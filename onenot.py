"""Promise tables whose circuits may use at most one NOT (notCount C <= 1), and plain FanInTwo tables.

The floor comes from the FanInTwo bound of the template framework: a circuit with at most one NOT is a
FanInTwo circuit, so a refuted K-1 for all FanInTwo circuits refutes it for the restricted class too.
That settles the unit exactly when a K-gate circuit with at most one NOT exists (true for every merged
one-NOT table we tested: values 9, 10, 11, 12). The mirror's circuit is used when it has at most one NOT;
otherwise a time-boxed SAT search with the NOT cap looks for one."""
import sys, os, re, json, time, threading, multiprocessing as mp
import promise, promise_mirror, subbounds, genpromise, finish_promise, enc, value
from pysat.card import CardEnc
from pysat.solvers import Cadical153

def nots(gates):
    return sum(1 for op, _ in gates if op == 'not')

def _sat_cap(n, m, M, s, cap, q):
    N = n + m; rows = promise.rep_rows(n, m); g = promise.g_mask(n, m, M)
    F = enc.enc2(N, s, g, rows)
    wd, ix, P, Q, L, tb = enc.make(N, s)
    cls = [[(l // 2) if l % 2 == 0 else -(l // 2) for l in c] for c in F]
    top = max(abs(x) for c in cls for x in c)
    cls += CardEnc.atmost([ix(0, j, 3) + 1 for j in range(s)], cap, top_id=top).clauses
    S = Cadical153(bootstrap_with=cls)
    if not S.solve(): q.put(("unsat", None)); return
    gates, out = value.decode(N, s, S.get_model())
    ok = all(value.evaluate(N, gates, out, row) == g(row) for row in rows) and nots(gates) <= cap
    q.put(("sat", (gates, out)) if ok else ("bad", None))

def sat_cap(n, m, M, s, cap, seconds):
    q = mp.Queue(); p = mp.Process(target=_sat_cap, args=(n, m, M, s, cap, q)); p.start(); p.join(seconds)
    if p.is_alive(): p.terminate(); return "timeout", None
    return q.get() if not q.empty() else ("error", None)

def value_search(n, m, M, k_to, log, node_limit, k_from=1, plain_to=12):
    """Least K with a circuit by the plain mirror, up to `plain_to`. Above that, the proof's sub-bound
    hierarchy cannot be planned in reasonable time on 6x6 tables, so the unit is out of our reach."""
    import kerncegar
    N, rows, g, T, sel = promise_mirror.build(n, m, M)
    for K in range(k_from, min(plain_to, k_to) + 1):
        t0 = time.time(); res, info = kerncegar.try_k(sel, T, K, n=N, node_limit=node_limit)
        log(f"  K={K}: {res} ({time.time()-t0:.1f}s)")
        if res == 'refuted': continue
        if res == 'circuit':
            gates, out, t = info
            if K == k_from and K > 1: raise SystemExit("circuit at the first K tried; start lower")
            if not all(kerncegar.evaluate(N, gates, out, r) == g(r) for r in rows):
                # the rebuild can drop a final NOT step: the circuit then computes the complement
                if len(gates) < K and all(kerncegar.evaluate(N, gates, out, r) != g(r) for r in rows):
                    gates = list(gates) + [('not', [out])]; out = N + len(gates) - 1
                    if all(kerncegar.evaluate(N, gates, out, r) == g(r) for r in rows):
                        log(f"  K={K}: restored the final NOT the rebuild dropped")
                        return K, gates, out, sel, T
                log(f"  K={K}: the mirror's circuit is right on the selection only; a real one is searched by SAT")
                return K, None, None, sel, T
            return K, gates, out, sel, T
        raise SystemExit(f"K={K}: search over budget")
    raise SystemExit(f"value above {min(plain_to, k_to)}: beyond our reach")

def solve(n, m, M, k_to, log, cap=1, sat_seconds=600, node_limit=60_000_000, k_from=1):
    """Returns (k, gates, out, sel, T) with a k-gate circuit of at most `cap` NOTs and a refutable k-1."""
    k, gates, out, sel, T = value_search(n, m, M, k_to, log, node_limit, k_from)
    log(f"floor {k}; mirror circuit: " + ("none valid" if gates is None else f"{nots(gates)} NOT gates"))
    if gates is None or (cap is not None and nots(gates) > cap):
        c = cap if cap is not None else k
        st, circ = sat_cap(n, m, M, k, c, sat_seconds)
        log(f"SAT for {k} gates with at most {c} NOT: {st}")
        if st != "sat": raise SystemExit(f"no {k}-gate circuit with at most {c} NOT found ({st})")
        gates, out = circ
    return k, gates, out, sel, T

MAX_NODES = int(os.environ.get("PNP_MAX_NODES", "110000"))   # total kernel search nodes per proof

def hierarchy_cost(S, l2, l3, root_K):
    c = sum(subbounds.refutes(S, [], Z, L - 1)[1] for Z, L in l3)
    for Z, L in l2:
        c += subbounds.refutes(S, [e for e in l3 if (e[0] & Z) == Z and e[0] != Z], Z, L - 1)[1]
    ok, cr = subbounds.refutes_b_count(S, [e for e in l2 + l3 if e[1] >= 6], 0, root_K, 2_000_000)
    return (c + cr) if ok else None

def plan_small(S, n_lines, root_K, log, limits=(3_000, 5_000, 7_000, 10_000, 14_000, 20_000, 30_000)):
    """Sub-bounds planned with a small per-step budget keep every kernel search small; pick the cheapest."""
    best = None
    for lim in limits:
        l2, l3 = subbounds.plan_hierarchy_b(S, n_lines, root_K, limit=lim, log=lambda s: None)
        cost = hierarchy_cost(S, l2, l3, root_K)
        log(f"plan with step budget {lim}: {len(l2)}+{len(l3)} sub-bounds, total nodes {cost}")
        if cost is not None and (best is None or cost < best[2]): best = (l2, l3, cost)
        if best is not None and best[2] <= 40_000: break
    if best is None: raise SystemExit("root not refuted with any planned hierarchy")
    if best[2] > 40_000:
        best = refine(S, best[0], best[1], root_K, log)
    return best

def refine(S, l2, l3, root_K, log, seconds=240):
    """Greedy: lower or drop single sub-bounds while the total kernel search shrinks."""
    t0 = time.time()
    own3 = {}
    def c3(Z, L):
        if (Z, L) not in own3: own3[(Z, L)] = subbounds.refutes(S, [], Z, L - 1)[1]
        return own3[(Z, L)]
    def c2(Z, L, l3_):
        return subbounds.refutes(S, [e for e in l3_ if (e[0] & Z) == Z and e[0] != Z], Z, L - 1)[1]
    def croot(l2_, l3_):
        ok, c = subbounds.refutes_b_count(S, [e for e in l2_ + l3_ if e[1] >= 6], 0, root_K, 400_000)
        return c if ok else None
    L3 = dict(l3); L2 = dict(l2)
    cost2 = {Z: c2(Z, L, l3) for Z, L in l2}
    cr = croot(l2, l3)
    total = sum(c3(Z, L) for Z, L in l3) + sum(cost2.values()) + cr
    improved = True
    while improved and time.time() - t0 < seconds:
        improved = False
        for Z in sorted(L3, key=lambda z: -c3(z, L3[z])):
            if time.time() - t0 > seconds: break
            L = L3[Z]
            trial = dict(L3)
            if L - 1 >= 6: trial[Z] = L - 1
            else: del trial[Z]
            t3 = sorted(trial.items())
            hit = [Z2 for Z2 in L2 if (Z & Z2) == Z2 and Z != Z2]
            new2 = dict(cost2); new2.update({Z2: c2(Z2, L2[Z2], t3) for Z2 in hit})
            r = croot(sorted(L2.items()), t3)
            if r is None: continue
            tot = sum(c3(z, l) for z, l in t3) + sum(new2.values()) + r
            if tot < total:
                L3, cost2, total, improved = trial, new2, tot, True
    log(f"refined plan: total nodes {total} ({time.time()-t0:.0f}s)")
    return sorted(L2.items()), sorted(L3.items()), total

def chunk_sel_rows(final, n, m, NN, chunk=150):
    """Split the selected-rows theorem into chunks: one decide over all 2*NN points peaks ~2 GB in the kernel."""
    N = n + m
    row = lambda kk: f"(fun v : Fin {N} => (rawP.getD v.val 0).testBit {kk})"
    head = (f"set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
            f"theorem sel_rows : ∀ k < 2 * NN, (mz 0).testBit k = true → ∃ u : Fin {n}, ∃ v : Fin {m},\n"
            f"    List.ofFn {row('k')} = oneEach u v ∧ f {row('k')} = Atab u v := by\n  decide +kernel\n")
    assert final.count(head) == 1, "sel_rows block not found"
    total = 2 * NN; starts = list(range(0, total, chunk))
    parts = []
    for i, a in enumerate(starts):
        ln = min(chunk, total - a); kk = f"(k + {a})"
        parts.append(f"set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
                     f"theorem sel_rows_c{i} : ∀ k < {ln}, (mz 0).testBit {kk} = true → ∃ u : Fin {n}, ∃ v : Fin {m},\n"
                     f"    List.ofFn {row(kk)} = oneEach u v ∧ f {row(kk)} = Atab u v := by\n  decide +kernel\n\n")
    body = (f"theorem sel_rows : ∀ k < 2 * NN, (mz 0).testBit k = true → ∃ u : Fin {n}, ∃ v : Fin {m},\n"
            f"    List.ofFn {row('k')} = oneEach u v ∧ f {row('k')} = Atab u v := by\n"
            f"  intro k hk\n  have hNN : 2 * NN = {total} := by decide\n  rw [hNN] at hk\n")
    for i, a in enumerate(starts):
        b = min(a + chunk, total)
        step = (f"have h := sel_rows_c{i} (k - {a}) (by omega)\n"
                f"    rw [Nat.sub_add_cancel (by omega : {a} ≤ k)] at h\n    exact h\n")
        if i < len(starts) - 1:
            body += f"  by_cases h{i} : k < {b}\n  · {step}"
        else:
            body += f"  {step.replace(chr(10) + '    ', chr(10) + '  ')}"
    return final.replace(head, "".join(parts) + body)

MAX_STEP = int(os.environ.get("PNP_MAX_STEP", "20000"))   # largest single kernel search (memory follows it)

def plan3(S, n_lines, root_K, log, combos=((3_000, 3_000, 3_000), (3_000, 10_000, 30_000), (10_000, 10_000, 30_000), (3_000, 10_000, 10_000))):
    """Three levels of cuts (template rt3/rt2/rt1); keep the plan whose largest kernel step is smallest."""
    best = None
    for lims in combos:
        lv1, lv2, lv3 = subbounds.plan_hierarchy3_b(S, n_lines, root_K, lims=lims, log=lambda s: None)
        c = subbounds.cost3(S, lv1, lv2, lv3, root_K)
        log(f"3-level plan {lims}: {len(lv1)}+{len(lv2)}+{len(lv3)} sub-bounds, (total, largest) {c}")
        if c is None: continue
        if best is None or (c[1], c[0]) < (best[4], best[3]): best = (lv1, lv2, lv3, c[0], c[1])
        if best[4] <= 5_000 and best[3] <= 60_000: break
    if best is None: raise SystemExit("root not refuted with any three-level plan")
    return best

def pack(entries, costs, cap, max_groups=48):
    """Greedy bins of entries whose kernel searches add up to at most `cap` nodes (raised if too many bins)."""
    while True:
        bins = []
        for e, c in sorted(zip(entries, costs), key=lambda x: -x[1]):
            for b in bins:
                if b[0] + c <= cap: b[0] += c; b[1].append(e); break
            else:
                bins.append([c, [e]])
        if len(bins) <= max_groups: return [b[1] for b in bins]
        cap = int(cap * 1.5)

def group_levels(S, l1, l2, l3, cap=3_000):
    c3 = [subbounds.refutes(S, [], Z, L - 1)[1] for Z, L in l3]
    c2 = [subbounds.refutes(S, subbounds.pr_list(l3, Z), Z, L - 1)[1] for Z, L in l2]
    c1 = [subbounds.refutes(S, subbounds.pr_list(l2 + l3, Z), Z, L - 1)[1] for Z, L in l1]
    return {3: pack(l3, c3, max(cap, max(c3, default=0))), 2: pack(l2, c2, max(cap, max(c2, default=0))),
            1: pack(l1, c1, max(cap, max(c1, default=0)))}

def build_proof(mod, n, m, M, k, gates, out, sel, T, stmt, imports, log, onenot=True, monotone=False):
    S0, enc0 = subbounds.search_for(sel, T, [])
    masks = subbounds.line_masks(enc0, n, m)
    S, encm = subbounds.search_for(sel, T, masks)
    l1, l2, l3, cost, biggest = plan3(S, n + m, k - 1, log)
    log(f"hierarchy: {len(l1)}+{len(l2)}+{len(l3)} sub-bounds; kernel search nodes {cost}, largest step {biggest}")
    if cost > MAX_NODES or biggest > MAX_STEP:
        raise SystemExit(f"proof too heavy for the checker ({cost} search nodes, largest step {biggest})")
    src = genpromise.generate(open(finish_promise.TEMPLATE).read(), mod, n, m, M, k, encm, gates, out,
                              cut_masks=masks, entries={"groups": group_levels(S, l1, l2, l3)}, onenot=onenot, monotone=monotone)
    src = chunk_sel_rows(src, n, m, encm["NN"])
    body, sep, _ = src.partition(f"theorem PEqualNP.Outside.{mod} :"); assert sep
    # the unit's own imports replace the template's
    lines = body.split("\n"); i = 0
    while i < len(lines) and (lines[i].startswith("import ") or not lines[i].strip()): i += 1
    body = "\n".join(imports) + "\n\n" + "\n".join(lines[i:])
    full = f"PEqualNP.Outside.{mod}"
    hyp = "fun C hC _ _ hr" if onenot else "fun C hC _ hr"
    lower = f"{full}.lowerP C ({full}.mono_fan C hC) hr" if monotone else f"{full}.lowerP C hC hr"
    final = body + f"theorem {full} :" + stmt + f" :=\n  ⟨⟨{full}.witness, {full}.upperP⟩, {hyp} => {lower}⟩\n"
    assert '"' not in final and len(final.encode()) < 512 * 1024
    return final

def skeleton_parts(path, mod):
    skel = open(path).read()
    imports = [l for l in skel.split("\n") if l.startswith("import ")]
    _, sep, rest = skel.partition(f"theorem PEqualNP.Outside.{mod} :"); assert sep
    stmt = rest.rstrip(); assert stmt.endswith("sorry"); stmt = stmt[:-len("sorry")].rstrip()
    assert stmt.endswith(":= by"); stmt = stmt[:-len(":= by")].rstrip()
    return stmt, imports

def main(unit, log=print):
    gap = json.load(open(f"{finish_promise.REPO}/.pnp/{unit}.json"))["gap"]
    tpl = gap["template"]
    if "Monotone2" in tpl: return "SKIP AND/OR-only form"
    onenot = "notCount C ≤ 1" in tpl
    if "notCount" in tpl and not onenot: return "SKIP other NOT cap"
    n, m, M = finish_promise.parse(tpl)
    k, gates, out, sel, T = solve(n, m, M, min(15, int(gap.get("value_max", 15))), log, cap=1 if onenot else None)
    num = unit.split('-')[-1]; mod = f"V_meta_{num}__k{k}"; path = f"{finish_promise.REPO}/lean/PEqualNP/Outside/{mod}.lean"
    rc, msg = finish_promise.run(["tools/pnp.sh", "value", unit, str(k)]); log("value: " + msg.strip()[-160:])
    stmt, imports = skeleton_parts(path, mod)
    final = build_proof(mod, n, m, M, k, gates, out, sel, T, stmt, imports, log, onenot=onenot)
    open(path, "w").write(final); log(f"wrote {path} ({len(final)} bytes); checking...")
    t0 = time.time(); rc, msg = finish_promise.run(["tools/pnp.sh", "check", unit], timeout=3000)
    log(f"check exit {rc} after {time.time()-t0:.0f}s: " + msg.strip()[-400:])
    return f"CHECKED {k} {path}" if rc == 0 else f"FAILED {k} {path}"

if __name__ == '__main__':
    res = {}
    def go(): res["r"] = main(sys.argv[1], log=lambda s: print(s, flush=True))
    threading.stack_size(1 << 29); th = threading.Thread(target=go); th.start(); th.join()
    print("RESULT", res.get("r"), flush=True)
