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

def value_search(n, m, M, k_to, log, node_limit, k_from=1, plain_to=11):
    """Least K with a circuit: the plain mirror up to `plain_to`, then the sub-bound hierarchy (sound pruning)."""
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
                raise SystemExit(f"K={K}: mirror circuit wrong on promised rows")
            return K, gates, out, sel, T
        k_from = K; break
    else:
        k_from = min(plain_to, k_to) + 1
    for K in range(k_from, k_to + 1):
        try:
            return promise_mirror.solve_hier(n, m, M, K, K, log=lambda s: log("  " + s))
        except SystemExit as e:
            if "no value found" in str(e): continue      # K refuted with the hierarchy
            raise
    raise SystemExit("no value found up to k_to")

def solve(n, m, M, k_to, log, cap=1, sat_seconds=600, node_limit=60_000_000, k_from=1):
    """Returns (k, gates, out, sel, T) with a k-gate circuit of at most `cap` NOTs and a refutable k-1."""
    k, gates, out, sel, T = value_search(n, m, M, k_to, log, node_limit, k_from)
    log(f"general value {k}; mirror circuit has {nots(gates)} NOT gates")
    if cap is not None and nots(gates) > cap:
        st, circ = sat_cap(n, m, M, k, cap, sat_seconds)
        log(f"SAT for {k} gates with at most {cap} NOT: {st}")
        if st != "sat": raise SystemExit(f"no {k}-gate circuit with at most {cap} NOT found ({st})")
        gates, out = circ
    return k, gates, out, sel, T

def build_proof(mod, n, m, M, k, gates, out, sel, T, stmt, imports, log, onenot=True, monotone=False):
    S0, enc0 = subbounds.search_for(sel, T, [])
    masks = subbounds.line_masks(enc0, n, m)
    S, encm = subbounds.search_for(sel, T, masks)
    l2, l3 = subbounds.plan_hierarchy_b(S, n + m, k - 1, log=log)
    rt = [e for e in l2 + l3 if e[1] >= 6]
    if subbounds.refutes_b(S, rt, 0, k - 1, 50_000_000) is not True:
        raise SystemExit("root not refuted with the hierarchy")
    log(f"hierarchy: {len(l2)} level-2, {len(l3)} level-3 sub-bounds")
    src = genpromise.generate(open(finish_promise.TEMPLATE).read(), mod, n, m, M, k, encm, gates, out,
                              cut_masks=masks, entries={2: l2, 3: l3}, onenot=onenot, monotone=monotone)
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
