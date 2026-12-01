"""Quick triage and finish for a promise-table value unit (AND/OR/NOT form only).
Floor by the mirror (budget per step), circuit at the floor by SAT (time-boxed); if they meet, plan the
sub-bound hierarchy, generate the proof into the desk skeleton, run tools/pnp.sh check.
Exit status / last line: RESULT CHECKED|FAILED|SKIP <reason>."""
import sys, os, json, time, threading, multiprocessing as mp
import promise, promise_mirror, subbounds, genpromise, selection, finish_promise, enc, cert, value

def sat_circuit(n, m, M, s, q):
    N = n + m; rows = promise.rep_rows(n, m); g = promise.g_mask(n, m, M)
    r, model, _ = cert.solve(enc.enc2(N, s, g, rows), log=lambda x: None)
    if not r: q.put(("unsat", None)); return
    gates, out = value.decode(N, s, model)
    ok = all(value.evaluate(N, gates, out, row) == g(row) for row in rows)
    q.put(("sat", (gates, out)) if ok else ("bad", None))

def sat_timeboxed(n, m, M, s, seconds):
    q = mp.Queue(); p = mp.Process(target=sat_circuit, args=(n, m, M, s, q)); p.start(); p.join(seconds)
    if p.is_alive(): p.terminate(); return "timeout", None
    return q.get() if not q.empty() else ("error", None)

def floor_climb(n, m, M, budget, log):
    N, rows, g, T, sel = promise_mirror.build(n, m, M)
    S, enc_ = subbounds.search_for(sel, T, [])
    F = 0
    for K in range(0, 16):
        t0 = time.time(); r = subbounds.refutes_b(S, [], 0, K, budget)
        log(f"  floor K={K}: {r} ({time.time()-t0:.0f}s)")
        if r is not True: break
        F = K + 1
    return F

def main(unit, log=print, floor_budget=20_000_000, sat_seconds=300):
    gap = json.load(open(f"{finish_promise.REPO}/.pnp/{unit}.json"))["gap"]
    tpl = gap["template"]
    if "Monotone2" in tpl: return "SKIP AND/OR-only (monotone) form"
    n, m, M = finish_promise.parse(tpl)
    F = floor_climb(n, m, M, floor_budget, log)
    log(f"floor {F}")
    if F < 1: return "SKIP no floor"
    status, circ = sat_timeboxed(n, m, M, F, sat_seconds)
    log(f"SAT at {F}: {status}")
    if status != "sat": return f"SKIP no {F}-gate circuit within {sat_seconds}s ({status})"
    gates, out = circ; k = F
    N, rows, g, T, sel = promise_mirror.build(n, m, M)
    S0, enc0 = subbounds.search_for(sel, T, [])
    masks = subbounds.line_masks(enc0, n, m)
    S, encm = subbounds.search_for(sel, T, masks)
    l2, l3 = subbounds.plan_hierarchy_b(S, n + m, k - 1, log=log)
    rt = [e for e in l2 + l3 if e[1] >= 6]
    if subbounds.refutes_b(S, rt, 0, k - 1, 50_000_000) is not True: return "SKIP root not refuted with the hierarchy"
    num = unit.split('-')[-1]; mod = f"V_meta_{num}__k{k}"; path = f"{finish_promise.REPO}/lean/PEqualNP/Outside/{mod}.lean"
    rc, msg = finish_promise.run(["tools/pnp.sh", "value", unit, str(k)]); log("value: " + msg.strip()[-160:])
    skel = open(path).read()
    _, sep, rest = skel.partition(f"theorem PEqualNP.Outside.{mod} :")
    stmt = rest.rstrip()[:-len("sorry")].rstrip(); stmt = stmt[:-len(":= by")].rstrip()
    src = genpromise.generate(open(finish_promise.TEMPLATE).read(), mod, n, m, M, k, encm, gates, out, cut_masks=masks, entries={2: l2, 3: l3})
    body, sep2, _ = src.partition(f"theorem PEqualNP.Outside.{mod} :")
    full = f"PEqualNP.Outside.{mod}"
    final = body + f"theorem {full} :" + stmt + f" :=\n  ⟨⟨{full}.witness, {full}.upperP⟩, fun C hC _ hr => {full}.lowerP C hC hr⟩\n"
    assert '"' not in final and len(final.encode()) < 512 * 1024
    open(path, "w").write(final); log(f"wrote {path} ({len(final)} bytes); checking...")
    t0 = time.time(); rc, msg = finish_promise.run(["tools/pnp.sh", "check", unit], timeout=3000)
    log(f"check exit {rc} after {time.time()-t0:.0f}s: " + msg.strip()[-400:])
    return f"CHECKED {k} {path}" if rc == 0 else f"FAILED {k} {path}"

if __name__ == '__main__':
    res = {}
    def go(): res["r"] = main(sys.argv[1], log=lambda s: print(s, flush=True))
    threading.stack_size(1 << 29); th = threading.Thread(target=go); th.start(); th.join()
    print("RESULT", res.get("r"), flush=True)
