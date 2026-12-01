"""Monotone promise tables: general floor (all t) by the mirror, smallest NOT-free circuit (t = 0 only)."""
import sys, time, json, threading
import kerncegar, promise, promise_mirror, selection, seltest

def try_t0(sel, T, K, n, node_limit):
    enc = selection.encode(sel, T)
    S = kerncegar.TracingSearch(NN=enc["NN"], AA=enc["AA"], HX=enc["HX"], HY=enc["HY"], rawP=enc["rawP"], TG=enc["TG"], cutMasks=[])
    S.node_limit = node_limit; m = S.mz(0); inputs_sig = [p & m for p in enc["rawP"]]
    try:
        r = S.chk([], [], 0, K, 0, (1 << 69) - 1, 1)
    except kerncegar.Found as fnd:
        return 'circuit', kerncegar.rebuild(fnd.trail, fnd.last, inputs_sig, n)
    except seltest.Budget:
        return 'budget', None
    return ('open' if r else 'refuted'), None

def run(n, m, M, k_from, k_to, node_limit=60_000_000, log=print):
    N, rows, g, T, sel = promise_mirror.build(n, m, M)
    floor = None
    for K in range(k_from, k_to + 1):
        t0 = time.time(); res, info = kerncegar.try_k(sel, T, K, n=N, node_limit=node_limit)
        log(f"general K={K}: {res} ({time.time()-t0:.1f}s)")
        if res == 'refuted': floor = K + 1; continue
        break
    log(f"general floor: {floor}")
    for K in range(floor or k_from, k_to + 1):
        t0 = time.time(); res, info = try_t0(sel, T, K, N, node_limit)
        if res == 'circuit':
            gates, out = info
            ok = all(kerncegar.evaluate(N, gates, out, r) == g(r) for r in rows) and all(op != 'not' for op, _ in gates)
            log(f"monotone K={K}: circuit, right on promised rows and NOT-free: {ok} ({time.time()-t0:.1f}s)")
            if ok: return floor, K, gates, out
        else:
            log(f"monotone K={K}: {res} ({time.time()-t0:.1f}s)")
    return floor, None, None, None

if __name__ == '__main__':
    n, m, M, a, b = map(int, sys.argv[1:6])
    def go():
        fl, k, gates, out = run(n, m, M, a, b, log=lambda s: print(s, flush=True))
        print("RESULT", json.dumps({"floor": fl, "mono_k": k, "gates": gates, "out": out}), flush=True)
    threading.stack_size(1 << 29); th = threading.Thread(target=go); th.start(); th.join()
