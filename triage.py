"""Fast triage of a value unit: lower bound (direct SAT to 8, then chains), circuit search at that bound."""
import sys, time, multiprocessing as mp
import enc, cert, value, chain, cegar_sat

def lower_bound(n, T, log):
    lb = 0
    for s in range(0, 9):
        F = enc.enc2(n, s, enc.rowfun_from_table(T), list(range(2 ** n)))
        r, model, _ = cert.solve(F, log=lambda m: None)
        if r:
            gates, out = value.decode(n, s, model)
            log(f"exact by direct SAT: k={s}")
            return s, True, (gates, out)
        lb = s + 1
    log(f"direct SAT: k >= {lb}")
    best = None
    for L in range(lb, lb + 4):
        found = chain.find(T, n, L, depths=(3,), log=log)
        if found is None: break
        best = (L, found)
    return (best[0] if best else lb), False, best

if __name__ == '__main__':
    n, T = int(sys.argv[1]), int(sys.argv[2])
    log = lambda m: print(m, flush=True)
    lb, exact, info = lower_bound(n, T, log)
    log(f"LOWER {lb} exact={exact}")
    if not exact:
        res = cegar_sat.find_circuit(n, lb, T, log=log)
        log(f"UPPER at {lb}: {'FOUND' if res else 'NONE'}")
