"""Exact circuit size of an n-input function given by its truth-table number T, with a Lean proof."""
import sys, time, json
import enc, cert, genlean

def decode(n, s, model):
    wd, ix, P, Q, L, tb = enc.make(n, s)
    true = set(v for v in model if v > 0)
    isT = lambda v: (v + 1) in true          # checker variable v+1 <-> DIMACS var v+1
    gates = []
    for j in range(s):
        ops = [o for o in range(4) if isT(ix(0, j, o))]
        s1 = [k for k in range(n + j + 1) if isT(ix(1, j, k))]
        s2 = [k for k in range(n + j + 1) if isT(ix(2, j, k))]
        o = ops[0]
        if o == 2: gates.append(('and', []))          # padding = TRUE
        elif o == 3: gates.append(('not', [s1[0]]))
        else: gates.append((('and', 'or')[o], [s1[0], s2[0]]))
    outs = [k for k in range(n + s + 1) if isT(ix(6, 0, k))]
    return gates, outs[0]

def evaluate(n, gates, out, x):
    w = [(x >> i) & 1 for i in range(n)]
    for o, ins in gates:
        v = [w[i] if i < len(w) else 0 for i in ins]
        w.append(int(all(v)) if o == 'and' else int(any(v)) if o == 'or' else 1 - (v[0] if v else 0))
    return w[out] if out < len(w) else 0

def run(n, T, lo, hi, rows=None, log=print):
    g = enc.rowfun_from_table(T)
    rows = rows if rows is not None else list(range(2 ** n))
    last_unsat = None
    for s in range(lo, hi + 1):
        F = enc.enc2(n, s, g, rows)
        r, model, proof = cert.solve(F, log=lambda m: log(f"  s={s}: {m}"))
        if not r:
            last_unsat = (s, F, proof); continue
        gates, out = decode(n, s, model)
        ok = all(evaluate(n, gates, out, x) == ((T >> x) & 1) for x in range(2 ** n))
        log(f"  circuit with {s} gates: {gates} out {out}; correct on all rows: {ok}")
        assert ok
        return s, gates, out, last_unsat
    return None

if __name__ == '__main__':
    n, T, lo, hi = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    print(run(n, T, lo, hi)[:3])
