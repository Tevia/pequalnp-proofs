"""Exact representation size for a promise table (Represents A, n x m, one active row and one column),
via enc2 on the n*m promised rows, in the row order and value lookup of Library.LRAT.PromiseGen."""
import sys, time, json
import enc, cert, value

def rep_rows(n, m): return [2 ** u + 2 ** (n + v) for u in range(n) for v in range(m)]
def g_mask(n, m, M):
    def g(r):
        lo, hi = r % (2 ** n), r // (2 ** n)
        return (M >> (m * (lo.bit_length() - 1) + (hi.bit_length() - 1))) & 1 == 1
    return g

def decode_eval(N, gates, out, r):
    return value.evaluate(N, gates, out, r)

def search(n, m, M, lo, hi, log=print):
    N = n + m; rows = rep_rows(n, m); g = g_mask(n, m, M)
    last_unsat = None
    for s in range(lo, hi + 1):
        F = enc.enc2(N, s, g, rows)
        t0 = time.time(); r, model, proof = cert.solve(F, log=lambda x: None)
        log(f"s={s}: {'SAT' if r else 'UNSAT'} in {time.time()-t0:.1f}s" + ("" if r else f", proof lines {len(proof)}"))
        if not r: last_unsat = (s, F, proof); continue
        gates, out = value.decode(N, s, model)
        ok = all(value.evaluate(N, gates, out, row) == g(row) for row in rows)
        log(f"  circuit {gates} out {out}; right on all {len(rows)} promised rows: {ok}")
        assert ok
        return s, gates, out, last_unsat
    return None

if __name__ == '__main__':
    n, m, M, lo, hi = map(int, sys.argv[1:6])
    res = search(n, m, M, lo, hi)
    if res: print("RESULT", json.dumps({"k": res[0], "gates": res[1], "out": res[2]}))
