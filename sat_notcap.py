"""SAT circuit search on the promised rows with at most `cap` NOT gates."""
import sys, json, time
from pysat.card import CardEnc
from pysat.solvers import Cadical153
import enc, value, promise
n, m, M, s, cap = map(int, sys.argv[1:6])
N = n + m; rows = promise.rep_rows(n, m); g = promise.g_mask(n, m, M)
F = enc.enc2(N, s, g, rows)
wd, ix, P, Q, L, tb = enc.make(N, s)
dim = lambda c: [(l // 2) if l % 2 == 0 else -(l // 2) for l in c]
cls = [dim(c) for c in F]
top = max(abs(x) for c in cls for x in c)
nots = [ix(0, j, 3) + 1 for j in range(s)]                  # DIMACS var of "gate j is NOT"
cls += CardEnc.atmost(nots, cap, top_id=top).clauses
S = Cadical153(bootstrap_with=cls); t0 = time.time(); r = S.solve()
if r:
    gates, out = value.decode(N, s, S.get_model())
    ok = all(value.evaluate(N, gates, out, row) == g(row) for row in rows)
    print(f"s={s} cap={cap}: SAT {time.time()-t0:.0f}s ok={ok} nots={sum(op=='not' for op,_ in gates)} " + json.dumps({"gates": gates, "out": out}), flush=True)
else:
    print(f"s={s} cap={cap}: UNSAT {time.time()-t0:.0f}s", flush=True)
