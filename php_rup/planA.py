"""Phase A: h helpers, then the units -x20, -x30, -x40 (no empty clause).  usage: planA.py h T [max_solutions]
Prints each solution found (blocking the helper contents after each)."""
import sys, time
from pysat.solvers import Cadical153
import php_sat
from php_sat import show
from php_search import rup
N = 4; v = lambda i, j: N * i + j
h, T = int(sys.argv[1]), int(sys.argv[2]); maxs = int(sys.argv[3]) if len(sys.argv) > 3 else 1
L = h + 3
fixed = {h + 1: {(v(2, 0), False)}, h + 2: {(v(3, 0), False)}, h + 3: {(v(4, 0), False)}}
t0 = time.time()
P, cl, lits, NV, F = php_sat.encode(5, 4, L, T, fixed_clauses=fixed, last_empty=False)
m = lambda r, l: P.id(("m", r, l))
print(f"phase A h={h} T={T}: {len(cl)} clauses", flush=True)
with Cadical153(bootstrap_with=cl) as S:
    for k in range(maxs):
        if not S.solve(): print(f"no more ({time.time()-t0:.0f}s)", flush=True); break
        model = set(x for x in S.get_model() if x > 0)
        run = [(sum(1 << u for u in range(NV) if m(r, (u, True)) in model),
                sum(1 << u for u in range(NV) if m(r, (u, False)) in model)) for r in range(1, L + 1)]
        G = list(F)
        for C in run: assert rup(G, C); G.append(C)
        print(f"SOL {k} ({time.time()-t0:.0f}s): " + " ; ".join(show(C, N) for C in run), flush=True)
        S.add_clause([-m(r, l) if m(r, l) in model else m(r, l) for r in range(1, h + 1) for l in lits])
