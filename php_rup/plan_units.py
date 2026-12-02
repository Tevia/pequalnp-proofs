"""PHP(5,4), L=12: the k clauses before the empty one are units; the first of them is -x00 (any negative
unit is -x00 up to symmetry).  usage: plan_units.py k"""
import sys
from pysat.formula import IDPool
from pysat.solvers import Cadical153
from pysat.card import CardEnc
import time
import php_sat
from php_sat import show
from php_search import rup
N = 4; L = 12; T = 8
k = int(sys.argv[1])
t0 = time.time()
P, cl, lits, NV, F = php_sat.encode(5, 4, L, T, fixed_clauses={L - k: {(0, False)}})
m = lambda r, l: P.id(("m", r, l))
for r in range(L - k + 1, L):
    cl += CardEnc.equals([m(r, l) for l in lits], 1, vpool=P).clauses
print(f"k={k}: {P.top} vars, {len(cl)} clauses", flush=True)
with Cadical153(bootstrap_with=cl) as S:
    ok = S.solve(); print("SAT" if ok else "UNSAT", f"({time.time()-t0:.0f}s)", flush=True)
    if ok:
        model = set(x for x in S.get_model() if x > 0)
        run = [(sum(1 << v for v in range(NV) if m(r, (v, True)) in model),
                sum(1 << v for v in range(NV) if m(r, (v, False)) in model)) for r in range(1, L + 1)]
        G = list(F)
        for C in run: assert rup(G, C); G.append(C)
        print("RUN (oldest first):")
        for C in run: print("  ", show(C, N))
