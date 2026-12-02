"""PHP(5,4), L given: helpers 1..p-1 use only pigeons 0,1 and the hole-0 column; units -x20 -x30 -x40 at
p, p+1, p+2; the rest free; the last clause empty.  usage: plan3r.py L p T"""
import sys
from php_sat import solve, show
N = 4; v = lambda i, j: N * i + j
L, p, T = map(int, sys.argv[1:4])
fixed = {p: {(v(2, 0), False)}, p + 1: {(v(3, 0), False)}, p + 2: {(v(4, 0), False)}}
R = {v(i, j) for i in (0, 1) for j in range(N)} | {v(i, 0) for i in range(5)}
al = {r: R for r in range(1, p)}
run = solve(5, 4, L, T, fixed_clauses=fixed, allowed_at=al)
if run:
    print("RUN (oldest first):")
    for C in run: print("  ", show(C, N))
