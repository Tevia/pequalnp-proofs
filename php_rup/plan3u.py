"""PHP(5,4), L=12: helpers 1..p-1, units -x20,-x30,-x40 at p,p+1,p+2, the rest free, the last clause empty.
usage: plan3u.py p restrict(0/1)  -- restrict=1 limits the helpers to pigeons 0 and 1"""
import sys
from php_sat import solve, show
N = 4; v = lambda i, j: N * i + j
p, restrict = int(sys.argv[1]), int(sys.argv[2])
fixed = {p: {(v(2, 0), False)}, p + 1: {(v(3, 0), False)}, p + 2: {(v(4, 0), False)}}
al = {r: {v(i, j) for i in (0, 1) for j in range(N)} for r in range(1, p)} if restrict else None
TS = {"default": 8, **{s: 12 for s in range(9, 13)}} if len(sys.argv) > 3 else 8
run = solve(5, 4, 12, TS, fixed_clauses=fixed, allowed_at=al)
if run:
    print("RUN (oldest first):")
    for C in run: print("  ", show(C, N))
