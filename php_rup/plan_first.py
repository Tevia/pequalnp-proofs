"""PHP(5,4), L=12: clause q is the unit -x20 (up to symmetry, the first negative unit); everything else free.
usage: plan_first.py q"""
import sys
from php_sat import solve, show
N = 4; v = lambda i, j: N * i + j
q = int(sys.argv[1])
TS = {"default": 8, **{s: 12 for s in range(9, 13)}}
run = solve(5, 4, 12, TS, fixed_clauses={q: {(v(2, 0), False)}})
if run:
    print("RUN (oldest first):")
    for C in run: print("  ", show(C, N))
