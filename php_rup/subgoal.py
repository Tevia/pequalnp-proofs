import sys
from php_sat import solve, show
N = 4; v = lambda i, j: N * i + j
h, T = int(sys.argv[1]), int(sys.argv[2])
target = {(v(2, 0), False)}
run = solve(5, 4, h + 1, T, fixed_clauses={h + 1: target}, last_empty=False)
if run:
    for C in run: print("  ", show(C, N))
