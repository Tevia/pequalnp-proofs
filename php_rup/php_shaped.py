import sys
from php_sat import solve, show
N = 4
v = lambda i, j: N * i + j
pos = lambda i, j: (v(i, j), True); neg = lambda i, j: (v(i, j), False)
helpers, T = int(sys.argv[1]), int(sys.argv[2])
tail = [[neg(2, 0)], [neg(3, 0)], [neg(4, 0)], [pos(2, 1)], [pos(3, 2)], []]
L = helpers + len(tail)
fixed = {helpers + 1 + k: set(c) for k, c in enumerate(tail)}
run = solve(5, 4, L, T, fixed_clauses=fixed)
if run:
    print("RUN (oldest first):")
    for C in run: print("  ", show(C, N))
