import sys
from php_sat import solve, show
N = 4; v = lambda i, j: N * i + j
ax = [(0, 1 << v(k, 0)) for k in (2, 3, 4)]   # units -x20 -x30 -x40 as axioms
for L in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    run = solve(5, 4, L, 8, axioms=ax, sym=False) if False else solve(5, 4, L, 8, axioms=ax)
    if run:
        for C in run: print("  ", show(C, N))
        break
