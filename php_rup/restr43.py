import sys
from php_sat import solve, show
N = 3; v = lambda i, j: N * i + j
pig = [int(c) for c in sys.argv[1]]
allowed = {v(i, j) for i in pig for j in range(N)}
for L in range(4, 8):
    run = solve(4, 3, L, 8, allowed=allowed)
    if run:
        for C in run: print("  ", show(C, N))
        break
