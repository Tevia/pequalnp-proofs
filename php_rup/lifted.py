import sys
from php_sat import solve, show
from php_search import setup, rup
N = 4; v = lambda i, j: N * i + j
P_ = lambda i, j: (v(i, j), True); N_ = lambda i, j: (v(i, j), False)
L, T = int(sys.argv[1]), int(sys.argv[2])
# the 4-pigeon run (x00|-x11), -x20, -x30, x21 lifted under x11 (pigeon 1 in hole 1): sub-pigeons 0,1,2,3 ->
# pigeons 0,2,3,4; sub-holes 0,1,2 -> holes 0,2,3; every clause gets -x11
opening = [{P_(0, 0), N_(2, 2), N_(1, 1)}, {N_(3, 0), N_(1, 1)}, {N_(4, 0), N_(1, 1)}, {P_(3, 2), N_(1, 1)}]
NV, F, _ = setup(5, 4)
G = list(F)
for c in opening:
    C = (sum(1 << x for x, s in c if s), sum(1 << x for x, s in c if not s))
    print(show(C, N), "RUP:", rup(G, C)); G.append(C)
fixed = {k + 1: c for k, c in enumerate(opening)}
run = solve(5, 4, L, T, fixed_clauses=fixed)
if run:
    print("RUN (oldest first):")
    for C in run: print("  ", show(C, N))
