"""Calibration: PHP(5,4), L=13, helpers 1..5 on pigeons 0,1 only, units -x20 -x30 -x40 at 6,7,8."""
from php_sat import solve, show
N = 4; v = lambda i, j: N * i + j
fixed = {6: {(v(2, 0), False)}, 7: {(v(3, 0), False)}, 8: {(v(4, 0), False)}}
al = {r: {v(i, j) for i in (0, 1) for j in range(N)} for r in range(1, 6)}
TS = 14
run = solve(5, 4, 13, TS, fixed_clauses=fixed, allowed_at=al)
if run:
    print("RUN (oldest first):")
    for C in run: print("  ", show(C, N))
