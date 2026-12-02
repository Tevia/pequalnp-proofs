"""Given a fixed prefix (run file) and a target clause, find the fewest helpers h so that prefix + h helpers +
target is a RUP run.  usage: seq.py prefix.txt "target" hmax T"""
import sys, time
from php_sat import solve, show
from runchk import parse
N = 4
pre = [parse(l.strip(), N) for l in open(sys.argv[1]) if l.strip() and not l.startswith('#')]
tgt = parse(sys.argv[2], N); hmax, T = int(sys.argv[3]), int(sys.argv[4])
def lits_of(C):
    p, n = C
    return {(v, True) for v in range(20) if (p >> v) & 1} | {(v, False) for v in range(20) if (n >> v) & 1}
for h in range(0, hmax + 1):
    L = len(pre) + h + 1
    fixed = {i + 1: lits_of(C) for i, C in enumerate(pre)}; fixed[L] = lits_of(tgt)
    run = solve(5, 4, L, T, fixed_clauses=fixed, last_empty=False)
    if run:
        print(f"h={h}: RUN")
        for C in run: print("  ", show(C, N))
        break
