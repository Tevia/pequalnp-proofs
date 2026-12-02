"""Check a hand-written run for PHP(M,N): one clause per line, literals like x01 / -x01, '()' for empty."""
import sys
from php_search import setup, up, rup, show
def parse(s, N):
    p = n = 0
    for tok in s.replace('(', ' ').replace(')', ' ').replace('|', ' ').split():
        neg = tok.startswith('-'); t = tok.lstrip('-')[1:]
        v = N * int(t[0]) + int(t[1])
        if neg: n |= 1 << v
        else: p |= 1 << v
    return (p, n)
def check(M, N, lines):
    NV, F, _ = setup(M, N); G = list(F); ok = True
    for i, s in enumerate(lines, 1):
        C = parse(s, N); r = rup(G, C)
        print(f"{i:2d} {'ok ' if r else 'BAD'} {show(C, N)}"); ok &= r
        G.append(C)
    return ok
if __name__ == '__main__':
    M, N = int(sys.argv[1]), int(sys.argv[2])
    lines = [l.strip() for l in open(sys.argv[3]) if l.strip() and not l.startswith('#')]
    print("ALL OK" if check(M, N, lines) else "FAILED", len(lines), "clauses")
