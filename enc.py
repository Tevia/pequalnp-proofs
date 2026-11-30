"""Python port of PEqualNP.Library.LRAT.LinkN.enc and LinkN2.enc2 (clause order preserved)."""
def make(n, s):
    wd = 2**n + n + s + 2
    ix = lambda kd, j, a: (kd*(s+1) + j)*wd + a
    P = lambda v: 2*v + 2
    Q = lambda v: 2*v + 3
    L = lambda v, b: P(v) if b else Q(v)
    tb = lambda r, k: (r >> k) & 1 == 1
    return wd, ix, P, Q, L, tb

def enc(n, s, g, rows):
    wd, ix, P, Q, L, tb = make(n, s)
    F = []
    # fOp
    for j in range(s): F.append([P(ix(0,j,0)), P(ix(0,j,1)), P(ix(0,j,2)), P(ix(0,j,3))])
    # fSrcAlo
    for e in (1, 2):
        for j in range(s): F.append([P(ix(e,j,k)) for k in range(n+j+1)])
    # fSrcEq
    def srcEq(e, j, k, r):
        if k < n: return [[Q(ix(e,j,k)), L(ix(e+3,j,r), tb(r,k))]]
        elif k < n + j:
            return [[Q(ix(e,j,k)), Q(ix(e+3,j,r)), P(ix(3,k-n,r))],
                    [Q(ix(e,j,k)), P(ix(e+3,j,r)), Q(ix(3,k-n,r))]]
        else: return [[Q(ix(e,j,k)), Q(ix(e+3,j,r))]]
    for e in (1, 2):
        for j in range(s):
            for r in rows:
                for k in range(n+j+1): F.extend(srcEq(e,j,k,r))
    # fGate
    for j in range(s):
        for r in rows:
            F.extend([[Q(ix(0,j,0)), Q(ix(3,j,r)), P(ix(4,j,r))],
                      [Q(ix(0,j,0)), Q(ix(3,j,r)), P(ix(5,j,r))],
                      [Q(ix(0,j,0)), P(ix(3,j,r)), Q(ix(4,j,r)), Q(ix(5,j,r))],
                      [Q(ix(0,j,1)), P(ix(3,j,r)), Q(ix(4,j,r))],
                      [Q(ix(0,j,1)), P(ix(3,j,r)), Q(ix(5,j,r))],
                      [Q(ix(0,j,1)), Q(ix(3,j,r)), P(ix(4,j,r)), P(ix(5,j,r))],
                      [Q(ix(0,j,2)), P(ix(3,j,r))],
                      [Q(ix(0,j,3)), P(ix(3,j,r)), P(ix(4,j,r))],
                      [Q(ix(0,j,3)), Q(ix(3,j,r)), Q(ix(4,j,r))]])
    # fOutAlo
    F.append([P(ix(6,0,k)) for k in range(n+s+1)])
    # fOutEq
    for r in rows:
        for k in range(n+s+1):
            if k < n:
                if tb(r,k) != g(r): F.append([Q(ix(6,0,k))])
            elif k < n + s: F.append([Q(ix(6,0,k)), L(ix(3,k-n,r), g(r))])
            else:
                if g(r): F.append([Q(ix(6,0,k))])
    # fOut
    if s != 0: F.append([P(ix(6,0,n+s-1)), P(ix(7,s-1,0))])
    # fPad
    for j in range(s):
        F.extend([[Q(ix(7,j,0)), P(ix(0,j,2))], [Q(ix(7,j,0)), P(ix(1,j,n+j))],
                  [Q(ix(7,j,0)), P(ix(2,j,n+j))], [P(ix(7,j,0)), Q(ix(0,j,2))],
                  [P(ix(7,j,0)), Q(ix(1,j,n+j))], [P(ix(7,j,0)), Q(ix(2,j,n+j))]])
    # fPre  (List.range (s - 1)) with natural subtraction
    for j in range(max(s-1,0)): F.append([Q(ix(7,j+1,0)), P(ix(7,j,0))])
    # fPadRd
    for j in range(s):
        for i in range(j):
            F.extend([[Q(ix(7,i,0)), Q(ix(1,j,n+i))], [Q(ix(7,i,0)), Q(ix(2,j,n+i))]])
    # fOrd
    for j in range(s):
        for k in range(n+j+1):
            for l in range(k+1):
                F.append([Q(ix(1,j,k)), Q(ix(2,j,l)), P(ix(7,j,0))] + ([P(ix(0,j,3))] if l == k else []))
    # fUsed
    for j in range(max(s-1,0)):
        F.append([P(ix(1,j+1+t,n+j)) for t in range(s-1-j)] + [P(ix(2,j+1+t,n+j)) for t in range(s-1-j)] + [P(ix(7,j,0))])
    # fNot
    for j in range(s):
        for k in range(n+j+1): F.append([Q(ix(0,j,3)), Q(ix(1,j,k)), P(ix(2,j,k))])
    # fNotNot
    for j in range(s):
        for i in range(j): F.append([Q(ix(0,j,3)), Q(ix(0,i,3)), Q(ix(1,j,n+i))])
    return F

def fLex(n, s):
    wd, ix, P, Q, L, tb = make(n, s)
    F = []
    for j in range(max(s-1,0)):
        base = [P(ix(7,j,0)), P(ix(1,j+1,n+j)), P(ix(2,j+1,n+j))]
        for a in range(n+j+1):
            for b in range(a): F.append([Q(ix(1,j,a)), Q(ix(1,j+1,b))] + base)
            for c in range(n+j+1):
                for d in range(c):
                    F.append([Q(ix(1,j,a)), Q(ix(1,j+1,a)), Q(ix(2,j,c)), Q(ix(2,j+1,d))] + base)
                F.append([Q(ix(1,j,a)), Q(ix(1,j+1,a)), Q(ix(2,j,c)), Q(ix(2,j+1,c)), Q(ix(0,j,1))] + base)
                F.append([Q(ix(1,j,a)), Q(ix(1,j+1,a)), Q(ix(2,j,c)), Q(ix(2,j+1,c)), Q(ix(0,j+1,0))] + base)
    return F

def enc2(n, s, g, rows): return enc(n, s, g, rows) + fLex(n, s)

def rowfun_from_table(T):
    # rowFun n (fun x => T.testBit (tableIndex x)) r  ==  T.testBit r  (tableIndex of x_i = r.testBit i is r, for r < 2^n)
    return lambda r: (T >> r) & 1 == 1
