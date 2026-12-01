"""Selections for the kernel search of V_meta_102313__k11 (decoded layout):
  positions 0..63           : 64 single truth-table rows (the FPM region)
  then X segments           : each = pairs (x, y_j) sharing one TRUE row x, between separators
  then Y segments           : each = pairs (x_j, y) sharing one FALSE row y, between separators
  separators                : the pair (0, 0) with AA bit 0 (position 63 doubles as the first one)
Bit p of input column i is x_i(low row of p); bit NN+p is x_i(high row of p). AA marks pair positions,
TG bit p is f(low row of p), HX / HY mark the end separator of each X / Y segment."""
from dataclasses import dataclass, field

@dataclass
class Selection:
    singles: list                 # 64 rows
    xgroups: list                 # [(x, [y1, y2, ...])]  x true, y false
    ygroups: list                 # [(y, [x1, x2, ...])]  y false, x true
    n: int = 7

def encode(sel, T):
    assert len(sel.singles) == 64
    lo, hi, inAA = [], [], []
    for r in sel.singles:
        lo.append(r); hi.append(0); inAA.append(0)
    segsX, segsY = [], []
    def add_groups(groups, as_x, segs):
        for key, others in groups:
            start = len(lo) - 1                     # previous position is the opening separator
            for o in others:
                x, y = (key, o) if as_x else (o, key)
                lo.append(x); hi.append(y); inAA.append(1)
            lo.append(0); hi.append(0); inAA.append(0)  # closing separator
            segs.append((start, len(lo) - 1))
    add_groups(sel.xgroups, True, segsX)
    add_groups(sel.ygroups, False, segsY)
    NN = len(lo)
    AA = sum(1 << p for p in range(NN) if inAA[p])
    TG = sum(((T >> lo[p]) & 1) << p for p in range(NN))
    rawP = [sum((((lo[p] >> i) & 1) << p) | (((hi[p] >> i) & 1) << (NN + p)) for p in range(NN)) for i in range(sel.n)]
    HX = 0
    for s in segsX: HX |= 1 << s[1]
    HY = 0
    for s in segsY: HY |= 1 << s[1]
    return dict(NN=NN, AA=AA, TG=TG, rawP=rawP, HX=HX, HY=HY, segsX=segsX, segsY=segsY, lo=lo, hi=hi)

def decode(NN, AA, rawP, segsX, segsY, n=7):
    row = lambda p, h: sum(((rawP[i] >> (p + (NN if h else 0))) & 1) << i for i in range(n))
    singles = [row(p, 0) for p in range(64)]
    xg = [(row(a + 1, 0), [row(p, 1) for p in range(a + 1, b)]) for a, b in segsX]
    yg = [(row(a + 1, 1), [row(p, 0) for p in range(a + 1, b)]) for a, b in segsY]
    return Selection(singles, xg, yg, n)
