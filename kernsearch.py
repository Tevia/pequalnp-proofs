"""Faithful Python mirror of the kernel-evaluated circuit search in the accepted proof
V_meta_102313__k11.lean (open-goat/pequalnp-proofs, Apache-2.0): chk and everything it calls.
Each function follows its Lean definition branch for branch (Bool.rec F T c == T if c else F),
with truncated natural subtraction. True means "not refuted"; chk(...) == False is what the
Lean proof needs for every case t.

Data (NN, AA, HX, HY, rawP, TG, cutMasks) comes from a Config, so other selections can be tried."""
import sys
from collections import namedtuple
sys.setrecursionlimit(1 << 20)

W = namedtuple('W', 's a b c r')
X = namedtuple('X', 'w s q u')
Cm = namedtuple('Cm', 'a b')

def sub(a, b): return a - b if a > b else 0

class Search:
    def __init__(self, NN, AA, HX, HY, rawP, TG, cutMasks, exclusions=(), MM=69, FPM_BITS=64):
        self.NN, self.AA, self.HX, self.HY = NN, AA, HX, HY
        self.rawP, self.TG, self.cutMasks, self.exclusions = list(rawP), TG, list(cutMasks), list(exclusions)
        self.MM = MM; self.FPM = (1 << FPM_BITS) - 1; self.FULL = (1 << NN) - 1
        self.nodes = 0

    # ---- masks for a case Z ----
    def kz(self, Z):
        if Z < 16384:
            x = 0
            for i in reversed(range(14)):               # foldr over range 14
                if (Z >> i) & 1: x |= (self.cutMasks[i] if i < len(self.cutMasks) else 0)
            return x
        return self.exclusions[Z - 16384] if Z - 16384 < len(self.exclusions) else 0
    def lz(self, Z): return self.AA & (self.kz(Z) ^ self.FULL)
    def fz(self, Z): return self.FPM & (self.kz(Z) ^ self.FULL)
    def mz(self, Z): l = self.lz(Z); return l | self.fz(Z) | (l << self.NN)
    def tz(self, Z): return self.TG & self.mz(Z)

    # ---- bit tools ----
    def sp(self, d, l, s):
        return (s ^ ((s >> self.NN) & l)) & (l if d else (s & l))
    def cov(self, d, l, v):
        x = 0
        for w in v: x |= self.sp(d, l, w.s)
        return x
    def twice(self, d, l, v):
        x = 0
        for i, w in enumerate(v): x |= self.sp(d, l, w.s) & self.cov(d, l, v[i + 1:])
        return x
    def wst(self, d, l, v): return l ^ self.twice(d, l, v)
    def hit(self, f, e):
        # Lean: Bool.rec (Bool.rec true false (f&e&HY == 0)) false (f&e&HX == 0)
        return (f & e & self.HX) != 0 and (f & e & self.HY) != 0
    def hits(self, f, m):
        for e in m:
            if self.hit(f, e): return True
        return False
    def flag(self, d, l, o, w): return (self.sp(d, l, w.s) & o) + self.AA
    def rect(self, d, l, o, v):
        m = []
        for w in v:
            fl = self.flag(d, l, o, w)
            if self.hits(fl, m): return True
            m = [fl] + m
        return False
    def join(self, k, f, cs, S, O, R):
        for c in cs:
            ha = self.hits(f, c.a)
            hb = self.hits(f, c.b)
            if ha:
                if hb: return True
                S, O = list(c.b) + S, list(c.a) + O
            else:
                if hb: S, O = list(c.a) + S, list(c.b) + O
                else: R = [c] + R
        return k([Cm(S, O)] + R)
    def bip(self, l, o, v):
        def rec(i, cs):
            if i == len(v): return False
            f = self.flag(False, l, o, v[i])
            return self.join(lambda cs2: rec(i + 1, cs2), f, cs, [f], [], [])
        return rec(0, [])
    def anyE(self, m):
        for i, f in enumerate(m):
            if self.hits(f, m[i + 1:]): return True
        return False
    def rmF(self, f, m):
        for i, e in enumerate(m):
            if self.hit(f, e): return m[:i] + m[i + 1:]
        return list(m)
    def star(self, m):
        for i, f in enumerate(m):
            t = m[i + 1:]
            if self.hits(f, t):
                if not self.anyE(t): return True
                r = self.rmF(f, t)
                if self.hits(f, r): return False
                return not self.anyE(r)
        return True
    def flk(self, l, o, v, k): return k([self.flag(False, l, o, w) for w in v])
    def mkX(self, d, l, o, v): return [X(w, w.s, w.s >> self.NN, self.sp(d, l, w.s) & o) for w in v]

    # ---- list surgery ----
    @staticmethod
    def rm(x, y, v, h): return h([w for w in v if w.s != x and w.s != y])
    @staticmethod
    def ins(o, v, h):
        for i, w in enumerate(v):
            if w.s <= o.s:
                if o.s == w.s: return False
                return h(v[:i] + [o] + v[i:])
        return h(v + [o])
    @staticmethod
    def addS(o, v):
        for i, w in enumerate(v):
            if w.s <= o.s:
                if o.s == w.s: return list(v)
                return v[:i] + [o] + v[i:]
        return v + [o]

    # ---- search ----
    def child(self, f, g, mk, z):
        if (z & g) == g: return mk(f(z))
        return False
    def put(self, m, s, x, y, v, h):
        if s == 0 or s == m: return False
        return self.ins(W(s, x, y, x | y, 0), v, h)
    def kids(self, c, e, n, z, x, y, a, cp, oa, oc, mk):
        rm = self.rm
        if oa and oc and c(lambda h: mk(lambda r: rm(a, cp, r, h)), z): return True
        if n + 1 <= e:
            if oc and c(lambda h: mk(lambda r: rm(cp, cp, r, h)), sub(z, x)): return True
            if oa and c(lambda h: mk(lambda r: rm(a, a, r, h)), sub(z, y)): return True
        if n + 2 <= e: return c(mk, sub(sub(z, x), y))
        return False
    def mid(self, f, m, g, e, n, z, v):
        def h(a, c, da, dc, s, x, y):
            self.nodes += 1
            zz = sub(z + (a.c & c.c), x | y)
            if (zz & g) != g: return False
            return self.kids(lambda mk, zq: self.child(f, g, mk, zq), e, n, zz, a.c, c.c, a.s, c.s,
                             da == 0, dc == 0, lambda hh: self.put(m, s, x, y, v, hh))
        return h
    @staticmethod
    def pair(h):
        def p(ax, cx):
            aw, s, q, u = ax; cw, s2, q2, u2 = cx
            if h(aw, cw, (u & s2) ^ u, (u2 & s) ^ u2, s & s2, aw.a | cw.a, aw.b & cw.b): return True
            return h(aw, cw, u & q2, u2 & q, s | s2, aw.a & cw.a, aw.b | cw.b)
        return p
    @staticmethod
    def f0(h): return lambda a, c, da, dc, s, x, y: h(a, c, da, dc, s, x, y) if (da | dc) == 0 else False
    @staticmethod
    def f1(h): return lambda a, c, da, dc, s, x, y: h(a, c, da, dc, s, x, y) if da * dc == 0 else False
    @staticmethod
    def f2(h): return h
    @staticmethod
    def scan(p, xs):
        for c in xs:
            if p(c): return True
        return False
    @staticmethod
    def pairs(h, xs):
        for i, a in enumerate(xs):
            for c in xs[i + 1:]:
                if h(a, c): return True
        return False
    @staticmethod
    def pairsP(q):
        def go(h, xs):
            for a in xs:
                if a.s == q:
                    for c in xs:
                        if c.s != q and h(a, c): return True
            return False
        return go
    @staticmethod
    def pairsQ(q, q2):
        def go(h, xs):
            for a in xs:
                if a.s == q:
                    for c in xs:
                        if c.s == q2 and h(a, c): return True
            return False
        return go
    @staticmethod
    def fr(xs): return [a for a in xs if a.w.r == 0]
    @staticmethod
    def fs(xs): return [a for a in xs if a.w.r != 0]
    def pairsN(self, h, xs):
        frx = self.fr(xs)
        if self.pairs(h, frx): return True
        fsx = self.fs(xs)
        for a in frx:
            for c in fsx:
                if h(a, c): return True
        return False
    def pairsS(self, h, xs): return self.pairs(h, self.fs(xs))
    def pairsC(self, H, h, xs):
        for i, a in enumerate(xs):
            for x in xs[i + 1:]:
                if ((H >> ((a.s + x.s) % self.MM)) & 1) == 1 and h(a, x): return True
        return False
    def nots(self, f, m, g, e, n, z, q, v, r):
        for a in r:
            if a.s + 1 == q: continue
            s = a.s ^ m; z1 = sub(z, a.c)
            def k(v2, a=a, s=s, z1=z1):
                if n <= e and self.child(f(s), g, lambda hh: self.rm(a.s, a.s, v2, hh), z1): return True
                if n + 1 <= e and self.child(f(s), g, lambda hh: hh(v2), sub(z1, a.c)): return True
                return False
            if self.ins(W(s, a.b, a.a, a.c, 0), v, k): return True
        return False
    def node(self, f, d, l, m, g, e, n, z, v, go):
        h = self.mid(f, m, g, e, sub(n, 1), z, v)
        xs = self.mkX(d, l, self.wst(d, l, v), v)
        if n <= e:
            if n + 1 <= e: return go(self.pair(self.f2(h)), xs)
            return go(self.pair(self.f1(h)), xs)
        return go(self.pair(self.f0(h)), xs)
    @staticmethod
    def prd(t, h): return h(t - 1) if t > 0 else False
    def cv(self, d, l, v, b):
        if d: return b()
        return b() if self.cov(d, l, v) == l else False
    def tstCore(self, d, l, e, v, F):
        n = len(v); o = self.wst(d, l, v)
        if n == e: return False if self.rect(d, l, o, v) else F(0)
        if n + 1 == e:
            if self.bip(l, o, v): return False
            return F(0) if self.flk(l, o, v, self.star) else F(1)
        return F(0)
    def tst(self, d, l, e, v, F):
        if self.cov(d, l, v) != l: return False
        return self.tstCore(d, l, e, v, F)
    def mv(self, F, l, m, g, k, t, z, v, y):
        n = len(v); pos = lambda x: x > 0
        if self.node(F(sub(k, 1), t), pos(t), l, m, g, sub(sub(k, t), y), n, z, v, self.pairsN): return True
        def outer(s):
            def FN(q):
                def g1(zq):
                    def g2(vq):
                        def inner(y2):
                            def deeper(s2):
                                def FN2(q2):
                                    return lambda zq2: lambda vq2: self.cv(pos(s2), l, vq2, lambda: self.tst(pos(s2), l, sub(sub(k, 1), s2), vq2,
                                        lambda y3: self.node(F(sub(k, 3), s2), pos(s2), l, m, g, sub(sub(sub(k, 2), s2), y3), len(vq2), zq2, vq2, self.pairsQ(q, q2))))
                                return self.nots(FN2, m, g, sub(sub(sub(k, 1), s2), y2), len(vq), zq, q + 1, vq, vq)
                            if self.node(F(sub(k, 2), s), pos(s), l, m, g, sub(sub(sub(k, 1), s), y2), len(vq), zq, vq, self.pairsP(q)): return True
                            return self.prd(s, deeper)
                        return self.cv(pos(s), l, vq, lambda: self.tst(pos(s), l, sub(k, s), vq, inner))
                    return g2
                return g1
            return self.nots(FN, m, g, sub(sub(k, s), y), n, z, 0, v, v)
        return self.prd(t, outer)
    def look(self, l, m, g, fuel):
        def L(k, t):
            def Lz(z):
                def Lv(v):
                    if fuel == 0: return True
                    if len(v) <= 1: return True
                    return self.tst(t > 0, l, sub(k + 1, t), v, lambda y: self.mv(lambda k2, t2: self.look(l, m, g, fuel - 1)(k2, t2), l, m, g, k, t, z, v, y))
                return Lv
            return Lz
        return L
    def look1(self, l, m, g, K, fuel):
        def L(k, t):
            def Lz(z):
                def Lv(v):
                    if fuel == 0: return True
                    if len(v) <= 1: return True
                    def body(y):
                        if self.node(self.look1(l, m, g, K, fuel - 1)(sub(k, 1), t), t > 0, l, m, g, sub(sub(k, t), y), len(v), z, v, self.pairsS): return True
                        return self.mv(lambda k2, t2: self.look(l, m, g, K)(k2, t2), l, m, g, k, t, z, v, y)
                    return self.tst(t > 0, l, sub(k + 1, t), v, body)
                return Lv
            return Lz
        return L
    def topC(self, l, m, g, K, H, ph, k, t, z, v):
        if len(v) <= 1: return True
        def body(y):
            if self.node(self.look1(l, m, g, K, K)(sub(k, 1), t), t > 0, l, m, g, sub(sub(k, t), y), len(v), z, v,
                         lambda h, xs: self.pairsC(H, h, self.fs(xs))): return True
            return self.mv(lambda k2, t2: self.look(l, m, g, K)(k2, t2), l, m, g, k, t, z, v, y) if ph == 1 else False
        return self.tst(t > 0, l, sub(k + 1, t), v, body)
    @staticmethod
    def pL(L):
        x = 0
        for d in reversed(L): x = (x << 5) + d
        return x
    def mkW(self, P, s):
        a = self.pL([1 if (s & n) == 0 else 0 for n in P]); b = self.pL([1 if (s & n) == n else 0 for n in P])
        return W(s, a, b, a | b, 3)
    def avl(self, P, m, L):
        res = []
        for w in reversed(L):
            wm = w & m
            if wm == 0 or wm == m: continue
            res = self.addS(self.mkW(P, wm), res)
        return res
    def anySub(self, d, l, v, c, h):
        if not v: return h([])
        w, t = v[0], v[1:]
        if self.anySub(d, l, t, c | self.sp(d, l, w.s), lambda r: h([w] + r)): return True
        if (c | self.cov(d, l, t)) == l: return self.anySub(d, l, t, c, h)
        return False
    @staticmethod
    def hasP(p, v): return True if p == 0 else any(w.s == p for w in v)
    def startv(self, l, m, g, B, K, t, p, H, ph, v):
        if not self.hasP(p, v): return False
        if not (len(v) <= sub(K + 1, t)): return False
        return self.child(lambda z: (lambda r: self.topC(l, m, g, K, H, ph, K, t, z, r)), g, lambda h: h(v), sub(B, sum(w.c for w in v)))
    def chk(self, E, Q, Z, K, t, H, ph):
        assert not E, "pairs E not supported in this mirror yet"
        l = self.lz(Z); m = self.mz(Z)
        P = [self.mz(e[0]) for e in Q]
        g = self.pL([16 for _ in Q]); B = self.pL([16 + sub(K, e[1]) for e in Q])
        p = 0
        v = self.avl(P, m, self.rawP)
        return self.anySub(t > 0, l, v, 0, lambda r: self.startv(l, m, g, B, K, t, p, H, ph, r))
