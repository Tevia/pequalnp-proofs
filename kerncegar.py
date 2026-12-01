"""Counterexample loop over the kernel-search mirror: either a real k-gate circuit (upper bound) or a
selection on which the mirror refutes k gates (floor, to be confirmed in Lean)."""
import random, time
import kernsearch, selection, seltest

class Found(Exception):
    def __init__(self, trail, last): self.trail, self.last = trail, last

class TracingSearch(kernsearch.Search):
    """Records gate placements; raises Found with the trail when the search reaches a single wire."""
    def __init__(self, *a, **k):
        super().__init__(*a, **k); self.trail = []; self.node_limit = None
    def mid(self, f, m, g, e, n, z, v):
        inner = super().mid(f, m, g, e, n, z, v)
        def h(a, c, da, dc, s, x, y):
            if self.node_limit and self.nodes > self.node_limit: raise seltest.Budget()
            op = 'and' if s == (a.s & c.s) else 'or'
            self.trail.append((op, a.s, c.s, s))
            try: return inner(a, c, da, dc, s, x, y)
            finally: self.trail.pop()
        return h
    def nots(self, f, m, g, e, n, z, q, v, r):
        def f2(s):
            fs = f(s)
            def wrapped(zq):
                inner = fs(zq)
                return inner
            return wrapped
        # trace each NOT placement around the original body
        for a in r:
            if a.s + 1 == q: continue
            s = a.s ^ m; z1 = kernsearch.sub(z, a.c)
            self.trail.append(('not', a.s, None, s))
            try:
                def k(v2, a=a, s=s, z1=z1):
                    if n <= e and self.child(f(s), g, lambda hh: self.rm(a.s, a.s, v2, hh), z1): return True
                    if n + 1 <= e and self.child(f(s), g, lambda hh: hh(v2), kernsearch.sub(z1, a.c)): return True
                    return False
                if self.ins(kernsearch.W(s, a.b, a.a, a.c, 0), v, k): return True
            finally:
                self.trail.pop()
        return False
    def _success(self, v):
        raise Found(list(self.trail), v[0].s if v else None)
    def look(self, l, m, g, fuel):
        base = super().look(l, m, g, fuel)
        def L(k, t):
            bz = base(k, t)
            def Lz(z):
                bv = bz(z)
                def Lv(v):
                    if fuel > 0 and len(v) <= 1: self._success(v)
                    return bv(v)
                return Lv
            return Lz
        return L
    def look1(self, l, m, g, K, fuel):
        base = super().look1(l, m, g, K, fuel)
        def L(k, t):
            bz = base(k, t)
            def Lz(z):
                bv = bz(z)
                def Lv(v):
                    if fuel > 0 and len(v) <= 1: self._success(v)
                    return bv(v)
                return Lv
            return Lz
        return L
    def topC(self, l, m, g, K, H, ph, k, t, z, v):
        if len(v) <= 1: self._success(v)
        return super().topC(l, m, g, K, H, ph, k, t, z, v)

def rebuild(trail, last, inputs_sig, n):
    """Gate list (op, [inputs]) over real wires from the recorded signatures; output wire index."""
    wire_of = {}
    for i, s in reversed(list(enumerate(inputs_sig))):
        wire_of.setdefault(s, i)
    gates = []
    for op, a, c, s in trail:
        if op == 'not': gates.append(('not', [wire_of[a]]))
        else: gates.append((op, [wire_of[a], wire_of[c]]))
        wire_of[s] = n + len(gates) - 1
    return gates, wire_of.get(last)

def evaluate(n, gates, out, x):
    w = [(x >> i) & 1 for i in range(n)]
    for op, ins in gates:
        vals = [w[i] for i in ins]
        w.append(int(all(vals)) if op == 'and' else int(any(vals)) if op == 'or' else 1 - vals[0])
    return w[out]

def try_k(sel, T, K, n=7, node_limit=3_000_000, MM=69):
    """Returns ('refuted', None) | ('circuit', (gates, out)) | ('budget', None)."""
    enc = selection.encode(sel, T)
    S = TracingSearch(NN=enc["NN"], AA=enc["AA"], HX=enc["HX"], HY=enc["HY"], rawP=enc["rawP"], TG=enc["TG"], cutMasks=[], MM=MM)
    S.node_limit = node_limit
    m = S.mz(0); inputs_sig = [p & m for p in enc["rawP"]]
    FF = (1 << MM) - 1
    for t in range(K + 1):
        S.nodes = 0
        try:
            r = S.chk([], [], 0, K, t, FF, 1)
        except Found as fnd:
            gates, out = rebuild(fnd.trail, fnd.last, inputs_sig, n)
            return 'circuit', (gates, out, t)
        except seltest.Budget:
            return 'budget', t
        if r: return 'open', t           # True without a recorded single-wire success
    return 'refuted', None

def loop(T, K, n=7, seed=0, max_rounds=200, node_limit=3_000_000, log=print, init_frac=1.0):
    """CEGAR: grow pairs until the mirror refutes K, or a real K-gate circuit is found."""
    rnd = random.Random(seed)
    f = lambda r: (T >> r) & 1
    edges = set(seltest.boundary_edges(T, n, 1))
    if init_frac < 1.0:
        edges = set(rnd.sample(sorted(edges), max(1, int(len(edges) * init_frac))))
    singles = rnd.sample(range(2 ** n), 64)
    for rnd_i in range(max_rounds):
        sel = seltest.from_edges(sorted(edges), singles, n)
        res, info = try_k(sel, T, K, n, node_limit)
        if res == 'refuted':
            log(f"round {rnd_i}: K={K} refuted with {len(edges)} pairs (NN={selection.encode(sel, T)['NN']})")
            return 'refuted', sel
        if res != 'circuit':
            log(f"round {rnd_i}: inconclusive ({res}, t={info})"); return res, None
        gates, out, t = info
        if out is None:
            log(f"round {rnd_i}: no output wire recovered"); return 'error', info
        bad = [x for x in range(2 ** n) if evaluate(n, gates, out, x) != f(x)]
        if not bad:
            log(f"round {rnd_i}: REAL circuit with {len(gates)} gates (t={t})")
            return 'circuit', (gates, out)
        # counterexample: add pairs joining a failing row to opposite-valued rows near it
        x = rnd.choice(bad)
        opp = [y for y in range(2 ** n) if f(y) != f(x)]
        opp.sort(key=lambda y: (bin(x ^ y).count('1'), rnd.random()))
        added = 0
        for y in opp:
            e = (x, y) if f(x) else (y, x)
            if e not in edges: edges.add(e); added += 1
            if added >= 2: break
        log(f"round {rnd_i}: candidate with {len(gates)} gates wrong on {len(bad)} rows; +{added} pairs at row {x}")
    return 'rounds', None
