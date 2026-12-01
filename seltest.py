"""Judge a selection with the kernel-search mirror: does it refute size K (all cases t)?"""
import time, threading
import kernsearch, selection

class Budget(Exception): pass

def judge(sel, T, K, node_limit=3_000_000, MM=69):
    enc = selection.encode(sel, T)
    S = kernsearch.Search(NN=enc["NN"], AA=enc["AA"], HX=enc["HX"], HY=enc["HY"], rawP=enc["rawP"], TG=enc["TG"], cutMasks=[], MM=MM)
    orig = S.mid
    def mid(*a, **k):
        h = orig(*a, **k)
        def hh(*x):
            if S.nodes > node_limit: raise Budget()
            return h(*x)
        return hh
    S.mid = mid
    FF = (1 << MM) - 1; out = {"refuted": True, "nodes": 0, "secs": 0.0, "open_t": None, "NN": enc["NN"]}
    t0 = time.time()
    for t in range(K + 1):
        S.nodes = 0
        try:
            r = S.chk([], [], 0, K, t, FF, 1)
        except Budget:
            out.update(refuted=None, open_t=t); break
        out["nodes"] += S.nodes
        if r: out.update(refuted=False, open_t=t); break
    out["secs"] = round(time.time() - t0, 1)
    return out

def run_in_thread(fn, *a):
    res = {}
    threading.stack_size(1 << 29)
    th = threading.Thread(target=lambda: res.update(v=fn(*a))); th.start(); th.join()
    return res["v"]

def boundary_edges(T, n, max_hd=1):
    f = lambda r: (T >> r) & 1
    return [(x, y) for x in range(2 ** n) if f(x) for y in range(2 ** n) if not f(y) and bin(x ^ y).count('1') <= max_hd]

def from_edges(edges, singles, n=7):
    xs = sorted(set(x for x, _ in edges)); ys = sorted(set(y for _, y in edges))
    xg = [(x, sorted(y for x2, y in edges if x2 == x)) for x in xs]
    yg = [(y, sorted(x for x, y2 in edges if y2 == y)) for y in ys]
    return selection.Selection(list(singles), xg, yg, n)
