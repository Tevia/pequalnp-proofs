"""Lower bounds by gate-elimination trees (q70: +1, q141: +2) over SAT-certified small bases,
in the style of the accepted proof V_meta_77271__k9."""
import functools
import enc, cert, restrict

@functools.lru_cache(maxsize=None)
def sat_exact(n, T, cap=9):
    """Exact size of the n-input function (by enc2 SAT on all rows), or cap if larger."""
    for s in range(0, cap):
        F = enc.enc2(n, s, enc.rowfun_from_table(T), list(range(2 ** n)))
        r, _, _ = cert.solve(F, log=lambda m: None)
        if r: return s
    return cap

def options(n, T):
    """(bound_if_children_bounds, kind, p, b) candidates; children = restrictions."""
    out = []
    for p in range(n):
        if restrict.essential_witness(T, n, p) is None: continue
        g = [restrict.restrict(T, n, p, b) for b in (0, 1)]
        nc = [restrict.nonconst_witness(g[b], n - 1) is not None for b in (0, 1)]
        if nc[0] and nc[1]: out.append(('q141', p, None, g))
        for b in (0, 1):
            if nc[b]: out.append(('q70', p, b, g))
    return out

@functools.lru_cache(maxsize=None)
def lb(n, T, sat_max_n=4):
    best = sat_exact(n, T) if n <= sat_max_n else 0
    if n >= 2:
        for kind, p, b, g in options(n, T):
            if kind == 'q141': v = min(lb(n - 1, g[0], sat_max_n), lb(n - 1, g[1], sat_max_n)) + 2
            else: v = lb(n - 1, g[b], sat_max_n) + 1
            best = max(best, v)
    return best

def derive(n, T, r, sat_max_n=4, prefer_tree=True):
    """A derivation of 'size >= r' as a nested tuple; None if impossible."""
    if r <= 0: return ('triv', n, T, r)
    tree_opts = []
    if n >= 2:
        for kind, p, b, g in options(n, T):
            if kind == 'q141':
                if min(lb(n - 1, g[0], sat_max_n), lb(n - 1, g[1], sat_max_n)) + 2 >= r:
                    tree_opts.append((kind, p, None, g))
            elif lb(n - 1, g[b], sat_max_n) + 1 >= r:
                tree_opts.append((kind, p, b, g))
    sat_ok = n <= sat_max_n and sat_exact(n, T) >= r
    if n <= 3 and sat_ok: return ('sat', n, T, r)
    if prefer_tree and tree_opts:
        kind, p, b, g = sorted(tree_opts, key=lambda o: 0 if o[0] == 'q141' else 1)[0]
        if kind == 'q141':
            return ('q141', n, T, r, p, [derive(n - 1, g[0], r - 2, sat_max_n), derive(n - 1, g[1], r - 2, sat_max_n)])
        return ('q70', n, T, r, p, b, derive(n - 1, g[b], r - 1, sat_max_n))
    if sat_ok: return ('sat', n, T, r)
    return None
