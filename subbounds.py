"""Sub-bound (cut) experiments for the kernel search: restrictions that drop one row / one column of a
promise table, their own bounds, and the root search's size with them as lemmas."""
import time
import kernsearch, selection

def search_for(sel, T, cut_masks):
    enc = selection.encode(sel, T)
    S = kernsearch.Search(NN=enc["NN"], AA=enc["AA"], HX=enc["HX"], HY=enc["HY"], rawP=enc["rawP"], TG=enc["TG"], cutMasks=cut_masks)
    return S, enc

def line_masks(enc, n, m):
    """mask i (< n): positions whose low or high row has row-input i on; n + j: column-input j."""
    masks = []
    for b in range(n + m):
        x = 0
        for p in range(enc["NN"]):
            if ((enc["lo"][p] >> b) & 1) or ((enc["hi"][p] >> b) & 1): x |= 1 << p
        masks.append(x)
    return masks

FF = (1 << 69) - 1
def refutes(S, Q, Z, K, node_limit=None):
    tot = 0
    for t in range(K + 1):
        S.nodes = 0
        if S.chk([], Q, Z, K, t, FF, 1): return False, tot + S.nodes
        tot += S.nodes
    return True, tot

def pOk(S, Z, Q):
    tz, mz = S.tz(Z), S.mz(Z)
    if tz == 0 or tz == mz: return False
    return all((S.mz(e[0]) & mz) == S.mz(e[0]) and S.tz(e[0]) != 0 and S.tz(e[0]) != S.mz(e[0]) for e in Q)

def bound(S, Z, Q, k_max):
    """Largest L <= k_max+1 with all t refuted at L-1 (i.e. proven 'needs >= L'), and total placements."""
    L, work = 0, 0
    for K in range(0, k_max + 1):
        ok, w = refutes(S, Q, Z, K); work += w
        if not ok: break
        L = K + 1
    return L, work

def plan_hierarchy(S, n_lines, root_K, log=print, min_L=6):
    """Level 3: two-line cuts (no lemmas). Level 2: one-line cuts (lemmas: their level-3 supersets).
    Returns (level2, level3, costs) where costs lists placements of every kernel theorem."""
    lvl3 = []
    for a in range(n_lines):
        for b in range(a + 1, n_lines):
            Z = (1 << a) | (1 << b)
            if not pOk(S, Z, []): continue
            L, _ = bound(S, Z, [], root_K)
            if L >= min_L: lvl3.append((Z, L))
    costs = {}
    for Z, L in lvl3: costs[("L3", Z)] = refutes(S, [], Z, L - 1)[1]
    lvl2 = []
    for a in range(n_lines):
        Z = 1 << a
        if not pOk(S, Z, []): continue
        lem = [e for e in lvl3 if (e[0] & Z) == Z and e[0] != Z]
        L, _ = bound(S, Z, lem, root_K)
        if L >= min_L:
            lvl2.append((Z, L)); costs[("L2", Z)] = refutes(S, lem, Z, L - 1)[1]
    rt = [e for e in lvl2 + lvl3 if e[1] >= 6]
    for t in range(root_K + 1):
        S.nodes = 0; r = S.chk([], rt, 0, root_K, t, FF, 1); costs[("root", t)] = S.nodes
        if r: costs["root_refuted"] = False; break
    else: costs["root_refuted"] = True
    return lvl2, lvl3, costs

class _Budget(Exception): pass

def refutes_b(S, Q, Z, K, limit):
    """refutes() with a placement budget: True / False / None (budget exhausted)."""
    orig = S.mid
    def mid(*a, **k):
        h = orig(*a, **k)
        def hh(*x):
            if S.nodes > limit: raise _Budget()
            return h(*x)
        return hh
    S.mid = mid
    try:
        tot = 0
        for t in range(K + 1):
            S.nodes = 0
            if S.chk([], Q, Z, K, t, FF, 1): return False
            tot += S.nodes
        return True
    except _Budget:
        return None
    finally:
        S.mid = orig

def bound_b(S, Z, Q, k_max, limit):
    L = 0
    for K in range(0, k_max + 1):
        r = refutes_b(S, Q, Z, K, limit)
        if r is not True: break
        L = K + 1
    return L

def plan_hierarchy_b(S, n_lines, root_K, limit=20_000_000, log=print, min_L=6):
    import time
    t0 = time.time(); lvl3 = []
    for a in range(n_lines):
        for b in range(a + 1, n_lines):
            Z = (1 << a) | (1 << b)
            if not pOk(S, Z, []): continue
            L = bound_b(S, Z, [], root_K, limit)
            if L >= min_L: lvl3.append((Z, L))
    log(f"  level 3: {len(lvl3)} entries ({time.time()-t0:.0f}s)")
    lvl2 = []
    for a in range(n_lines):
        Z = 1 << a
        if not pOk(S, Z, []): continue
        lem = [e for e in lvl3 if (e[0] & Z) == Z and e[0] != Z]
        L = bound_b(S, Z, lem, root_K, limit)
        if L >= min_L: lvl2.append((Z, L))
        log(f"  level 2: line {a} -> {L} ({time.time()-t0:.0f}s)")
    return lvl2, lvl3


def refutes_b_count(S, Q, Z, K, limit):
    """Like refutes_b, also returning the total node count: (True/False/None, nodes)."""
    orig = S.mid
    def mid(*a, **k):
        h = orig(*a, **k)
        def hh(*x):
            if S.nodes > limit: raise _Budget()
            return h(*x)
        return hh
    S.mid = mid
    tot = 0
    try:
        for t in range(K + 1):
            S.nodes = 0
            if S.chk([], Q, Z, K, t, FF, 1): return False, tot + S.nodes
            tot += S.nodes
        return True, tot
    except _Budget:
        return None, tot + S.nodes
    finally:
        S.mid = orig
