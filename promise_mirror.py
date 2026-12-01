"""Promise tables with the mirror: selection = all (true, false) promised-row pairs + promised rows as singles."""
import sys, json, time, threading
import kerncegar, seltest, promise, genpromise, selection

def build(n, m, M):
    N = n + m; rows = promise.rep_rows(n, m); g = promise.g_mask(n, m, M)
    T = genpromise.table_T(n, m, M)
    trues = [r for r in rows if g(r)]; falses = [r for r in rows if not g(r)]
    sel = seltest.from_edges([(x, y) for x in trues for y in falses], (rows * 3)[:64], N)
    return N, rows, g, T, sel

def solve(n, m, M, k_from=1, k_to=16, node_limit=60_000_000, log=print):
    N, rows, g, T, sel = build(n, m, M)
    for K in range(k_from, k_to + 1):
        t0 = time.time(); res, info = kerncegar.try_k(sel, T, K, n=N, node_limit=node_limit)
        log(f"K={K}: {res} ({time.time()-t0:.1f}s)")
        if res == 'refuted': continue
        if res == 'circuit':
            gates, out, t = info
            if all(kerncegar.evaluate(N, gates, out, r) == g(r) for r in rows):
                if K == k_from: raise SystemExit("circuit at the first K tried; start lower")
                return K, gates, out, sel, T
            raise SystemExit(f"K={K}: mirror circuit wrong on promised rows (needs refinement)")
        raise SystemExit(f"K={K}: inconclusive ({res})")
    raise SystemExit("no value found")

def solve_hier(n, m, M, k_from, k_to=15, log=print, node_limit=200_000_000):
    """Like solve, but each budget K uses the row/column sub-bound hierarchy as lemmas (sound pruning)."""
    import subbounds, kerncegar, seltest
    N, rows, g, T, sel = build(n, m, M)
    S0, enc = subbounds.search_for(sel, T, [])
    masks = subbounds.line_masks(enc, n, m)
    for K in range(k_from, k_to + 1):
        t0 = time.time()
        Sp, _ = subbounds.search_for(sel, T, masks)
        l2, l3 = subbounds.plan_hierarchy_b(Sp, n + m, K, log=log)
        rt = [e for e in l2 + l3 if e[1] >= 6]
        root = subbounds.refutes_b(Sp, rt, 0, K, node_limit)
        log(f"K={K}: hierarchy {len(l2)}+{len(l3)} sub-bounds ({time.time()-t0:.0f}s); root refuted with them: {root}")
        if root is True:
            continue
        if root is None: raise SystemExit(f'K={K}: root search over budget')
        # not refuted: extract the circuit with the same lemmas
        S = kerncegar.TracingSearch(NN=enc["NN"], AA=enc["AA"], HX=enc["HX"], HY=enc["HY"], rawP=enc["rawP"], TG=enc["TG"], cutMasks=masks)
        S.node_limit = node_limit; mm = S.mz(0); sig = [p & mm for p in enc["rawP"]]
        for t in range(K + 1):
            try:
                if S.chk([], rt, 0, K, t, (1 << 69) - 1, 1):
                    raise SystemExit(f"K={K} t={t}: open without a recorded circuit")
            except kerncegar.Found as fnd:
                gates, out = kerncegar.rebuild(fnd.trail, fnd.last, sig, N)
                ok = all(kerncegar.evaluate(N, gates, out, r) == g(r) for r in rows)
                log(f"K={K}: circuit with {len(gates)} gates, right on promised rows: {ok} ({time.time()-t0:.0f}s)")
                if ok: return K, gates, out, sel, T
                raise SystemExit(f"K={K}: circuit wrong on promised rows (needs refinement)")
        raise SystemExit(f"K={K}: root refuted on second pass?")
    raise SystemExit("no value found up to k_to")
