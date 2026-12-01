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
