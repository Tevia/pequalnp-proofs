"""Find a restriction chain f (n inputs) -> g (n-d inputs) with size(g) >= L - d, so that
essential_drop d times plus a SAT floor for g gives size(f) >= L."""
import itertools, time
import enc, cert, restrict

def unsat_at(T, m, s, rows=None):
    """True if no circuit with s gates computes the m-input function T (enc2 on all rows)."""
    if s < 0: return True
    F = enc.enc2(m, s, enc.rowfun_from_table(T), rows if rows is not None else list(range(2 ** m)))
    r, model, proof = cert.solve(F, log=lambda m_: None)
    return (not r), F, proof

def chains(T, n, d):
    """Yield (steps, g) where steps = [(i, b, T_before, m_before)], applying restrictions in order;
    i indexes the CURRENT function's inputs (insertBit convention)."""
    for vars_ in itertools.combinations(range(n), d):
        for bits in itertools.product((0, 1), repeat=d):
            # restrict highest original index first so lower indices keep their meaning
            cur, m, steps, ok = T, n, [], True
            for v, b in sorted(zip(vars_, bits), reverse=True):
                if restrict.essential_witness(cur, m, v) is None: ok = False; break
                nxt = restrict.restrict(cur, m, v, b)
                if restrict.nonconst_witness(nxt, m - 1) is None: ok = False; break
                steps.append((v, b, cur, m)); cur, m = nxt, m - 1
            if ok: yield steps, cur

def find(T, n, L, depths=(3, 2, 1), log=print):
    for d in depths:
        seen = {}
        t0 = time.time(); tried = 0
        for steps, g in chains(T, n, d):
            if g in seen: continue
            tried += 1
            res = unsat_at(g, n - d, L - d - 1)
            seen[g] = res[0]
            if res[0]:
                log(f"  depth {d}: chain found after {tried} distinct functions ({time.time()-t0:.1f}s): "
                    f"{[(v, b) for v, b, _, _ in steps]} -> {n-d}-input table {g}, proof lines {len(res[2])}")
                return d, steps, g, res[1], res[2]
        log(f"  depth {d}: none among {tried} distinct functions ({time.time()-t0:.1f}s)")
    return None
