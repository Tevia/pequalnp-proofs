"""Incremental CEGAR circuit search: one solver kept alive; each counterexample row adds only its
own clauses of enc2 (the row-independent part, symmetry breaking included, is loaded once)."""
import random, sys, time, json
from pysat.solvers import Solver
import enc, value

def dimacs(c): return [(l // 2) if l % 2 == 0 else -(l // 2) for l in c]

def split(n, s, g):
    base = enc.enc2(n, s, g, [])
    bset = set(map(tuple, base))
    def row(r):
        return [c for c in enc.enc2(n, s, g, [r]) if tuple(c) not in bset]
    return base, row

def search(n, s, T, seed=0, solver='cadical153', start_rows=8, add_per_round=2, budget=None, log=print,
           extra=None):
    rnd = random.Random(seed); g = enc.rowfun_from_table(T)
    base, row = split(n, s, g)
    S = Solver(name=solver, bootstrap_with=[dimacs(c) for c in base] + [dimacs(c) for c in (extra or [])])
    rows = set(); t0 = time.time(); rounds = 0
    for r in rnd.sample(range(2 ** n), start_rows):
        rows.add(r); S.append_formula([dimacs(c) for c in row(r)])
    while True:
        if budget and time.time() - t0 > budget:
            log(f"[{solver} seed {seed}] s={s}: budget out after {rounds} rounds, {len(rows)} rows"); S.delete(); return None
        rounds += 1
        if not S.solve():
            log(f"[{solver} seed {seed}] s={s}: none exists (UNSAT on {len(rows)} rows, {time.time()-t0:.0f}s)")
            S.delete(); return 'unsat'
        gates, out = value.decode(n, s, S.get_model())
        bad = [x for x in range(2 ** n) if value.evaluate(n, gates, out, x) != ((T >> x) & 1)]
        if not bad:
            log(f"[{solver} seed {seed}] s={s}: FOUND after {rounds} rounds, {len(rows)} rows, {time.time()-t0:.0f}s")
            S.delete(); return gates, out
        for r in rnd.sample(bad, min(add_per_round, len(bad))):
            rows.add(r); S.append_formula([dimacs(c) for c in row(r)])

if __name__ == '__main__':
    n, s, T, seed, solver, budget = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5], int(sys.argv[6])
    res = search(n, s, T, seed=seed, solver=solver, budget=budget, log=lambda m: print(m, flush=True))
    if isinstance(res, tuple):
        print("CIRCUIT " + json.dumps({"k": s, "gates": res[0], "out": res[1]}), flush=True)
