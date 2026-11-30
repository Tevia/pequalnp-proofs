"""Counterexample-guided choice of a small row set making 'size s' unsatisfiable."""
import random, time
import enc, cert, value

def cegar(n, s, T, seed=0, start=None, log=print):
    rnd = random.Random(seed)
    g = enc.rowfun_from_table(T)
    rows = list(start) if start else rnd.sample(range(2 ** n), 3)
    while True:
        F = enc.enc2(n, s, g, sorted(rows))
        r, model, proof = cert.solve(F, log=lambda m: None)
        if not r:
            log(f"  cegar seed={seed}: UNSAT with {len(rows)} rows, {len(F)} clauses, proof lines {len(proof)}")
            return sorted(rows), F, proof
        gates, out = value.decode(n, s, model)
        bad = [x for x in range(2 ** n) if value.evaluate(n, gates, out, x) != ((T >> x) & 1)]
        rows.append(rnd.choice(bad))
