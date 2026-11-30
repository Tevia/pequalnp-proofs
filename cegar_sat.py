"""CEGAR synthesis: find an s-gate circuit correct on all rows (or show none exists)."""
import random, sys, time
import enc, cert, value

def find_circuit(n, s, T, seed=0, log=print):
    rnd = random.Random(seed); g = enc.rowfun_from_table(T)
    rows = rnd.sample(range(2 ** n), 4); t0 = time.time()
    while True:
        F = enc.enc2(n, s, g, sorted(rows))
        r, model, _ = cert.solve(F, log=lambda m: None)
        if not r:
            log(f"s={s}: no circuit (UNSAT on {len(rows)} rows) after {time.time()-t0:.0f}s"); return None
        gates, out = value.decode(n, s, model)
        bad = [x for x in range(2 ** n) if value.evaluate(n, gates, out, x) != ((T >> x) & 1)]
        if not bad:
            log(f"s={s}: circuit found with {len(rows)} rows after {time.time()-t0:.0f}s: {gates} out {out}")
            return gates, out
        rows.append(rnd.choice(bad))

if __name__ == '__main__':
    n, s, T = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    print(find_circuit(n, s, T, seed=int(sys.argv[4]) if len(sys.argv) > 4 else 0), flush=True)
