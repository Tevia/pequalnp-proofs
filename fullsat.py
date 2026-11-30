"""Search an s-gate circuit on all rows with a chosen PySAT solver; print it if found."""
import sys, time, json
from pysat.solvers import Solver
import enc, value
n, s, T, name = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
F = enc.enc2(n, s, enc.rowfun_from_table(T), list(range(2 ** n)))
S = Solver(name=name, bootstrap_with=[[(l // 2) if l % 2 == 0 else -(l // 2) for l in c] for c in F])
t0 = time.time(); r = S.solve()
if r:
    gates, out = value.decode(n, s, S.get_model())
    ok = all(value.evaluate(n, gates, out, x) == ((T >> x) & 1) for x in range(2 ** n))
    print("FOUND", name, f"{time.time()-t0:.0f}s", ok, json.dumps({"k": s, "gates": gates, "out": out}), flush=True)
else:
    print("UNSAT", name, f"{time.time()-t0:.0f}s", flush=True)
