import sys, time, json, enc, cert, value, promise
n, m, M, s = map(int, sys.argv[1:5])
N = n + m; rows = promise.rep_rows(n, m); g = promise.g_mask(n, m, M)
F = enc.enc2(N, s, g, rows); t0 = time.time()
r, model, proof = cert.solve(F, log=lambda x: None)
if r:
    gates, out = value.decode(N, s, model)
    ok = all(value.evaluate(N, gates, out, row) == g(row) for row in rows)
    print(f"s={s}: SAT in {time.time()-t0:.1f}s; right on promised rows: {ok}; CIRCUIT " + json.dumps({"gates": gates, "out": out}), flush=True)
else:
    print(f"s={s}: UNSAT in {time.time()-t0:.1f}s, proof lines {len(proof)}", flush=True)
