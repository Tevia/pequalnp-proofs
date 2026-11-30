"""Triage: tree lower bound (4-input SAT bases), then parallel CEGAR circuit search at that size."""
import sys, time, json, multiprocessing as mp
import tree, cegar_sat

def worker(args):
    n, s, T, seed = args
    return cegar_sat.find_circuit(n, s, T, seed=seed, log=lambda m: print(f"  [seed {seed}] {m}", flush=True))

if __name__ == '__main__':
    n, T, budget = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    t0 = time.time()
    L = tree.lb(n, T)
    print(f"TREE_LB {L} ({time.time()-t0:.0f}s)", flush=True)
    with mp.Pool(3) as pool:
        res = pool.map_async(worker, [(n, L, T, sd) for sd in range(3)])
        try:
            out = res.get(timeout=budget)
        except mp.TimeoutError:
            print("UPPER NONE (budget exhausted)", flush=True); pool.terminate(); sys.exit(0)
    found = [o for o in out if o]
    if found:
        gates, o = found[0]
        print("UPPER FOUND " + json.dumps({"k": L, "gates": gates, "out": o}), flush=True)
    else:
        print(f"UPPER NONE (no {L}-gate circuit exists)", flush=True)
