import sys, json, threading, kerncegar
name, T, Ks = sys.argv[1], int(sys.argv[2]), [int(k) for k in sys.argv[3].split(',')]
limit = int(sys.argv[4]) if len(sys.argv) > 4 else 3_000_000
def go():
    for K in Ks:
        r = kerncegar.loop(T, K, max_rounds=150, node_limit=limit, log=lambda m: print(f"[{name} K={K}] {m}", flush=True))
        print(f"RESULT {name} K={K}: {r[0]}" + (" " + json.dumps({"gates": r[1][0], "out": r[1][1]}) if r[0] == 'circuit' else ""), flush=True)
        if r[0] == 'circuit': break
threading.stack_size(1 << 29); th = threading.Thread(target=go); th.start(); th.join()
