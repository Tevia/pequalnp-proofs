import sys, time, threading
import bignat, kernsearch
def run(path, ts):
    B = bignat.bignats(path)
    S = kernsearch.Search(NN=501, AA=B[0], HX=B[1], HY=B[2], rawP=[B[i] for i in range(3, 10)], TG=B[10],
                          cutMasks=[B[i] for i in range(11, 25)])
    FF = (1 << 69) - 1
    for t in ts:
        S.nodes = 0; t0 = time.time()
        r = S.chk([], [], 0, 10, t, FF, 1)
        print(f"t={t}: chk = {r}  ({time.time()-t0:.1f}s, {S.nodes} gate placements)", flush=True)
threading.stack_size(1 << 29)
th = threading.Thread(target=run, args=(sys.argv[1], [int(x) for x in sys.argv[2:]])); th.start(); th.join()
