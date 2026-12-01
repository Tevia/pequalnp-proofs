import sys, time, threading
import bignat, kernsearch
def run(path, K):
    B = bignat.bignats(path)
    S = kernsearch.Search(NN=501, AA=B[0], HX=B[1], HY=B[2], rawP=[B[i] for i in range(3, 10)], TG=B[10],
                          cutMasks=[B[i] for i in range(11, 25)])
    FF = (1 << 69) - 1
    for t in range(K + 1):
        S.nodes = 0; t0 = time.time()
        r = S.chk([], [], 0, K, t, FF, 1)
        print(f"K={K} t={t}: chk = {r}  ({time.time()-t0:.1f}s, {S.nodes} placements)", flush=True)
        if r: break
threading.stack_size(1 << 29)
th = threading.Thread(target=run, args=(sys.argv[1], int(sys.argv[2]))); th.start(); th.join()
