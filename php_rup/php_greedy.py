"""Guided search for short RUP runs refuting PHP(M, N): at each step learn the candidate clause that most
strengthens unit propagation (score: refutable single literals, then refutable literal pairs)."""
import itertools, random, sys, time
from php_search import setup, up, rup, minimize, show

def cands(F, NV, K):
    seen = set(); out = []
    for k in range(1, K + 1):
        for vs in itertools.combinations(range(NV), k):
            for signs in itertools.product((0, 1), repeat=k):
                t = sum(1 << v for v, s in zip(vs, signs) if s)
                f = sum(1 << v for v, s in zip(vs, signs) if not s)
                if up(F, t, f) is None:
                    C = minimize(F, (f, t), NV)
                    if C not in seen and C not in F: seen.add(C); out.append(C)
    return out

def score(F, NV):
    s1 = 0; s2 = 0
    for v in range(NV):
        for sg in (0, 1):
            if up(F, (1 << v) if sg else 0, 0 if sg else (1 << v)) is None: s1 += 1
    for a, b in itertools.combinations(range(NV), 2):
        for sa, sb in itertools.product((0, 1), repeat=2):
            t = ((1 << a) if sa else 0) | ((1 << b) if sb else 0)
            f = ((1 << a) if not sa else 0) | ((1 << b) if not sb else 0)
            if up(F, t, f) is None: s2 += 1
    return (s1, s2)

def run_once(M, N, K, rnd, max_len, log):
    NV, F0, perms = setup(M, N)
    learned = []
    while len(learned) < max_len:
        F = F0 + learned
        if rup(F, (0, 0)): return learned + [(0, 0)]
        cs = cands(F, NV, K)
        rnd.shuffle(cs)
        scored = sorted(((score(F + [C], NV), -bin(C[0]).count('1') - bin(C[1]).count('1'), i, C) for i, C in enumerate(cs)), reverse=True)
        top = [x for x in scored if x[0] == scored[0][0] and x[1] == scored[0][1]]
        pick = rnd.choice(top)[3]
        learned.append(pick)
        log(f"    step {len(learned)}: {show(pick, N)} score {scored[0][0]} ({len(cs)} candidates)")
    return None

if __name__ == '__main__':
    M, N, K, tries, max_len = map(int, sys.argv[1:6])
    best = None
    for s in range(tries):
        t0 = time.time()
        r = run_once(M, N, K, random.Random(s), max_len, log=lambda x: None)
        L = len(r) if r else None
        print(f"seed {s}: run length {L} ({time.time()-t0:.0f}s)", flush=True)
        if r and (best is None or len(r) < len(best)):
            best = r
            for C in r: print("   ", show(C, N), flush=True)
