"""Shortest RUP runs refuting PHP(M, N), by iterative deepening over minimized RUP clauses.
Candidates at each step: clauses obtained from UP-refuting partial assignments of size <= K, minimized
(literals dropped while the clause stays RUP); states are deduplicated up to pigeon/hole symmetry."""
import itertools, sys, time

def setup(M, N):
    NV = M * N
    var = lambda i, j: N * i + j
    F = [(sum(1 << var(i, j) for j in range(N)), 0) for i in range(M)]
    for j in range(N):
        for i, k in itertools.combinations(range(M), 2):
            F.append((0, (1 << var(i, j)) | (1 << var(k, j))))
    perms = []
    for pp in itertools.permutations(range(M)):
        for hp in itertools.permutations(range(N)):
            perms.append([var(pp[v // N], hp[v % N]) for v in range(NV)])
    return NV, F, perms

def up(F, t, f):
    changed = True
    while changed:
        changed = False
        for p, n in F:
            if (p & t) or (n & f): continue
            op = p & ~f; on = n & ~t
            if op == 0 and on == 0: return None
            if on == 0 and (op & (op - 1)) == 0: t |= op; changed = True
            elif op == 0 and (on & (on - 1)) == 0: f |= on; changed = True
        if t & f: return None
    return t, f

def rup(F, C): return up(F, C[1], C[0]) is None

def minimize(F, C, NV):
    p, n = C
    for b in range(NV):
        if (p >> b) & 1 and rup(F, (p & ~(1 << b), n)): p &= ~(1 << b)
        if (n >> b) & 1 and rup(F, (p, n & ~(1 << b))): n &= ~(1 << b)
    return (p, n)

def permute(mask, perm):
    out = 0
    while mask:
        b = (mask & -mask).bit_length() - 1; out |= 1 << perm[b]; mask &= mask - 1
    return out

def canon(clauses, perms):
    best = None
    for pm in perms:
        key = tuple(sorted((permute(p, pm), permute(n, pm)) for p, n in clauses))
        if best is None or key < best: best = key
    return best

def candidates(F, NV, K):
    seen = set(); out = []
    for k in range(1, K + 1):
        for vs in itertools.combinations(range(NV), k):
            for signs in itertools.product((0, 1), repeat=k):
                t = sum(1 << v for v, s in zip(vs, signs) if s)
                f = sum(1 << v for v, s in zip(vs, signs) if not s)
                if up(F, t, f) is None:
                    C = minimize(F, (f, t), NV)          # clause = negation of the assignment
                    if C not in seen and C not in F: seen.add(C); out.append(C)
    return out

def search(M, N, max_len, K, log=print):
    NV, F0, perms = setup(M, N)
    best = [None]; visited = {}
    def dfs(learned, depth_left):
        F = F0 + learned
        if rup(F, (0, 0)): best[0] = learned + [(0, 0)]; return True
        if depth_left <= 1: return False
        key = canon(learned, perms) if (len(perms) <= 2000 or len(learned) <= 2) else tuple(sorted(learned))
        if visited.get(key, -1) >= depth_left: return False
        visited[key] = depth_left
        for C in candidates(F, NV, K):
            if dfs(learned + [C], depth_left - 1): return True
        return False
    for L in range(1, max_len + 1):
        t0 = time.time(); visited.clear()
        if dfs([], L):
            log(f"PHP({M},{N}): run of length {L} found ({time.time()-t0:.1f}s)"); return best[0]
        log(f"PHP({M},{N}): no run of length {L} with candidates from assignments <= {K} ({time.time()-t0:.1f}s)")
    return None

def show(C, N):
    p, n = C
    lits = [f"x{v // N}{v % N}" for v in range(64) if (p >> v) & 1] + [f"-x{v // N}{v % N}" for v in range(64) if (n >> v) & 1]
    return "(" + " | ".join(lits) + ")"

if __name__ == '__main__':
    M, N, Lmax, K = map(int, sys.argv[1:5])
    run = search(M, N, Lmax, K)
    if run:
        for C in run: print("  learn", show(C, N))
