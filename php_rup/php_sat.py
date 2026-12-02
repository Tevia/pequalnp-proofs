"""SAT encoding: does PHP(M, N) have a RUP run of L learned clauses (the last one empty), with every unit
propagation reaching its conflict within T parallel rounds?  Forced literals are an under-approximation
(each needs a reason), so a model is a genuine run; it is re-checked with plain unit propagation."""
import itertools, sys, time
from pysat.formula import IDPool
from pysat.solvers import Cadical153
from php_search import setup, up, rup, show

def encode(M, N, L, T, sym=True, fixed_clauses=None, last_empty=True, width=None, useful=False, allowed=None, axioms=(), allowed_at=None):
    NV, F, _ = setup(M, N)
    F = list(F) + list(axioms)
    lits = [(v, s) for v in range(NV) for s in (True, False)]          # (var, positive?)
    neg = lambda l: (l[0], not l[1])
    fixed = []
    for p, n in F:
        fixed.append([(v, True) for v in range(NV) if (p >> v) & 1] + [(v, False) for v in range(NV) if (n >> v) & 1])
    P = IDPool(); cl = []
    m = lambda r, l: P.id(("m", r, l))            # literal l is in learned clause r (r = 1..L)
    Tv = lambda s, t, l: P.id(("T", s, t, l))     # in the check of clause s, literal l forced true by round t
    for r in range(1, L + 1):
        for v in range(NV): cl.append([-m(r, (v, True)), -m(r, (v, False))])
    if last_empty:
        for l in lits: cl.append([-m(L, l)])          # the last clause is empty
    TT = T
    for s in range(1, L + 1):
        T = TT.get(s, TT['default']) if isinstance(TT, dict) else TT
        # round 0: exactly the negations of the clause's literals
        for l in lits:
            cl.append([-Tv(s, 0, neg(l)), m(s, l)]); cl.append([Tv(s, 0, neg(l)), -m(s, l)])
        for t in range(T):
            for l in lits:
                reasons = [Tv(s, t, l)]
                for di, D in enumerate(fixed):
                    if l in D:
                        R = P.id(("R", s, t, di, l)); reasons.append(R)
                        for l2 in D:
                            if l2 != l: cl.append([-R, Tv(s, t, neg(l2))])
                for r in range(1, s):
                    U = P.id(("U", s, t, r, l)); reasons.append(U)
                    cl.append([-U, m(r, l)])
                    for l2 in lits:
                        if l2 != l: cl.append([-U, -m(r, l2), Tv(s, t, neg(l2))])
                cl.append([-Tv(s, t + 1, l)] + reasons)
        # conflict at round T: some clause of F or an earlier learned clause has every literal false
        ks = []
        for di, D in enumerate(fixed):
            K = P.id(("K", s, di)); ks.append(K)
            for l2 in D: cl.append([-K, Tv(s, T, neg(l2))])
        for r in range(1, s):
            K = P.id(("KL", s, r)); ks.append(K)
            cl.append([-K] + [m(r, l) for l in lits])          # the conflict clause is not empty... (an empty
            for l2 in lits: cl.append([-K, -m(r, l2), Tv(s, T, neg(l2))])   # learned clause would end the run)
        cl.append(ks)
    if width is not None:   # every learned clause has at most `width` literals
        from pysat.card import CardEnc
        for r in range(1, L):
            cl += CardEnc.atmost([m(r, l) for l in lits], width, vpool=P).clauses
    if useful:   # every learned clause (but the last) is used by a later propagation or conflict
        for r in range(1, L):
            uses = [P.id(("U", s, t, r, l)) for s in range(r + 1, L + 1) for t in range(T) for l in lits]
            uses += [P.id(("KL", s, r)) for s in range(r + 1, L + 1)]
            cl.append(uses)
    if allowed is not None:   # learned clauses use only these variables
        for r in range(1, L + 1):
            for v in range(NV):
                if v not in allowed: cl.append([-m(r, (v, True))]); cl.append([-m(r, (v, False))])
    for r, al in (allowed_at or {}).items():   # clause r uses only these variables
        for v in range(NV):
            if v not in al: cl.append([-m(r, (v, True))]); cl.append([-m(r, (v, False))])
    for r, lits_r in (fixed_clauses or {}).items():   # clauses fixed by the caller (exact contents)
        for l in lits:
            cl.append([m(r, l)] if l in lits_r else [-m(r, l)])
    if sym and not fixed_clauses and allowed is None:   # symmetry breaking on the first clause: it mentions pigeon 0 and hole 0
        cl.append([m(1, (0, True)), m(1, (0, False))])
    return P, cl, lits, NV, F

def solve(M, N, L, T, log=print, sym=True, fixed_clauses=None, last_empty=True, width=None, useful=False, allowed=None, axioms=(), allowed_at=None):
    t0 = time.time()
    P, cl, lits, NV, F = encode(M, N, L, T, sym=sym and not axioms, fixed_clauses=fixed_clauses, last_empty=last_empty, width=width, useful=useful, allowed=allowed, axioms=axioms, allowed_at=allowed_at)
    log(f"PHP({M},{N}) L={L} T={T}: {P.top} vars, {len(cl)} clauses ({time.time()-t0:.0f}s)")
    with Cadical153(bootstrap_with=cl) as S:
        ok = S.solve()
        log(f"  {'SAT' if ok else 'UNSAT'} ({time.time()-t0:.0f}s)")
        if not ok: return None
        model = set(x for x in S.get_model() if x > 0)
    run = []
    for r in range(1, L + 1):
        p = sum(1 << v for v in range(NV) if P.id(("m", r, (v, True))) in model)
        n = sum(1 << v for v in range(NV) if P.id(("m", r, (v, False))) in model)
        run.append((p, n))
    # independent re-check with plain unit propagation
    G = list(F)
    for C in run:
        assert rup(G, C), f"not RUP: {show(C, N)}"
        G.append(C)
    return run

if __name__ == '__main__':
    M, N, L, T = map(int, sys.argv[1:5])
    W = int(sys.argv[5]) if len(sys.argv) > 5 else None
    run = solve(M, N, L, T, width=W, useful=len(sys.argv) > 6)
    if run:
        print("RUN (oldest first):")
        for C in run: print("  ", show(C, N))
