"""SAT-solve a checker-format CNF with PySAT CaDiCaL (DRUP proof), then rebuild LRAT-style hints
(with the unit literal of every hint) by our own unit propagation, trim to the needed steps, and
emit the token stream of PEqualNP.Library.LRAT.Checker (keys, packed words)."""
import time
from pysat.solvers import Cadical153

def to_dimacs(c): return [ (l//2) if l % 2 == 0 else -(l//2) for l in c ]
def from_dimacs(d): return 2*d if d > 0 else 2*(-d)+1
def neg(l): return l ^ 1

def solve(F, log=print):
    S = Cadical153(bootstrap_with=[to_dimacs(c) for c in F], with_proof=True)
    t0 = time.time(); r = S.solve(); dt = time.time() - t0
    model = S.get_model() if r else None
    proof = S.get_proof() if not r else None
    S.delete()
    log(f"solve: {'SAT' if r else 'UNSAT'} in {dt:.1f}s" + (f", proof lines {len(proof)}" if proof else ""))
    return r, model, proof

class DB:
    """Clause store with occurrence lists; complete unit propagation (correct, not fast)."""
    def __init__(self):
        self.cl = {}; self.occ = {}; self.units = []
    def add(self, cid, lits):
        lits = list(dict.fromkeys(lits))
        self.cl[cid] = lits
        if len(lits) == 1: self.units.append(cid)
        for l in lits: self.occ.setdefault(l, []).append(cid)
    def rup(self, lemma):
        false = set(); trail = []
        def val(l):
            if l in false: return False
            if (l ^ 1) in false: return True
            return None
        todo = []
        def setfalse(l):
            if l not in false: false.add(l); todo.append(l)
        def examine(cid):
            un = None; cnt = 0
            for l in self.cl[cid]:
                v = val(l)
                if v is True: return None
                if v is None:
                    cnt += 1; un = l
                    if cnt > 1: return None
            if cnt == 0: return 'conflict'
            trail.append((cid, un)); setfalse(un ^ 1); return 'unit'
        for l in lemma: setfalse(l)
        for cid in self.units:
            if examine(cid) == 'conflict': return trail, cid
        i = 0
        while i < len(todo):
            fl = todo[i]; i += 1
            for cid in self.occ.get(fl, ()):
                if examine(cid) == 'conflict': return trail, cid
        return None

def build(F, proof, log=print):
    """Return (keys for F, token list) for checkW, or raise."""
    db = DB()
    for i, c in enumerate(F): db.add(('F', i), c)
    steps = []   # (lid, lemma, hints[(cid,u)], conflict cid)
    n_lem = 0
    t0 = time.time()
    lemmas = []
    for line in proof:
        t = line.split()
        if not t or t[0] in ('d', 'c'): continue
        lits = [from_dimacs(int(x)) for x in t if x != '0']
        lemmas.append(lits)
    if not lemmas or lemmas[-1] != []: lemmas.append([])
    for lits in lemmas:
        res = db.rup(lits)
        if res is None:
            raise RuntimeError(f"lemma {n_lem} is not RUP: {lits[:8]}")
        trail, conf = res
        lid = ('L', n_lem); n_lem += 1
        steps.append((lid, lits, trail, conf))
        if lits == []: break
        db.add(lid, lits)
    log(f"replayed {n_lem} lemmas in {time.time()-t0:.1f}s")
    # trim: backward from the empty clause, keep needed hints only
    byid = {s[0]: s for s in steps}
    need = {steps[-1][0]}
    out = []
    for lid, lits, trail, conf in reversed(steps):
        if lid not in need: continue
        # dependencies of the conflict among the trail
        lit_reason = {u: cid for cid, u in trail}
        req = set(); stack = [conf]; used = set()
        while stack:
            cid = stack.pop()
            if cid in used: continue
            used.add(cid)
            lits_c = F[cid[1]] if cid[0] == 'F' else byid[cid][1]
            for l in lits_c:
                # a false literal of the clause: if it was made false by propagation, its reason is needed
                if neg(l) in lit_reason and lit_reason[neg(l)] != cid:
                    stack.append(lit_reason[neg(l)])
        hints = [(cid, u) for cid, u in trail if cid in used]
        for cid, _ in hints:
            if cid[0] == 'L': need.add(cid)
        if conf[0] == 'L': need.add(conf)
        out.append((lid, lits, hints, conf))
    out.reverse()
    log(f"trimmed to {len(out)} steps")
    # keys: formula clauses used get keys first (by use count), then derived lemmas
    use = {}
    for lid, lits, hints, conf in out:
        for cid, _ in hints: use[cid] = use.get(cid, 0) + 1
        use[conf] = use.get(conf, 0) + 1
    order = sorted(use, key=lambda c: -use[c])
    key = {}
    for c in order: key[c] = len(key)
    for lid, *_ in out:
        if lid not in key: key[lid] = len(key)
    fk = [ (key[('F', i)] + 1) if ('F', i) in key else 0 for i in range(len(F)) ]
    toks = []
    for lid, lits, hints, conf in out:
        toks.append(key[lid]); toks.extend(lits); toks.append(0)
        for cid, u in hints: toks.extend([key[cid], u])
        toks.append(key[conf])
    return fk, toks

def check_tokens(F, fk, toks):
    """Python re-implementation of Checker.check semantics, to test before Lean."""
    db = {}
    for c, q in zip(F, fk):
        if q != 0: db[q-1] = set(c)
    i = 0
    while i < len(toks):
        k = toks[i]; i += 1; C = set()
        while toks[i] != 0: C.add(toks[i]); i += 1
        i += 1; Fl = set(C)
        while True:
            D = db.get(toks[i]); i += 1
            if D is None: return False
            rest = D - Fl
            if not rest:
                if not C: return True
                db[k] = C; break
            u = toks[i]; i += 1
            if rest != {u}: return False
            Fl.add(neg(u))
    return False

def pack(fields, W, per=64):
    words = []
    for a in range(0, len(fields), per):
        chunk = fields[a:a+per]; w = 1
        for x in reversed(chunk):
            assert 0 <= x < (1 << W)
            w = (w << W) | x
        words.append(w)
    return words

def unpack(words, W):
    out = []
    for w in words:
        while w != 1:
            out.append(w & ((1 << W) - 1)); w >>= W
    return out
