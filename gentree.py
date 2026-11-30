"""Lean file for a value unit: gate-elimination tree (q70/q141 from the accepted proof V_meta_77271__k9,
Apache-2.0, copied verbatim) over small LRAT-certified SAT bases."""
import enc, cert, restrict
LIB_SRC = "/home/user/pequalnp-proofs/lean/PEqualNP/Outside/V_meta_77271__k9.lean"
OPS = {'and': '.and', 'or': '.or', 'not': '.not'}
SO = "set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\n"

def library():
    lines = open(LIB_SRC).read().splitlines()
    a = next(i for i, l in enumerate(lines) if l.startswith("lemma lLC"))
    b = next(i for i, l in enumerate(lines) if l.startswith("def tableFn"))
    blk = "\n".join(lines[a:b]).rstrip()
    for name in ("lemma q70 ", "lemma q141 ", "lemma yn "): assert name in blk
    assert '"' not in blk
    return blk

def lst(nums): return "[\n" + ",\n".join(str(x) for x in nums) + "]"

def cert_block(j, n, T, r):
    """namespace Certj proving: no circuit with r-1 gates (so r <= t)."""
    s = r - 1
    rows = list(range(2 ** n))
    F = enc.enc2(n, s, enc.rowfun_from_table(T), rows)
    ok, _, proof = cert.solve(F, log=lambda m: None)
    assert ok is False
    fk, toks = cert.build(F, proof, log=lambda m: None)
    assert cert.check_tokens(F, fk, toks)
    W = max(max(toks), max(fk)).bit_length()
    words, fkw = cert.pack(toks, W), cert.pack(fk, W)
    lam = f"(fun x : Fin {n} → Bool => ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))"
    txt = (f"namespace Cert{j}\nsection\n\nopen PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN\n\n"
           f"def fn (x : Fin {n} → Bool) : Bool := ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)\n\n"
           f"def rows : List ℕ := [{','.join(map(str, rows))}]\n\n"
           f"def F : List (List ℕ) := enc2 {n} {s} (rowFun {n} fn) rows\n\n"
           f"def c_Kw : List Nat := {lst(fkw)}\n\n"
           f"noncomputable def c_K : List Nat := unpack {W} c_Kw\n\n"
           f"def c_P : List Nat := {lst(words)}\n\n"
           f"{SO}theorem unsat : ¬ FormulaSat F :=\n  checkW_sound F c_K {W} c_P (by decide +kernel)\n\n"
           f"theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize {n} {lam} t →\n    {r} ≤ t :=\n"
           f"  size_of_unsat2 {n} {s} fn rows (by decide) unsat\nend\nend Cert{j}\n")
    return txt, len(toks)

def pi_vec(N, p):
    return "![" + ", ".join(str(j if j < p else (0 if j == p else j - 1)) for j in range(N)) + "]"

def nc_pair(T, N, p, b):
    g = restrict.restrict(T, N, p, b)
    y0, y1 = restrict.nonconst_witness(g, N - 1)
    return restrict.insert_bit(y0, p, b), restrict.insert_bit(y1, p, b)

def branch(N, T, p, b, child_T, child_name, indent):
    I = " " * indent; M = N - 1; pv = pi_vec(N, p); bs = 'true' if b else 'false'
    return (f"{I}have link : ∀ x : Fin {M} → Bool,\n"
            f"{I}    tableFn {N} {T} (Function.update (x ∘ {pv}) {p} {bs}) =\n"
            f"{I}      tableFn {M} {child_T} x := by decide +kernel\n"
            f"{I}have lifted := yn ({pv} : Fin {N} → Fin {M}) _ u reduced\n"
            f"{I}have small : HasCircuitSize {M} (tableFn {M} {child_T}) u := by\n"
            f"{I}  simpa only [show (fun x : Fin {M} → Bool =>\n"
            f"{I}    tableFn {N} {T} (Function.update (x ∘ {pv}) {p} {bs})) =\n"
            f"{I}      (tableFn {M} {child_T}) from funext link] using lifted\n"
            f"{I}have bound := {child_name} u small\n"
            f"{I}omega\n")

class Gen:
    def __init__(self):
        self.nodes = {}; self.order = []; self.certs = []; self.cert_tokens = 0
    def node(self, d):
        kind = d[0]; key = (d[1], d[2], d[3])
        if key in self.nodes: return self.nodes[key]
        n, T, r = key
        if kind == 'sat':
            j = len(self.certs); txt, nt = cert_block(j, n, T, r)
            self.certs.append(txt); self.cert_tokens += nt
            body = f"  have bound := Cert{j}.lower s h\n  omega\n"
        elif kind == 'q70':
            p, b, child = d[4], d[5], d[6]
            cname = self.node(child)
            x0, _ = restrict.essential_witness(T, n, p)
            a1, a2 = nc_pair(T, n, p, b)
            bs = 'true' if b else 'false'
            body = (f"  have dep : ∃ x : Fin {n} → Bool,\n"
                    f"      tableFn {n} {T} (Function.update x {p} (!x {p})) ≠ tableFn {n} {T} x :=\n"
                    f"    ⟨(assignment {n} {x0}), by decide⟩\n"
                    f"  have nc : ∃ x y : Fin {n} → Bool,\n"
                    f"      tableFn {n} {T} (Function.update x {p} {bs}) ≠ tableFn {n} {T} (Function.update y {p} {bs}) := "
                    f"⟨(assignment {n} {a1}), (assignment {n} {a2}), by decide⟩\n"
                    f"  obtain ⟨u, hu, reduced⟩ := q70 {n - 1} (tableFn {n} {T}) {p} {bs} s dep nc h\n"
                    + branch(n, T, p, b, child[2], cname, 2))
        elif kind == 'q141':
            p, kids = d[4], d[5]
            cn = [self.node(k) for k in kids]
            x0, _ = restrict.essential_witness(T, n, p)
            w = [nc_pair(T, n, p, b) for b in (0, 1)]
            body = (f"  have dep : ∃ x : Fin {n} → Bool,\n"
                    f"      tableFn {n} {T} (Function.update x {p} (!x {p})) ≠ tableFn {n} {T} x :=\n"
                    f"    ⟨(assignment {n} {x0}), by decide⟩\n"
                    f"  have nc : ∀ b : Bool, ∃ x y : Fin {n} → Bool,\n"
                    f"      tableFn {n} {T} (Function.update x {p} b) ≠ tableFn {n} {T} (Function.update y {p} b) := by\n"
                    f"    intro b\n    cases b\n"
                    f"    · exact ⟨(assignment {n} {w[0][0]}), (assignment {n} {w[0][1]}), by decide⟩\n"
                    f"    · exact ⟨(assignment {n} {w[1][0]}), (assignment {n} {w[1][1]}), by decide⟩\n"
                    f"  obtain ⟨b, u, hu, reduced⟩ := q141 {n - 1} (tableFn {n} {T}) {p} s dep nc h\n"
                    f"  cases b\n"
                    f"  · " + branch(n, T, p, 0, kids[0][2], cn[0], 4).lstrip() +
                    f"  · " + branch(n, T, p, 1, kids[1][2], cn[1], 4).lstrip())
        else:
            raise ValueError(kind)
        name = f"node{len(self.nodes)}"
        txt = (f"{SO}theorem {name} (s : ℕ) (h : HasCircuitSize {n} (tableFn {n} {T}) s) : {r} ≤ s := by\n" + body)
        self.nodes[key] = name; self.order.append(txt)
        return name

def gen(module, N, T, k, gates, out, deriv):
    G = Gen(); root = G.node(deriv)
    wit = ",\n      ".join(f"⟨{OPS[o]}, [{', '.join(map(str, ins))}]⟩" for o, ins in gates)
    lam = f"(fun x : Fin {N} → Bool => ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))"
    parts = ["import PEqualNP.Defs\nimport PEqualNP.Library.LRAT.LinkN2\n", f"namespace {module}\n"]
    parts += G.certs
    parts.append(library() + "\n")
    parts.append("def tableFn (n a : ℕ) (x : Fin n → Bool) : Bool := a.testBit (tableIndex x)\n")
    parts.append("def assignment (n a : ℕ) (i : Fin n) : Bool := a.testBit i.val\n")
    parts.append(f"def fn : (Fin {N} → Bool) → Bool := tableFn {N} {T}\n")
    parts += G.order
    parts.append(f"theorem lower (s : ℕ) (h : HasCircuitSize {N} (tableFn {N} {T}) s) : {k} ≤ s :=\n  {root} s h\n")
    parts.append(f"end {module}\n")
    parts.append(f"namespace {module}\nopen PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity\n"
                 f"def witness : Circuit := ⟨[{wit}], {out}⟩\n"
                 f"theorem upper : HasCircuitSize {N} fn {k} :=\n"
                 f"  ⟨witness, by simp [witness, FanInTwo], by decide, by decide +kernel⟩\nend {module}\n")
    parts.append(f"theorem {module} : PEqualNP.MetaComplexity.HasCircuitSize {N} {lam} {k} ∧\n"
                 f"  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize {N} {lam} t → {k} ≤ t :=\n"
                 f"  ⟨{module}.upper, {module}.lower⟩\n")
    return "\n".join(parts), len(G.nodes), len(G.certs), G.cert_tokens
