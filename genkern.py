"""Generate a value proof for a monotone 7-input function from the accepted proof V_meta_102313__k11.lean
(Apache-2.0), used as a template: its ~4000 lines of soundness proofs are kept verbatim; only the
per-function parts are replaced (packed data, segments, formula, case theorems, witness, value, names)."""
import re
import selection

TEMPLATE_MODULE = "V_meta_102313__k11"
TEMPLATE_T = 340282302031217587607991889125668028416

def fmt_nat(x):
    """Big numbers as nested Nat.lor / Nat.shiftLeft over 64-bit hex chunks (no numeral over 20 digits)."""
    if x < (1 << 64): return hex(x) if x else "0"
    chunks = []
    while x: chunks.append(x & ((1 << 64) - 1)); x >>= 64
    expr = hex(chunks[-1])
    for c in reversed(chunks[:-1]):
        expr = f"Nat.lor (Nat.shiftLeft ({expr}) 64) {hex(c)}"
    return expr

def is_monotone(T, n):
    f = lambda r: (T >> r) & 1
    return all(f(x) <= f(x | (1 << i)) for x in range(2 ** n) for i in range(n))

def min_terms(T, n):
    f = lambda r: (T >> r) & 1
    assert all(f(x) <= f(x | (1 << i)) for x in range(2 ** n) for i in range(n)), "function must be monotone"
    return [x for x in range(2 ** n) if f(x) and all(not f(x & ~(1 << i)) for i in range(n) if (x >> i) & 1)]

def nest(items, op):
    expr = items[0]
    for it in items[1:]: expr = f"({expr} {op} {it})"
    return expr

def formulas(T, n):
    terms = min_terms(T, n)
    def term(x, lit, op):
        vs = [lit(i) for i in range(n) if (x >> i) & 1]
        return nest(vs, op)
    f_expr = nest([term(x, lambda i: f"x {i}", "&&") for x in terms], "||")
    ef_expr = nest([term(x, lambda i: f"rawP.getD {i} 0", "&&&") for x in terms], "|||")
    return f_expr, ef_expr

def case_block(K):
    out = []
    for t in range(K + 1):
        out.append("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
                   f"theorem k{K}t{t}ok : chk [] rt 0 {K} {t} FF 1 = false := by decide +kernel\n"
                   f"lemma k{K}t{t} : ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chk [] rt 0 {K} {t} p.1 p.2 = false := one k{K}t{t}ok")
    bullets = "\n".join(f"  · exact k{K}t{t}" + (")" if t == K else "") for t in range(K + 1))
    out.append(f"lemma iroot : Imp [] 0 {K + 1} := imp_ts (Or.inl rfl) root_p (by norm_num) ir (fun t ht => by\n  interval_cases t\n" + bullets)
    return "\n".join(out)

def generate(template_text, module_name, T, k, sel_enc, gates, out_wire, n=7):
    src = template_text
    assert TEMPLATE_MODULE in src and str(TEMPLATE_T) in src
    # 1. packed data
    raw = list(sel_enc["rawP"]) + [0] * (7 - len(sel_enc["rawP"]))   # bigNat_3..9 hold the input columns (unused ones 0)
    data = [sel_enc["AA"], sel_enc["HX"], sel_enc["HY"]] + raw + [sel_enc["TG"]] + [0] * 14
    assert len(data) == 25
    for i, v in enumerate(data):
        src, c = re.subn(rf"^def bigNat_{i} : Nat := .*$", f"def bigNat_{i} : Nat := {fmt_nat(v)}", src, count=1, flags=re.M)
        assert c == 1, i
    # 2. NN and segments
    src, c = re.subn(r"^def NN : Nat := \d+$", f"def NN : Nat := {sel_enc['NN']}", src, count=1, flags=re.M); assert c == 1
    for name in ("segsX", "segsY"):
        lst = "[" + ", ".join(f"({a}, {b})" for a, b in sel_enc[name]) + "]"
        src, c = re.subn(rf"^def {name} : List \(ℕ × ℕ\) := \[.*\]$", f"def {name} : List (ℕ × ℕ) := {lst}", src, count=1, flags=re.M); assert c == 1
    # 3. formula
    if is_monotone(T, n):
        f_expr, ef_expr = formulas(T, n)
        src, c = re.subn(r"^def f \(x : Fin 7 → Bool\) : Bool := .*$", f"def f (x : Fin 7 → Bool) : Bool := {f_expr}", src, count=1, flags=re.M); assert c == 1  # arity fixed below
        src, c = re.subn(r"^def EF : ℕ := .*$", f"def EF : ℕ := {ef_expr}", src, count=1, flags=re.M); assert c == 1
    else:
        # Not monotone: f reads the table by its row index, EF is the table on the selected rows as a number,
        # and f_bit is one kernel computation over the 2*NN selected bits.
        idx = " + ".join(f"(if x {i} then {1 << i} else 0)" for i in range(n))
        f_expr = f"Nat.testBit ({fmt_nat(T)}) ({idx})"
        cols = list(sel_enc["rawP"])[:n]
        EFv = 0
        for b in range(2 * sel_enc["NN"]):
            r = sum(((cols[i] >> b) & 1) << i for i in range(n))
            EFv |= ((T >> r) & 1) << b
        src, c = re.subn(r"^def f \(x : Fin 7 → Bool\) : Bool := .*$", f"def f (x : Fin 7 → Bool) : Bool := {f_expr}", src, count=1, flags=re.M); assert c == 1
        src, c = re.subn(r"^def EF : ℕ := .*$", f"def EF : ℕ := {fmt_nat(EFv)}", src, count=1, flags=re.M); assert c == 1
        old_proof = "  simp only [f, EF, Nat.testBit_or, Nat.testBit_and]\n  rfl\n"
        assert src.count(old_proof) == 1
        src = src.replace(old_proof, "  exact f_bit_all k hlt\n")
        lemma = ("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
                 "lemma f_bit_all : ∀ k, k < 2 * NN → EF.testBit k = f (fun v : Fin 7 => (rawP.getD v.val 0).testBit k) := by\n"
                 "  decide +kernel\n")
        anchor = "lemma f_bit (k : ℕ)"
        assert src.count(anchor) == 1
        src = src.replace(anchor, lemma + anchor)
    # 4. case theorems and root lemma (K = k - 1)
    start = src.index("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem k10t0ok")
    end_marker = "  · exact k10t10)"
    end = src.index(end_marker) + len(end_marker)
    src = src[:start] + case_block(k - 1) + src[end:]
    # 5. witness
    wit = ", ".join(f"⟨.{op}, [{', '.join(map(str, ins))}]⟩" for op, ins in gates)
    src, c = re.subn(r"^  ⟨\[⟨\..*\], \d+⟩$", f"  ⟨[{wit}], {out_wire}⟩", src, count=1, flags=re.M); assert c == 1
    # 6. value k in the final theorems
    for old, new in [("HasCircuitSize 7 target t) : 11 ≤ t", f"HasCircuitSize 7 target t) : {k} ≤ t"),
                     ("have hge : 11 ≤ gates.length", f"have hge : {k} ≤ gates.length"),
                     ("theorem upperV : HasCircuitSize 7 target 11 :=", f"theorem upperV : HasCircuitSize 7 target {k} :="),
                     ("theorem valueV : HasCircuitSize 7 target 11 ∧ ∀ t : ℕ, HasCircuitSize 7 target t → 11 ≤ t :=",
                      f"theorem valueV : HasCircuitSize 7 target {k} ∧ ∀ t : ℕ, HasCircuitSize 7 target t → {k} ≤ t :=")]:
        assert src.count(old) == 1, old
        src = src.replace(old, new)
    tail_start = src.index(f"theorem PEqualNP.Outside.{TEMPLATE_MODULE} :")
    tail = src[tail_start:]
    tail = tail.replace(f") 11 ∧", f") {k} ∧").replace("→ 11 ≤ t", f"→ {k} ≤ t")
    src = src[:tail_start] + tail
    # 7. target table and module name
    src = src.replace(str(TEMPLATE_T), str(T))
    src = src.replace(TEMPLATE_MODULE, module_name)
    # 8. arity other than 7: only the final section (formula, bridges, target, value) mentions it
    if n != 7:
        assert n < 7
        cut = src.index("def f (x : Fin 7 → Bool)")
        head, tail = src[:cut], src[cut:]
        tail = tail.replace("Fin 7", f"Fin {n}").replace("rawP.length = 7", f"rawP.length = {n}")
        tail = tail.replace("HasCircuitSize 7 ", f"HasCircuitSize {n} ")
        raw_old = "def rawP : List ℕ := [bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9]"
        assert head.count(raw_old) == 1
        head = head.replace(raw_old, "def rawP : List ℕ := [" + ", ".join(f"bigNat_{3 + i}" for i in range(n)) + "]")
        src = head + tail
        assert "Fin 7" not in tail
    assert '"' not in src
    return src
