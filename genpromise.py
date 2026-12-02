"""Value proofs for promise tables ("one active row and one active column": Represents an n x m table,
FanInTwo, ReadsBack (n+m)) from the accepted proof V_meta_102313__k11.lean (Apache-2.0) as template.
The search core is kept verbatim; the bridges are weakened to circuits that are right on the selected
rows only (all of them promised rows), and the final section derives that from Represents."""
import re
import genkern, selection

def promise_formulas(n, m, M):
    cells = [(u, v) for u in range(n) for v in range(m) if (M >> (m * u + v)) & 1]
    f_expr = genkern.nest([f"(x {u} && x {n + v})" for u, v in cells], "||")
    ef_expr = genkern.nest([f"(rawP.getD {u} 0 &&& rawP.getD {n + v} 0)" for u, v in cells], "|||")
    return f_expr, ef_expr

def table_T(n, m, M):
    """Total table whose bits at promised rows are the table entries (TG reads it at low rows)."""
    T = 0
    for u in range(n):
        for v in range(m):
            if (M >> (m * u + v)) & 1: T |= 1 << (2 ** u + 2 ** (n + v))
    return T

def generate(template_text, module_name, n, m, M, k, sel_enc, gates, out_wire, cut_masks=(), entries=(), monotone=False, onenot=False):
    N = n + m; T = table_T(n, m, M)
    # start from the 7-input generator for data, segments, cases, witness slot and names, then rework
    f_expr, ef_expr = promise_formulas(n, m, M)
    src = template_text
    assert genkern.TEMPLATE_MODULE in src
    raw = list(sel_enc["rawP"])
    cm = list(cut_masks) + [0] * (14 - len(cut_masks)); assert len(cm) == 14
    data = [sel_enc["AA"], sel_enc["HX"], sel_enc["HY"]] + raw[:7] + [sel_enc["TG"]] + cm
    for i, v in enumerate(data):
        src, c = re.subn(rf"^def bigNat_{i} : Nat := .*$", f"def bigNat_{i} : Nat := {genkern.fmt_nat(v)}", src, count=1, flags=re.M); assert c == 1
    extra = "\n".join(f"def bigNat_{25 + j} : Nat := {genkern.fmt_nat(v)}" for j, v in enumerate(raw[7:]))
    if extra:
        src = re.sub(r"^(def bigNat_24 : Nat := .*)$", lambda mt: mt.group(1) + "\n" + extra, src, count=1, flags=re.M)
    cols = [f"bigNat_{3 + i}" for i in range(min(N, 7))] + [f"bigNat_{25 + j}" for j in range(max(0, N - 7))]
    raw_old = "def rawP : List ℕ := [bigNat_3, bigNat_4, bigNat_5, bigNat_6, bigNat_7, bigNat_8, bigNat_9]"
    assert src.count(raw_old) == 1
    src = src.replace(raw_old, "def rawP : List ℕ := [" + ", ".join(cols) + "]")
    src, c = re.subn(r"^def NN : Nat := \d+$", f"def NN : Nat := {sel_enc['NN']}", src, count=1, flags=re.M); assert c == 1
    for name in ("segsX", "segsY"):
        lst = "[" + ", ".join(f"({a}, {b})" for a, b in sel_enc[name]) + "]"
        src, c = re.subn(rf"^def {name} : List \(ℕ × ℕ\) := \[.*\]$", f"def {name} : List (ℕ × ℕ) := {lst}", src, count=1, flags=re.M); assert c == 1
    src, c = re.subn(r"^def f \(x : Fin 7 → Bool\) : Bool := .*$", f"def f (x : Fin {N} → Bool) : Bool := {f_expr}", src, count=1, flags=re.M); assert c == 1
    src, c = re.subn(r"^def EF : ℕ := .*$", f"def EF : ℕ := {ef_expr}", src, count=1, flags=re.M); assert c == 1
    start = src.index("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem k10t0ok")
    end_marker = "  · exact k10t10)"; end = src.index(end_marker) + len(end_marker)
    src = src[:start] + genkern.case_block(k - 1) + src[end:]
    lv = entries if isinstance(entries, dict) else {3: list(entries)}
    if lv.get("groups"):
        for level in (3, 2, 1):
            src = add_level_groups(src, level, lv["groups"].get(level, []))
    else:
        src = add_entries(src, lv.get(3, []))
        src = add_entries2(src, lv.get(2, []))
        src = add_entries1(src, lv.get(1, []))
    # arity and the weakened bridges (only the final section mentions them)
    cut = src.index("lemma rawP_len")
    head, tail = src[:cut], src[cut:]
    tail = tail.replace("rawP.length = 7", f"rawP.length = {N}").replace("Fin 7", f"Fin {N}")
    row = f"(fun v : Fin {N} => (rawP.getD v.val 0).testBit k)"
    old_hyp1 = f"    (hf : ∀ y : Fin {N} → Bool, D.eval (List.ofFn y) = f y) :"
    new_hyp1 = f"    (hf : ∀ k : ℕ, (mz 0).testBit k = true → D.eval (List.ofFn {row}) = f {row}) :"
    old_hyp2 = f"    (hf : ∀ y : Fin {N} → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn y) = f y) :"
    new_hyp2 = f"    (hf : ∀ k : ℕ, (mz 0).testBit k = true → Circuit.eval ⟨gates, o⟩ (List.ofFn {row}) = f {row}) :"
    assert tail.count(old_hyp1) == 1 and tail.count(old_hyp2) == 1, (tail.count(old_hyp1), tail.count(old_hyp2))
    tail = tail.replace(old_hyp1, new_hyp1).replace(old_hyp2, new_hyp2)
    assert tail.count("      have h := hf (row k)\n") == 2
    tail = tail.replace("      have h := hf (row k)\n", "      have h := hf k hk\n")
    # replace everything from `section nin` with the promise final section
    nin = tail.index("section nin")
    A = f"(fun (i : Fin {n}) (j : Fin {m}) => Nat.testBit {M} ({m} * i.val + j.val))"
    wit = ", ".join(f"⟨.{op}, [{', '.join(map(str, ins))}]⟩" for op, ins in gates)
    mod = f"PEqualNP.Outside.{module_name}"
    final = f"""section nin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def Atab : Fin {n} → Fin {m} → Bool := {A}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_rows : ∀ k < 2 * NN, (mz 0).testBit k = true → ∃ u : Fin {n}, ∃ v : Fin {m},
    List.ofFn {row} = oneEach u v ∧ f {row} = Atab u v := by
  decide +kernel

theorem lowerP (D : Circuit) (hD : FanInTwo D) (hr : Represents Atab D) : {k} ≤ D.size := by
  have hf : ∀ k : ℕ, (mz 0).testBit k = true → D.eval (List.ofFn {row}) = f {row} := by
    intro k hk
    have hlt : k < 2 * NN := by
      by_contra hge
      have h0 : (mz 0).testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le mz0_lt (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [h0] at hk
      exact Bool.noConfusion hk
    obtain ⟨u, v, h1, h2⟩ := sel_rows k hlt hk
    rw [h1, h2]
    exact hr u v
  by_contra hlt
  exact iroot D.size (by omega) (bridge D hD hf)

def witness : Circuit := ⟨[{wit}], {out_wire}⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upperP : FanInTwo witness ∧ NestedCover.ReadsBack {N} witness ∧ witness.size ≤ {k} ∧ Represents Atab witness :=
  ⟨by simp [witness, FanInTwo], by decide +kernel, by decide, by decide +kernel⟩

end nin
end {mod}

theorem {mod} : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack {N} C ∧
  C.size ≤ {k} ∧
  PEqualNP.Represents.Represents {A} C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack {N} C →
  PEqualNP.Represents.Represents {A} C →
  {k} ≤ C.size) :=
  ⟨⟨{mod}.witness, {mod}.upperP⟩, fun C hC _ hr => {mod}.lowerP C hC hr⟩
"""
    if monotone:
        final = monotone_final(final, mod, N, k)
    if onenot:
        final = onenot_final(final, mod, N, k)
    src = head + tail[:nin] + final
    src = src.replace(genkern.TEMPLATE_MODULE, module_name)
    assert '"' not in src and str(genkern.TEMPLATE_T) not in src
    return src


def add_entries(src, entries):
    """Level-3 sub-bounds (proved without lemmas), one group and one kernel theorem per entry."""
    if not entries: return src
    old_def = "def row3g0 : List (ℕ × ℕ) := []\ndef rt3 : List (ℕ × ℕ) := row3g0\n"
    assert src.count(old_def) == 1
    defs = "".join(f"def row3g{i} : List (ℕ × ℕ) := [({Z}, {L})]\n" for i, (Z, L) in enumerate(entries))
    defs += "def rt3 : List (ℕ × ℕ) := " + " ++ ".join(f"row3g{i}" for i in range(len(entries))) + "\n"
    src = src.replace(old_def, defs)
    old_thm = ("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
               "theorem row3g0ok : row3g0.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel\n"
               "theorem r3 : rt3.all (fun e => okE [] (pr [] e.1) e) = true := by\n"
               "  simp only [rt3, List.all_append, Bool.and_true, row3g0ok]\n")
    assert src.count(old_thm) == 1
    thms = "".join("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
                   f"theorem row3g{i}ok : row3g{i}.all (fun e => okE [] (pr [] e.1) e) = true := by decide +kernel\n"
                   for i in range(len(entries)))
    thms += ("theorem r3 : rt3.all (fun e => okE [] (pr [] e.1) e) = true := by\n"
             "  simp only [rt3, List.all_append, Bool.and_true, " + ", ".join(f"row3g{i}ok" for i in range(len(entries))) + "]\n")
    return src.replace(old_thm, thms)


def add_entries2(src, entries):
    """Level-2 sub-bounds: proved with the level-3 entries that refine them (pr rt3 e.1) as lemmas."""
    if not entries: return src
    old_def = "def row2g0 : List (ℕ × ℕ) := []\ndef rt2 : List (ℕ × ℕ) := row2g0\n"
    assert src.count(old_def) == 1
    defs = "".join(f"def row2g{i} : List (ℕ × ℕ) := [({Z}, {L})]\n" for i, (Z, L) in enumerate(entries))
    defs += "def rt2 : List (ℕ × ℕ) := " + " ++ ".join(f"row2g{i}" for i in range(len(entries))) + "\n"
    src = src.replace(old_def, defs)
    old_thm = ("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
               "theorem row2g0ok : row2g0.all (fun e => okE [] (pr rt3 e.1) e) = true := by decide +kernel\n"
               "theorem r2 : rt2.all (fun e => okE [] (pr rt3 e.1) e) = true := by\n"
               "  simp only [rt2, List.all_append, Bool.and_true, row2g0ok]\n")
    assert src.count(old_thm) == 1
    thms = "".join("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
                   f"theorem row2g{i}ok : row2g{i}.all (fun e => okE [] (pr rt3 e.1) e) = true := by decide +kernel\n"
                   for i in range(len(entries)))
    thms += ("theorem r2 : rt2.all (fun e => okE [] (pr rt3 e.1) e) = true := by\n"
             "  simp only [rt2, List.all_append, Bool.and_true, " + ", ".join(f"row2g{i}ok" for i in range(len(entries))) + "]\n")
    return src.replace(old_thm, thms)


def add_entries1(src, entries):
    """Level-1 sub-bounds (template rt1): proved with rt2 and rt3 entries that refine them as lemmas."""
    if not entries: return src
    old_def = "def row1g0 : List (ℕ × ℕ) := []\ndef rt1 : List (ℕ × ℕ) := row1g0\n"
    assert src.count(old_def) == 1
    defs = "".join(f"def row1g{i} : List (ℕ × ℕ) := [({Z}, {L})]\n" for i, (Z, L) in enumerate(entries))
    defs += "def rt1 : List (ℕ × ℕ) := " + " ++ ".join(f"row1g{i}" for i in range(len(entries))) + "\n"
    src = src.replace(old_def, defs)
    old_thm = ("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
               "theorem row1g0ok : row1g0.all (fun e => okE [] (pr (rt2 ++ rt3) e.1) e) = true := by decide +kernel\n"
               "theorem r1 : rt1.all (fun e => okE [] (pr (rt2 ++ rt3) e.1) e) = true := by\n"
               "  simp only [rt1, List.all_append, Bool.and_true, row1g0ok]\n")
    assert src.count(old_thm) == 1
    thms = "".join("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
                   f"theorem row1g{i}ok : row1g{i}.all (fun e => okE [] (pr (rt2 ++ rt3) e.1) e) = true := by decide +kernel\n"
                   for i in range(len(entries)))
    thms += ("theorem r1 : rt1.all (fun e => okE [] (pr (rt2 ++ rt3) e.1) e) = true := by\n"
             "  simp only [rt1, List.all_append, Bool.and_true, " + ", ".join(f"row1g{i}ok" for i in range(len(entries))) + "]\n")
    return src.replace(old_thm, thms)

LEVEL_LEMMAS = {3: "pr [] e.1", 2: "pr rt3 e.1", 1: "pr (rt2 ++ rt3) e.1"}

def add_level_groups(src, level, groups):
    """Sub-bounds of one template level, several entries per kernel theorem (groups: list of lists of (Z, L))."""
    groups = [g_ for g_ in groups if g_]
    if not groups: return src
    lem = LEVEL_LEMMAS[level]; rt = f"rt{level}"; rg = f"row{level}g"
    old_def = f"def {rg}0 : List (ℕ × ℕ) := []\ndef {rt} : List (ℕ × ℕ) := {rg}0\n"
    assert src.count(old_def) == 1
    defs = "".join(f"def {rg}{i} : List (ℕ × ℕ) := [" + ", ".join(f"({Z}, {L})" for Z, L in grp) + "]\n" for i, grp in enumerate(groups))
    defs += f"def {rt} : List (ℕ × ℕ) := " + " ++ ".join(f"{rg}{i}" for i in range(len(groups))) + "\n"
    src = src.replace(old_def, defs)
    old_thm = ("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
               f"theorem {rg}0ok : {rg}0.all (fun e => okE [] ({lem}) e) = true := by decide +kernel\n"
               f"theorem r{level} : {rt}.all (fun e => okE [] ({lem}) e) = true := by\n"
               f"  simp only [{rt}, List.all_append, Bool.and_true, {rg}0ok]\n")
    old_thm = old_thm.replace("(pr [] e.1)", "(pr [] e.1)")
    if src.count(old_thm) != 1:
        old_thm = old_thm.replace(f"({lem})", lem if level == 3 else f"({lem})")
    assert src.count(old_thm) == 1, f"level {level} theorem block not found"
    thms = "".join("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"
                   f"theorem {rg}{i}ok : {rg}{i}.all (fun e => okE [] ({lem}) e) = true := by decide +kernel\n"
                   for i in range(len(groups)))
    thms += (f"set_option maxRecDepth 100000 in\ntheorem r{level} : {rt}.all (fun e => okE [] ({lem}) e) = true := by\n"
             f"  simp only [{rt}, List.all_append, Bool.and_true, " + ", ".join(f"{rg}{i}ok" for i in range(len(groups))) + "]\n")
    return src.replace(old_thm, thms)

def monotone_final(final, mod, N, k):
    """AND/OR-only statements: the witness is Monotone2; the floor comes from the FanInTwo bound."""
    lemma = ("theorem mono_fan (D : Circuit) (h : Monotone2 D) : FanInTwo D := by\n"
             "  intro g hg\n"
             "  obtain ⟨hop, hlen⟩ := h g hg\n"
             "  refine ⟨?_, hlen⟩\n"
             "  rcases hop with hop | hop <;> simp [hop]\n\n")
    final = final.replace("def witness : Circuit :=", lemma + "def witness : Circuit :=", 1)
    old_up = f"theorem upperP : FanInTwo witness ∧ NestedCover.ReadsBack {N} witness ∧ witness.size ≤ {k} ∧ Represents Atab witness :=\n  ⟨by simp [witness, FanInTwo],"
    new_up = f"theorem upperP : Monotone2 witness ∧ NestedCover.ReadsBack {N} witness ∧ witness.size ≤ {k} ∧ Represents Atab witness :=\n  ⟨by simp [witness, Monotone2],"
    assert final.count(old_up) == 1; final = final.replace(old_up, new_up)
    final = final.replace("PEqualNP.MetaComplexity.FanInTwo C", "PEqualNP.MetaComplexity.Monotone2 C")
    old_ex = f"fun C hC _ hr => {mod}.lowerP C hC hr⟩"
    new_ex = f"fun C hC _ hr => {mod}.lowerP C ({mod}.mono_fan C hC) hr⟩"
    assert final.count(old_ex) == 1; final = final.replace(old_ex, new_ex)
    return final


def onenot_final(final, mod, N, k):
    """At most one NOT: the witness has notCount <= 1; the floor comes from the FanInTwo bound
    (a circuit with at most one NOT is still a FanInTwo circuit)."""
    old_up = (f"theorem upperP : FanInTwo witness ∧ NestedCover.ReadsBack {N} witness ∧ witness.size ≤ {k} ∧ Represents Atab witness :=\n"
              "  ⟨by simp [witness, FanInTwo], by decide +kernel, by decide, by decide +kernel⟩")
    new_up = (f"theorem upperP : FanInTwo witness ∧ NestedCover.ReadsBack {N} witness ∧ PEqualNP.NotBracket.notCount witness ≤ 1 ∧ witness.size ≤ {k} ∧ Represents Atab witness :=\n"
              "  ⟨by simp [witness, FanInTwo], by decide +kernel, by decide +kernel, by decide, by decide +kernel⟩")
    assert final.count(old_up) == 1; final = final.replace(old_up, new_up)
    old_ex = f"fun C hC _ hr => {mod}.lowerP C hC hr⟩"
    new_ex = f"fun C hC _ _ hr => {mod}.lowerP C hC hr⟩"
    assert final.count(old_ex) == 1; final = final.replace(old_ex, new_ex)
    return final
