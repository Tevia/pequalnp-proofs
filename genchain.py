"""Value-unit Lean file: restriction chain (essential_drop) + small SAT floor + witness circuit.
The restriction machinery is copied verbatim from the accepted proof V_meta_75719__k7 (Apache-2.0)."""
import restrict, cert
HELPER_SRC = "/home/user/pequalnp-proofs/lean/PEqualNP/Outside/V_meta_75719__k7.lean"
OPS = {'and': 'GateOp.and', 'or': 'GateOp.or', 'not': 'GateOp.not'}

def helper_block():
    lines = open(HELPER_SRC).read().splitlines()
    start = next(i for i, l in enumerate(lines) if l.startswith("def rowVec"))
    end = next(i for i, l in enumerate(lines) if l.startswith("def rows : List"))
    block = "\n".join(lines[start:end]).rstrip()
    assert "theorem essential_drop" in block and '"' not in block
    return block

def lst(nums):
    return "[\n" + ",\n".join(str(x) for x in nums) + "]"

def gen(module, n, T, k, gates, out_wire, steps, base_T, base_s, rows, fkw, W, words):
    """steps: [(v, b, T_before, m_before)] from fn0 (n inputs) down; base function has n - len(steps) inputs;
    floor: base needs >= base_s + 1 gates; each step adds one; total floor = base_s + 1 + len(steps) = k."""
    d = len(steps); m = n - d
    assert base_s + 1 + d == k, (base_s, d, k)
    tables = [s[2] for s in steps] + [base_T]
    L = ["import PEqualNP.Defs\nimport PEqualNP.Library.LRAT.LinkN2\n",
         f"namespace {module}\nopen PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN\n"]
    for idx, t in enumerate(tables):
        L.append(f"def fn{idx} (x : Fin {n - idx} → Bool) : Bool := ({t} : ℕ).testBit (tableIndex x)")
    L.append("")
    L.append(helper_block() + "\n")
    L.append(f"def rows : List ℕ := [{','.join(map(str, rows))}]\n")
    L.append(f"def F : List (List ℕ) := enc2 {m} {base_s} (rowFun {m} fn{d}) rows\n")
    L.append(f"def c_Kw : List Nat := {lst(fkw)}\n")
    L.append(f"noncomputable def c_K : List Nat := unpack {W} c_Kw\n")
    L.append(f"def c_P : List Nat := {lst(words)}\n")
    L.append("set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\n"
             f"theorem unsat : ¬ FormulaSat F :=\n  checkW_sound F c_K {W} c_P (by decide +kernel)\n")
    L.append(f"theorem lower_{d} : ∀ t : ℕ, HasCircuitSize {m} fn{d} t → {base_s + 1} ≤ t :=\n"
             f"  size_of_unsat2 {m} {base_s} fn{d} rows (by decide) unsat\n")
    for idx in range(d - 1, -1, -1):
        v, b, Tb, mb = steps[idx]
        x0, x1 = restrict.essential_witness(Tb, mb, v)
        nxtT = tables[idx + 1]
        y0, y1 = restrict.nonconst_witness(nxtT, mb - 1)
        bound_next = base_s + 1 + (d - 1 - idx)
        L.append(f"theorem lower_{idx} : ∀ t : ℕ, HasCircuitSize {mb} fn{idx} t → {bound_next + 1} ≤ t :=\n"
                 f"  essential_drop ⟨{v}, by decide⟩ {'true' if b else 'false'} fn{idx} fn{idx + 1}\n"
                 f"    (by decide)\n"
                 f"    (rowVec {mb} {x0}) (rowVec {mb} {x1}) (by decide) (by decide)\n"
                 f"    (rowVec {mb - 1} {y0}) (rowVec {mb - 1} {y1}) (by decide)\n"
                 f"    {bound_next} lower_{idx + 1}\n")
    g = ", ".join(f"Gate.mk {OPS[o]} [{', '.join(map(str, ins))}]" for o, ins in gates)
    L.append(f"def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [{g}] {out_wire}\n")
    L.append(f"theorem upper : HasCircuitSize {n} fn0 {k} :=\n  ⟨wit, by simp [wit, FanInTwo], by decide, by decide⟩\n")
    L.append(f"end {module}\n")
    fn = f"(fun x : Fin {n} → Bool => ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))"
    L.append(f"theorem {module} : PEqualNP.MetaComplexity.HasCircuitSize {n} {fn} {k} ∧\n"
             f"  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize {n} {fn} t → {k} ≤ t :=\n"
             f"  ⟨{module}.upper, {module}.lower_0⟩\n")
    return "\n".join(L)
