"""Write a value-unit Lean file in the shape of the accepted V_meta_9640__k3 proof."""
import textwrap
OPN = {'and': 'PEqualNP.CircuitLowerBounds.GateOp.and', 'or': 'PEqualNP.CircuitLowerBounds.GateOp.or',
       'not': 'PEqualNP.CircuitLowerBounds.GateOp.not'}

def wrap_list(nums, per_line=1):
    lines = [", ".join(str(x) for x in nums[i:i+per_line]) for i in range(0, len(nums), per_line)]
    return "[\n" + ",\n".join(lines) + "]"

def gen(module, n, T, k, gates, out_wire, rows, s_floor, fkw, W, words, seg=None):
    """gates: list of (op, [inputs]); value k = len(gates); floor proof: no circuit with s_floor = k-1 gates."""
    ns = module.split('.')[-1]
    g = ", ".join(f"PEqualNP.CircuitLowerBounds.Gate.mk {OPN[o]} [{', '.join(map(str, ins))}]" for o, ins in gates)
    fn = f"(fun x : Fin {n} → Bool => ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))"
    L = []
    L.append("import PEqualNP.Defs\nimport PEqualNP.Library.LRAT.LinkN2\n")
    L.append(f"namespace {module}\nopen PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN\n")
    L.append(f"def fn (x : Fin {n} → Bool) : Bool := ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)\n")
    L.append(f"def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [{g}] {out_wire}\n")
    L.append(f"theorem upper : PEqualNP.MetaComplexity.HasCircuitSize {n} fn {k} :=\n"
             f"  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩\n")
    if k == 0:
        raise ValueError("k = 0 needs no floor")
    L.append(f"def rows : List ℕ := [{','.join(map(str, rows))}]\n")
    L.append(f"def F : List (List ℕ) := enc2 {n} {s_floor} (rowFun {n} fn) rows\n")
    L.append(f"def c_Kw : List Nat := {wrap_list(fkw)}\n")
    L.append(f"noncomputable def c_K : List Nat := unpack {W} c_Kw\n")
    L.append(f"def c_P : List Nat := {wrap_list(words)}\n")
    L.append("set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\n"
             f"theorem unsat : ¬ FormulaSat F :=\n  checkW_sound F c_K {W} c_P (by decide +kernel)\n")
    L.append(f"theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize {n} fn t → {k} ≤ t :=\n"
             f"  size_of_unsat2 {n} {s_floor} fn rows (by decide) unsat\n")
    L.append(f"end {module}\n")
    L.append(f"theorem {module} :\n"
             f"  PEqualNP.MetaComplexity.HasCircuitSize {n} {fn} {k} ∧\n"
             f"  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize {n} {fn} t → {k} ≤ t :=\n"
             f"  ⟨{module}.upper, {module}.lower⟩\n")
    return "\n".join(L)
