"""Write the Lean proof for a RUP run refuting PHP(5,4).  usage: gen_lean.py run.txt out.lean NAME BOUND"""
import sys, re
from runchk import parse
run_file, out, name, bound = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
lines = [l.strip() for l in open(run_file) if l.strip() and not l.startswith('#')]
assert len(lines) <= bound
N = 4
def lean_clause(s):
    p, n = parse(s, N)
    lits = [f"(({v // N}, {v % N}), true)" for v in range(20) if (p >> v) & 1]
    lits += [f"(({v // N}, {v % N}), false)" for v in range(20) if (n >> v) & 1]
    return "[" + ", ".join(lits) + "]"
assert parse(lines[-1], N) == (0, 0), "the run must end with the empty clause"
rho = ",\n  ".join(lean_clause(s) for s in reversed(lines))   # newest first
import os
here = os.path.dirname(os.path.abspath(sys.argv[0]))
tmpl_path = next(q for q in (os.path.join(here, 'RupCheck.lean'), os.path.join(here, 'tst', 'RupCheck.lean')) if os.path.exists(q))
tmpl = open(tmpl_path).read()
body = tmpl.split("namespace PEqualNP.Outside.L_meta_9246", 1)[1].rsplit("end PEqualNP.Outside.L_meta_9246", 1)[0]
stmt = (f"∃ ρ : List (PEqualNP.ProofComplexity.Clause (Fin (4 + 1) × Fin 4)), "
        f"PEqualNP.Search.IsRUPRun (PEqualNP.ProofComplexity.PHP (4 + 1) 4) ρ ∧ "
        f"(∅ : PEqualNP.ProofComplexity.Clause (Fin (4 + 1) × Fin 4)) ∈ ρ ∧ ρ.length ≤ {bound}")
text = f"""import Mathlib
import PEqualNP.Defs

/-!
A run of {len(lines)} clauses learned by unit propagation (RUP) that refutes the pigeonhole formula
with 5 pigeons and 4 holes, checked clause by clause by evaluation (`decide +kernel`) against a
Boolean unit-propagation checker proved sound for `IsRUP`.
-/

namespace {name}
{body}
/-- The run, newest clause first (the empty clause is learned last). -/
def rho : List (List Lit) := [
  {rho}]

theorem main_aux : {stmt} :=
  ⟨rho.map List.toFinset, run_sound rho (by decide +kernel), by simp [rho], by simp [rho]⟩

end {name}

theorem {name} : ({stmt}) := by
  exact {name}.main_aux
"""
open(out, 'w').write(text)
print("wrote", out, len(lines), "clauses")
