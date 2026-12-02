import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9246

open PEqualNP.ProofComplexity PEqualNP.Search

abbrev V : Type := Fin (4 + 1) × Fin 4
abbrev Lit : Type := Literal V

/-- The literals of the clause `D` that unit propagation forces from the forced literals `S`. -/
def unitOf (S : List Lit) (D : List Lit) : List Lit :=
  D.filter (fun l => D.all (fun l' => decide (l' = l) || decide (negLit l' ∈ S)))

/-- One parallel round of unit propagation over the clauses `G`. -/
def round (G : List (List Lit)) (S : List Lit) : List Lit :=
  S ++ (G.flatMap (unitOf S)).filter (fun l => decide (l ∉ S))

/-- `n` rounds of unit propagation. -/
def clo (G : List (List Lit)) : ℕ → List Lit → List Lit
  | 0, S => S
  | n + 1, S => clo G n (round G S)

/-- Some clause of `G` has every literal made false. -/
def conflict (G : List (List Lit)) (S : List Lit) : Bool :=
  G.any (fun D => D.all (fun l => decide (negLit l ∈ S)))

/-- `C` is RUP over `G`, checked with `n` rounds of unit propagation. -/
def rupB (G : List (List Lit)) (C : List Lit) (n : ℕ) : Bool :=
  conflict G (clo G n (C.map negLit))

theorem round_sound {Γ : Set (Clause V)} {A : Set Lit} {G : List (List Lit)}
    (hG : ∀ D ∈ G, D.toFinset ∈ Γ) {S : List Lit} (hS : ∀ l ∈ S, UPForces Γ A l) :
    ∀ l ∈ round G S, UPForces Γ A l := by
  intro l hl
  simp only [round, List.mem_append, List.mem_filter, List.mem_flatMap] at hl
  rcases hl with hl | ⟨⟨D, hD, hlD⟩, _⟩
  · exact hS l hl
  · simp only [unitOf, List.mem_filter, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hlD
    obtain ⟨hlD, hall⟩ := hlD
    refine UPForces.unit (D := D.toFinset) (hG D hD) (List.mem_toFinset.2 hlD) ?_
    intro l' hl' hne
    rcases hall l' (List.mem_toFinset.1 hl') with h | h
    · exact absurd h hne
    · exact hS _ h

theorem clo_sound {Γ : Set (Clause V)} {A : Set Lit} {G : List (List Lit)}
    (hG : ∀ D ∈ G, D.toFinset ∈ Γ) : ∀ (n : ℕ) (S : List Lit), (∀ l ∈ S, UPForces Γ A l) →
    ∀ l ∈ clo G n S, UPForces Γ A l
  | 0, S, hS => hS
  | n + 1, S, hS => clo_sound hG n (round G S) (round_sound hG hS)

theorem rup_sound {Γ : Set (Clause V)} {G : List (List Lit)} (hG : ∀ D ∈ G, D.toFinset ∈ Γ)
    {C : List Lit} {n : ℕ} (h : rupB G C n = true) : IsRUP Γ C.toFinset := by
  simp only [rupB, conflict, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨D, hD, hall⟩ := h
  refine ⟨D.toFinset, hG D hD, fun l hl => ?_⟩
  refine clo_sound hG n (C.map negLit) ?_ _ (hall l (List.mem_toFinset.1 hl))
  intro l' hl'
  apply UPForces.hyp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl'
  exact ⟨c, by simpa using hc, rfl⟩

/-- The clauses of the pigeonhole formula with 5 pigeons and 4 holes, as lists. -/
def pigeons : List (List Lit) :=
  (List.finRange (4 + 1)).map (fun i => (List.finRange 4).map (fun j => ((i, j), true)))

def holes : List (List Lit) :=
  (List.finRange 4).flatMap (fun j => (List.finRange (4 + 1)).flatMap (fun i =>
    (List.finRange (4 + 1)).filterMap (fun i' =>
      if i < i' then some [((i, j), false), ((i', j), false)] else none)))

def phpL : List (List Lit) := pigeons ++ holes

theorem phpL_mem : ∀ D ∈ phpL, D.toFinset ∈ PHP (4 + 1) 4 := by
  intro D hD
  simp only [phpL, List.mem_append] at hD
  rcases hD with hD | hD
  · simp only [pigeons, List.mem_map, List.mem_finRange, true_and] at hD
    obtain ⟨i, rfl⟩ := hD
    refine Or.inl ⟨i, ?_⟩
    ext x
    simp [List.mem_finRange]
  · simp only [holes, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at hD
    obtain ⟨j, i, i', hD⟩ := hD
    split_ifs at hD with hlt
    · cases hD
      exact Or.inr ⟨i, i', j, ne_of_lt hlt, by ext x; simp⟩

/-- A run, NEWEST FIRST, every clause RUP over the formula and the clauses learned before it. -/
def runB : List (List Lit) → Bool
  | [] => true
  | C :: ρ => runB ρ && rupB (phpL ++ ρ) C 12

theorem run_sound : ∀ ρ : List (List Lit), runB ρ = true →
    IsRUPRun (PHP (4 + 1) 4) (ρ.map List.toFinset)
  | [], _ => IsRUPRun.nil
  | C :: ρ, h => by
    simp only [runB, Bool.and_eq_true] at h
    refine IsRUPRun.learn (run_sound ρ h.1) (rup_sound ?_ h.2)
    intro D hD
    rcases List.mem_append.1 hD with hD | hD
    · exact Or.inl (phpL_mem D hD)
    · exact Or.inr (List.mem_map.2 ⟨D, hD, rfl⟩)

end PEqualNP.Outside.L_meta_9246
