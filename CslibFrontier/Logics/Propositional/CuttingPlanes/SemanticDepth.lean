/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.StabbingPlanes.LowerBounds
import CslibFrontier.Logics.Propositional.CuttingPlanes.Partition

/-!
# Depth of binary semantic Cutting Planes

Assign depths to the lines of a semantic derivation so that both premises of
each inference have strictly smaller depth. Initial sets and tautologies can
have depth zero. At a false line it suffices to test the first premise. If
this premise is true, the second must be false. A linear inequality on a split
assignment can be tested by one comparison of privately computed integers.

## Main results

* `Cslib.Logic.PL.StabbingPlanes.exists_realProtocol_of_semanticCP` finds a
  falsified clause in at most as many comparisons as the assigned depth of a
  contradiction. There is no bound on the integer coefficients.
-/

public section

namespace Cslib.Logic.PL

variable {W : Type*} {k : ℕ}

/-- A binary semantic derivation with specified upper bounds on line depths.
A line is initial, universal, or follows from two earlier lines at strictly
smaller depths. The two premises may coincide. -/
@[expose] def IsSemanticDerivationAtDepth (init : Set (Set W)) (D : Fin k → Set W)
    (depth : Fin k → ℕ) : Prop :=
  ∀ j, D j ∈ init ∨ D j = Set.univ ∨
    ∃ l r : Fin k, l < j ∧ r < j ∧ depth l < depth j ∧ depth r < depth j ∧ D l ∩ D r ⊆ D j

/-- Forget the depth bounds on a semantic derivation. -/
theorem IsSemanticDerivationAtDepth.isSemanticDerivation {init : Set (Set W)}
    {D : Fin k → Set W} {depth : Fin k → ℕ} (h : IsSemanticDerivationAtDepth init D depth) :
    IsSemanticDerivation init D := by
  intro j
  rcases h j with h₀ | h₁ | ⟨l, r, hl, hr, _, _, hsub⟩
  · exact Or.inl h₀
  · exact Or.inr (Or.inl h₁)
  · exact Or.inr (Or.inr ⟨l, r, hl, hr, hsub⟩)

/-- Every semantic derivation admits the line indices as upper bounds on depth. -/
theorem IsSemanticDerivation.atDepth_val {init : Set (Set W)} {D : Fin k → Set W}
    (h : IsSemanticDerivation init D) : IsSemanticDerivationAtDepth init D Fin.val := by
  intro j
  rcases h j with h₀ | h₁ | ⟨l, r, hl, hr, hsub⟩
  · exact Or.inl h₀
  · exact Or.inr (Or.inl h₁)
  · exact Or.inr (Or.inr ⟨l, r, hl, hr, hl, hr, hsub⟩)

namespace StabbingPlanes

/-- A binary semantic refutation by integer inequalities yields a real protocol
for finding a false clause. Each inference costs at most one comparison along
the selected branch, regardless of how often lines are reused. -/
theorem exists_realProtocol_of_semanticCP {X Y : Type*}
    [DecidableEq X] [DecidableEq Y] {φ : CNF (X ⊕ Y)} {D : Fin k → Set (X ⊕ Y → Bool)}
    {depth : Fin k → ℕ} {j : Fin k}
    (h : IsSemanticDerivationAtDepth ((fun J : Ineq (X ⊕ Y) => {σ | J.Holds σ}) '' φ.toIneqs)
      D depth)
    (he : ∀ i, ∃ J : Ineq (X ⊕ Y), D i = {σ | J.Holds σ}) (hj : D j = ∅) :
    ∃ P : RealProtocol (X → Bool) (Y → Bool) (Clause (X ⊕ Y)),
      P.Solves (SearchCNF φ) Set.univ Set.univ ∧ P.depth ≤ depth j := by
  have step (i : Fin k) :
      ∃ P : RealProtocol (X → Bool) (Y → Bool) (Clause (X ⊕ Y)),
        (∀ x y, Sum.elim x y ∉ D i → SearchCNF φ x y (P.run x y)) ∧ P.depth ≤ depth i := by
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      rcases h i with hinit | hall | ⟨l, r, hl, hr, hdl, hdr, hsub⟩
      · obtain ⟨_, ⟨c, hc, rfl⟩, hline⟩ := hinit
        refine ⟨.output c, fun x y hfalse => ⟨hc, ?_⟩, Nat.zero_le _⟩
        rw [← hline] at hfalse
        exact Bool.eq_false_iff.mpr (fun htrue =>
          hfalse ((Clause.holds_toIneq_iff _ _).mpr htrue))
      · exact ⟨.output [], fun x y hfalse => (hfalse (by rw [hall]; trivial)).elim,
          Nat.zero_le _⟩
      · obtain ⟨L, hL, hdL⟩ := ih l hl
        obtain ⟨R, hR, hdR⟩ := ih r hr
        obtain ⟨J, hJ⟩ := he l
        refine ⟨.query (fun x => (Ineq.leftSumOn id J.coeff x : ℝ))
          (fun y => ((J.bound - Ineq.rightSumOn id J.coeff y : ℤ) : ℝ)) L R, ?_, ?_⟩
        · intro x y hfalse
          rw [RealProtocol.run]
          split
          · next hnot =>
            rw [Int.cast_lt, J.leftSum_lt_sub_rightSum_iff] at hnot
            exact hL x y (by rw [hJ]; exact hnot)
          · next hh =>
            rw [Int.cast_lt, J.leftSum_lt_sub_rightSum_iff] at hh
            have hmem : Sum.elim x y ∈ D l := by rw [hJ]; exact not_not.mp hh
            exact hR x y (fun hmem' => hfalse (hsub ⟨hmem, hmem'⟩))
        · rw [RealProtocol.depth]
          omega
  obtain ⟨P, hP, hd⟩ := step j
  exact ⟨P, fun x _ y _ => hP x y (by simp [hj]), hd⟩

end StabbingPlanes

end Cslib.Logic.PL
