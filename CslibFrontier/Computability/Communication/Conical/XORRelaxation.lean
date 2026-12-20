/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Conical.XORLocal
public import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation
import CslibFrontier.Computability.Communication.Conical.Replication

/-!
# Linear programming relaxations for Max 3-XOR

A common relaxation represents every Boolean assignment by a feasible point.
Each instance has its own affine objective that agrees with the score at these
points. The approximation guarantee bounds its value at any feasible point by
the scaled score of some Boolean assignment.

## Main results

* `IsXORRelaxation.lower_bound` transfers a local probability gap on `n` variables
  to a lower bound on the size of every formulation on at least `10002 * n` variables.
-/

public section

namespace Cslib.Communication.Conical

open Finset Matrix

/-- A common relaxation for Max 3-XOR with multiplicative approximation factor `r`.
The feasible set and the assignment points are shared by all instances. -/
structure IsXORRelaxation {N : ℕ} {ι : Type*} [Fintype ι] (P : Set (ι → ℝ))
    (V : (Fin N → Bool) → ι → ℝ) (r : ℝ) : Prop where
  /-- Every Boolean assignment gives a feasible point. -/
  points : ∀ y, V y ∈ P
  /-- Every nonempty instance admits an affine objective with the stated guarantee. -/
  objectives : ∀ M : ℕ, 0 < M → ∀ T : Fin M → Finset (Fin N), (∀ i, (T i).card = 3) →
    ∀ b : Fin M → Bool, ∃ a : ι → ℝ, ∃ t : ℝ, (∀ y, a ⬝ᵥ V y + t = score T b y) ∧
      ∀ z ∈ P, ∃ y, a ⬝ᵥ z + t ≤ r * score T b y

/-- An injective renaming of variables preserves the score after restricting the assignment. -/
theorem score_map {N n M : ℕ} (T : Fin M → Finset (Fin n)) (b : Fin M → Bool)
    (e : Fin n ↪ Fin N) (y : Fin N → Bool) :
    score (fun i => (T i).map e) b y = score T b (fun j => y (e j)) := by
  simp only [score, predictedParity, parityOn_eq_sum, sum_map]

/-- A local probability gap for a single Max 3-XOR instance gives a formulation size
bound for every common relaxation with enough variables to hold the address table. -/
theorem IsXORRelaxation.lower_bound {N n M d s : ℕ} {r c δ : ℝ} {ι : Type*} [Fintype ι]
    {P : Set (ι → ℝ)} {V : (Fin N → Bool) → ι → ℝ} (h : IsXORRelaxation P V r)
    (hEF : HasExtendedFormulation P s) (hN : n * 10002 ≤ N) (hM : 0 < M)
    (T : Fin M → Finset (Fin n)) (b : Fin M → Bool) (hT : ∀ i, (T i).card = 3)
    (hd : 3 < d) (hc : c ≤ 1) (hscore : ∀ z, r * score T b z ≤ c)
    (Λ : ((Fin n → Bool) → ℝ) →ₗ[ℝ] ℝ) (hΛ : Λ 1 = 1)
    (hpos : ∀ τ, width τ < d → 0 ≤ Λ (subcube τ))
    (hδ : 0 ≤ δ) (hgap : c + δ ≤ Λ (score T b)) :
    4 ^ d * δ ^ 2 ≤ (s : ℝ) + 1 := by
  let slot : Fin n × Fin 10002 ↪ Fin N :=
    finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hN)
  let pad (y : Fin n → Fin 10002 → Bool) :=
    Function.extend slot (Function.uncurry y) (fun _ => false)
  let pick (x : Fin n → Fin 10002) : Fin n ↪ Fin N :=
    ⟨fun i => slot (i, x i), fun _ _ he => congrArg Prod.fst (slot.injective he)⟩
  have hpick (x : Fin n → Fin 10002) (y : Fin n → Fin 10002 → Bool) (i : Fin n) :
      pad y (pick x i) = y i (x i) :=
    slot.injective.extend_apply (Function.uncurry y) (fun _ => false) (i, x i)
  choose a t ha hv using fun x => h.objectives M hM (fun i => (T i).map (pick x))
    (fun i => (card_map _).trans (hT i)) b
  have hnonneg (y : Fin n → Bool) : 0 ≤ score T b y := by
    exact expect_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
  refine replication_lower_bound (q := 10002) (by decide) le_rfl hnonneg
    ((totalDegree_score_le T b hT).trans_lt hd) hc Λ hΛ hpos hδ hgap
    (V := fun y => V (pad y)) (A := Matrix.of a) (t := t) hEF (fun y => h.points _) ?_ ?_
  · intro x y
    change a x ⬝ᵥ V (pad y) + t x = _
    rw [ha, score_map]
    simp only [hpick]
  · intro x z hz
    obtain ⟨y, hy⟩ := hv x z hz
    rw [score_map] at hy
    exact hy.trans (hscore _)

end Cslib.Communication.Conical
