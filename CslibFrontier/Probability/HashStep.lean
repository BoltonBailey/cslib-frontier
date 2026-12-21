/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field

/-!
# One step of a hash chain is nearly independent of its report

**[OpenAI2026HamiltonianPermanent, proof of Lemma 7.2, property 1 of the hash chain].** Let a
batch `x` be uniform on a finite set `A`, with report `R x` and next batch `σ x ∈ B`. Suppose that
on every typical report cell the fibers of `σ` are within a factor `1 ± ε` of their mean. Then
the joint law of `(R x, σ x)` is within `ε + 2 τ` in `L¹` of the law of `R x` times an independent
uniform batch, where `τ` is the probability of an atypical report
(`Cslib.HashStep.sum_abs_joint_sub_prod_le`).

The comparison propagates along the chain: the `L¹` distance does not grow under a deterministic
map applied to both laws (`Cslib.HashStep.sum_abs_push_le`), so the errors of the successive
steps add up, as in the paper.

Laws on finite sets are functions to `ℝ`; the `L¹` distance is twice the total variation.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 7.2
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.HashStep

variable {A B Ω : Type} [Fintype A] [Fintype B] [Fintype Ω] [DecidableEq Ω] [DecidableEq B]

/-- **One step of the hash chain.** For a uniform batch, the joint law of the report and the next
batch is within `ε + 2 τ` of the product of the report law and the uniform law on `B`. -/
theorem sum_abs_joint_sub_prod_le [Nonempty A] [Nonempty B] (R : A → Ω) (σ : A → B)
    (T : Finset Ω) {ε : ℝ} (hε : 0 ≤ ε)
    (hfib : ∀ ω ∈ T, ∀ z, |((univ.filter fun x => R x = ω ∧ σ x = z).card : ℝ) -
      (univ.filter fun x => R x = ω).card / Fintype.card B| ≤
        ε * ((univ.filter fun x => R x = ω).card / Fintype.card B)) :
    ∑ ω, ∑ z, |((univ.filter fun x => R x = ω ∧ σ x = z).card : ℝ) / Fintype.card A -
      (univ.filter fun x => R x = ω).card / Fintype.card A * (1 / Fintype.card B)| ≤
        ε + 2 * ((univ.filter fun x => R x ∉ T).card / Fintype.card A) := by
  classical
  have ha : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 Fintype.card_pos
  have hb : (0 : ℝ) < Fintype.card B := Nat.cast_pos.2 Fintype.card_pos
  let c : Ω → ℝ := fun ω => ((univ.filter fun x => R x = ω).card : ℝ)
  let f : Ω → B → ℝ := fun ω z => ((univ.filter fun x => R x = ω ∧ σ x = z).card : ℝ)
  have hfsum (ω : Ω) : ∑ z, f ω z = c ω := by
    simpa only [f, c, ← Nat.cast_sum, filter_filter] using congrArg (Nat.cast (R := ℝ))
      (card_eq_sum_card_fiberwise (s := univ.filter fun x => R x = ω) (fun _ _ => mem_univ _)).symm
  have hcsum (S : Finset Ω) : ∑ ω ∈ S, c ω = ((univ.filter fun x => R x ∈ S).card : ℝ) := by
    simpa only [c, ← Nat.cast_sum] using congrArg (Nat.cast (R := ℝ))
      (sum_card_fiberwise_eq_card_filter univ S R)
  rw [show (∑ ω, ∑ z, |f ω z / Fintype.card A - c ω / Fintype.card A * (1 / Fintype.card B)|) =
      (∑ ω, ∑ z, |f ω z - c ω / Fintype.card B|) / Fintype.card A by
    simp only [sum_div]
    refine sum_congr rfl fun ω _ => sum_congr rfl fun z _ => ?_
    rw [show f ω z / Fintype.card A - c ω / Fintype.card A * (1 / Fintype.card B) =
      (f ω z - c ω / Fintype.card B) / Fintype.card A by ring, abs_div, abs_of_pos ha]]
  rw [div_le_iff₀ ha, add_mul, mul_assoc, div_mul_cancel₀ _ ha.ne', ← sum_add_sum_compl T]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ ∑ ω ∈ T, ∑ _z : B, ε * (c ω / Fintype.card B) :=
        sum_le_sum fun ω hω => sum_le_sum fun z _ => hfib ω hω z
      _ = ε * ∑ ω ∈ T, c ω := by
        simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
          mul_left_comm (Fintype.card B : ℝ), mul_div_cancel₀ _ hb.ne']
      _ ≤ ε * Fintype.card A := by
        gcongr
        rw [hcsum]
        exact Nat.cast_le.2 (card_le_univ _)
  · calc
      _ ≤ ∑ ω ∈ Tᶜ, ∑ z, (f ω z + c ω / Fintype.card B) := sum_le_sum fun ω _ =>
        sum_le_sum fun z _ => by
          simpa only [abs_of_nonneg (show 0 ≤ f ω z by positivity),
            abs_of_nonneg (show 0 ≤ c ω / Fintype.card B by positivity)] using
            abs_sub (f ω z) (c ω / Fintype.card B)
      _ = 2 * ∑ ω ∈ Tᶜ, c ω := by
        simp only [sum_add_distrib, hfsum, sum_const, card_univ, nsmul_eq_mul,
          mul_div_cancel₀ _ hb.ne', two_mul]
      _ = _ := by simp only [hcsum, mem_compl]

/-- **Deterministic maps do not increase `L¹` distances.** -/
theorem sum_abs_push_le {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (g : α → β)
    (p q : α → ℝ) :
    ∑ y, |∑ x ∈ univ.filter (fun x => g x = y), p x - ∑ x ∈ univ.filter (fun x => g x = y), q x|
      ≤ ∑ x, |p x - q x| := by
  simp_rw [← sum_sub_distrib]
  exact (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _).trans_eq (sum_fiberwise univ g _)

end Cslib.HashStep
