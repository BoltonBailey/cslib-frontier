/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Universal inclusions as scalar factorizations

The generic substitution in the proof of [OpenAI2026HamiltonianPermanent, Proposition 9.2]: if
`T = {P v : Q v = 0}` is universally included in `T' = {P' v' : Q' v' = 0}`, substitute
`X = K^s / rowspan(Q)` for the `s` inputs of `T`, with `v_i` the classes of the standard basis
vectors and each label's subspace spanned by its `v_i`. The inclusion expresses the inputs of `T'`
through those of `T`: there is a scalar matrix `A`, using for each restricted input of `T'` only
inputs of `T` with the same label, with `P' A - P = J Q` and `Q' A = J' Q`
(`Cslib.SubspaceExpr.PPExpr.Le.exists_factor`).

## Main results

* `Cslib.SubspaceExpr.PPExpr.Le.exists_factor`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of
  Proposition 9.2][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Matrix Cslib.ForMathlib.Matrix

namespace Cslib.SubspaceExpr

variable {K J : Type*} [Field K]

namespace PPExpr

variable {e : Type}

/-- **A universal inclusion factors through scalar matrices**
[OpenAI2026HamiltonianPermanent, proof of Proposition 9.2]. -/
theorem Le.exists_factor {T T' : PPExpr K J e} (h : T.Le T') :
    ∃ (A : Matrix T'.σ T.σ K) (Jm : Matrix e T.γ K) (J' : Matrix T'.γ T.γ K),
      (∀ k i, A k i ≠ 0 → T'.lab k = none ∨ T'.lab k = T.lab i) ∧
      T'.P * A = T.P + Jm * T.Q ∧ T'.Q * A = J' * T.Q := by
  classical
  set W : Submodule K (T.σ → K) := Submodule.span K (Set.range fun g i => T.Q g i)
  set M := (T.σ → K) ⧸ W
  set v : T.σ → M := fun i => W.mkQ (Pi.single i 1)
  set S : J → Submodule K M := fun j => Submodule.span K (v '' {i | T.lab i = some j})
  have hmk : ∀ x : T.σ → K, W.mkQ x = ∑ i, x i • v i := fun x => by
    conv_lhs => rw [show x = ∑ i, x i • Pi.single i (1 : K) by
      funext r; simp [Finset.sum_apply, Pi.single_apply]]
    simp [v, map_sum]
  have hv : ∀ i, v i ∈ labSub S (T.lab i) := fun i => by
    rcases hl : T.lab i with _ | j
    · exact Submodule.mem_top
    · exact Submodule.subset_span ⟨i, hl, rfl⟩
  have hQ : matMap T.Q v = 0 := by
    funext g
    rw [matMap_apply, ← hmk, Pi.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨g, rfl⟩
  have hT : matMap T.P v ∈ T.eval S := mem_eval.mpr ⟨v, hv, hQ, rfl⟩
  obtain ⟨v', hv', hQ', hP'⟩ := mem_eval.mp (h M S hT)
  -- Express each input of `T'` through the `v_i`.
  have hrep : ∀ k, ∃ a : T.σ → K, W.mkQ a = v' k ∧
      ∀ i, a i ≠ 0 → T'.lab k = none ∨ T'.lab k = T.lab i := by
    intro k
    have hk := hv' k
    rcases hl : T'.lab k with _ | j
    · obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective W (v' k)
      exact ⟨a, ha, fun _ _ => Or.inl rfl⟩
    · rw [hl] at hk
      obtain ⟨l, hlsupp, hlc⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp hk
      refine ⟨fun i => l i, ?_, fun i hi => Or.inr ?_⟩
      · rw [hmk, ← hlc, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
        intro i; simp
      · have := hlsupp (Finsupp.mem_support_iff.mpr hi)
        exact this.symm
  choose a ha hasupp using hrep
  set A : Matrix T'.σ T.σ K := fun k i => a k i
  have hv'A : ∀ k, v' k = ∑ i, A k i • v i := fun k => by rw [← ha k, hmk]
  -- The relations.
  have hrel : ∀ {γ : Type} (X : Matrix γ T'.σ K) (Y : Matrix γ T.σ K),
      matMap X v' = matMap Y v → ∃ Jm : Matrix γ T.γ K, X * A = Y + Jm * T.Q := by
    intro γ X Y hXY
    have hrow : ∀ r, (fun i => (X * A) r i - Y r i) ∈ W := fun r => by
      have := congrFun hXY r
      rw [matMap_apply, matMap_apply] at this
      simp only [hv'A, smul_sum, smul_smul] at this
      rw [sum_comm] at this
      simp only [← sum_smul] at this
      rw [← hmk, ← hmk] at this
      have h2 := sub_eq_zero.mpr this
      rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h2
      convert h2 using 1
      funext i
      rw [Pi.sub_apply, Matrix.mul_apply]
    choose c hc using fun r => (Submodule.mem_span_range_iff_exists_fun K).mp (hrow r)
    refine ⟨fun r g => c r g, ?_⟩
    ext r i
    have := congrFun (hc r) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.add_apply, Matrix.mul_apply (M := fun r g => c r g)]
    linear_combination -this
  obtain ⟨Jm, hJ⟩ := hrel T'.P T.P hP'
  obtain ⟨J', hJ'⟩ := hrel T'.Q 0 (by rw [hQ', matMap_zero, LinearMap.zero_apply])
  refine ⟨A, Jm, J', fun k i hk => hasupp k i hk, hJ, ?_⟩
  rw [hJ', zero_add]

end PPExpr

end Cslib.SubspaceExpr
