/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Ops
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Column ranks of subspace expressions

For expressions `F_k` in `X` and columns `c_k ∈ K^e`, the expression `Σ_k c_k F_k` in `X^e`
(`Cslib.SubspaceExpr.PPExpr.addImg` with `U = 0`) is the image of the direct sum `⊕_k F_k` under
the column map. Its dimension, the *column rank*, is at most `Σ_k dim_* F_k`, with equality when
the columns are linearly independent. For any expression `U` in `X^e`, dropping or repeating
columns can only lower `dim_*(U + Σ_k c_k F_k)`, and reordering them does not change it. These are
the facts about column maps that the proof of Theorem 8.1 uses
[OpenAI2026HamiltonianPermanent, Section 10.3].

## Main results

* `Cslib.SubspaceExpr.dim_addImg_zero_le_sum`: the column rank is at most `Σ_k dim_* F_k`.
* `Cslib.SubspaceExpr.dim_addImg_zero_eq_sum_of_linearIndependent`: linearly independent columns
  put the `F_k` in direct sum.
* `Cslib.SubspaceExpr.dim_addImg_comp_le`: dropping or repeating columns can only lower the rank.
* `Cslib.SubspaceExpr.dim_addImg_comp_equiv`: reordering the columns does not change it.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 10.3, proof of
  Theorem 8.1][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.SubspaceExpr

open Cslib.ForMathlib.Matrix (matMap matMap_apply)

variable {K J : Type*} [Field K] (D : DimCalculus K J)
variable {e ι : Type} [Fintype e] [DecidableEq e] [Fintype ι] [DecidableEq ι]

/-- The matrix with columns `c_k`, on the coordinates of `⊕_k F_k`. -/
private def colMat (c : ι → e → K) : Matrix e (Σ _ : ι, Unit) K := fun r x => c x.1 r

/-- `Σ_k c_k F_k` is the image of `⊕_k F_k` under the column map. -/
private theorem dim_addImg_zero_eq (F : ι → PPExpr K J Unit) (c : ι → e → K) :
    D.dim (PPExpr.addImg (PPExpr.zero e) F c) = D.dim ((PPExpr.dsum F).image (colMat c)) := by
  refine D.dim_eq_of_eval_eq fun N _ _ S => ?_
  ext w
  rw [PPExpr.mem_eval_addImg, PPExpr.eval_image, Submodule.mem_map]
  have hmap (v : (Σ _ : ι, Unit) → N) :
      matMap (colMat c) v = ∑ k, fun r => c k r • v ⟨k, ()⟩ := by
    funext r
    rw [matMap_apply, Fintype.sum_sigma]
    simp [colMat, Finset.sum_apply]
  constructor
  · rintro ⟨u, hu, x, hx, rfl⟩
    rw [PPExpr.eval_zero, Submodule.mem_bot] at hu
    subst hu
    refine ⟨fun y => x y.1, (PPExpr.mem_eval_dsum _ S _).mpr fun k => ?_, by rw [hmap, zero_add]⟩
    have := hx k
    rw [PPExpr.MemOne] at this
    convert this using 1
  · rintro ⟨v, hv, rfl⟩
    refine ⟨0, by rw [PPExpr.eval_zero]; exact Submodule.zero_mem _, fun k => v ⟨k, ()⟩,
      fun k => ?_, by rw [hmap, zero_add]⟩
    have := (PPExpr.mem_eval_dsum _ S _).mp hv k
    rw [PPExpr.MemOne]
    convert this using 1

/-- **The column rank is at most the total dimension of the events**: the rank loss
`Σ_k dim_* F_k - dim_*(Σ_k c_k F_k)` is nonnegative. -/
theorem dim_addImg_zero_le_sum (F : ι → PPExpr K J Unit) (c : ι → e → K) :
    D.dim (PPExpr.addImg (PPExpr.zero e) F c) ≤ ∑ k, D.dim (F k) := by
  rw [dim_addImg_zero_eq, ← D.dim_dsum F]
  exact D.dim_image_le _ _

/-- **Linearly independent columns put their events in direct sum**:
`dim_*(Σ_k c_k F_k) = Σ_k dim_* F_k`. -/
theorem dim_addImg_zero_eq_sum_of_linearIndependent (F : ι → PPExpr K J Unit) {c : ι → e → K}
    (hc : LinearIndependent K c) :
    D.dim (PPExpr.addImg (PPExpr.zero e) F c) = ∑ k, D.dim (F k) := by
  -- the column map is injective, so it has a left inverse
  have hker : LinearMap.ker (colMat c).mulVecLin = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun v hv => ?_
    have h0 := Fintype.linearIndependent_iff.mp hc (fun k => v ⟨k, ()⟩) (by
      funext r
      simpa [Matrix.mulVec, dotProduct, colMat, Fintype.sum_sigma, Finset.sum_apply, mul_comm]
        using congrFun hv r)
    funext ⟨k, ⟨⟩⟩
    exact h0 k
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  have hB : LinearMap.toMatrix' g * colMat c = 1 := by
    rw [← Matrix.toMatrix'_mulVecLin (colMat c), ← LinearMap.toMatrix'_comp, hg,
      LinearMap.toMatrix'_id]
  rw [dim_addImg_zero_eq, D.dim_image_of_leftInverse hB, D.dim_dsum]

/-- **Reindexing the columns can only lower the column rank**: for any `f : ι' → ι`,
`dim_*(U + Σ_k c_{f k} F_{f k}) ≤ dim_*(U + Σ_k c_k F_k)`; in particular, dropping or repeating
columns does. -/
theorem dim_addImg_comp_le {ι' : Type} [Fintype ι'] [DecidableEq ι'] (U : PPExpr K J e)
    (F : ι → PPExpr K J Unit) (c : ι → e → K) (f : ι' → ι) :
    D.dim (PPExpr.addImg U (F ∘ f) (c ∘ f)) ≤ D.dim (PPExpr.addImg U F c) := by
  refine D.dim_mono fun N _ _ S w hw => ?_
  rw [PPExpr.mem_eval_addImg] at hw ⊢
  obtain ⟨u, hu, x, hx, rfl⟩ := hw
  -- group the terms by the fibres of `f`
  refine ⟨u, hu, fun k => ∑ k' ∈ Finset.univ.filter (f · = k), x k', fun k => ?_, ?_⟩
  · rw [PPExpr.MemOne, ← Finset.sum_fn]
    refine Submodule.sum_mem _ fun k' hk' => ?_
    rw [← (Finset.mem_filter.mp hk').2]
    exact hx k'
  · rw [← Finset.sum_fiberwise Finset.univ f]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    funext r
    simp only [Finset.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k' hk' => ?_
    rw [← (Finset.mem_filter.mp hk').2]
    rfl

/-- **Reordering the columns does not change the column rank.** -/
theorem dim_addImg_comp_equiv {ι' : Type} [Fintype ι'] [DecidableEq ι'] (U : PPExpr K J e)
    (F : ι → PPExpr K J Unit) (c : ι → e → K) (π : ι' ≃ ι) :
    D.dim (PPExpr.addImg U (F ∘ π) (c ∘ π)) = D.dim (PPExpr.addImg U F c) := by
  refine le_antisymm (dim_addImg_comp_le D U F c π) ?_
  simpa [Function.comp_assoc] using dim_addImg_comp_le D U (F ∘ π) (c ∘ π) π.symm

end Cslib.SubspaceExpr
