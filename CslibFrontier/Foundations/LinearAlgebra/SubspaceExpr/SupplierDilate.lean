/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import CslibFrontier.Foundations.Analysis.Convex.OneSidedDeriv

/-!
# Dilation invariance of the threshold rank

For a supplier value, we prove the following steps of [OpenAI2026HamiltonianPermanent, Lemma 9.1].

## Main results

* the threshold rank is unchanged by a common positive dilation of the labels
  (`Cslib.SubspaceExpr.SupplierValue.rank_dilate`) and by scaling one label
  by any positive factor
  (`Cslib.SubspaceExpr.SupplierValue.rank_shorten_eq`). The proof adjoins a shortened copy
  `u_t = (A, t y, t θ)` of a supplier `u = (A, y, θ)`: at every root bias `s ≥ 0` the root absorbs
  `u_0` and `u` absorbs `u_1`, so by convexity along the segment `u_t` leaves the value unchanged;
* suppliers at lower biases add no rank next to the same suppliers at higher biases
  (`Cslib.SubspaceExpr.SupplierValue.rank_add_lower`), so the rank is monotone in the biases
  (`Cslib.SubspaceExpr.SupplierValue.rank_mono_bias`); it is right-continuous in the bias reduction
  (`Cslib.SubspaceExpr.SupplierValue.tendsto_rank_lower`).

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Lemma 9.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Set Filter Topology Module
open Cslib.ForMathlib.ConvexOn (tendsto_rightDeriv_right)

namespace Cslib.SubspaceExpr

universe u v

variable {K : Type*} [Field K]

namespace SupplierValue

variable {Y : Type*} [TopologicalSpace Y] {C : SiteCone Y} (V : SupplierValue.{u, v, _, _} K C)
variable {E : Type u} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {σ : Type v} [Fintype σ]

/-- The label `(t y, t θ)`. -/
@[expose] def shorten (C : SiteCone Y) (t : ℝ) (ℓ : Y × ℝ) : Y × ℝ := (C.dil t ℓ.1, t * ℓ.2)

variable (A : σ → Submodule K E) (lab : σ → Y × ℝ)

/-- **A shortened copy of a supplied subspace does not change the rooted value** at root biases
`s ≥ 0`. -/
private theorem rootVal_add_shorten (W : Submodule K E) (y : Y) (θ : ℝ)
    (hW : W ≤ labSum A lab (y, θ))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    V.rootVal (Sum.elim A fun _ : PUnit => W) (Sum.elim lab fun _ => (C.dil t y, t * θ)) s =
      V.rootVal A lab s := by
  have hspan : ⨆ x, Sum.elim (Sum.elim A fun _ : PUnit => W) (fun _ : PUnit => (⊤ : Submodule K E))
      x = ⊤ := iSup_root _
  have hR : ∀ (l : Y × ℝ) (θ' : ℝ), l.2 ≤ θ' → W ≤ labSum (Sum.elim A fun _ : PUnit =>
      (⊤ : Submodule K E)) (Sum.elim lab fun _ => (C.tip, s)) (l.1, θ') →
        V.rootVal (Sum.elim A fun _ : PUnit => W) (Sum.elim lab fun _ => l) s =
          V.rootVal A lab s := fun l θ' hθ hl => by
    rw [rootVal, rootVal, val_swap]
    exact V.val_add_redundant _ _ (iSup_root A) W l.1 hθ hl
  have h0 := hR (C.tip, 0) s hs (by
    rw [labSum_sumElim]
    exact le_sup_of_le_right (by rw [labSum_unit_self]; exact le_top))
  have h1 := hR (y, θ) θ le_rfl (by
    rw [labSum_sumElim]
    exact le_sup_of_le_left hW)
  refine le_antisymm ?_ ?_
  · have hc := V.val_convex _ (Sum.elim (Sum.elim lab fun _ : PUnit => (C.tip, 0))
      fun _ : PUnit => (C.tip, s)) (Sum.elim (Sum.elim lab fun _ : PUnit => (y, θ))
        fun _ : PUnit => (C.tip, s)) hspan t ht0 ht1
    have hlab : (fun x : (σ ⊕ PUnit) ⊕ PUnit => (C.geo ((Sum.elim (Sum.elim lab
        fun _ : PUnit => (C.tip, 0)) fun _ : PUnit => (C.tip, s)) x).1 ((Sum.elim (Sum.elim lab
          fun _ : PUnit => (y, θ)) fun _ : PUnit => (C.tip, s)) x).1 t,
        (1 - t) * ((Sum.elim (Sum.elim lab fun _ : PUnit => (C.tip, 0))
          fun _ : PUnit => (C.tip, s)) x).2 + t * ((Sum.elim (Sum.elim lab
            fun _ : PUnit => (y, θ)) fun _ : PUnit => (C.tip, s)) x).2)) =
        Sum.elim (Sum.elim lab fun _ : PUnit => (C.dil t y, t * θ))
          fun _ : PUnit => (C.tip, s) := by
      funext x
      rcases x with (x | x) | x
      · simp only [Sum.elim_inl, C.geo_self]
        ext <;> simp only
        ring
      · simp only [Sum.elim_inl, Sum.elim_inr, C.geo_tip]
        ext <;> simp only
        ring
      · simp only [Sum.elim_inr, C.geo_self]
        ext <;> simp only
        ring
    rw [hlab] at hc
    rw [rootVal] at h0 h1
    rw [h0, h1] at hc
    change V.val _ _ ≤ _
    linarith
  · rw [rootVal, rootVal, val_swap]
    exact V.val_le_add _ _ _ _ (iSup_root A)

/-- **Shortening one label can only decrease the rank.** -/
private theorem rank_update_shorten_le [DecidableEq σ] (i : σ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    V.rank A (Function.update lab i (shorten C t (lab i))) ≤ V.rank A lab := by
  have h1 : V.rank A (Function.update lab i (shorten C t (lab i))) ≤
      V.rank (Sum.elim A fun _ : PUnit => A i) (Sum.elim lab fun _ => shorten C t (lab i)) := by
    refine V.rank_mono _ _ _ _ fun ℓ => iSup₂_le fun j hj => ?_
    by_cases hji : j = i
    · subst hji
      rw [labSum_sumElim]
      refine le_sup_of_le_right ?_
      rw [Function.update_self] at hj
      subst hj
      exact le_of_eq (labSum_unit_self _ _).symm
    · rw [Function.update_of_ne hji] at hj
      rw [labSum_sumElim]
      exact le_sup_of_le_left (hj ▸ le_labSum A lab j)
  have h2 : ∀ s ≥ 0, V.rootVal (Sum.elim A fun _ : PUnit => A i)
      (Sum.elim lab fun _ => shorten C t (lab i)) s = V.rootVal A lab s := fun s hs =>
    V.rootVal_add_shorten A lab (A i) (lab i).1 (lab i).2 (le_labSum A lab i) ht0 ht1 hs
  refine h1.trans (le_of_eq ?_)
  rw [rank, rank, derivWithin_congr (fun s hs => h2 s (le_of_lt hs)) (h2 0 le_rfl)]

theorem shorten_shorten (a b : ℝ) (ℓ : Y × ℝ) :
    shorten C a (shorten C b ℓ) = shorten C (a * b) ℓ := by
  simp only [shorten, C.dil_mul]
  ext <;> simp only
  ring

theorem shorten_one (ℓ : Y × ℝ) : shorten C 1 ℓ = ℓ := by
  simp [shorten, C.dil_one]

/-- Shortening the labels on a finite set can only decrease the rank. -/
private theorem rank_shorten_finset_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (lab₂ : σ → Y × ℝ) (F : Finset σ) :
    ∀ lab₁ : σ → Y × ℝ, (∀ j ∈ F, lab₁ j = shorten C t (lab₂ j)) → (∀ j ∉ F, lab₁ j = lab₂ j) →
      V.rank A lab₁ ≤ V.rank A lab₂ := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro lab₁ _ h
    rw [show lab₁ = lab₂ from funext fun j => h j (Finset.notMem_empty j)]
  | insert j F hj ih =>
    intro lab₁ h1 h2
    have hupd : lab₁ = Function.update (Function.update lab₁ j (lab₂ j)) j
        (shorten C t ((Function.update lab₁ j (lab₂ j)) j)) := by
      rw [Function.update_self, Function.update_idem, ← h1 j (Finset.mem_insert_self j F),
        Function.update_eq_self]
    rw [hupd]
    refine (V.rank_update_shorten_le A _ j ht0 ht1).trans (ih _ (fun k hk => ?_) fun k hk => ?_)
    · rw [Function.update_of_ne (by rintro rfl; exact hj hk)]
      exact h1 k (Finset.mem_insert_of_mem hk)
    · by_cases hkj : k = j
      · subst hkj
        rw [Function.update_self]
      · rw [Function.update_of_ne hkj]
        exact h2 k (by simp [hkj, hk])

/-- **The rank is unchanged by a common positive dilation of the labels.** -/
theorem rank_dilate {c : ℝ} (hc : 0 < c) :
    V.rank A (fun s => shorten C c (lab s)) = V.rank A lab := by
  have hfun : V.rootVal A (fun s => shorten C c (lab s)) =
      fun x => c * V.rootVal A lab (x / c) := funext fun x => by
    rw [rootVal, rootVal, ← V.val_dilate _ _ (iSup_root A) c hc]
    congr 1
    funext y
    rcases y with y | y
    · rfl
    · simp only [Sum.elim_inr, C.dil_tip]
      ext <;> simp only
      field_simp
  have hf := (V.convexOn_rootVal A lab).hasDerivWithinAt_rightDeriv_of_mem_interior
    (x := 0) (by simp)
  have hdiv : HasDerivWithinAt (fun x : ℝ => x / c) (1 / c) (Ioi 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Ioi 0)).div_const c
  have hmaps : MapsTo (fun x : ℝ => x / c) (Ioi 0) (Ioi 0) := fun x hx =>
    div_pos (mem_Ioi.mp hx) hc
  have hcomp := (HasDerivWithinAt.comp_of_eq (0 : ℝ) hf hdiv hmaps (by simp)).const_mul c
  rw [rank, rank, hfun]
  rw [show (fun x => c * V.rootVal A lab (x / c)) = fun x => c * (V.rootVal A lab ∘
    fun x => x / c) x from rfl, hcomp.derivWithin (uniqueDiffWithinAt_Ioi 0)]
  field_simp

/-- **The rank is unchanged by shortening one label by a factor in (0, 1].**
[OpenAI2026HamiltonianPermanent, Lemma 9.1]. -/
private theorem rank_shorten_eq_of_le_one [DecidableEq σ] (i : σ) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    V.rank A (Function.update lab i (shorten C t (lab i))) = V.rank A lab := by
  refine le_antisymm (V.rank_update_shorten_le A lab i ht0.le ht1) ?_
  rw [← V.rank_dilate A (Function.update lab i (shorten C t (lab i))) (inv_pos.mpr ht0)]
  refine V.rank_shorten_finset_le A ht0.le ht1 _ (Finset.univ.erase i) _ (fun j hj => ?_)
    fun j hj => ?_
  · rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), shorten_shorten,
      mul_inv_cancel₀ ht0.ne', shorten_one]
  · have : j = i := by simpa using hj
    subst this
    rw [Function.update_self, shorten_shorten, inv_mul_cancel₀ ht0.ne', shorten_one]

/-- Scaling one label by any positive factor preserves the threshold rank.
[OpenAI2026HamiltonianPermanent, Lemma 9.1]. -/
theorem rank_shorten_eq [DecidableEq σ] (i : σ) {t : ℝ} (ht : 0 < t) :
    V.rank A (Function.update lab i (shorten C t (lab i))) = V.rank A lab := by
  rcases le_total t 1 with h | h
  · exact V.rank_shorten_eq_of_le_one A lab i ht h
  have he := V.rank_shorten_eq_of_le_one A (Function.update lab i (shorten C t (lab i))) i
    (inv_pos.mpr ht) (inv_le_one_of_one_le₀ h)
  rw [Function.update_self, Function.update_idem, shorten_shorten, inv_mul_cancel₀ ht.ne',
    shorten_one, Function.update_eq_self] at he
  exact he.symm

/-- **Suppliers at lower biases are redundant** next to the same suppliers at higher biases: if
each label of `lab` is that of `lab'` at a lower bias, adjoining the suppliers at `lab` to those at
`lab'` leaves the rank unchanged. -/
theorem rank_add_lower (lab' : σ → Y × ℝ)
    (h : ∀ s, (lab s).1 = (lab' s).1 ∧ (lab s).2 ≤ (lab' s).2) :
    V.rank (Sum.elim A A) (Sum.elim lab' lab) = V.rank A lab' := by
  have hroot : V.rootVal (Sum.elim A A) (Sum.elim lab' lab) = V.rootVal A lab' := funext fun s => by
    rw [rootVal, rootVal, val_swap]
    refine V.val_add_redundant_list _ _ (iSup_root A) A lab (fun j => (lab' j).2)
      (fun j => (h j).2) fun j => ?_
    rw [labSum_sumElim, (h j).1]
    exact le_sup_of_le_left (le_labSum A lab' j)
  rw [rank, rank, hroot]

/-- **The rank is monotone in the biases.** -/
theorem rank_mono_bias (lab' : σ → Y × ℝ)
    (h : ∀ s, (lab s).1 = (lab' s).1 ∧ (lab s).2 ≤ (lab' s).2) :
    V.rank A lab ≤ V.rank A lab' :=
  (V.rank_mono _ _ _ _ fun ℓ => by rw [labSum_sumElim]; exact le_sup_right).trans
    (le_of_eq (V.rank_add_lower A lab lab' h))

/-- The rank after lowering every bias by `c` is read from the right derivative at `c`. -/
theorem rank_lower (c : ℝ) :
    V.rank A (lower lab c) = finrank K E - derivWithin (V.rootVal A lab) (Ioi c) c := by
  have hfun : V.rootVal A (lower lab c) = fun s => V.rootVal A lab (s + c) - c * finrank K E :=
    funext fun s => by rw [V.rootVal_add]; ring
  have hf := (V.convexOn_rootVal A lab).hasDerivWithinAt_rightDeriv_of_mem_interior
    (x := c) (by simp)
  have hadd : HasDerivWithinAt (fun x : ℝ => x + c) 1 (Ioi 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Ioi 0)).add_const c
  have hmaps : MapsTo (fun x : ℝ => x + c) (Ioi 0) (Ioi c) := fun x hx => by
    simp only [mem_Ioi] at hx ⊢; linarith
  have hcomp := (HasDerivWithinAt.comp_of_eq (0 : ℝ) hf hadd hmaps (by simp)).sub_const
    (c * finrank K E)
  rw [rank, hfun, show (fun s => V.rootVal A lab (s + c) - c * finrank K E) =
    fun s => (V.rootVal A lab ∘ fun x => x + c) s - c * finrank K E from rfl,
    hcomp.derivWithin (uniqueDiffWithinAt_Ioi 0), mul_one]

/-- The rank is right-continuous as a function of the amount subtracted from every bias. -/
theorem tendsto_rank_lower (c : ℝ) :
    Tendsto (fun t => V.rank A (lower lab t)) (𝓝[>] c) (𝓝 (V.rank A (lower lab c))) := by
  simp only [rank_lower]
  exact tendsto_const_nhds.sub (tendsto_rightDeriv_right (V.convexOn_rootVal A lab) c)

end SupplierValue

end Cslib.SubspaceExpr
