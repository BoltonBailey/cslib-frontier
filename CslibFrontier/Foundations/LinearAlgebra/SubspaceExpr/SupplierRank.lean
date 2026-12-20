/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierValue
import CslibFrontier.Foundations.Analysis.Convex.OneSidedDeriv

/-!
# Boundary cases of the supplier threshold rank

These are intermediate steps toward the rank properties of Section 9.1 in
[OpenAI2026HamiltonianPermanent]. They use the abstract supplier value on a site cone.
No additivity under direct sums is assumed.

## Main results

* `SupplierValue.rank_empty` gives rank zero to an empty family.
* `SupplierValue.rank_tip_of_spans` gives full rank to a spanning family at the tip
  with a common positive bias.
-/

public section

universe u v

open Set Filter Topology Module
open Cslib.ForMathlib.ConvexOn (tendsto_slope_right)

namespace Cslib.SubspaceExpr

variable {K : Type*} [Field K]

namespace SupplierValue

variable {Y : Type*} [TopologicalSpace Y] {C : SiteCone Y} (V : SupplierValue.{u, v, _, _} K C)
variable {E : Type u} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {σ : Type v} [Fintype σ]

/-- **The root alone** has value `s dim E`. -/
theorem val_root (s : ℝ) :
    V.val (fun _ : PUnit.{v+1} => (⊤ : Submodule K E)) (fun _ => (C.tip, s)) = s * finrank K E := by
  have hspan : ⨆ _ : PUnit.{v+1}, (⊤ : Submodule K E) = ⊤ := iSup_const
  have h0 : V.val (fun _ : PUnit.{v+1} => (⊤ : Submodule K E)) (fun _ => (C.tip, 0)) = 0 := by
    have := V.val_dilate (fun _ : PUnit.{v+1} => (⊤ : Submodule K E)) (fun _ => (C.tip, 0)) hspan 2
      two_pos
    simp only [C.dil_tip, mul_zero] at this
    linarith
  have := V.val_shift (fun _ : PUnit.{v+1} => (⊤ : Submodule K E)) (fun _ => (C.tip, 0)) hspan s
  simp only [zero_add] at this
  rw [this, h0, zero_add]

/-- The threshold rank depends only on the subspace supplied at each label. -/
theorem rank_congr {σ' : Type v} [Fintype σ'] (A : σ → Submodule K E) (lab : σ → Y × ℝ)
    (A' : σ' → Submodule K E) (lab' : σ' → Y × ℝ) (h : ∀ ℓ, labSum A lab ℓ = labSum A' lab' ℓ) :
    V.rank A lab = V.rank A' lab' :=
  le_antisymm (V.rank_mono A lab A' lab' fun ℓ => (h ℓ).le)
    (V.rank_mono A' lab' A lab fun ℓ => (h ℓ).ge)

/-- An empty family has rank zero. -/
theorem rank_empty [IsEmpty σ] (A : σ → Submodule K E) (lab : σ → Y × ℝ) :
    V.rank A lab = 0 := by
  have h : V.rootVal A lab = fun s : ℝ => s * (finrank K E : ℝ) := funext fun s => by
    rw [rootVal, ← V.val_root s]
    refine V.val_congr _ _ _ _ fun ℓ => ?_
    rw [labSum_sumElim]
    have : labSum A lab ℓ = ⊥ := by simp [labSum]
    rw [this, bot_sup_eq]
  rw [rank, h]
  have : HasDerivWithinAt (fun s : ℝ => s * (finrank K E : ℝ)) (finrank K E) (Ioi 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (finrank K E : ℝ)).hasDerivWithinAt
  rw [this.derivWithin (uniqueDiffWithinAt_Ioi 0), sub_self]

variable (A : σ → Submodule K E)

/-- A spanning list at the tip with a common positive bias has full rank. -/
theorem rank_tip_of_spans {b : ℝ} (hb : 0 < b) (hA : ⨆ s, A s = ⊤) :
    V.rank A (fun _ => (C.tip, b)) = finrank K E := by
  have hconst : ∀ s ≤ b, V.rootVal A (fun _ => (C.tip, b)) s = V.val A fun _ => (C.tip, b) :=
    fun s hs => V.val_add_redundant A _ hA ⊤ C.tip hs (by
      rw [← hA]
      exact iSup_le fun x => le_iSup₂_of_le x rfl le_rfl)
  have hzero : derivWithin (V.rootVal A fun _ => (C.tip, b)) (Ioi 0) 0 = 0 := by
    refine tendsto_nhds_unique (tendsto_slope_right (V.convexOn_rootVal A _) 0) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hb] with t ht
    rw [slope_def_field, hconst t ht.2.le, hconst 0 hb.le, sub_self, zero_div]
  rw [rank, hzero, sub_zero]

end SupplierValue

end Cslib.SubspaceExpr
