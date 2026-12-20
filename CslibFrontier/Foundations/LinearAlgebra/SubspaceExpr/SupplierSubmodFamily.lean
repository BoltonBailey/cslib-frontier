/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierValue
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierDilate
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierRank
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierSubmod

/-!
# Diminishing rank increments for finite families

`SupplierValue.rank_submod` extends the single-supplier inequality of
[OpenAI2026HamiltonianPermanent, Lemma 9.1] to arbitrary finite families.
Comparison of the base families uses only containment of the total subspace at
each label. The enumerations can differ and the labels may repeat.

`SupplierValue.labSum_update_insert` computes the subspace at a label after activating
one more supplier in a fixed family. The same identity applies to any label type.

Iterating `SupplierValue.rank_submod` one supplier at a time, adjoining a finite family gains at
most the sum of the gains of its single suppliers (`SupplierValue.rank_gain_le_sum`). Hence
raising the biases of a family gains at most the sum of the gains of its single suppliers
(`SupplierValue.rank_sub_le_sum_single`).
-/

public section

universe u v

namespace Cslib.SubspaceExpr.SupplierValue

variable {K : Type*} [Field K]
variable {E : Type u} [AddCommGroup E] [Module K E]

/-- Activating one more supplier joins its contribution to the previous label sum. -/
theorem labSum_update_insert {τ : Type v} {Λ : Type*} [DecidableEq τ] (B : τ → Submodule K E)
    (labB : τ → Λ) (F : Finset τ) (j : τ) (ℓ : Λ) :
    labSum (fun i => if i ∈ insert j F then B i else ⊥) labB ℓ =
      labSum (fun i => if i ∈ F then B i else ⊥) labB ℓ ⊔
        labSum (fun _ : PUnit.{v+1} => B j) (fun _ => labB j) ℓ := by
  refine le_antisymm (iSup₂_le fun i hi => ?_) (sup_le (iSup₂_le fun i hi => ?_) ?_)
  · by_cases hij : i = j
    · subst hij
      subst hi
      simp only [Finset.mem_insert_self, ↓reduceIte]
      exact le_sup_of_le_right (le_of_eq (labSum_unit_self _ _).symm)
    · by_cases hiF : i ∈ F
      · simp only [Finset.mem_insert, hij, hiF, or_true, ↓reduceIte]
        refine le_sup_of_le_left (le_iSup₂_of_le i hi ?_)
        simp [hiF]
      · simp [hij, hiF]
  · by_cases hiF : i ∈ F
    · refine le_iSup₂_of_le i hi ?_
      simp [hiF]
    · simp [hiF]
  · by_cases hℓ : labB j = ℓ
    · subst hℓ
      rw [labSum_unit_self]
      exact le_iSup₂_of_le j rfl (by simp)
    · rw [labSum_unit_of_ne _ hℓ]
      exact bot_le

variable {Y : Type*} [TopologicalSpace Y] {C : SiteCone Y} (V : SupplierValue.{u, v, _, _} K C)
variable [FiniteDimensional K E] {σ : Type v} [Fintype σ]

/-- **Diminishing increments of the threshold rank** [OpenAI2026HamiltonianPermanent,
Lemma 9.1]: adjoining the same family to a larger base gains at most as much rank. -/
theorem rank_submod {σ' τ : Type v} [Fintype σ'] [Fintype τ] (A : σ → Submodule K E)
    (lab : σ → Y × ℝ) (A' : σ' → Submodule K E) (lab' : σ' → Y × ℝ)
    (hLL' : ∀ ℓ, labSum A lab ℓ ≤ labSum A' lab' ℓ) (B : τ → Submodule K E)
    (labB : τ → Y × ℝ) :
    V.rank (Sum.elim A' B) (Sum.elim lab' labB) - V.rank A' lab' ≤
      V.rank (Sum.elim A B) (Sum.elim lab labB) - V.rank A lab := by
  classical
  have key : ∀ F : Finset τ,
      V.rank (Sum.elim A' fun i => if i ∈ F then B i else ⊥) (Sum.elim lab' labB) -
          V.rank A' lab' ≤
        V.rank (Sum.elim A fun i => if i ∈ F then B i else ⊥) (Sum.elim lab labB) -
          V.rank A lab := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      have h : ∀ {σ₀ : Type v} [Fintype σ₀] (A₀ : σ₀ → Submodule K E) (lab₀ : σ₀ → Y × ℝ),
          V.rank (Sum.elim A₀ fun i => if i ∈ (∅ : Finset τ) then B i else ⊥)
            (Sum.elim lab₀ labB) = V.rank A₀ lab₀ := fun A₀ lab₀ =>
        V.rank_congr _ _ _ _ fun ℓ => by
          rw [labSum_sumElim]
          have : labSum (fun i => if i ∈ (∅ : Finset τ) then B i else ⊥) labB ℓ = ⊥ := by
            simp [labSum]
          rw [this, sup_bot_eq]
      rw [h, h, sub_self, sub_self]
    | insert j F hj ih =>
      have h : ∀ {σ₀ : Type v} [Fintype σ₀] (A₀ : σ₀ → Submodule K E) (lab₀ : σ₀ → Y × ℝ),
          V.rank (Sum.elim A₀ fun i => if i ∈ insert j F then B i else ⊥)
            (Sum.elim lab₀ labB) = V.rank (Sum.elim (Sum.elim A₀ fun i => if i ∈ F then B i else ⊥)
              fun _ : PUnit.{v+1} => B j) (Sum.elim (Sum.elim lab₀ labB) fun _ => labB j) :=
        fun A₀ lab₀ => V.rank_congr _ _ _ _ fun ℓ => by
          simp only [labSum_sumElim]
          rw [labSum_update_insert, sup_assoc]
      have hstep := V.rank_submod_one (Sum.elim A fun i => if i ∈ F then B i else ⊥)
        (Sum.elim lab labB) (Sum.elim A' fun i => if i ∈ F then B i else ⊥)
        (Sum.elim lab' labB) (fun ℓ => by
          simp only [labSum_sumElim]
          exact sup_le_sup_right (hLL' ℓ) _) (B j) (labB j).1 (labB j).2
      rw [h, h]
      simp only [Prod.mk.eta] at hstep
      linarith
  have hB : (fun i => if i ∈ (Finset.univ : Finset τ) then B i else ⊥) = B := by
    funext i
    simp
  simpa [hB] using key Finset.univ

/-- **Adjoining a finite family gains at most the sum of the single-supplier gains**, by
diminishing increments. -/
theorem rank_gain_le_sum {τ : Type v} [Fintype τ] (A : σ → Submodule K E) (lab : σ → Y × ℝ)
    (B : τ → Submodule K E) (labB : τ → Y × ℝ) :
    V.rank (Sum.elim A B) (Sum.elim lab labB) - V.rank A lab ≤
      ∑ j, (V.rank (Sum.elim A fun _ : PUnit.{v+1} => B j) (Sum.elim lab fun _ => labB j) -
        V.rank A lab) := by
  classical
  have key : ∀ F : Finset τ,
      V.rank (Sum.elim A fun j => if j ∈ F then B j else ⊥) (Sum.elim lab labB) - V.rank A lab ≤
        ∑ j ∈ F, (V.rank (Sum.elim A fun _ : PUnit.{v+1} => B j) (Sum.elim lab fun _ => labB j) -
          V.rank A lab) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      have : V.rank (Sum.elim A fun j => if j ∈ (∅ : Finset τ) then B j else ⊥)
          (Sum.elim lab labB) = V.rank A lab := V.rank_congr _ _ _ _ fun ℓ => by
        rw [labSum_sumElim]
        simp [labSum]
      rw [this, sub_self, Finset.sum_empty]
    | insert j F hj ih =>
      have hstep := V.rank_submod A lab (Sum.elim A fun i => if i ∈ F then B i else ⊥)
        (Sum.elim lab labB) (fun ℓ => by rw [labSum_sumElim]; exact le_sup_left)
        (fun _ : PUnit.{v+1} => B j) (fun _ => labB j)
      have hcongr : V.rank (Sum.elim A fun i => if i ∈ insert j F then B i else ⊥)
          (Sum.elim lab labB) = V.rank (Sum.elim (Sum.elim A fun i => if i ∈ F then B i else ⊥)
            fun _ : PUnit.{v+1} => B j) (Sum.elim (Sum.elim lab labB) fun _ => labB j) :=
        V.rank_congr _ _ _ _ fun ℓ => by
          simp only [labSum_sumElim]
          rw [labSum_update_insert, sup_assoc]
      rw [Finset.sum_insert hj, hcongr]
      linarith
  simpa using key Finset.univ

/-- **Raising the biases gains at most the sum of the single-supplier gains**: if every label of
`lab` is the label of `lab'` at a lower bias, the rank at `lab'` exceeds the rank at `lab` by at
most the sum over the suppliers of the rank that each one gains alone. -/
theorem rank_sub_le_sum_single (A : σ → Submodule K E) (lab lab' : σ → Y × ℝ)
    (h : ∀ s, (lab s).1 = (lab' s).1 ∧ (lab s).2 ≤ (lab' s).2) :
    V.rank A lab' - V.rank A lab ≤ ∑ s, (V.rank (fun _ : PUnit.{v+1} => A s) (fun _ => lab' s) -
      V.rank (fun _ : PUnit.{v+1} => A s) (fun _ => lab s)) := by
  have hLL : V.rank (Sum.elim A A) (Sum.elim lab lab') = V.rank A lab' := by
    rw [← V.rank_add_lower A lab lab' h]
    exact V.rank_congr _ _ _ _ fun ℓ => by simp only [labSum_sumElim, sup_comm]
  have hgain := V.rank_gain_le_sum A lab A lab'
  rw [hLL] at hgain
  refine hgain.trans (Finset.sum_le_sum fun s _ => ?_)
  have h1 := V.rank_submod (fun _ : PUnit.{v+1} => A s) (fun _ => lab s) A lab
    (fun ℓ => iSup₂_le fun _ hs => hs ▸ le_labSum A lab s) (fun _ : PUnit.{v+1} => A s)
    (fun _ => lab' s)
  have h2 : V.rank (Sum.elim (fun _ : PUnit.{v+1} => A s) fun _ : PUnit.{v+1} => A s)
      (Sum.elim (fun _ => lab s) fun _ => lab' s) =
        V.rank (fun _ : PUnit.{v+1} => A s) (fun _ => lab' s) := by
    rw [← V.rank_add_lower (fun _ : PUnit.{v+1} => A s) (fun _ => lab s) (fun _ => lab' s)
      fun _ => h s]
    exact V.rank_congr _ _ _ _ fun ℓ => by simp only [labSum_sumElim, sup_comm]
  rwa [h2] at h1

end Cslib.SubspaceExpr.SupplierValue
