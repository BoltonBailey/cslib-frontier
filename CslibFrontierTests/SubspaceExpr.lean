/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Tests for unrestricted and labelled inputs, a nonzero constraint, and a non-vacuous
finrank witness for `Cslib.SubspaceExpr.DimCalculus` with nonzero dimensions and a nontrivial
rank–nullity split. -/

set_option linter.privateModule false

open Cslib.SubspaceExpr Matrix Cslib.ForMathlib.Matrix

private def oneInput (label : Option Unit) : PPExpr ℚ Unit Unit where
  σ := Unit
  γ := Unit
  lab := fun _ => label
  P := 1
  Q := 0

private theorem mem_oneInput (label : Option Unit) (S : Unit → Submodule ℚ ℚ) (w : Unit → ℚ) :
    w ∈ (oneInput label).eval S ↔ w () ∈ PPExpr.labSub S label := by
  rw [PPExpr.mem_eval]
  change (∃ v : Unit → ℚ, (∀ _ : Unit, v () ∈ PPExpr.labSub S label) ∧
    matMap (0 : Matrix Unit Unit ℚ) v = 0 ∧ matMap (1 : Matrix Unit Unit ℚ) v = w) ↔ _
  simp [matMap_one, matMap_zero]

example :
    let S : Unit → Submodule ℚ ℚ := fun _ => ⊥
    let v : Unit → ℚ := fun _ => 1
    v ∈ (oneInput none).eval S ∧ v ∉ (oneInput (some ())).eval S := by
  simp [mem_oneInput, PPExpr.labSub]

/-- One unrestricted input with the constraint `v = 0` and identity output: the constraint is
enforced, so the expression contains zero and excludes `1`. -/
private def constrained : PPExpr ℚ Unit Unit where
  σ := Unit
  γ := Unit
  lab := fun _ => none
  P := 1
  Q := 1

private theorem mem_constrained (S : Unit → Submodule ℚ ℚ) (w : Unit → ℚ) :
    w ∈ constrained.eval S ↔ w () = 0 := by
  rw [PPExpr.mem_eval]
  change (∃ v : Unit → ℚ, (∀ _ : Unit, v () ∈ PPExpr.labSub S none) ∧
    matMap (1 : Matrix Unit Unit ℚ) v = 0 ∧ matMap (1 : Matrix Unit Unit ℚ) v = w) ↔ _
  simp only [matMap_one, LinearMap.id_apply, PPExpr.labSub, Submodule.mem_top, implies_true,
    true_and]
  constructor
  · rintro ⟨v, rfl, rfl⟩
    rfl
  · intro h
    exact ⟨w, funext fun _ => h, rfl⟩

example (S : Unit → Submodule ℚ ℚ) :
    (fun _ => (0 : ℚ)) ∈ constrained.eval S ∧ (fun _ => (1 : ℚ)) ∉ constrained.eval S := by
  simp [mem_constrained]

private def zeroSub : Unit → Submodule ℚ ℚ := fun _ => ⊥

private noncomputable def evalDsumEquiv {ι : Type} [Fintype ι] [DecidableEq ι]
    {e : ι → Type} (T : ∀ i, PPExpr ℚ Unit (e i)) :
    ((PPExpr.dsum T).eval zeroSub) ≃ₗ[ℚ] (∀ i, (T i).eval zeroSub) where
  toFun w i := ⟨fun r => w.val ⟨i, r⟩, (PPExpr.mem_eval_dsum T zeroSub w.val).mp w.property i⟩
  invFun f := ⟨fun x => (f x.1).val x.2,
    (PPExpr.mem_eval_dsum T zeroSub _).mpr fun i => (f i).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def evalKerInfEquiv {e m : Type} [Fintype e] [Fintype m]
    (A : Matrix m e ℚ) (T : PPExpr ℚ Unit e) :
    LinearMap.ker ((matMap A).domRestrict (T.eval zeroSub)) ≃ₗ[ℚ]
      ((T.kerInf A).eval zeroSub) where
  toFun x := ⟨x.val.val, by rw [PPExpr.eval_kerInf]; exact ⟨x.val.property, x.property⟩⟩
  invFun y := by
    rcases y with ⟨yv, hy⟩
    rw [PPExpr.eval_kerInf] at hy
    exact ⟨⟨yv, hy.1⟩, hy.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def finrankCalculus : DimCalculus ℚ Unit where
  dim T := (Module.finrank ℚ (T.eval zeroSub) : ℝ)
  dim_nonneg _ := Nat.cast_nonneg _
  dim_mono h := by exact_mod_cast Submodule.finrank_mono (h ℚ zeroSub)
  dim_dsum T := by
    rw [(evalDsumEquiv T).finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
  dim_kernel A T := by
    have hker := LinearMap.finrank_range_add_finrank_ker ((matMap A).domRestrict (T.eval zeroSub))
    rw [LinearMap.range_domRestrict, ← PPExpr.eval_image, (evalKerInfEquiv A T).finrank_eq] at hker
    exact_mod_cast hker.symm

private def twoFree : PPExpr ℚ Unit (Fin 2) where
  σ := Fin 2
  γ := Empty
  lab := fun _ => none
  P := 1
  Q := 0

private def proj0 : Matrix Unit (Fin 2) ℚ :=
  Matrix.of fun _ i => if i = 0 then 1 else 0

private theorem eval_twoFree : twoFree.eval zeroSub = ⊤ := by
  ext w
  simp only [PPExpr.mem_eval, Submodule.mem_top, iff_true]
  refine ⟨w, fun _ => trivial, ?_, ?_⟩
  · funext g
    exact g.elim
  · change matMap (1 : Matrix (Fin 2) (Fin 2) ℚ) w = w
    rw [matMap_one, LinearMap.id_apply]

private theorem eval_twoFree_image_proj0 : (twoFree.image proj0).eval zeroSub = ⊤ := by
  rw [PPExpr.eval_image, eval_twoFree]
  ext w
  simp only [Submodule.mem_map, Submodule.mem_top, true_and, iff_true]
  refine ⟨fun i => if i = 0 then w () else 0, ?_⟩
  funext u
  cases u
  simp [matMap_apply, proj0]

private theorem finrank_twoFree_kerInf_proj0 :
    Module.finrank ℚ ((twoFree.kerInf proj0).eval zeroSub) = 1 := by
  have e : ((twoFree.kerInf proj0).eval zeroSub) ≃ₗ[ℚ] ℚ :=
    { toFun := fun w => w.val 1
      invFun := fun q => ⟨![0, q], by
        rw [PPExpr.eval_kerInf, eval_twoFree]
        refine ⟨trivial, ?_⟩
        funext u
        cases u
        simp [matMap_apply, proj0]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun w => by
        rcases w with ⟨wv, hw⟩
        rw [PPExpr.eval_kerInf] at hw
        ext i
        have hw0 : wv 0 = 0 := by
          have h0 := congrFun hw.2 ()
          simpa [matMap_apply, proj0] using h0
        fin_cases i
        · exact hw0.symm
        · rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_self]

private theorem finrank_eq_card_of_eq_top {e : Type} [Fintype e] {p : Submodule ℚ (e → ℚ)}
    (h : p = ⊤) : Module.finrank ℚ p = Fintype.card e := by
  subst h
  simp [finrank_top]

private theorem finrank_eq_zero_of_eq_bot {e : Type} {p : Submodule ℚ (e → ℚ)}
    (h : p = ⊥) : Module.finrank ℚ p = 0 := by
  subst h
  exact finrank_bot ℚ _

example :
    let D := finrankCalculus
    D.dim (oneInput none) = 1 ∧
      D.dim (oneInput (some ())) = 0 ∧
      D.dim constrained = 0 ∧
      D.dim twoFree = 2 ∧
      D.dim (twoFree.image proj0) = 1 ∧
      D.dim (twoFree.kerInf proj0) = 1 ∧
      D.dim twoFree = D.dim (twoFree.image proj0) + D.dim (twoFree.kerInf proj0) := by
  have h1 : (oneInput none).eval zeroSub = ⊤ := by
    ext w
    simp [mem_oneInput, PPExpr.labSub]
  have h0 : (oneInput (some ())).eval zeroSub = ⊥ := by
    ext w
    simp [mem_oneInput, PPExpr.labSub, zeroSub, funext_iff, Unique.forall_iff]
  have hc : constrained.eval zeroSub = ⊥ := by
    ext w
    simp [mem_constrained, funext_iff, Unique.forall_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, finrankCalculus.dim_kernel proj0 twoFree⟩
  · change (Module.finrank ℚ ((oneInput none).eval zeroSub) : ℝ) = 1
    rw [finrank_eq_card_of_eq_top h1]
    simp
  · change (Module.finrank ℚ ((oneInput (some ())).eval zeroSub) : ℝ) = 0
    rw [finrank_eq_zero_of_eq_bot h0]
    simp
  · change (Module.finrank ℚ (constrained.eval zeroSub) : ℝ) = 0
    rw [finrank_eq_zero_of_eq_bot hc]
    simp
  · change (Module.finrank ℚ (twoFree.eval zeroSub) : ℝ) = 2
    rw [finrank_eq_card_of_eq_top eval_twoFree]
    simp
  · change (Module.finrank ℚ ((twoFree.image proj0).eval zeroSub) : ℝ) = 1
    rw [finrank_eq_card_of_eq_top eval_twoFree_image_proj0]
    simp
  · change (Module.finrank ℚ ((twoFree.kerInf proj0).eval zeroSub) : ℝ) = 1
    rw [finrank_twoFree_kerInf_proj0]
    simp
