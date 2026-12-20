/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Large-Support Vectors in Finite-Dimensional Coordinate Subspaces

Proves `Cslib.ForMathlib.Submodule.exists_mem_card_support_ge_finrank`: over any field `K`, every
subspace `W ≤ (Fin k → K)` contains a vector whose support has cardinality at least
`Module.finrank K W`.
-/

public section

namespace Cslib.ForMathlib.Submodule

/-- Every `K`-subspace `W ≤ (Fin k → K)` over a field `K` contains a vector whose support size is
at least `Module.finrank K W` (via pivot coordinates). -/
theorem exists_mem_card_support_ge_finrank {K : Type*} [Field K] [DecidableEq K] {k : ℕ}
    (W : Submodule K (Fin k → K)) :
    ∃ u ∈ W, Module.finrank K W ≤ (Finset.univ.filter fun i : Fin k => u i ≠ 0).card := by
  suffices hpiv : ∀ m ≤ Module.finrank K W, ∃ (S : Finset (Fin k)) (e : S → W),
      S.card = m ∧ ∀ a b : S, (e a).val b.val = if a = b then 1 else 0 by
    obtain ⟨S, e, hScard, hdelta⟩ := hpiv (Module.finrank K W) le_rfl
    refine ⟨∑ a : S, (e a).val, Submodule.sum_mem W fun a _ => (e a).property, ?_⟩
    rw [← hScard]
    refine Finset.card_le_card fun i hi => ?_
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    have hval : (∑ a : S, (e a).val) i = 1 := by
      rw [Finset.sum_apply]
      have h1 : ∀ a : S, (e a).val i = if a = ⟨i, hi⟩ then 1 else 0 := fun a =>
        hdelta a ⟨i, hi⟩
      simp_rw [h1]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hval]
    exact one_ne_zero
  intro m hm
  induction m with
  | zero =>
    exact ⟨∅, fun a => False.elim (Finset.notMem_empty a.val a.property), Finset.card_empty,
      fun a => False.elim (Finset.notMem_empty a.val a.property)⟩
  | succ m ih =>
    obtain ⟨S, e, hScard, hdelta⟩ := ih (Nat.le_of_succ_le hm)
    let proj : W →ₗ[K] (S → K) :=
      { toFun := fun v b => v.val b.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hnotinj : ¬ Function.Injective proj := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hScard] at hle
      omega
    have hex : ∃ w : W, w ≠ 0 ∧ proj w = 0 := by
      by_contra hall
      push Not at hall
      refine hnotinj fun v₁ v₂ hv => ?_
      by_contra hne
      have hsub : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hne
      exact hall (v₁ - v₂) hsub (by rw [map_sub, hv, sub_self])
    obtain ⟨w, hw_ne, hw_proj⟩ := hex
    have hex_i : ∃ i₀ : Fin k, w.val i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw_ne (Subtype.ext (funext hall))
    obtain ⟨i₀, hi₀⟩ := hex_i
    have hi₀S : i₀ ∉ S := by
      intro hmem
      have h0 : w.val i₀ = 0 := congrFun hw_proj ⟨i₀, hmem⟩
      exact hi₀ h0
    let w' : W := (w.val i₀)⁻¹ • w
    have hw'i₀ : w'.val i₀ = 1 := by
      simp only [w', SetLike.val_smul, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hi₀]
    have hw'S : ∀ b : S, w'.val b.val = 0 := fun b => by
      have h0 : w.val b.val = 0 := congrFun hw_proj b
      simp only [w', SetLike.val_smul, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
    let S' : Finset (Fin k) := insert i₀ S
    let e' : S' → W := fun a =>
      if ha : a.val = i₀ then w'
      else
        let aS : S := ⟨a.val, (Finset.mem_insert.mp a.property).resolve_left ha⟩
        e aS - ((e aS).val i₀) • w'
    refine ⟨S', e', by rw [Finset.card_insert_of_notMem hi₀S, hScard], fun a b => ?_⟩
    by_cases ha : a.val = i₀
    · by_cases hb : b.val = i₀
      · have hab : a = b := Subtype.ext (ha.trans hb.symm)
        simp only [e', ↓reduceDIte, hb, hw'i₀, hab, ↓reduceIte]
      · have hab : a ≠ b := fun h => hb (ha ▸ congrArg Subtype.val h.symm)
        let bS : S := ⟨b.val, (Finset.mem_insert.mp b.property).resolve_left hb⟩
        simp only [e', ha, ↓reduceDIte, hab, ↓reduceIte]
        exact hw'S bS
    · let aS : S := ⟨a.val, (Finset.mem_insert.mp a.property).resolve_left ha⟩
      by_cases hb : b.val = i₀
      · have hab : a ≠ b := fun h => ha (hb ▸ congrArg Subtype.val h)
        simp only [e', ha, ↓reduceDIte, hab, ↓reduceIte, hb, AddSubgroupClass.coe_sub,
          SetLike.val_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw'i₀, mul_one, sub_self]
      · let bS : S := ⟨b.val, (Finset.mem_insert.mp b.property).resolve_left hb⟩
        have hab_iff : (a = b) ↔ (aS = bS) := by
          simp only [Subtype.ext_iff]
          rfl
        simp only [e', ha, ↓reduceDIte, AddSubgroupClass.coe_sub, SetLike.val_smul, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, hab_iff]
        rw [hw'S bS, mul_zero, sub_zero]
        exact hdelta aS bS

end Cslib.ForMathlib.Submodule

end
