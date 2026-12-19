/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PropertyTesting.Algebraic.BinaryReedMullerBKSSZ.Defs
public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
import CslibFrontier.Computability.PropertyTesting.Algebraic.BinaryReedMullerBKSSZ.Internal.AffineAndFlat
import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.NormNum

/-!
# Binary Reed–Muller Minimum Distance, `k`-Wise Uniformity, and AKKLR Flat Characterization

Proves the exact minimum distance `2 ^ (n - d)`, `(2 ^ (d + 1) - 1)`-wise uniformity
[Reed1954] [Muller1954], and the AKKLR `(d + 1)`-flat parity-sum characterization
[AlonKaufmanKrivelevichLitsynRon2005] of binary Reed–Muller codes.

## Main results

* `Cslib.PropertyTesting.ReedMuller.minDist_and_kwise_reedMuller_zmod2`: exact minimum distance
  `2 ^ (n - d)` and `(2 ^ (d + 1) - 1)`-wise uniformity of `RM(n, d)`.
* `Cslib.PropertyTesting.ReedMuller.mem_reedMuller_zmod2_iff_forall_flatSum`: AKKLR `(d + 1)`-flat
  characterization of `RM(n, d)`.
-/

public section

namespace Cslib.PropertyTesting.ReedMuller

open Finset Function Cslib.BitString Internal
open scoped BigOperators

private theorem dual_reedMuller_zmod2 {n d : ℕ} (hdn : d < n)
    {h : (Fin n → ZMod 2) → ZMod 2}
    (horth : ∀ g ∈ Code.reedMuller (ZMod 2) n d, ∑ x : Fin n → ZMod 2, h x * g x = 0) :
    h ∈ Code.reedMuller (ZMod 2) n (n - d - 1) := by
  rw [mem_reedMuller_zmod2_iff_subsetMobius]
  intro S hS
  have hSc : #Sᶜ ≤ d := by finset_card
  have hind : (∑ x : Fin n → ZMod 2, h x * ∏ i ∈ Sᶜ, (1 + x i)) =
      ∑ T ∈ S.powerset, h (setInd T) := by
    rw [Fintype.sum_equiv (supportZMod2Equiv n) _
      (fun T => h (setInd T) * ∏ i ∈ Sᶜ, (1 + setInd T i)) fun x => by
        rw [show setInd (supportZMod2Equiv n x) = x from funext fun i => by
          rcases ZMod.eq_zero_or_one (x i) with hx | hx <;>
            simp [setInd, supportZMod2Equiv_apply, hx]]]
    have hprod (T : Finset (Fin n)) :
        (∏ i ∈ Sᶜ, (1 + setInd T i)) = if T ∈ S.powerset then 1 else 0 := by
      by_cases hT : T ⊆ S
      · rw [ite_eq_left (mem_powerset.2 hT)]
        exact prod_eq_one fun i hi => by
          simp [setInd, show i ∉ T from fun h => (mem_compl.1 hi) (hT h)]
      · rw [ite_eq_right fun h => hT (mem_powerset.1 h)]
        obtain ⟨i, hiT, hiS⟩ := not_subset.1 hT
        exact prod_eq_zero (mem_compl.2 hiS) (by simp [setInd, hiT, CharTwo.add_self_eq_zero])
    simp only [hprod, mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [← hind]
  exact horth _ (Code.mem_reedMuller.2
    ⟨∏ i ∈ Sᶜ, (1 + MvPolynomial.X i), by total_degree, funext fun x => by simp [map_prod]⟩)

private theorem kwise_surjective_reedMuller_zmod2 {n d : ℕ} (S : Finset (Fin n → ZMod 2))
    (hS : #S < 2 ^ (d + 1)) :
    Surjective (fun (g : Code.reedMuller (ZMod 2) n d) (x : S) => g.val x.val) := by
  by_cases hdlt : d < n
  · let res : Code.reedMuller (ZMod 2) n d →ₗ[ZMod 2] (S → ZMod 2) :=
      { toFun := fun g x => g.val x.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    change Surjective res
    by_contra hnsurj
    obtain ⟨φ, hφ0, hφker⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range res)
      (lt_top_iff_ne_top.2 fun htop => hnsurj (LinearMap.range_eq_top.1 htop))
    let h : (Fin n → ZMod 2) → ZMod 2 := fun x => if hx : x ∈ S then φ (Pi.single ⟨x, hx⟩ 1) else 0
    have hh0 : h ≠ 0 := fun hh0 => hφ0 <| LinearMap.ext fun y => by
      rw [map_eq_sum_single φ y, LinearMap.zero_apply]
      exact sum_eq_zero fun x _ => by
        rw [show φ (Pi.single x 1) = 0 by simpa [h, x.property] using congrFun hh0 x.val, smul_zero]
    have horth : ∀ g ∈ Code.reedMuller (ZMod 2) n d, ∑ x : Fin n → ZMod 2, h x * g x = 0 := by
      intro g hg
      have hmem := hφker ⟨⟨g, hg⟩, rfl⟩
      rw [LinearMap.mem_ker, map_eq_sum_single] at hmem
      rw [← sum_subset (subset_univ S) (fun _ _ hxS => by simp [h, hxS]), ← sum_attach S,
        attach_eq_univ]
      exact (sum_congr rfl fun x _ => by simp [h, x.property, res, mul_comm]).trans hmem
    have hdist := pow_sub_le_hammingNorm_reedMuller (dual_reedMuller_zmod2 hdlt horth) hh0
    have hsupp : hammingNorm h ≤ #S := card_le_card fun x hx => by
      by_contra hxS
      simp [h, hxS] at hx
    rw [show n - (n - d - 1) = d + 1 by omega] at hdist
    omega
  · intro y
    refine ⟨⟨fun x => if hx : x ∈ S then y ⟨x, hx⟩ else 0,
      mem_reedMuller_zmod2_iff_lowDegree.2
        (lowDegree_mono (by simpa using (by omega : n ≤ d)) (mem_lowDegree_self _))⟩,
      funext fun x => by simp [x.property]⟩

open scoped Classical in
/-- **Exact minimum distance `2 ^ (n - d)`, `(2 ^ (d + 1) - 1)`-wise coordinate surjectivity, and
`(2 ^ (d + 1) - 1)`-wise uniformity** (`d ≤ n`) [Reed1954] [Muller1954]. -/
theorem minDist_and_kwise_reedMuller_zmod2 {n d : ℕ} (hdn : d ≤ n) :
    Code.minDist (Code.reedMuller (ZMod 2) n d : Set ((Fin n → ZMod 2) → ZMod 2)) =
      ((2 ^ (n - d) : ℕ) : ℕ∞) ∧
    (∀ S : Finset (Fin n → ZMod 2), #S < 2 ^ (d + 1) →
      Surjective (fun (g : Code.reedMuller (ZMod 2) n d) (x : S) => g.val x.val)) ∧
    (∀ S : Finset (Fin n → ZMod 2), #S < 2 ^ (d + 1) →
      ∀ y : S → ZMod 2,
        #{g : Code.reedMuller (ZMod 2) n d | (fun x : S => g.val x.val) = y} * 2 ^ #S =
          Fintype.card (Code.reedMuller (ZMod 2) n d)) := by
  refine ⟨le_antisymm ?_ ((Code.le_minDist_iff_hammingNorm _).2 fun f hf hf0 =>
      Nat.cast_le.2 (pow_sub_le_hammingNorm_reedMuller hf hf0)),
    kwise_surjective_reedMuller_zmod2, fun S hS y => ?_⟩
  · let P : MvPolynomial (Fin n) (ZMod 2) := ∏ i : Fin d, MvPolynomial.X (Fin.castLE hdn i)
    have hnorm : hammingNorm (fun x => MvPolynomial.eval x P) = 2 ^ (n - d) := by
      rw [hammingNorm, show (univ.filter fun x : Fin n → ZMod 2 => MvPolynomial.eval x P ≠ 0) =
          univ.filter fun x : Fin n → ZMod 2 => ∀ j : Fin d, x (Fin.castLE hdn j) = 1 by
        ext x
        simp only [mem_filter, mem_univ, true_and, P, map_prod, MvPolynomial.eval_X,
          prod_ne_zero_iff, ForMathlib.ZMod.ne_zero_iff_eq_one, forall_const],
        card_filter_prefix_eq hdn 1]
    exact (Code.minDist_le_hammingDist
      (Code.eval_mem_reedMuller (by total_degree : P.totalDegree ≤ d)) (Submodule.zero_mem _)
      (hammingNorm_pos_iff.1 (hnorm ▸ pow_pos (by norm_num) _))).trans_eq
      (by rw [hammingDist_zero_right, hnorm])
  · let res : Code.reedMuller (ZMod 2) n d →+ (S → ZMod 2) :=
      { toFun := fun g x => g.val x.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
    simpa only [res, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fintype.card_fun, Fintype.card_coe,
      ZMod.card] using AddMonoidHom.card_filter_eq_mul_card_of_surjective res
        (kwise_surjective_reedMuller_zmod2 S hS) y

/-- **AKKLR `(d + 1)`-flat exact characterization** [AlonKaufmanKrivelevichLitsynRon2005]. -/
theorem mem_reedMuller_zmod2_iff_forall_flatSum {n d : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) :
    f ∈ Code.reedMuller (ZMod 2) n d ↔
      ∀ (x₀ : Fin n → ZMod 2) (v : FlatFrame n (d + 1)), flatSum f x₀ v.val = 0 := by
  refine ⟨flatSum_eq_zero_of_mem_reedMuller, fun hall => ?_⟩
  rw [mem_reedMuller_zmod2_iff_subsetMobius]
  intro S hS
  obtain ⟨S₀, hS₀sub, hS₀card⟩ := exists_subset_card_eq (by omega : d + 1 ≤ #S)
  let e : Fin (d + 1) ≃ S₀ := (Fintype.equivFinOfCardEq (by simpa using hS₀card)).symm
  let v : Fin (d + 1) → Fin n → ZMod 2 := fun j => Pi.single (e j).val 1
  have hv_inj : Injective (fun j => (e j).val) := Subtype.val_injective.comp e.injective
  have hlin (c : Fin (d + 1) → ZMod 2) (i : Fin n) :
      linComb v c i = if h : i ∈ S₀ then c (e.symm ⟨i, h⟩) else 0 := by
    simp only [linComb, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, v, Pi.single_apply]
    by_cases h : i ∈ S₀
    · rw [dite_eq_left h, sum_eq_single (e.symm ⟨i, h⟩)
        (fun j _ hj => by simp [show i ≠ (e j).val from fun heq =>
          hj (e.symm_apply_eq.2 (Subtype.ext heq)).symm]) (by simp)]
      simp
    · rw [dite_eq_right h]
      exact sum_eq_zero fun j _ => by
        simp [show i ≠ (e j).val from fun heq => h (heq ▸ (e j).property)]
  have hsum : (∑ T ∈ S.powerset, f (setInd T)) =
      ∑ p ∈ (S \ S₀).powerset ×ˢ (univ : Finset (Fin (d + 1) → ZMod 2)),
        f (setInd p.1 + linComb v p.2) :=
    sum_nbij' (fun T => (T \ S₀, fun j => if (e j).val ∈ T then 1 else 0))
      (fun p => p.1 ∪ (univ.filter fun j => p.2 j = 1).image fun j => (e j).val)
      (fun _ hT => mem_product.2
        ⟨mem_powerset.2 (sdiff_subset_sdiff (mem_powerset.1 hT) Subset.rfl), mem_univ _⟩)
      (fun _ hp => mem_powerset.2 (union_subset
        ((mem_powerset.1 (mem_product.1 hp).1).trans sdiff_subset) fun _ hi =>
          let ⟨j, _, hj⟩ := mem_image.1 hi
          hj ▸ hS₀sub (e j).property))
      (fun T _ => by
        ext i
        simp only [mem_union, mem_sdiff, mem_image, mem_filter, mem_univ, true_and]
        by_cases hi : i ∈ S₀
        · refine ⟨?_, fun h => Or.inr ⟨e.symm ⟨i, hi⟩, by simp [h], by simp⟩⟩
          rintro (⟨_, hni⟩ | ⟨j, hj, rfl⟩)
          · exact absurd hi hni
          · exact by_contra fun h => by simp [h] at hj
        · exact ⟨fun h => h.elim And.left fun ⟨j, _, hj⟩ => absurd (hj ▸ (e j).property) hi,
            fun h => Or.inl ⟨h, hi⟩⟩)
      (fun p hp => Prod.ext
        (by
          ext i
          simp only [mem_sdiff, mem_union, mem_image, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨h, hni⟩ => h.resolve_right fun ⟨j, _, hj⟩ => hni (hj ▸ (e j).property),
            fun h => ⟨Or.inl h, (mem_sdiff.1 (mem_powerset.1 (mem_product.1 hp).1 h)).2⟩⟩)
        (funext fun j => by
          have hnot : (e j).val ∉ p.1 :=
            fun h => (mem_sdiff.1 (mem_powerset.1 (mem_product.1 hp).1 h)).2 (e j).property
          simp only [mem_union, hnot, false_or, mem_image, mem_filter, mem_univ, true_and,
            hv_inj.eq_iff, exists_eq_right]
          rcases ZMod.eq_zero_or_one (p.2 j) with h | h <;> simp [h]))
      fun T _ => congrArg f <| funext fun i => by
        simp only [Pi.add_apply, hlin, setInd, mem_sdiff]
        by_cases hi : i ∈ S₀ <;> simp [hi]
  rw [hsum, sum_product]
  exact sum_eq_zero fun T₁ _ => hall (setInd T₁) ⟨v, isFlatFrame_single_inj hv_inj⟩

end Cslib.PropertyTesting.ReedMuller
