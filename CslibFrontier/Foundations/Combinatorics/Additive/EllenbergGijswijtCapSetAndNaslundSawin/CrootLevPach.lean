/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.Combinatorics.Additive.EllenbergGijswijtCapSetAndNaslundSawin.Internal
import CslibFrontier.Foundations.Combinatorics.Additive.EllenbergGijswijtCapSetAndNaslundSawin.SliceRank
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Croot–Lev–Pach exponential `3`-AP-free bounds on `(ZMod 4)^n`

Pure-algebraic, zero-`Real`, zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
formalization of the Croot–Lev–Pach polynomial-method upper bound (`card_zmodFour_threeAPFree_le`,
`card_zmodFour_threeAPFree_cube_le`, [CrootLevPach2017]) and super-`2^n` product-cap lower bound
(`exists_zmodFour_threeAPFree_six_pow`) on `(ZMod 4)^n`.

## Main definitions

* `Cslib.Combinatorics.SliceRankMethod.IsZModFourThreeAPFree`,
  `Cslib.Combinatorics.SliceRankMethod.instDecidableIsZModFourThreeAPFree`: distinct-triple
  `3`-AP-free predicate on `Fin n → ZMod 4` (`x + y = 2 • z → x = y`, avoiding the `2`-torsion
  degeneracy of Mathlib's `ThreeAPFree` on `ZMod 4`) and its computable decidability instance.

## Main results

* `Cslib.Combinatorics.SliceRankMethod.card_zmodFour_threeAPFree_le`:
  `#A ≤ 3 * 2 ^ n * ∑ j ∈ range (n / 3 + 1), n.choose j`.
* `Cslib.Combinatorics.SliceRankMethod.card_zmodFour_threeAPFree_cube_le`:
  `#A ^ 3 ≤ 27 * 54 ^ n` (`54^(1/3) ≈ 3.7798 < 4`).
* `Cslib.Combinatorics.SliceRankMethod.exists_zmodFour_threeAPFree_six_pow`: explicit `3`-AP-free
  sets of size `6 ^ m > 2 ^ (2 * m)` in `(ZMod 4)^(2 * m)`.

## References

* E. Croot, V. F. Lev, and P. P. Pach, *Progression-free sets in `ℤ_4^n` are exponentially small*,
  Annals of Mathematics (2017) [CrootLevPach2017].
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SliceRankMethod

open Finset
open scoped BigOperators
open Internal

/-- `A ⊆ (Fin n → ZMod 4)` has no three distinct elements in arithmetic progression
(`x + y = 2 • z → x = y`). Unlike Mathlib's `ThreeAPFree` (`a + c = b + b → a = b`), which forbids
`2`-element pairs `{x, x + 2 • u}` on `(ZMod 4)^n` because `2 • (2 • u) = 0`, requiring only
`x = y` handles `2`-torsion faithfully (while additive cancellation still rules out `x = z ≠ y`
and `y = z ≠ x`). -/
@[expose] def IsZModFourThreeAPFree {n : ℕ} (A : Finset (Fin n → ZMod 4)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y = 2 • z → x = y

/-- Computable decidability of `IsZModFourThreeAPFree`. -/
instance instDecidableIsZModFourThreeAPFree {n : ℕ}
    (A : Finset (Fin n → ZMod 4)) : Decidable (IsZModFourThreeAPFree A) :=
  inferInstanceAs (Decidable (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y = 2 • z → x = y))

private def zmod4Equiv : ZMod 2 × ZMod 2 ≃ ZMod 4 where
  toFun q := (if q.1 = 0 then 0 else 1) + (if q.2 = 0 then 0 else 2)
  invFun x := (if x = 1 ∨ x = 3 then 1 else 0, if x = 2 ∨ x = 3 then 1 else 0)
  left_inv := by decide
  right_inv := by decide

private def liftZ4Equiv (n : ℕ) : (Fin n → ZMod 2) × (Fin n → ZMod 2) ≃ (Fin n → ZMod 4) where
  toFun q i := zmod4Equiv (q.1 i, q.2 i)
  invFun x := (fun i => (zmod4Equiv.symm (x i)).1, fun i => (zmod4Equiv.symm (x i)).2)
  left_inv q := Prod.ext
    (funext fun i => congr_arg Prod.fst (zmod4Equiv.left_inv (q.1 i, q.2 i)))
    (funext fun i => congr_arg Prod.snd (zmod4Equiv.left_inv (q.1 i, q.2 i)))
  right_inv x := funext fun i => zmod4Equiv.right_inv (x i)

private theorem zmod4Equiv_add_eq_two_smul :
    ∀ c u v w : ZMod 2,
      zmod4Equiv (c, u) + zmod4Equiv (c, v) = 2 • zmod4Equiv (c + u + v, w) := by
  decide

private theorem zmod2_add_self : ∀ a b : ZMod 2, a + b + b = a := by
  decide

private theorem zmod2_multilinear_eq_zero_imp {n : ℕ} {MK : Finset (Finset (Fin n))}
    (α : MK → ZMod 2)
    (hall : ∀ x : Fin n → ZMod 2, (∑ I : MK, α I * ∏ i ∈ I.val, x i) = 0) : α = 0 := by
  by_contra hne
  obtain ⟨I₁, hI₁⟩ := Function.ne_iff.mp hne
  obtain ⟨I₀, hI₀_mem, hI₀_min⟩ := exists_min_image (univ.filter fun I : MK => α I ≠ 0)
    (fun I => #I.val) ⟨I₁, mem_filter.mpr ⟨mem_univ I₁, hI₁⟩⟩
  let x₀ : Fin n → ZMod 2 := fun i => if i ∈ I₀.val then 1 else 0
  have heval := hall x₀
  rw [Fintype.sum_eq_single I₀] at heval
  · rw [prod_eq_one fun i hi => by simp only [x₀, ite_eq_left hi], mul_one] at heval
    exact (mem_filter.mp hI₀_mem).2 heval
  · intro I hI_ne
    by_cases hα0 : α I = 0
    · rw [hα0, zero_mul]
    · have hle : #I₀.val ≤ #I.val := hI₀_min I (mem_filter.mpr ⟨mem_univ I, hα0⟩)
      obtain ⟨i₀, hi₀I, hi₀_not⟩ := not_subset.mp fun hsub =>
        hI_ne (Subtype.ext (eq_of_subset_of_card_le hsub hle))
      rw [prod_eq_zero hi₀I (by simp only [x₀, ite_eq_right hi₀_not]), mul_zero]

private theorem exists_zmod2_lowDeg_vanishing_outside {n k : ℕ} (hk : k ≤ n)
    {S' : Finset (Fin n → ZMod 2)} (hgt : ∑ j ∈ range (n - k), n.choose j < #S') :
    ∃ α : (univ.filter fun I : Finset (Fin n) => #I ≤ k) → ZMod 2,
      (∀ x : Fin n → ZMod 2, x ∉ S' → ∑ I, α I * ∏ i ∈ I.val, x i = 0) ∧
      ∃ c₀ ∈ S', ∑ I, α I * ∏ i ∈ I.val, c₀ i ≠ 0 := by
  let MK : Finset (Finset (Fin n)) := univ.filter fun I => #I ≤ k
  have hMK_card : #MK = ∑ j ∈ range (k + 1), n.choose j := by
    rw [card_filter_card_le_eq_sum_choose, Fintype.card_fin]
  have hsplit : (∑ j ∈ range (k + 1), n.choose j) + ∑ j ∈ range (n - k), n.choose j = 2 ^ n := by
    rw [← Nat.sum_range_choose n, show n + 1 = (k + 1) + (n - k) by omega,
      sum_range_add (fun m => n.choose m) (k + 1) (n - k)]
    congr 1
    rw [← sum_range_reflect (fun j => n.choose (k + 1 + j)) (n - k)]
    refine sum_congr rfl fun j hj => ?_
    have hjlt := mem_range.mp hj
    rw [show k + 1 + (n - k - 1 - j) = n - j by omega, Nat.choose_symm (by omega)]
  let complS' : Finset (Fin n → ZMod 2) := univ \ S'
  have hcompl_card : #complS' + #S' = 2 ^ n := by
    simpa only [complS', card_univ, Fintype.card_pi, prod_const, Fintype.card_fin, ZMod.card] using
      card_sdiff_add_card_eq_card (subset_univ S')
  let evalCompl : (MK → ZMod 2) →ₗ[ZMod 2] ({x : Fin n → ZMod 2 // x ∈ complS'} → ZMod 2) :=
    { toFun := fun α x => ∑ I : MK, α I * ∏ i ∈ I.val, x.val i
      map_add' := fun _ _ => funext fun _ => by simp only [Pi.add_apply, add_mul, sum_add_distrib]
      map_smul' := fun _ _ => funext fun _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_assoc] }
  have hnot_inj : ¬ Function.Injective evalCompl := fun hinj => by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_coe] at hle
    omega
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨α, hα_compl, hα_ne⟩ := hnot_inj
  have hvan : ∀ x : Fin n → ZMod 2, x ∉ S' → ∑ I : MK, α I * ∏ i ∈ I.val, x i = 0 := fun x hx =>
    congr_fun hα_compl ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩
  obtain ⟨c₀, hc₀_ne⟩ : ∃ c₀ : Fin n → ZMod 2, ∑ I : MK, α I * ∏ i ∈ I.val, c₀ i ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hα_ne (zmod2_multilinear_eq_zero_imp α h0)
  exact ⟨α, hvan, c₀, by_contra fun hnot => hc₀_ne (hvan c₀ hnot), hc₀_ne⟩

private theorem zmod2_multilinear_shift_sliceRank_le {n k : ℕ}
    (α : (univ.filter fun I : Finset (Fin n) => #I ≤ k) → ZMod 2)
    (c₀ : Fin n → ZMod 2) (U : Finset (Fin n → ZMod 2)) :
    HasOrderSliceRankLe (ZMod 2) 2
      (fun f : Fin 2 → U => ∑ I, α I * ∏ i ∈ I.val, (c₀ + (f 0).val + (f 1).val) i)
      (2 * ∑ j ∈ range (k / 2 + 1), n.choose j) := by
  let MK : Finset (Finset (Fin n)) := univ.filter fun I => #I ≤ k
  let idxSet : Finset (Σ _I : MK, Σ _B : Finset (Fin n), Finset (Fin n)) :=
    (univ : Finset MK).sigma fun I =>
      I.val.powerset.sigma fun B => (I.val \ B).powerset
  let Mhalf : Finset (Finset (Fin n)) := univ.filter fun J => #J ≤ k / 2
  let lbl : (Σ _I : MK, Σ _B : Finset (Fin n), Finset (Fin n)) → Fin 2 → Finset (Fin n) :=
    fun ω j => match j with | 0 => ω.2.2 | 1 => ω.2.1
  let basis : Fin 2 → Finset (Fin n) → U → ZMod 2 := fun _ J u => ∏ i ∈ J, u.val i
  let coef : (Σ _I : MK, Σ _B : Finset (Fin n), Finset (Fin n)) → ZMod 2 :=
    fun ω => α ω.1 * ∏ i ∈ (ω.1.val \ ω.2.1) \ ω.2.2, c₀ i
  have hcov : ∀ ω ∈ idxSet, ∃ j : Fin 2, lbl ω j ∈ Mhalf := by
    intro ⟨I, B, A⟩ hω
    rcases mem_sigma.mp hω with ⟨_, hBA⟩
    rcases mem_sigma.mp hBA with ⟨hB, hA⟩
    have hdisj : Disjoint A B := Disjoint.mono_left (mem_powerset.mp hA) disjoint_sdiff_self_left
    have hc1 := card_union_of_disjoint hdisj
    have hc2 : #(A ∪ B) ≤ #I.val :=
      card_le_card (union_subset ((mem_powerset.mp hA).trans sdiff_subset) (mem_powerset.mp hB))
    have hc3 := (mem_filter.mp I.property).2
    by_cases h0 : #A ≤ k / 2
    · exact ⟨0, mem_filter.mpr ⟨mem_univ _, h0⟩⟩
    · exact ⟨1, mem_filter.mpr ⟨mem_univ _, by
        dsimp only [lbl]
        omega⟩⟩
  have hT₂_exp : ∀ f : Fin 2 → U,
      ∑ I : MK, α I * ∏ i ∈ I.val, (c₀ + (f 0).val + (f 1).val) i =
        ∑ ω ∈ idxSet, coef ω * ∏ j : Fin 2, basis j (lbl ω j) (f j) := fun f => by
    rw [sum_sigma]
    refine sum_congr rfl fun I _ => ?_
    rw [sum_sigma, show ∏ i ∈ I.val, (c₀ + (f 0).val + (f 1).val) i =
        ∏ i ∈ I.val, ((f 1).val i + ((f 0).val i + c₀ i)) from
      prod_congr rfl fun i _ => by
        simp only [Pi.add_apply]
        ring, prod_add, mul_sum]
    refine sum_congr rfl fun B _ => ?_
    rw [prod_add, mul_sum, mul_sum]
    refine sum_congr rfl fun A _ => ?_
    dsimp only [coef, basis, lbl]
    rw [Fin.prod_univ_two]
    ring
  have hsr := hasOrderSliceRankLe_of_covered_sum idxSet Mhalf coef lbl basis hcov hT₂_exp
  rwa [card_filter_card_le_eq_sum_choose, Fintype.card_fin] at hsr

/-- **Croot–Lev–Pach (2017) `(ZMod 4)^n` `3`-AP-Free Bound** (`∀ n : ℕ`). -/
theorem card_zmodFour_threeAPFree_le {n : ℕ} {A : Finset (Fin n → ZMod 4)}
    (hA : IsZModFourThreeAPFree A) :
    #A ≤ 3 * 2 ^ n * ∑ j ∈ range (n / 3 + 1), n.choose j := by
  let Ac (c : Fin n → ZMod 2) : Finset (Fin n → ZMod 2) :=
    univ.filter fun u => liftZ4Equiv n (c, u) ∈ A
  have hA_sum : #A = ∑ c : Fin n → ZMod 2, #(Ac c) := by
    simp_rw [Ac, card_filter]
    rw [← Fintype.sum_prod_type',
      Fintype.sum_equiv (liftZ4Equiv n) _ (fun x => if x ∈ A then 1 else 0) (fun _ => rfl),
      ← card_filter, filter_mem_eq_inter, univ_inter]
  let k : ℕ := (2 * n) / 3
  set C : ℕ := ∑ j ∈ range (n / 3 + 1), n.choose j
  let R : ℕ := 2 * C
  let S' : Finset (Fin n → ZMod 2) := univ.filter fun c => R < #(Ac c)
  have hS'_le : #S' ≤ ∑ j ∈ range (n - k), n.choose j := by
    by_contra hgt
    push Not at hgt
    obtain ⟨α, hP_compl, c₀, hc₀_S', hc₀_ne⟩ := exists_zmod2_lowDeg_vanishing_outside (by omega) hgt
    let T₂ (f : Fin 2 → Ac c₀) : ZMod 2 := ∑ I, α I * ∏ i ∈ I.val, (c₀ + (f 0).val + (f 1).val) i
    have hT₂_diag : ∀ f : Fin 2 → Ac c₀, T₂ f ≠ 0 ↔ ∀ i j : Fin 2, f i = f j := fun f => by
      have hoff : f 0 ≠ f 1 → T₂ f = 0 := fun h01 => hP_compl _ fun hm => by
        obtain ⟨w, hw⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le R) (mem_filter.mp hm).2)
        have hsum : liftZ4Equiv n (c₀, (f 0).val) + liftZ4Equiv n (c₀, (f 1).val) =
            2 • liftZ4Equiv n (c₀ + (f 0).val + (f 1).val, w) :=
          funext fun i => zmod4Equiv_add_eq_two_smul (c₀ i) ((f 0).val i) ((f 1).val i) (w i)
        exact h01 (Subtype.ext (congr_arg Prod.snd ((liftZ4Equiv n).injective
          (hA _ (mem_filter.mp (f 0).property).2 _ (mem_filter.mp (f 1).property).2
            _ (mem_filter.mp hw).2 hsum))))
      refine ⟨fun hne i j => by
          fin_cases i <;> fin_cases j <;>
            first | rfl | exact by_contra fun h => hne (hoff h)
                  | exact by_contra fun h => hne (hoff (Ne.symm h)),
        fun hall => by
          have hsum_c₀ : c₀ + (f 0).val + (f 1).val = c₀ := by
            rw [congr_arg Subtype.val (hall 0 1)]
            exact funext fun i => zmod2_add_self (c₀ i) ((f 1).val i)
          dsimp only [T₂]
          rwa [hsum_c₀]⟩
    have hAc_le : Fintype.card (Ac c₀) ≤ R :=
      (hasOrderSliceRankLe_diagonal_iff (ZMod 2) (by decide : 2 ≤ 2) hT₂_diag R).mp
        (by
          simpa only [R, C, show k / 2 = n / 3 by omega] using
            zmod2_multilinear_shift_sliceRank_le α c₀ (Ac c₀))
    rw [Fintype.card_coe] at hAc_le
    have := (mem_filter.mp hc₀_S').2
    omega
  have hS'_le3 : #S' ≤ C := hS'_le.trans (sum_le_sum_of_subset (range_mono (by omega)))
  have hcard_univ : #(univ : Finset (Fin n → ZMod 2)) = 2 ^ n := by
    simp only [card_univ, Fintype.card_pi, prod_const, Fintype.card_fin, ZMod.card]
  rw [hA_sum, ← sum_filter_add_sum_filter_not univ (fun c => R < #(Ac c))]
  have hpart1 : ∑ c ∈ S', #(Ac c) ≤ #S' * 2 ^ n :=
    (sum_le_sum fun c _ => (card_le_univ (Ac c)).trans_eq hcard_univ).trans_eq
      (by rw [sum_const, smul_eq_mul])
  have hpart2 : ∑ c ∈ univ.filter (fun c => ¬ R < #(Ac c)), #(Ac c) ≤ 2 ^ n * R :=
    ((sum_le_sum fun c hc => le_of_not_gt (mem_filter.mp hc).2).trans
      (sum_le_sum_of_subset (filter_subset _ _))).trans_eq
      (by rw [sum_const, hcard_univ, smul_eq_mul])
  calc (∑ c ∈ S', #(Ac c)) + ∑ c ∈ univ.filter (fun c => ¬ R < #(Ac c)), #(Ac c)
      ≤ #S' * 2 ^ n + 2 ^ n * (2 * C) := add_le_add hpart1 hpart2
    _ ≤ C * 2 ^ n + 2 ^ n * (2 * C) := add_le_add (Nat.mul_le_mul_right _ hS'_le3) le_rfl
    _ = 3 * 2 ^ n * C := by ring

/-- **Pure-`ℕ` exponential saving on `(ZMod 4)^n`:** `#A ^ 3 ≤ 27 * 54 ^ n` (`54 < 64 = 4 ^ 3`,
exact base `3 * 2^(1/3) ≈ 3.7798 < 4`). -/
theorem card_zmodFour_threeAPFree_cube_le {n : ℕ} {A : Finset (Fin n → ZMod 4)}
    (hA : IsZModFourThreeAPFree A) :
    #A ^ 3 ≤ 27 * 54 ^ n := by
  have hle := card_zmodFour_threeAPFree_le hA
  have hc : (∑ j ∈ range (n / 3 + 1), n.choose j) ^ 3 * 4 ^ n ≤ 27 ^ n := by
    simpa only [card_filter_powerset_card_le_eq_sum_choose, card_univ, Fintype.card_fin] using
      card_filter_card_le_third_pow_three_mul_four_pow_le (univ : Finset (Fin n))
  refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 4 ^ n)
  calc 4 ^ n * #A ^ 3
      ≤ 4 ^ n * (3 * 2 ^ n * ∑ j ∈ range (n / 3 + 1), n.choose j) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 3)
    _ = 27 * 8 ^ n * ((∑ j ∈ range (n / 3 + 1), n.choose j) ^ 3 * 4 ^ n) := by
          rw [mul_pow, mul_pow, pow_right_comm 2 n 3, show (2 ^ 3 : ℕ) = 8 by decide]
          ring
    _ ≤ 27 * 8 ^ n * 27 ^ n := Nat.mul_le_mul_left _ hc
    _ = 4 ^ n * (27 * 54 ^ n) := by
          have h8_27 : 8 ^ n * 27 ^ n = 4 ^ n * 54 ^ n := by
            rw [← mul_pow, ← mul_pow]
            norm_num
          calc 27 * 8 ^ n * 27 ^ n = 27 * (8 ^ n * 27 ^ n) := by ring
            _ = 27 * (4 ^ n * 54 ^ n) := by rw [h8_27]
            _ = 4 ^ n * (27 * 54 ^ n) := by ring

private def zmodFourBase2 : Finset (Fin 2 → ZMod 4) :=
  {![0, 0], ![2, 2], ![0, 1], ![2, 1], ![1, 0], ![1, 2]}

/-- **Super-`2^n` `(ZMod 4)^(2 * m)` lower bound:** `3`-AP-free sets of size
`6 ^ m > 2 ^ (2 * m)` for every `1 ≤ m`. -/
theorem exists_zmodFour_threeAPFree_six_pow (m : ℕ) :
    ∃ A : Finset (Fin (2 * m) → ZMod 4), IsZModFourThreeAPFree A ∧ #A = 6 ^ m ∧
      (1 ≤ m → 2 ^ (2 * m) < #A) := by
  have hfree : IsZModFourThreeAPFree (prodConcatPow zmodFourBase2 m) :=
    prodConcatPow_preserves IsZModFourThreeAPFree
      (fun x hx y hy _ _ _ => by rw [mem_singleton.mp hx, mem_singleton.mp hy])
      (by decide)
      (fun hX hY x hx y hy z hz hsum => by
        obtain ⟨qx, qy, qz, hxX, hxY, hyX, hyY, hzX, hzY, rfl, rfl, rfl, h1, h2⟩ :=
          prodConcatFinset_threeAP_decomp hx hy hz hsum
        rw [hX qx.1 hxX qy.1 hyX qz.1 hzX h1, hY qx.2 hxY qy.2 hyY qz.2 hzY h2]) m
  have hcard : #(prodConcatPow zmodFourBase2 m) = 6 ^ m := by
    rw [card_prodConcatPow, show #zmodFourBase2 = 6 by decide]
  refine ⟨prodConcatPow zmodFourBase2 m, hfree, hcard, fun hm => ?_⟩
  rw [hcard, pow_mul]
  exact Nat.pow_lt_pow_left (by decide : 2 ^ 2 < 6) (by omega)

end Cslib.Combinatorics.SliceRankMethod
