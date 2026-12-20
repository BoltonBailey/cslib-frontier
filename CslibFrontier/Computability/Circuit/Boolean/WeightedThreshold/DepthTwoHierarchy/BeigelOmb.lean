/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.LTF
public import CslibFrontier.Computability.Communication.PatternMatrix.Duality
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.BooleanAnalysis.MinskyPapert
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Tactic.NatDegree
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `ODD-MAX-BIT`, Discrete Lagrange Jump Lemma, and Beigel's PTF Weight Bound

Defines `ODD-MAX-BIT` (`omb`) and proves Beigel's exponential PTF dynamic-range, integer-weight,
and approximate-degree lower bounds via a noisy discrete Lagrange jump lemma on quadratic nodes
`t_k = 12 k² + 1` paired with multi-block Minsky–Papert symmetrization [Beigel1994],
[BuhrmanVereshchaginDeWolf2007], [Sherstov2007].
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Finset BitString Polynomial Cslib.Communication
open scoped BigOperators

/-! ### `ODD-MAX-BIT` (`OMB_m`) -/

/-- `ODD-MAX-BIT_m` (`OMB_m`): `true` iff the highest set bit of `z : BitString m` has even
0-based index (equivalently odd 1-based index), and `false` on the all-zero string [Beigel1994]. -/
@[expose]
def omb (m : ℕ) (z : BitString m) : Bool :=
  intLtfEval (fun i : Fin m => (-1 : ℤ) ^ i.val * (2 : ℤ) ^ i.val) 1 z

/-- Explicit characterization of `omb m z`: `omb m z = true` iff there exists an even-indexed set
bit `h` such that all bits strictly above `h` are `false`. -/
theorem omb_eq_true_iff {m : ℕ} (z : BitString m) :
    omb m z = true ↔ ∃ h : Fin m, z h = true ∧ h.val % 2 = 0 ∧ ∀ i : Fin m,
        h < i → z i = false := by
  set f : Fin m → ℤ := fun i => (-1 : ℤ) ^ i.val * (2 : ℤ) ^ i.val * ((z i).toNat : ℤ)
  rw [show (omb m z = true) ↔ 1 ≤ ∑ i : Fin m, f i from decide_eq_true_iff]
  have htop_iff {h : Fin m} (hh : z h = true) (habove : ∀ i, h < i → z i = false) :
      (1 ≤ ∑ i, f i) ↔ h.val % 2 = 0 := by
    have hpref : |∑ i : Fin m with i < h, f i| ≤ (2 : ℤ) ^ h.val - 1 :=
      (abs_sum_le_sum_abs _ _).trans <|
        (sum_le_sum (g := fun i : Fin m => (2 : ℤ) ^ i.val) fun i _ => by
          cases hzi : z i <;> simp [f, hzi, abs_mul, abs_pow]).trans <|
        (sum_image fun _ _ _ _ => Fin.ext).symm.trans_le <|
        (sum_le_sum_of_subset_of_nonneg
          (image_subset_iff.mpr fun _ hi => mem_range.mpr (mem_filter.mp hi).2)
          fun _ _ _ => by positivity).trans_eq (by simpa using geom_sum_mul (2 : ℤ) h.val)
    have hsp : ∑ i, f i = (-1 : ℤ) ^ h.val * (2 : ℤ) ^ h.val + ∑ i with i < h, f i := by
      rw [← add_sum_erase univ f (mem_univ h),
        show f h = (-1 : ℤ) ^ h.val * (2 : ℤ) ^ h.val by simp [f, hh],
        ← sum_subset (s₁ := univ.filter (· < h))
          (fun i hi => mem_erase.mpr ⟨(mem_filter.mp hi).2.ne, mem_univ _⟩) fun i hi hni => by
          simp [f, habove i (lt_of_le_of_ne
            (not_lt.mp fun hlt => hni (mem_filter.mpr ⟨mem_univ _, hlt⟩))
            (mem_erase.mp hi).1.symm)]]
    have := abs_le.mp hpref
    rcases Nat.mod_two_eq_zero_or_one h.val with hm | hm
    · simp only [Even.neg_one_pow (Nat.even_iff.mpr hm), one_mul] at hsp; omega
    · simp only [Odd.neg_one_pow (Nat.odd_iff.mpr hm), neg_one_mul] at hsp; omega
  refine ⟨fun hS => ?_, fun ⟨_, hh, hev, hab⟩ => (htop_iff hh hab).mpr hev⟩
  let S := univ.filter fun i : Fin m => z i = true
  have hne : S.Nonempty := by_contra fun hemp => by
    rw [sum_eq_zero fun i _ => by
      simp [f, Bool.eq_false_iff.mpr fun hzi => hemp ⟨i, mem_filter.mpr ⟨mem_univ _, hzi⟩⟩]] at hS
    omega
  have habove i (hi : S.max' hne < i) : z i = false := Bool.eq_false_iff.mpr fun hzi =>
    not_le.mpr hi (le_max' S i (mem_filter.mpr ⟨mem_univ i, hzi⟩))
  exact ⟨S.max' hne, (mem_filter.mp (max'_mem S hne)).2,
    (htop_iff (mem_filter.mp (max'_mem S hne)).2 habove).mp hS, habove⟩

/-- `omb m 0 = false` (all-zero input). -/
@[simp]
theorem omb_zero (m : ℕ) : omb m (0 : BitString m) = false := by
  simp [omb, intLtfEval]

/-! ### Discrete Lagrange Jump Lemma on Quadratic Nodes `t_k = 12 * k^2 + 1` -/

private theorem sum_Icc_div_sq_le (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∑ j ∈ Finset.Icc 1 d, 1 / (c * (j : ℝ) ^ 2) ≤ 2 / c := by
  simp_rw [one_div, mul_inv, ← mul_sum, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    ((Finset.ext fun _ => by simp only [mem_Icc, mem_Ioo]; omega : Icc 1 d = Ioo 0 (d + 1)) ▸
      (sum_Ioo_inv_sq_le (α := ℝ) 0 (d + 1)).trans_eq (by norm_num)) (by positivity)

private theorem prod_sq_div_abs_sub_sq_le_two {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    ∏ j ∈ (Finset.Icc 1 d).erase k, ((j : ℝ) ^ 2 / |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) ≤ 2 := by
  refine le_of_mul_le_mul_left (a := (1 / 2 : ℝ)) ?_ (by norm_num)
  rw [one_div_mul_cancel two_ne_zero,
    show ∏ j ∈ (Icc 1 d).erase k, ((j : ℝ) ^ 2 / |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) =
        (∏ j ∈ (Icc 1 d).erase k, ((j : ℝ) / |(k : ℝ) - j|)) *
          ∏ j ∈ (Icc 1 d).erase k, ((j : ℝ) / ((k : ℝ) + j)) from
      (prod_congr rfl fun j _ => by
        rw [show (k : ℝ) ^ 2 - (j : ℝ) ^ 2 = ((k : ℝ) - j) * ((k : ℝ) + j) by ring,
          sq (j : ℝ), abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + j),
          ← div_mul_div_comm]).trans prod_mul_distrib,
    mul_left_comm, (eq_div_iff (by positivity : (k : ℝ) + k ≠ 0)).mpr
      (by ring : (1 / 2 : ℝ) * ((k : ℝ) + k) = k),
    mul_prod_erase _ (fun j : ℕ => (j : ℝ) / ((k : ℝ) + j)) (mem_Icc.mpr ⟨hk1, hkd⟩),
    show (Icc 1 d).erase k = Ico 1 k ∪ Ico (k + 1) (d + 1) from by
      rw [← Ico_add_one_right_eq_Icc, ← Ico_union_Ico_eq_Ico hk1 (by omega : k ≤ d + 1),
        ← insert_Ico_add_one_left_eq_Ico (Nat.lt_succ_of_le hkd), union_insert,
        erase_insert (by simp only [mem_union, mem_Ico]; omega)],
    prod_union (disjoint_left.mpr fun _ h1 h2 => by simp only [mem_Ico] at h1 h2; omega),
    show ∏ j ∈ Ico 1 k, ((j : ℝ) / |(k : ℝ) - j|) = 1 from (prod_div_distrib ..).trans <|
      (congrArg (_ / ·) <| (prod_congr rfl fun j hj => by
        rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (mem_Ico.mp hj).2.le)),
          ← Nat.cast_sub (mem_Ico.mp hj).2.le]).trans <|
        (prod_Ico_reflect (fun x : ℕ => (x : ℝ)) 1 (m := k) (n := k) (by omega)).trans <|
          by rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel]).trans <|
      div_self (prod_ne_zero_iff.mpr fun j hj => (Nat.cast_pos.mpr (mem_Ico.mp hj).1).ne'),
    one_mul, ← Ico_add_one_right_eq_Icc,
    ← prod_Ico_consecutive (fun j : ℕ => (j : ℝ) / ((k : ℝ) + j))
      (by omega : 1 ≤ d - k + 1) (by omega),
    show k + 1 = 1 + k by omega, show d + 1 = d - k + 1 + k by omega,
    ← prod_Ico_add (fun j : ℕ => (j : ℝ) / |(k : ℝ) - j|) 1 (d - k + 1) k,
    ← mul_assoc, ← prod_mul_distrib, prod_eq_one fun i hi => by
      have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (mem_Ico.mp hi).1
      rw [Nat.cast_add, sub_add_cancel_left, abs_neg, abs_of_nonneg hi_pos.le,
        div_mul_div_comm, mul_comm ((k : ℝ) + i), div_self (by positivity)], one_mul]
  exact prod_le_one₀ (fun _ _ => by positivity) fun j _ =>
    div_le_one_of_le₀ (by linarith) (by positivity)

private theorem lagrange_basis_eval_zero (s : Finset ℕ) (v : ℕ → ℝ) (k : ℕ) :
    (Lagrange.basis s v k).eval 0 = ∏ j ∈ s.erase k, (-v j) / (v k - v j) := by
  simp [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, div_eq_mul_inv, mul_comm]

private theorem range_succ_erase_zero (d : ℕ) :
    (Finset.range (d + 1)).erase 0 = Finset.Icc 1 d :=
  (congrArg (·.erase 0)
    ((range_eq_Ico (d + 1)).trans (insert_Ico_add_one_left_eq_Ico (Nat.succ_pos d)).symm)).trans <|
    (erase_insert (by simp)).trans (Ico_add_one_right_eq_Icc 1 d)

private theorem sum_abs_lagrange_basis_quad_eval_zero_le (d : ℕ) :
    ∑ k ∈ Finset.Icc 1 d,
      |(Lagrange.basis (Finset.range (d + 1)) (fun j => 12 * (j : ℝ) ^ 2 + 1) k).eval 0| ≤
        1 / 2 := by
  set v : ℕ → ℝ := fun j => 12 * (j : ℝ) ^ 2 + 1
  refine (sum_le_sum (g := fun k : ℕ => 1 / (4 * (k : ℝ) ^ 2)) fun k hk => ?_).trans
    (by linarith [sum_Icc_div_sq_le d (c := 4) (by norm_num)])
  have ⟨hk1, hkd⟩ := mem_Icc.mp hk
  rw [lagrange_basis_eval_zero, abs_prod, ← mul_prod_erase _ _
    (mem_erase.mpr ⟨(by omega : (0 : ℕ) ≠ k), mem_range.mpr (by omega)⟩),
    erase_right_comm, range_succ_erase_zero,
    show |(-v 0) / (v k - v 0)| = 1 / (12 * (k : ℝ) ^ 2) by simp [v, abs_div],
    show ∏ j ∈ (Icc 1 d).erase k, |(-v j) / (v k - v j)| =
        (∏ j ∈ (Icc 1 d).erase k, (1 + 1 / (12 * (j : ℝ) ^ 2))) *
          ∏ j ∈ (Icc 1 d).erase k, ((j : ℝ) ^ 2 / |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) from
      (prod_congr rfl fun j hj => by
        have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (mem_Icc.mp (mem_erase.mp hj).2).1
        rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < v j),
          show v k - v j = 12 * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2) by dsimp only [v]; ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12),
          show v j = (1 + 1 / (12 * (j : ℝ) ^ 2)) * (12 * (j : ℝ) ^ 2) by
            rw [add_mul, one_mul, one_div_mul_cancel (by positivity)],
          mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (12 : ℝ) ≠ 0)]).trans prod_mul_distrib]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul
    ((prod_le_prod_of_subset_of_one_le₀ (erase_subset _ _) (fun _ _ => by positivity)
      fun _ _ _ => le_add_of_nonneg_right (by positivity)).trans <|
      (Real.prod_one_add_le_exp_sum _ fun _ => by positivity).trans <|
        ((Real.exp_le_exp (y := (1 / 6 : ℝ))).mpr
          (by linarith [sum_Icc_div_sq_le d (c := 12) (by norm_num)])).trans <|
          (Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans
            (by norm_num : _ ≤ (3 / 2 : ℝ)))
    (prod_sq_div_abs_sub_sq_le_two hk1 hkd) (prod_nonneg fun _ _ => by positivity) (by norm_num))
    (by positivity)).trans_eq (by ring)

private theorem discrete_lagrange_jump_noisy {d : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ d)
    {A ε : ℝ} (h0 : q.eval 0 ≤ -A)
    (hpos : ∀ t : ℕ, 1 ≤ t → t ≤ 12 * d ^ 2 + 1 → -ε ≤ q.eval (t : ℝ)) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 12 * d ^ 2 + 1 ∧ 2 * A - 3 * ε ≤ q.eval (t : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact ⟨1, le_rfl, by omega, by
      have h1 := hpos 1 le_rfl (by omega)
      rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq), eval_C] at h0 h1 ⊢
      linarith⟩
  let q' : ℝ[X] := q + Polynomial.C ε
  let v : ℕ → ℝ := fun k => 12 * (k : ℝ) ^ 2 + 1
  have hv_cast (k : ℕ) : ((12 * k ^ 2 + 1 : ℕ) : ℝ) = v k := by simp [v]
  have hq'_nn {k : ℕ} (hk : k ≤ d) : 0 ≤ q'.eval (v k) := by
    simp only [q', Polynomial.eval_add, Polynomial.eval_C]
    linarith [hv_cast k ▸ hpos (12 * k ^ 2 + 1) (by omega) (by gcongr)]
  obtain ⟨kstar, hkstar_mem, hkstar_max⟩ := exists_max_image
    (Icc 1 d) (fun k => q'.eval (v k)) ⟨1, mem_Icc.mpr ⟨le_rfl, hd_pos⟩⟩
  have hsplit := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate (v := v) (s := range (d + 1))
    (fun a _ b _ hab => Nat.cast_injective (R := ℝ)
      ((sq_eq_sq₀ (Nat.cast_nonneg a) (Nat.cast_nonneg b)).mp (by dsimp only [v] at hab; linarith)))
    (degree_le_natDegree.trans_lt <| (WithBot.coe_lt_coe.mpr
      (Nat.lt_succ_of_le ((natDegree_add_le q (C ε)).trans (max_le hq (by simp))))).trans_eq
        (congrArg Nat.cast (card_range (d + 1)).symm)))
  rw [Lagrange.interpolate_apply, ← Polynomial.coe_evalRingHom, map_sum,
    ← add_sum_erase _ _ (mem_range.mpr (Nat.succ_pos d)), range_succ_erase_zero] at hsplit
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] at hsplit
  have habs : |∑ k ∈ Icc 1 d, q'.eval (v k) * (Lagrange.basis (range (d + 1)) v k).eval 0| ≤
      (1 / 2 : ℝ) * q'.eval (v kstar) :=
    (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun k hk => by
      rw [abs_mul, abs_of_nonneg (hq'_nn (mem_Icc.mp hk).2)]
      exact mul_le_mul_of_nonneg_right (hkstar_max k hk) (abs_nonneg _)).trans <|
      (mul_sum ..).symm.trans_le <| (mul_le_mul_of_nonneg_left
        (sum_abs_lagrange_basis_quad_eval_zero_le d)
        (hq'_nn (mem_Icc.mp hkstar_mem).2)).trans_eq (mul_comm _ _)
  refine ⟨12 * kstar ^ 2 + 1, by omega, by have := (mem_Icc.mp hkstar_mem).2; gcongr, ?_⟩
  rw [hv_cast]
  have h0_nn : 0 ≤ q'.eval (v 0) * (Lagrange.basis (range (d + 1)) v 0).eval 0 :=
    mul_nonneg (hq'_nn (Nat.zero_le d)) <| (lagrange_basis_eval_zero ..).symm ▸
      prod_nonneg fun j _ => div_nonneg_of_nonpos (neg_nonpos.mpr (by positivity))
        (by simp only [v, Nat.cast_zero]; linarith [sq_nonneg (j : ℝ)])
  simp only [q', eval_add, eval_C] at hsplit habs h0_nn; linarith [(abs_le.mp habs).1]

/-! ### Multi-block `OMB` Embedding and Coordinate-Slice Polynomials -/

private def ombBlockIdx {r s m : ℕ} (hm : 2 * r * s ≤ m) (j : Fin r) (t : Fin s) : Fin m :=
  ⟨2 * (j.val * s + t.val) + j.val % 2, by
    have hmul := Nat.mul_le_mul_right s j.isLt
    have := t.isLt
    have : 2 * (r * s) = 2 * r * s := by ring
    simp only [Nat.succ_mul] at hmul; omega⟩

private def ombBlockEmbed {r s m : ℕ} (hs : 0 < s) (x : BitString (r * s)) : BitString m :=
  fun i =>
    let j := i.val / 2 / s
    let t := i.val / 2 % s
    if h : j < r ∧ i.val % 2 = j % 2 then
      x (finProdFinEquiv (⟨j, h.1⟩, ⟨t, Nat.mod_lt _ hs⟩))
    else false

private theorem ombBlockIdx_mod_two {r s m : ℕ} (hm : 2 * r * s ≤ m) (j : Fin r) (t : Fin s) :
    (ombBlockIdx hm j t).val % 2 = j.val % 2 := by
  dsimp only [ombBlockIdx]; omega

private theorem ombBlockEmbed_apply {r s m : ℕ} (hs : 0 < s) (hm : 2 * r * s ≤ m)
    (x : BitString (r * s)) (j : Fin r) (t : Fin s) :
    ombBlockEmbed hs x (ombBlockIdx hm j t) = x (finProdFinEquiv (j, t)) := by
  have hd2 : (ombBlockIdx hm j t).val / 2 = j.val * s + t.val := by dsimp only [ombBlockIdx]; omega
  have hj : (ombBlockIdx hm j t).val / 2 / s = j.val := by
    rw [hd2, mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt t.isLt, add_zero]
  have ht : (ombBlockIdx hm j t).val / 2 % s = t.val := by
    rw [hd2, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
  dsimp only [ombBlockEmbed]
  split_ifs with hcond
  · exact congrArg (fun u => x (finProdFinEquiv u)) (Prod.ext (Fin.ext hj) (Fin.ext ht))
  · exact absurd ⟨hj ▸ j.isLt, (ombBlockIdx_mod_two hm j t).trans (hj ▸ rfl)⟩ hcond

private theorem omb_ombBlockEmbed_of_mem_blockLayer {r s m : ℕ} (hs : 0 < s) (hm : 2 * r * s ≤ m)
    {k : Fin r → ℕ} {j : Fin r} (hj_pos : 1 ≤ k j) (habove : ∀ j' : Fin r, j < j' → k j' = 0)
    {x : BitString (r * s)} (hx : x ∈ blockLayer s r k) :
    omb m (ombBlockEmbed hs x) = decide (j.val % 2 = 0) := by
  let S := univ.filter fun t : Fin s => x (finProdFinEquiv (j, t)) = true
  have hne_j : S.Nonempty :=
    card_pos.mp ((Nat.zero_lt_one.trans_le hj_pos).trans_eq ((mem_filter.mp hx).2 j).symm)
  let t_max : Fin s := S.max' hne_j
  have htop_true : ombBlockEmbed hs x (ombBlockIdx hm j t_max) = true :=
    (ombBlockEmbed_apply hs hm x j t_max).trans (mem_filter.mp (max'_mem S hne_j)).2
  have htop_above (i : Fin m) (hi : ombBlockIdx hm j t_max < i) :
      ombBlockEmbed hs x i = false := by
    by_contra hne
    simp only [Bool.not_eq_false, ombBlockEmbed] at hne
    split_ifs at hne with hcond
    let u1 : Fin r := ⟨i.val / 2 / s, hcond.1⟩
    let u2 : Fin s := ⟨i.val / 2 % s, Nat.mod_lt _ hs⟩
    have hdm : u1.val * s + u2.val = i.val / 2 := mul_comm s u1.val ▸ Nat.div_add_mod (i.val / 2) s
    have hi_mod : i.val % 2 = u1.val % 2 := hcond.2
    have hu1_le : u1 ≤ j := le_of_not_gt fun hgt =>
      Nat.ne_of_gt (card_pos.mpr ⟨u2, mem_filter.mpr ⟨mem_univ _, hne⟩⟩)
        (((mem_filter.mp hx).2 u1).trans (habove u1 hgt))
    simp only [Fin.lt_def, ombBlockIdx] at hi
    rcases eq_or_lt_of_le hu1_le with rfl | hlt
    · have := le_max' S u2 (mem_filter.mpr ⟨mem_univ _, hne⟩)
      omega
    · have := u2.isLt
      have hmul := Nat.mul_le_mul_right s hlt
      simp only [Nat.succ_mul] at hmul; omega
  rw [Bool.eq_iff_iff, omb_eq_true_iff, decide_eq_true_iff]
  refine ⟨fun ⟨h', hh', hev, hab⟩ => ombBlockIdx_mod_two hm j t_max ▸ (le_antisymm
      (not_lt.mp fun hgt => Bool.false_ne_true ((htop_above _ hgt).symm.trans hh'))
      (not_lt.mp fun hlt => Bool.false_ne_true ((hab _ hlt).symm.trans htop_true))) ▸ hev,
    fun hev => ⟨ombBlockIdx hm j t_max, htop_true,
      (ombBlockIdx_mod_two hm j t_max).trans hev, htop_above⟩⟩

private noncomputable def mvPolyCoordSlice {r : ℕ} (Q : MvPolynomial (Fin r) ℝ)
    (k : Fin r → ℕ) (jt : Fin r) (c : ℝ) : ℝ[X] :=
  Polynomial.C c *
    MvPolynomial.aeval (fun a => if a = jt then Polynomial.X else Polynomial.C (k a : ℝ)) Q

private theorem natDegree_mvPolyCoordSlice_le {r d : ℕ} {Q : MvPolynomial (Fin r) ℝ}
    (hQ : Q.totalDegree ≤ d) (k : Fin r → ℕ) (jt : Fin r) (c : ℝ) :
    (mvPolyCoordSlice Q k jt c).natDegree ≤ d := by
  rw [mvPolyCoordSlice, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  nat_degree [Polynomial.algebraMap_eq]
  refine (sum_le_sum fun a _ => Nat.mul_le_mul_left _ (by split_ifs <;> nat_degree :
    (if a = jt then Polynomial.X else Polynomial.C (k a : ℝ)).natDegree ≤ 1)).trans ?_
  simpa only [mul_one, ← Finsupp.sum_fintype _ (fun _ n => n) fun _ => rfl] using
    (le_sup (f := fun e' : Fin r →₀ ℕ => e'.sum fun _ n => n) ‹_›).trans hQ

private theorem eval_mvPolyCoordSlice {r : ℕ} (Q : MvPolynomial (Fin r) ℝ)
    (k : Fin r → ℕ) (jt : Fin r) (c x : ℝ) :
    (mvPolyCoordSlice Q k jt c).eval x =
      c * MvPolynomial.eval (Function.update (fun a => (k a : ℝ)) jt x) Q := by
  simp only [mvPolyCoordSlice, Polynomial.eval_mul, Polynomial.eval_C, MvPolynomial.aeval_def]
  rw [← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left,
    show (Polynomial.evalRingHom x).comp (algebraMap ℝ ℝ[X]) = RingHom.id ℝ from
      RingHom.ext fun _ => Polynomial.eval_C]
  exact congrArg (c * MvPolynomial.eval · Q) (funext fun a => by by_cases h : a = jt <;> simp [h])

private theorem exists_beigel_jump_point {r d : ℕ} {Q : MvPolynomial (Fin r) ℝ}
    (hQdeg : Q.totalDegree ≤ d) {A₀ ε : ℝ}
    (hQ_zero : A₀ ≤ MvPolynomial.eval (fun _ : Fin r => (0 : ℝ)) Q)
    (hQ_sign : ∀ {k : Fin r → ℕ} {j : Fin r}, (∀ a, k a ≤ 12 * d ^ 2 + 1) → 1 ≤ k j →
      (∀ j' : Fin r, j < j' → k j' = 0) →
      -ε ≤ (-1 : ℝ) ^ (j.val + 1) * MvPolynomial.eval (fun a => (k a : ℝ)) Q) :
    ∀ t : ℕ, t ≤ r →
      ∃ k : Fin r → ℕ, (∀ j, k j ≤ 12 * d ^ 2 + 1) ∧ (∀ j : Fin r, t ≤ j.val → k j = 0) ∧
        (2 : ℝ) ^ t * (A₀ - 3 * ε) + 3 * ε ≤
          (-1 : ℝ) ^ t * MvPolynomial.eval (fun a => (k a : ℝ)) Q := fun t => by
  induction t with
  | zero =>
    exact fun _ => ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ _ => rfl,
      by simpa only [pow_zero, one_mul, sub_add_cancel, Nat.cast_zero] using hQ_zero⟩
  | succ t ih =>
    intro ht
    obtain ⟨k, hk_le, hk_hi, hk_val⟩ := ih (by omega)
    let jt : Fin r := ⟨t, by omega⟩
    let q := mvPolyCoordSlice Q k jt ((-1 : ℝ) ^ (t + 1))
    have heval (u : ℕ) : q.eval (u : ℝ) =
        (-1 : ℝ) ^ (t + 1) * MvPolynomial.eval (fun a => (Function.update k jt u a : ℝ)) Q :=
      (eval_mvPolyCoordSlice ..).trans <| congrArg (_ * MvPolynomial.eval · Q)
        (funext fun a => by by_cases h : a = jt <;> simp [h])
    have hupd_le u (hus : u ≤ 12 * d ^ 2 + 1) a : Function.update k jt u a ≤ 12 * d ^ 2 + 1 := by
      by_cases h : a = jt <;> simp [h, hus, hk_le]
    have hupd_hi u (j' : Fin r) (hj' : jt < j') : Function.update k jt u j' = 0 :=
      (Function.update_of_ne hj'.ne' u k).trans (hk_hi j' hj'.le)
    obtain ⟨u, -, hus, hqu⟩ := discrete_lagrange_jump_noisy
      (A := (2 : ℝ) ^ t * (A₀ - 3 * ε) + 3 * ε) (natDegree_mvPolyCoordSlice_le hQdeg k jt _)
      (by linarith [(show q.eval 0 = -((-1 : ℝ) ^ t * MvPolynomial.eval (fun a => (k a : ℝ)) Q) by
        rw [← Nat.cast_zero, heval 0, ← hk_hi jt le_rfl, Function.update_eq_self, pow_succ,
          mul_neg_one, neg_mul])])
      (fun u hu1 hus => heval u ▸ hQ_sign (j := jt) (hupd_le u hus)
        (by simpa only [Function.update_self] using hu1) (hupd_hi u))
    exact ⟨Function.update k jt u, hupd_le u hus, hupd_hi u, by
      rw [pow_succ']
      linarith [heval u ▸ hqu]⟩

/-! ### Beigel's PTF Dynamic-Range, Integer-Weight, and Inapproximability Bounds -/

/-- **Noisy Beigel polynomial bound on `OMB_m`** (generalizing [Beigel1994]): if `p` has degree
`≤ d` on `BitString m`, `|p z| ≤ M` everywhere, `-ε ≤ signVal (omb m z) * p z` everywhere
(`0 ≤ ε`), and `A₀ ≤ p 0`, then for every `r` with `2 * r * (12 * d ^ 2 + 1) ≤ m`,
`(2 : ℝ) ^ r * (A₀ - 3 * ε) ≤ M`. -/
theorem beigel_omb_noisy_bound {m d r : ℕ} {p : BitString m → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin m) d) {M A₀ ε : ℝ} (hε : 0 ≤ ε)
    (hM : ∀ z : BitString m, |p z| ≤ M)
    (hsign : ∀ z : BitString m, -ε ≤ signVal (omb m z) * p z)
    (h0 : A₀ ≤ p 0)
    (hm : 2 * r * (12 * d ^ 2 + 1) ≤ m) :
    (2 : ℝ) ^ r * (A₀ - 3 * ε) ≤ M := by
  set s : ℕ := 12 * d ^ 2 + 1
  have hs_pos : 0 < s := by positivity
  obtain ⟨Q, hQdeg, hQeval⟩ := exists_mvPoly_totalDegree_le_eval_eq_multiLayerAverage
    (w := s) (s := r) (comp_mem_lowDegree (φ := ombBlockEmbed hs_pos) (fun i => by
      dsimp only [ombBlockEmbed]
      split_ifs
      · exact bitVal_mem_lowDegree _
      · simpa only [bitVal_false] using const_mem_lowDegree 1 (0 : ℝ)) hp)
  obtain ⟨k, hk_le, -, hk_val⟩ := exists_beigel_jump_point hQdeg
    (by
      have huniq : blockLayer s r (fun _ => 0) = {0} := eq_singleton_iff_unique_mem.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, fun _ =>
            card_eq_zero.mpr (filter_eq_empty_iff.mpr fun _ _ => Bool.false_ne_true)⟩,
          fun x hx => funext fun u => let ⟨⟨j, t⟩, hjt⟩ := finProdFinEquiv.surjective u
            Bool.eq_false_iff.mpr fun h => Nat.ne_of_gt
              (card_pos.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, by simpa only [hjt] using h⟩⟩)
              ((mem_filter.mp hx).2 j)⟩
      exact (by simpa only [Nat.cast_zero, multiLayerAverage, huniq, expect_singleton,
          show (ombBlockEmbed hs_pos (0 : BitString (r * s)) : BitString m) = 0 from
            funext fun _ => by simp [ombBlockEmbed]] using
          hQeval (fun _ => 0) fun _ => Nat.zero_le s :
        MvPolynomial.eval (fun _ : Fin r => (0 : ℝ)) Q = p 0).symm ▸ h0)
    (fun {k j} hk hj_pos habove => by
      rw [hQeval k hk, multiLayerAverage, mul_expect,
        show (-1 : ℝ) ^ (j.val + 1) = signVal (decide (j.val % 2 = 0)) by
          rcases Nat.even_or_odd' j.val with ⟨c, h | h⟩ <;> simp [h, pow_add, pow_mul]]
      exact le_expect (blockLayer_nonempty hk) fun x hx =>
        omb_ombBlockEmbed_of_mem_blockLayer hs_pos hm hj_pos habove hx ▸ hsign _) r le_rfl
  linarith [show (-1 : ℝ) ^ r * MvPolynomial.eval (fun a => (k a : ℝ)) Q ≤ M from
    (le_abs_self _).trans <| by
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hQeval k hk_le,
        multiLayerAverage] using
        abs_le.mpr ⟨le_expect (blockLayer_nonempty hk_le) fun _ _ => (abs_le.mp (hM _)).1,
          expect_le (blockLayer_nonempty hk_le) fun _ _ => (abs_le.mp (hM _)).2⟩]

private theorem two_mul_div_omb_le (m d : ℕ) :
    2 * (m / (24 * d ^ 2 + 2)) * (12 * d ^ 2 + 1) ≤ m :=
  (show _ = (24 * d ^ 2 + 2) * (m / (24 * d ^ 2 + 2)) by ring).trans_le (Nat.mul_div_le m _)

/-- **Beigel's (*Computational Complexity* 1994; conf. SCT 1992) PTF dynamic-range lower bound on
`OMB_m`** [Beigel1994]: every degree-`d` real polynomial `p` sign-representing `omb m` with unit
margin (`1 ≤ signVal (omb m z) * p z`) and range `|p z| ≤ M` satisfies
`2 ^ (m / (24 * d ^ 2 + 2)) ≤ M`. -/
theorem beigel_omb_ptf_range_ge {m d : ℕ} {p : BitString m → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin m) d) {M : ℝ}
    (hM : ∀ z : BitString m, |p z| ≤ M)
    (hsign : ∀ z : BitString m, 1 ≤ signVal (omb m z) * p z) :
    (2 : ℝ) ^ (m / (24 * d ^ 2 + 2)) ≤ M := by
  simpa only [mul_zero, sub_zero, mul_one] using
    beigel_omb_noisy_bound hp (le_rfl : (0 : ℝ) ≤ 0) hM (fun z => by linarith [hsign z])
      (show (1 : ℝ) ≤ p 0 by simpa using hsign 0) (two_mul_div_omb_le m d)

/-- **Beigel's (*Computational Complexity* 1994; conf. SCT 1992) integer PTF weight lower bound on
`OMB_m`** [Beigel1994]: any degree-`d` integer-coefficient polynomial threshold function
`∑_{|S| ≤ d} c S * monomial S` computing `omb m` with margin `≥ 1` has `ℓ₁` coefficient weight at
least `2 ^ (m / (24 * d ^ 2 + 2))`. -/
theorem beigel_omb_ptf_weight_ge {m d : ℕ} (c : Finset (Fin m) → ℤ)
    (hsign : ∀ z : BitString m,
      1 ≤ signVal (omb m z) * ∑ S : Finset (Fin m) with #S ≤ d, (c S : ℝ) * monomial ℝ S z) :
    2 ^ (m / (24 * d ^ 2 + 2)) ≤ ∑ S : Finset (Fin m) with #S ≤ d, (c S).natAbs := by
  exact_mod_cast beigel_omb_ptf_range_ge
    ((show (fun z => ∑ S : Finset (Fin m) with #S ≤ d, (c S : ℝ) * monomial ℝ S z) =
        ∑ S : Finset (Fin m) with #S ≤ d, (c S : ℝ) • monomial ℝ S from
      funext fun z => by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]) ▸
      sum_mem_lowDegree _ fun S hS =>
        Submodule.smul_mem _ _ (monomial_mem_lowDegree (mem_filter.mp hS).2))
    (M := ((∑ S : Finset (Fin m) with #S ≤ d, (c S).natAbs : ℕ) : ℝ)) (fun z =>
      (abs_sum_le_sum_abs _ _).trans <| (Nat.cast_sum (R := ℝ) ..).symm ▸ sum_le_sum fun S _ => by
        rw [abs_mul, monomial_apply, Nat.cast_natAbs, Int.cast_abs]
        split_ifs <;> simp [abs_nonneg]) hsign

/-- **Inapproximability of `OMB_m` in degree `d`** [Beigel1994], [BuhrmanVereshchaginDeWolf2007],
[Sherstov2007]: if `0 < δ` and `2 / δ < 2 ^ (m / (24 * d ^ 2 + 2))`, then `omb m` cannot be
`(1 - δ)`-approximated in `ℓ^∞` by any degree-`d` real polynomial. -/
theorem not_isApproxByDegree_omb {m d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hgt : 2 / δ < (2 : ℝ) ^ (m / (24 * d ^ 2 + 2))) :
    ¬ IsApproxByDegree d (1 - δ) (omb m) := by
  rintro ⟨q, hqdeg, hqerr⟩
  have hmargin (z : BitString m) : δ ≤ signVal (omb m z) * q z := by
    linarith [mul_sub (signVal (omb m z)) (signVal (omb m z)) (q z), signVal_mul_self (omb m z),
      (le_abs_self (signVal (omb m z) * (signVal (omb m z) - q z))).trans <|
        by simpa only [abs_mul, abs_signVal, one_mul] using hqerr z]
  linarith [beigel_omb_noisy_bound hqdeg (M := 2) (le_rfl : (0 : ℝ) ≤ 0)
    (fun z => by linarith [abs_sub_abs_le_abs_sub (q z) (signVal (omb m z)),
      abs_sub_comm (q z) (signVal (omb m z)), abs_signVal (omb m z), hqerr z])
    (fun z => by linarith [hmargin z]) (by simpa using hmargin 0) (two_mul_div_omb_le m d),
    (div_lt_iff₀ hδ).mp hgt]

end Cslib.Circuits.Boolean.WeightedThreshold
