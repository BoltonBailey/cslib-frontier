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
import Mathlib.Tactic.FieldSimp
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
  unfold omb intLtfEval
  rw [decide_eq_true_iff]
  set f : Fin m → ℤ := fun i => (-1 : ℤ) ^ i.val * (2 : ℤ) ^ i.val * ((z i).toNat : ℤ)
  have hpref (h : Fin m) : |∑ i : Fin m with i < h, f i| ≤ (2 : ℤ) ^ h.val - 1 := by
    have himg : (univ.filter fun i : Fin m => i < h).image Fin.val = Finset.range h.val := by
      ext k
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
      exact ⟨fun ⟨i, hi, hik⟩ => hik ▸ hi, fun hk => ⟨⟨k, lt_trans hk h.isLt⟩, hk, rfl⟩⟩
    calc |∑ i : Fin m with i < h, f i|
        ≤ ∑ i : Fin m with i < h, |f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m with i < h, (2 : ℤ) ^ i.val := sum_le_sum fun i _ => by
          cases hzi : z i <;> simp [f, hzi, abs_mul, abs_pow]
      _ = ∑ k ∈ Finset.range h.val, (2 : ℤ) ^ k := by
          rw [← himg, Finset.sum_image fun _ _ _ _ heq => Fin.ext heq]
      _ = (2 : ℤ) ^ h.val - 1 := by simpa using geom_sum_mul (2 : ℤ) h.val
  have htop_iff (h : Fin m) (hh : z h = true) (habove : ∀ i : Fin m, h < i → z i = false) :
      (1 ≤ ∑ i : Fin m, f i) ↔ h.val % 2 = 0 := by
    have hsp : (∑ i : Fin m, f i) = f h + ∑ i : Fin m with i < h, f i := by
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => i < h), add_comm]
      congr 1
      exact Finset.sum_eq_single h
        (fun i hi hne => by
          simp [f, habove i (lt_of_le_of_ne (not_lt.mp (mem_filter.mp hi).2) hne.symm)])
        (fun hnot => (hnot (mem_filter.mpr ⟨mem_univ h, lt_irrefl h⟩)).elim)
    have habs := abs_le.mp (hpref h)
    rcases Nat.mod_two_eq_zero_or_one h.val with he | ho
    · rw [show f h = (2 : ℤ) ^ h.val by
        simp [f, hh, Even.neg_one_pow (Nat.even_iff.mpr he)]] at hsp
      omega
    · rw [show f h = -((2 : ℤ) ^ h.val) by
        simp [f, hh, Odd.neg_one_pow (Nat.odd_iff.mpr ho)]] at hsp
      omega
  refine ⟨fun hS => ?_, fun ⟨h, hh, heven, habove⟩ => (htop_iff h hh habove).mpr heven⟩
  set ones : Finset (Fin m) := univ.filter fun i => z i = true
  have hne : ones.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    have : ∑ i : Fin m, f i = 0 := sum_eq_zero fun i _ => by
      simp [f, Bool.eq_false_iff.mpr (hemp (mem_univ i))]
    change 1 ≤ ∑ i : Fin m, f i at hS
    omega
  let h := ones.max' hne
  have hh : z h = true := (mem_filter.mp (Finset.max'_mem ones hne)).2
  have habove (i : Fin m) (hi : h < i) : z i = false := Bool.eq_false_iff.mpr fun hzi =>
    not_le.mpr hi (Finset.le_max' ones i (mem_filter.mpr ⟨mem_univ i, hzi⟩))
  exact ⟨h, hh, (htop_iff h hh habove).mp hS, habove⟩

/-- `omb m 0 = false` (all-zero input). -/
@[simp]
theorem omb_zero (m : ℕ) : omb m (0 : BitString m) = false := by
  unfold omb intLtfEval
  have h0 : ∀ i : Fin m, (0 : BitString m) i = false := fun _ => rfl
  simp only [h0, Bool.toNat_false, Nat.cast_zero, mul_zero, sum_const_zero]
  decide

/-! ### Discrete Lagrange Jump Lemma on Quadratic Nodes `t_k = 12 * k^2 + 1` -/

private theorem sum_Icc_inv_sq_le (d : ℕ) :
    ∑ j ∈ Finset.Icc 1 d, ((j : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have hI : Finset.Icc 1 d = Finset.Ioo 0 (d + 1) := by
    ext x
    simp only [mem_Icc, mem_Ioo]
    omega
  rw [hI]
  exact (sum_Ioo_inv_sq_le (α := ℝ) 0 (d + 1)).trans_eq (by norm_num)

private theorem prod_sq_div_abs_sub_sq_le_two {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    ∏ j ∈ (Finset.Icc 1 d).erase k, ((j : ℝ) ^ 2 / |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) ≤ 2 := by
  have hk_mem : k ∈ Finset.Icc 1 d := mem_Icc.mpr ⟨hk1, hkd⟩
  have hdiff : ∏ j ∈ (Finset.Icc 1 d).erase k, |(k : ℝ) - (j : ℝ)| =
      ((k - 1).factorial : ℝ) * ((d - k).factorial : ℝ) := by
    have hsplit : (Finset.Icc 1 d).erase k =
        Finset.Ico 1 k ∪ Finset.Ico (1 + k) (d - k + 1 + k) := by
      ext j
      simp only [mem_erase, mem_Icc, mem_union, mem_Ico]
      omega
    have hdisj : Disjoint (Finset.Ico 1 k) (Finset.Ico (1 + k) (d - k + 1 + k)) :=
      Finset.disjoint_left.mpr fun j h1 h2 => by
        simp only [mem_Ico] at h1 h2
        omega
    rw [hsplit, Finset.prod_union hdisj]
    congr 1
    · rw [Finset.prod_congr rfl fun j hj => by
        rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr (mem_Ico.mp hj).2)),
          ← Nat.cast_sub (mem_Ico.mp hj).2.le]]
      exact_mod_cast (Finset.prod_Ico_reflect (fun j : ℕ => j) 1 (m := k) (n := k) (by omega)).trans
        (by rw [show k + 1 - k = 1 by omega, show k + 1 - 1 = k - 1 + 1 by omega,
          Finset.prod_Ico_id_eq_factorial])
    · rw [Finset.prod_congr rfl fun j hj => by
        have hlt : k ≤ j := Nat.le_of_add_left_le (mem_Ico.mp hj).1
        rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hlt)), neg_sub, ← Nat.cast_sub hlt]]
      exact_mod_cast (Finset.prod_Ico_add_right_sub_eq (f := fun j : ℕ => j) 1 (d - k + 1) k).trans
        (Finset.prod_Ico_id_eq_factorial (d - k))
  have hsum : (∏ j ∈ (Finset.Icc 1 d).erase k, ((k : ℝ) + (j : ℝ))) =
      ((d + k).factorial : ℝ) / (2 * (k : ℝ) * (k.factorial : ℝ)) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (by
      rw [← mul_assoc, show 2 * k = k + k by omega, mul_comm _ (k + k),
        Finset.mul_prod_erase (Finset.Icc 1 d) (fun j => k + j) hk_mem,
        ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_add (fun j : ℕ => j) 1 (d + 1) k,
        mul_comm, ← Finset.prod_Ico_id_eq_factorial k, ← Finset.prod_Ico_id_eq_factorial (d + k),
        show 1 + k = k + 1 by omega, show d + 1 + k = d + k + 1 by omega,
        Finset.prod_Ico_consecutive _ (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ d + k + 1)] :
      (∏ j ∈ (Finset.Icc 1 d).erase k, (k + j)) * (2 * k * k.factorial) = (d + k).factorial)
  have hnum : (∏ j ∈ (Finset.Icc 1 d).erase k, (j : ℝ) ^ 2) =
      (d.factorial : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (by
      rw [mul_comm, Finset.mul_prod_erase _ (fun j : ℕ => j ^ 2) hk_mem, Finset.prod_pow,
        ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_id_eq_factorial] :
      (∏ j ∈ (Finset.Icc 1 d).erase k, j ^ 2) * k ^ 2 = d.factorial ^ 2)
  have hfac_r : (d.factorial : ℝ) ^ 2 ≤ ((d - k).factorial : ℝ) * ((d + k).factorial : ℝ) := by
    have hch : (2 * d).choose (d - k) ≤ (2 * d).choose d := by
      simpa [Nat.mul_div_right d two_pos] using Nat.choose_le_middle (d - k) (2 * d)
    have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : d - k ≤ 2 * d)
    have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : d ≤ 2 * d)
    rw [show 2 * d - (d - k) = d + k by omega] at h1
    rw [show 2 * d - d = d by omega] at h2
    exact_mod_cast (by
      nlinarith [Nat.choose_pos (by omega : d - k ≤ 2 * d), Nat.factorial_pos (2 * d)] :
      d.factorial ^ 2 ≤ (d - k).factorial * (d + k).factorial)
  have hk_fac : (k : ℝ) * ((k - 1).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.mul_factorial_pred (by omega)
  have hrew (j : ℕ) : |(k : ℝ) ^ 2 - (j : ℝ) ^ 2| = |(k : ℝ) - (j : ℝ)| * ((k : ℝ) + (j : ℝ)) := by
    rw [show (k : ℝ) ^ 2 - (j : ℝ) ^ 2 = ((k : ℝ) - (j : ℝ)) * ((k : ℝ) + (j : ℝ)) by ring,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + (j : ℝ))]
  simp_rw [hrew]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, hnum, hdiff, hsum]
  have hpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show (d.factorial : ℝ) ^ 2 / (k : ℝ) ^ 2 /
      (((k - 1).factorial : ℝ) * ((d - k).factorial : ℝ) *
        (((d + k).factorial : ℝ) / (2 * (k : ℝ) * (k.factorial : ℝ)))) =
      (2 * (d.factorial : ℝ) ^ 2) / (((d - k).factorial : ℝ) * ((d + k).factorial : ℝ)) by
    field_simp
    rw [← hk_fac], div_le_iff₀ (by positivity)]
  linarith

private theorem lagrange_basis_eval_zero (s : Finset ℕ) (v : ℕ → ℝ) (k : ℕ) :
    (Lagrange.basis s v k).eval 0 = ∏ j ∈ s.erase k, (-v j) / (v k - v j) := by
  rw [Lagrange.basis, Polynomial.eval_prod]
  exact prod_congr rfl fun _ _ => by
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, zero_sub, div_eq_mul_inv, mul_comm]

private theorem range_succ_erase_zero (d : ℕ) :
    (Finset.range (d + 1)).erase 0 = Finset.Icc 1 d := by
  ext j
  simp only [mem_erase, mem_range, mem_Icc]
  omega

private theorem sum_abs_lagrange_basis_quad_eval_zero_le (d : ℕ) :
    ∑ k ∈ Finset.Icc 1 d,
      |(Lagrange.basis (Finset.range (d + 1)) (fun j => 12 * (j : ℝ) ^ 2 + 1) k).eval 0| ≤
        1 / 2 := by
  set v : ℕ → ℝ := fun j => 12 * (j : ℝ) ^ 2 + 1
  have hprod_exp : ∏ j ∈ Finset.Icc 1 d, (1 + 1 / (12 * (j : ℝ) ^ 2)) ≤ 3 / 2 :=
    (Real.prod_one_add_le_exp_sum _ fun _ => by positivity).trans <|
      ((Real.exp_le_exp (y := (1 / 6 : ℝ))).mpr (by
        simp_rw [one_div, mul_inv, ← Finset.mul_sum]
        linarith [sum_Icc_inv_sq_le d])).trans <|
        (Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans (by norm_num)
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 d) :
      |(Lagrange.basis (Finset.range (d + 1)) v k).eval 0| ≤ 1 / (4 * (k : ℝ) ^ 2) := by
    have ⟨hk1, hkd⟩ := mem_Icc.mp hk
    rw [lagrange_basis_eval_zero, Finset.abs_prod, ← Finset.mul_prod_erase _ _
      (mem_erase.mpr ⟨(by omega : (0 : ℕ) ≠ k), mem_range.mpr (by omega)⟩),
      Finset.erase_right_comm, range_succ_erase_zero,
      show |(-v 0) / (v k - v 0)| = 1 / (12 * (k : ℝ) ^ 2) by
        simp only [v, Nat.cast_zero, zero_pow two_ne_zero, mul_zero, zero_add, add_sub_cancel_right,
          abs_div, abs_neg, abs_one, abs_of_pos (by positivity : (0 : ℝ) < 12 * (k : ℝ) ^ 2)],
      show ∏ j ∈ (Finset.Icc 1 d).erase k, |(-v j) / (v k - v j)| =
          (∏ j ∈ (Finset.Icc 1 d).erase k, (1 + 1 / (12 * (j : ℝ) ^ 2))) *
            ∏ j ∈ (Finset.Icc 1 d).erase k, ((j : ℝ) ^ 2 / |(k : ℝ) ^ 2 - (j : ℝ) ^ 2|) by
        rw [← Finset.prod_mul_distrib]
        refine prod_congr rfl fun j hj => ?_
        have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (mem_erase.mp hj).2).1
        simp only [v, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 12 * (j : ℝ) ^ 2 + 1)]
        rw [show (12 * (k : ℝ) ^ 2 + 1) - (12 * (j : ℝ) ^ 2 + 1) =
            12 * ((k : ℝ) ^ 2 - (j : ℝ) ^ 2) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 12)]
        field_simp]
    have h1 := (Finset.prod_le_prod_of_subset_of_one_le₀ (erase_subset k _)
      (fun _ _ => by positivity) fun j _ _ => by
        linarith [show (0 : ℝ) ≤ 1 / (12 * (j : ℝ) ^ 2) by positivity]).trans hprod_exp
    refine (mul_le_mul_of_nonneg_left
      ((mul_le_mul h1 (prod_sq_div_abs_sub_sq_le_two hk1 hkd)
        (Finset.prod_nonneg fun _ _ => by positivity) (by norm_num)).trans_eq
        (show (3 / 2 : ℝ) * 2 = 3 by norm_num))
      (by positivity)).trans_eq (by ring)
  refine (sum_le_sum hterm).trans ?_
  simp_rw [one_div, mul_inv, ← Finset.mul_sum]
  linarith [sum_Icc_inv_sq_le d]

private theorem discrete_lagrange_jump_noisy {d : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ d)
    {A ε : ℝ} (h0 : q.eval 0 ≤ -A)
    (hpos : ∀ t : ℕ, 1 ≤ t → t ≤ 12 * d ^ 2 + 1 → -ε ≤ q.eval (t : ℝ)) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 12 * d ^ 2 + 1 ∧ 2 * A - 3 * ε ≤ q.eval (t : ℝ) := by
  by_cases hA : A ≤ ε
  · exact ⟨1, le_rfl, by omega, by linarith [hpos 1 le_rfl (by omega)]⟩
  push Not at hA
  have hd_pos : 1 ≤ d := by
    by_contra h0d
    have hconst := Polynomial.eq_C_of_natDegree_eq_zero (by omega : q.natDegree = 0)
    have h1 := hpos 1 le_rfl (by omega)
    rw [hconst, Polynomial.eval_C] at h0 h1
    linarith
  let q' : ℝ[X] := q + Polynomial.C ε
  let s : Finset ℕ := Finset.range (d + 1)
  let v : ℕ → ℝ := fun k => 12 * (k : ℝ) ^ 2 + 1
  have hv_cast (k : ℕ) : ((12 * k ^ 2 + 1 : ℕ) : ℝ) = v k := by simp [v]
  have hq'_deg : q'.degree < #s := by
    rw [card_range]
    have hnd : q'.natDegree ≤ d := (Polynomial.natDegree_add_le _ _).trans (max_le hq (by simp))
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hnd)
  have hv_inj : Set.InjOn v s := fun a _ b _ hab =>
    Nat.cast_injective (R := ℝ) ((sq_eq_sq₀ (Nat.cast_nonneg a) (Nat.cast_nonneg b)).mp (by
      dsimp only [v] at hab
      linarith))
  have hq'_nn (k : ℕ) (hk : k ∈ s) : 0 ≤ q'.eval (v k) := by
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have h := hv_cast k ▸ hpos (12 * k ^ 2 + 1) (by omega) (by nlinarith)
    simp only [q', Polynomial.eval_add, Polynomial.eval_C]
    linarith
  have hL0_nn : 0 ≤ (Lagrange.basis s v 0).eval 0 := by
    rw [lagrange_basis_eval_zero, range_succ_erase_zero]
    refine Finset.prod_nonneg fun j _ => ?_
    simp only [v, Nat.cast_zero]
    exact div_nonneg_of_nonpos (neg_nonpos.mpr (by positivity)) (by nlinarith)
  obtain ⟨kstar, hkstar_mem, hkstar_max⟩ := Finset.exists_max_image
    (Finset.Icc 1 d) (fun k => q'.eval (v k)) ⟨1, mem_Icc.mpr ⟨le_rfl, hd_pos⟩⟩
  have ⟨hk1, hkd⟩ := mem_Icc.mp hkstar_mem
  have hB_nn : 0 ≤ q'.eval (v kstar) := hq'_nn kstar (mem_range.mpr (by omega))
  have hsplit : q'.eval 0 = q'.eval (v 0) * (Lagrange.basis s v 0).eval 0 +
      ∑ k ∈ Finset.Icc 1 d, q'.eval (v k) * (Lagrange.basis s v k).eval 0 := by
    have hinterp := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate hv_inj hq'_deg)
    rw [Lagrange.interpolate_apply, ← Polynomial.coe_evalRingHom, map_sum,
      ← Finset.add_sum_erase _ _ (mem_range.mpr (by omega : 0 < d + 1)),
      range_succ_erase_zero] at hinterp
    simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] using hinterp
  have habs : |∑ k ∈ Finset.Icc 1 d, q'.eval (v k) * (Lagrange.basis s v k).eval 0| ≤
      (1 / 2 : ℝ) * q'.eval (v kstar) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (sum_le_sum (g := fun k => q'.eval (v kstar) * |(Lagrange.basis s v k).eval 0|) fun k hk => by
        have hk_le : k ≤ d := (mem_Icc.mp hk).2
        rw [abs_mul, abs_of_nonneg (hq'_nn k (mem_range.mpr (by omega)))]
        exact mul_le_mul_of_nonneg_right (hkstar_max k hk) (abs_nonneg _)).trans <| by
        rw [← Finset.mul_sum]
        linarith [mul_le_mul_of_nonneg_left (sum_abs_lagrange_basis_quad_eval_zero_le d) hB_nn]
  refine ⟨12 * kstar ^ 2 + 1, by omega, by nlinarith, ?_⟩
  have h0_nn := mul_nonneg (hq'_nn 0 (mem_range.mpr (by omega : 0 < d + 1))) hL0_nn
  rw [hv_cast]
  simp only [q', Polynomial.eval_add, Polynomial.eval_C] at hsplit habs h0_nn
  linarith [(abs_le.mp habs).1]

/-! ### Multi-block `OMB` Embedding and Coordinate-Slice Polynomials -/

private def ombBlockIdx {r s m : ℕ} (hm : 2 * r * s ≤ m) (j : Fin r) (t : Fin s) : Fin m :=
  ⟨2 * (j.val * s + t.val) + j.val % 2, by
    have : j.val * s + t.val + 1 ≤ r * s := by nlinarith [j.isLt, t.isLt]
    have : 2 * (r * s) = 2 * r * s := by ring
    omega⟩

private def ombBlockEmbed {r s m : ℕ} (hs : 0 < s) (x : BitString (r * s)) : BitString m :=
  fun i =>
    let j := i.val / 2 / s
    let t := i.val / 2 % s
    if h : j < r ∧ i.val % 2 = j % 2 then
      x (finProdFinEquiv (⟨j, h.1⟩, ⟨t, Nat.mod_lt _ hs⟩))
    else false

@[local grind =]
private theorem ombBlockIdx_mod_two {r s m : ℕ} (hm : 2 * r * s ≤ m) (j : Fin r) (t : Fin s) :
    (ombBlockIdx hm j t).val % 2 = j.val % 2 := by
  dsimp only [ombBlockIdx]
  omega

private theorem ombBlockEmbed_apply {r s m : ℕ} (hs : 0 < s) (hm : 2 * r * s ≤ m)
    (x : BitString (r * s)) (j : Fin r) (t : Fin s) :
    ombBlockEmbed hs x (ombBlockIdx hm j t) = x (finProdFinEquiv (j, t)) := by
  have hdiv2 : (ombBlockIdx hm j t).val / 2 = j.val * s + t.val := by
    dsimp only [ombBlockIdx]
    omega
  have hj : (ombBlockIdx hm j t).val / 2 / s = j.val := by
    rw [hdiv2, mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt t.isLt, add_zero]
  have ht : (ombBlockIdx hm j t).val / 2 % s = t.val := by
    rw [hdiv2, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
  have hcond : (ombBlockIdx hm j t).val / 2 / s < r ∧
      (ombBlockIdx hm j t).val % 2 = (ombBlockIdx hm j t).val / 2 / s % 2 := by grind
  simp only [ombBlockEmbed, hcond]
  exact congrArg (fun u => x (finProdFinEquiv u)) (Prod.ext (Fin.ext hj) (Fin.ext ht))

private theorem ombBlockEmbed_zero {r s m : ℕ} (hs : 0 < s) :
    (ombBlockEmbed hs (0 : BitString (r * s)) : BitString m) = 0 := by
  funext i
  dsimp only [ombBlockEmbed]
  split_ifs <;> rfl

private theorem omb_ombBlockEmbed_of_mem_blockLayer {r s m : ℕ} (hs : 0 < s) (hm : 2 * r * s ≤ m)
    {k : Fin r → ℕ} {j : Fin r} (hj_pos : 1 ≤ k j) (habove : ∀ j' : Fin r, j < j' → k j' = 0)
    {x : BitString (r * s)} (hx : x ∈ blockLayer s r k) :
    omb m (ombBlockEmbed hs x) = decide (j.val % 2 = 0) := by
  have hne_j : (univ.filter fun t : Fin s => x (finProdFinEquiv (j, t)) = true).Nonempty :=
    Finset.card_pos.mp
      ((Nat.lt_of_lt_of_le Nat.zero_lt_one hj_pos).trans_eq ((mem_filter.mp hx).2 j).symm)
  let t_max : Fin s := (univ.filter fun t : Fin s => x (finProdFinEquiv (j, t)) = true).max' hne_j
  have htop_true : ombBlockEmbed hs x (ombBlockIdx hm j t_max) = true :=
    (ombBlockEmbed_apply hs hm x j t_max).trans (mem_filter.mp (Finset.max'_mem _ hne_j)).2
  have htop_above (i : Fin m) (hi : ombBlockIdx hm j t_max < i) :
      ombBlockEmbed hs x i = false := by
    by_contra hne
    have hti : ombBlockEmbed hs x i = true := Bool.eq_true_of_not_eq_false hne
    dsimp only [ombBlockEmbed] at hti
    split_ifs at hti with hcond
    let u1 : Fin r := ⟨i.val / 2 / s, hcond.1⟩
    let u2 : Fin s := ⟨i.val / 2 % s, Nat.mod_lt _ hs⟩
    have hi_eq : i = ombBlockIdx hm u1 u2 := Fin.ext <| by
      dsimp only [ombBlockIdx, u1, u2]
      have hdm := Nat.div_add_mod (i.val / 2) s
      rw [mul_comm] at hdm
      omega
    have hu1_le : u1 ≤ j := le_of_not_gt fun hgt =>
      Nat.ne_of_gt (Finset.card_pos.mpr ⟨u2, mem_filter.mpr ⟨mem_univ _, hti⟩⟩)
        (((mem_filter.mp hx).2 u1).trans (habove u1 hgt))
    rw [hi_eq] at hi
    simp only [Fin.lt_def, ombBlockIdx] at hi
    rcases eq_or_lt_of_le hu1_le with rfl | hlt
    · have : u2 ≤ t_max := Finset.le_max' _ u2 (mem_filter.mpr ⟨mem_univ _, hti⟩)
      omega
    · have : u1.val * s + u2.val + 1 ≤ j.val * s := by
        nlinarith [show u1.val + 1 ≤ j.val from hlt, u2.isLt]
      omega
  rw [Bool.eq_iff_iff, omb_eq_true_iff, decide_eq_true_iff]
  refine ⟨fun ⟨h', hh'_true, hh'_even, hh'_above⟩ => ?_,
    fun _ => ⟨ombBlockIdx hm j t_max, htop_true, by grind, htop_above⟩⟩
  rcases lt_trichotomy h' (ombBlockIdx hm j t_max) with hlt | rfl | hgt
  · exact absurd ((hh'_above _ hlt).symm.trans htop_true) Bool.false_ne_true
  · grind
  · exact absurd ((htop_above _ hgt).symm.trans hh'_true) Bool.false_ne_true

private noncomputable def mvPolyCoordSlice {r : ℕ} (Q : MvPolynomial (Fin r) ℝ)
    (k : Fin r → ℕ) (jt : Fin r) (c : ℝ) : ℝ[X] :=
  Polynomial.C c *
    MvPolynomial.aeval (fun a => if a = jt then Polynomial.X else Polynomial.C (k a : ℝ)) Q

private theorem natDegree_mvPolyCoordSlice_le {r d : ℕ} {Q : MvPolynomial (Fin r) ℝ}
    (hQ : Q.totalDegree ≤ d) (k : Fin r → ℕ) (jt : Fin r) (c : ℝ) :
    (mvPolyCoordSlice Q k jt c).natDegree ≤ d := by
  dsimp only [mvPolyCoordSlice]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  nat_degree [Polynomial.algebraMap_eq]
  refine (sum_le_sum fun a _ => Nat.mul_le_mul_left _
    (show (if a = jt then Polynomial.X else Polynomial.C (k a : ℝ)).natDegree ≤ 1 by
      split_ifs <;> nat_degree)).trans ?_
  simp only [mul_one, ← Finsupp.sum_fintype _ (fun _ n => n) fun _ => rfl]
  exact (Finset.le_sup (f := fun e' : Fin r →₀ ℕ => e'.sum fun _ n => n) ‹_›).trans hQ

private theorem eval_mvPolyCoordSlice {r : ℕ} (Q : MvPolynomial (Fin r) ℝ)
    (k : Fin r → ℕ) (jt : Fin r) (c x : ℝ) :
    (mvPolyCoordSlice Q k jt c).eval x =
      c * MvPolynomial.eval (Function.update (fun a => (k a : ℝ)) jt x) Q := by
  have hc : (Polynomial.evalRingHom x).comp (algebraMap ℝ ℝ[X]) = RingHom.id ℝ := by
    ext y
    simp
  dsimp only [mvPolyCoordSlice]
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  congr 1
  change Polynomial.evalRingHom x (MvPolynomial.eval₂ (algebraMap ℝ ℝ[X]) _ Q) = _
  rw [MvPolynomial.eval₂_comp_left, hc]
  exact congrArg (fun v => MvPolynomial.eval v Q) (funext fun a => by
    by_cases h : a = jt <;> simp [h])

private theorem exists_beigel_jump_point {r d : ℕ} {Q : MvPolynomial (Fin r) ℝ}
    (hQdeg : Q.totalDegree ≤ d) {A₀ ε : ℝ}
    (hQ_zero : A₀ ≤ MvPolynomial.eval (fun _ : Fin r => (0 : ℝ)) Q)
    (hQ_sign : ∀ {k : Fin r → ℕ} {j : Fin r}, (∀ a, k a ≤ 12 * d ^ 2 + 1) → 1 ≤ k j →
      (∀ j' : Fin r, j < j' → k j' = 0) →
      -ε ≤ (-1 : ℝ) ^ (j.val + 1) * MvPolynomial.eval (fun a => (k a : ℝ)) Q) :
    ∀ t : ℕ, t ≤ r →
      ∃ k : Fin r → ℕ, (∀ j, k j ≤ 12 * d ^ 2 + 1) ∧ (∀ j : Fin r, t ≤ j.val → k j = 0) ∧
        (2 : ℝ) ^ t * (A₀ - 3 * ε) + 3 * ε ≤
          (-1 : ℝ) ^ t * MvPolynomial.eval (fun a => (k a : ℝ)) Q := by
  intro t
  induction t with
  | zero =>
    exact fun _ => ⟨fun _ => 0, fun _ => Nat.zero_le _, fun _ _ => rfl,
      by simpa only [pow_zero, one_mul, sub_add_cancel, Nat.cast_zero] using hQ_zero⟩
  | succ t ih =>
    intro ht
    obtain ⟨k, hk_le, hk_hi, hk_val⟩ := ih (by omega)
    let jt : Fin r := ⟨t, by omega⟩
    let q : ℝ[X] := mvPolyCoordSlice Q k jt ((-1 : ℝ) ^ (t + 1))
    have hupd_cast (u : ℕ) : Function.update (fun a => (k a : ℝ)) jt (u : ℝ) =
        fun a => (Function.update k jt u a : ℝ) :=
      (Function.comp_update (Nat.cast (R := ℝ)) k jt u).symm
    have hupd_le u (hus : u ≤ 12 * d ^ 2 + 1) a : Function.update k jt u a ≤ 12 * d ^ 2 + 1 := by
      by_cases h : a = jt <;> simp [h, hus, hk_le]
    have hq0 : q.eval 0 ≤ -((2 : ℝ) ^ t * (A₀ - 3 * ε) + 3 * ε) := by
      rw [eval_mvPolyCoordSlice,
        show (0 : ℝ) = ((k jt : ℕ) : ℝ) by rw [hk_hi jt le_rfl, Nat.cast_zero],
        Function.update_eq_self, pow_succ, mul_neg_one, neg_mul]
      linarith
    have hq_pos u (hu1 : 1 ≤ u) (hus : u ≤ 12 * d ^ 2 + 1) : -ε ≤ q.eval (u : ℝ) := by
      rw [eval_mvPolyCoordSlice, hupd_cast u]
      refine hQ_sign (j := jt) (hupd_le u hus) (by simpa only [Function.update_self] using hu1)
        fun j' hj' => ?_
      rw [Function.update_of_ne (ne_of_gt hj')]
      exact hk_hi j' (le_of_lt hj')
    obtain ⟨u, hu1, hus, hqu⟩ :=
      discrete_lagrange_jump_noisy (natDegree_mvPolyCoordSlice_le hQdeg k jt _) hq0 hq_pos
    refine ⟨Function.update k jt u, hupd_le u hus, fun j' hj' => ?_, ?_⟩
    · rw [Function.update_of_ne (Fin.ne_of_val_ne (by
        dsimp only [jt]
        omega))]
      exact hk_hi j' (by omega)
    · rw [eval_mvPolyCoordSlice, hupd_cast u] at hqu
      rw [pow_succ']
      linarith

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
  have hp_emb_deg : (fun x : BitString (r * s) => p (ombBlockEmbed hs_pos x)) ∈
      lowDegree ℝ (Fin (r * s)) d := comp_mem_lowDegree (fun i => by
    dsimp only [ombBlockEmbed]
    split_ifs
    · exact bitVal_mem_lowDegree _
    · simpa only [bitVal_false] using const_mem_lowDegree 1 (0 : ℝ)) hp
  obtain ⟨Q, hQdeg, hQeval⟩ :=
    exists_mvPoly_totalDegree_le_eval_eq_multiLayerAverage (w := s) (s := r) hp_emb_deg
  have hQ_sign {k : Fin r → ℕ} {j : Fin r} (hk : ∀ a, k a ≤ s) (hj_pos : 1 ≤ k j)
      (habove : ∀ j' : Fin r, j < j' → k j' = 0) :
      -ε ≤ (-1 : ℝ) ^ (j.val + 1) * MvPolynomial.eval (fun a => (k a : ℝ)) Q := by
    rw [hQeval k hk, multiLayerAverage, Finset.mul_expect]
    have hsig : (-1 : ℝ) ^ (j.val + 1) = signVal (decide (j.val % 2 = 0)) := by
      rcases Nat.mod_two_eq_zero_or_one j.val with h | h
      · simpa only [h, decide_true, signVal_true] using Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
      · simpa only [show j.val % 2 ≠ 0 by omega, decide_false, signVal_false] using
          Even.neg_one_pow (Nat.even_iff.mpr (by omega))
    refine Finset.le_expect (blockLayer_nonempty hk) fun x hx => ?_
    rw [hsig, ← omb_ombBlockEmbed_of_mem_blockLayer hs_pos hm hj_pos habove hx]
    exact hsign (ombBlockEmbed hs_pos x)
  have hQ_zero : A₀ ≤ MvPolynomial.eval (fun _ : Fin r => (0 : ℝ)) Q := by
    have huniq : blockLayer s r (fun _ => 0) = {0} := by
      ext x
      simp only [blockLayer, mem_filter, mem_univ, true_and, mem_singleton, weight,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff, Bool.not_eq_true]
      refine ⟨fun hx => funext fun u => ?_, fun hx j _ _ => hx ▸ rfl⟩
      obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective u
      exact hx j (x := t) trivial
    exact (by simpa only [Nat.cast_zero, multiLayerAverage, huniq, Finset.expect_singleton,
        ombBlockEmbed_zero] using hQeval (fun _ => 0) fun _ => Nat.zero_le s :
      MvPolynomial.eval (fun _ : Fin r => (0 : ℝ)) Q = p 0).symm ▸ h0
  obtain ⟨k, hk_le, -, hk_val⟩ := exists_beigel_jump_point hQdeg hQ_zero hQ_sign r le_rfl
  have hle : (-1 : ℝ) ^ r * MvPolynomial.eval (fun a => (k a : ℝ)) Q ≤ M :=
    (le_abs_self _).trans <| by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hQeval k hk_le, multiLayerAverage]
      exact abs_le.mpr
        ⟨Finset.le_expect (blockLayer_nonempty hk_le) fun x _ => (abs_le.mp (hM _)).1,
         Finset.expect_le (blockLayer_nonempty hk_le) fun x _ => (abs_le.mp (hM _)).2⟩
  linarith

/-- **Beigel's (*Computational Complexity* 1994; conf. SCT 1992) PTF dynamic-range lower bound on
`OMB_m`** [Beigel1994]: every degree-`d` real polynomial `p` sign-representing `omb m` with unit
margin (`1 ≤ signVal (omb m z) * p z`) and range `|p z| ≤ M` satisfies
`2 ^ (m / (24 * d ^ 2 + 2)) ≤ M`. -/
theorem beigel_omb_ptf_range_ge {m d : ℕ} {p : BitString m → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin m) d) {M : ℝ}
    (hM : ∀ z : BitString m, |p z| ≤ M)
    (hsign : ∀ z : BitString m, 1 ≤ signVal (omb m z) * p z) :
    (2 : ℝ) ^ (m / (24 * d ^ 2 + 2)) ≤ M := by
  have h0 : (1 : ℝ) ≤ p 0 := by simpa using hsign 0
  have hdiv : 2 * (m / (24 * d ^ 2 + 2)) * (12 * d ^ 2 + 1) ≤ m := by
    nlinarith [Nat.mul_div_le m (24 * d ^ 2 + 2)]
  simpa only [mul_zero, sub_zero, mul_one] using
    beigel_omb_noisy_bound hp (le_rfl : (0 : ℝ) ≤ 0) hM (fun z => by linarith [hsign z]) h0 hdiv

/-- **Beigel's (*Computational Complexity* 1994; conf. SCT 1992) integer PTF weight lower bound on
`OMB_m`** [Beigel1994]: any degree-`d` integer-coefficient polynomial threshold function
`∑_{|S| ≤ d} c S * monomial S` computing `omb m` with margin `≥ 1` has `ℓ₁` coefficient weight at
least `2 ^ (m / (24 * d ^ 2 + 2))`. -/
theorem beigel_omb_ptf_weight_ge {m d : ℕ} (c : Finset (Fin m) → ℤ)
    (hsign : ∀ z : BitString m,
      1 ≤ signVal (omb m z) * ∑ S : Finset (Fin m) with #S ≤ d, (c S : ℝ) * monomial ℝ S z) :
    2 ^ (m / (24 * d ^ 2 + 2)) ≤ ∑ S : Finset (Fin m) with #S ≤ d, (c S).natAbs := by
  let p : BitString m → ℝ :=
    fun z => ∑ S : Finset (Fin m) with #S ≤ d, (c S : ℝ) * monomial ℝ S z
  have hp_deg : p ∈ lowDegree ℝ (Fin m) d := by
    rw [show p = ∑ S : Finset (Fin m) with #S ≤ d, (c S : ℝ) • monomial ℝ S from
      funext fun z => by simp only [p, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
    exact sum_mem_lowDegree _ fun S hS =>
      Submodule.smul_mem _ _ (monomial_mem_lowDegree (mem_filter.mp hS).2)
  have hM (z : BitString m) :
      |p z| ≤ ((∑ S : Finset (Fin m) with #S ≤ d, (c S).natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun S _ => by
      rw [abs_mul, monomial_apply, Nat.cast_natAbs, Int.cast_abs]
      split_ifs <;> simp [abs_nonneg]
  exact_mod_cast beigel_omb_ptf_range_ge hp_deg hM hsign

/-- **Inapproximability of `OMB_m` in degree `d`** [Beigel1994], [BuhrmanVereshchaginDeWolf2007],
[Sherstov2007]: if `0 < δ` and `2 / δ < 2 ^ (m / (24 * d ^ 2 + 2))`, then `omb m` cannot be
`(1 - δ)`-approximated in `ℓ^∞` by any degree-`d` real polynomial. -/
theorem not_isApproxByDegree_omb {m d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hgt : 2 / δ < (2 : ℝ) ^ (m / (24 * d ^ 2 + 2))) :
    ¬ IsApproxByDegree d (1 - δ) (omb m) := by
  rintro ⟨q, hqdeg, hqerr⟩
  have hsign (z : BitString m) : 1 ≤ signVal (omb m z) * ((1 / δ) * q z) := by
    have h2 : signVal (omb m z) * (signVal (omb m z) - q z) ≤ 1 - δ :=
      (le_abs_self _).trans <| by simpa only [abs_mul, abs_signVal, one_mul] using hqerr z
    rw [mul_sub, signVal_mul_self] at h2
    rw [← mul_assoc, mul_comm (signVal (omb m z)), mul_assoc, one_div, inv_mul_eq_div,
      one_le_div hδ]
    linarith
  have hM (z : BitString m) : |(1 / δ) * q z| ≤ 2 / δ := by
    have htri := abs_sub_abs_le_abs_sub (q z) (signVal (omb m z))
    rw [abs_signVal, abs_sub_comm] at htri
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / δ), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (by linarith [hqerr z]) hδ.le
  linarith [beigel_omb_ptf_range_ge (Submodule.smul_mem _ (1 / δ) hqdeg) hM hsign]

end Cslib.Circuits.Boolean.WeightedThreshold
