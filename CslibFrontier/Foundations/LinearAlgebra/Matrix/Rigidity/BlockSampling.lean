/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.Hadamard
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.SpikyRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Scale Block-Label Sampling Lower Bound for Hadamard Spiky Rank

This module formalizes the elementary zero-`Real.log` (using only integer `Nat.log`),
zero-measure-theory multi-scale block-label sampling contradiction for `2 ^ n × 2 ^ n` real
Hadamard matrices:

1. Nonzero-filtered rank-1 family extraction from a canonical `Cslib.ForMathlib.Matrix.spikyRank`
   decomposition (`Cslib.ForMathlib.Matrix.exists_rankOne_of_spikyRank_le`), with total wire weight
   `≤ 2 * r * N`.
2. Dyadic scale partition, wire-weight identities, and division-free window averaging.
3. Row-degree pruning (`A₀`), two-stage finite product Bernoulli distribution on
   `Mid.powerset × A₀.powerset`, and an `E[|X| · |Y|]` lower bound.
4. Pointwise Hadamard submatrix rank upper bound `E[|X| · |Y|] ≤ N · (|Large| + α |Mid|)`.
5. Contradiction under the six finite parameter hypotheses
   (`Cslib.ForMathlib.Matrix.core_block_sampling_contradiction`).

## Main results

* `Cslib.ForMathlib.Matrix.exists_rankOne_of_spikyRank_le`: extracts a finite nonzero-filtered
  rank-1 family with total wire weight `≤ 2 * r * N` from a matrix of spiky rank `≤ r`.
* `Cslib.ForMathlib.Matrix.core_block_sampling_contradiction`: no `2 ^ n × 2 ^ n` real Hadamard
  matrix admits a finite nonzero-filtered rank-1 decomposition whose wire count satisfies the six
  block-sampling parameter hypotheses.

## References

* [L. Hambardzumyan, K. Myasnikov, A. Riazanov, M. Shirley, and A. Shraibman,
  *Spiky Rank and Its Applications to Rigidity and Circuits*]
  [HambardzumyanMyasnikovRiazanovShirleyShraibman2026]
* [S. V. Lokam, *Complexity Lower Bounds using Linear Algebra*][Lokam2009]
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Finset

/-! ### Part 1: Finite product Bernoulli weights on `Finset.powerset` -/

section BernoulliPowerset

variable {γ : Type*} [DecidableEq γ]

/-- Product Bernoulli weight `∏_{i ∈ T} w i * ∏_{i ∈ U \ T} (1 - w i)` on subsets `T ⊆ U`. -/
private def bernoulliWeight (U : Finset γ) (w : γ → ℝ) (T : Finset γ) : ℝ :=
  (∏ i ∈ T, w i) * (∏ i ∈ U \ T, (1 - w i))

private theorem bernoulliWeight_nonneg {U : Finset γ} {w : γ → ℝ}
    (hw : ∀ i ∈ U, 0 ≤ w i ∧ w i ≤ 1) {T : Finset γ} (hT : T ⊆ U) :
    0 ≤ bernoulliWeight U w T :=
  mul_nonneg (Finset.prod_nonneg fun i hi => (hw i (hT hi)).1)
    (Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hw i (Finset.mem_sdiff.mp hi).1).2)

private theorem sum_bernoulliWeight (U : Finset γ) (w : γ → ℝ) :
    ∑ T ∈ U.powerset, bernoulliWeight U w T = 1 := by
  simpa only [bernoulliWeight, add_sub_cancel, Finset.prod_const_one] using
    (Finset.prod_add w (fun i => 1 - w i) U).symm

private theorem sum_bernoulliWeight_subset (U S : Finset γ) (hSU : S ⊆ U) (w : γ → ℝ) :
    ∑ T ∈ U.powerset.filter (fun T => S ⊆ T), bernoulliWeight U w T = ∏ i ∈ S, w i := by
  rw [← mul_one (∏ i ∈ S, w i), ← sum_bernoulliWeight (U \ S) w, Finset.mul_sum]
  symm
  refine Finset.sum_nbij' (S ∪ ·) (· \ S)
    (fun T' hT' => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset hSU ((Finset.mem_powerset.mp hT').trans Finset.sdiff_subset)),
      Finset.subset_union_left⟩)
    (fun T hT => Finset.mem_powerset.mpr
      (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) Subset.rfl))
    (fun T' hT' => Finset.union_sdiff_cancel_left
      (Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hT')))
    (fun T hT => Finset.union_sdiff_of_subset (Finset.mem_filter.mp hT).2)
    fun T' hT' => by
      have hd : Disjoint S T' := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hT')
      have hsdiff : U \ (S ∪ T') = (U \ S) \ T' := by
        ext x
        simp [Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
      simp only [bernoulliWeight, Finset.prod_union hd, hsdiff, mul_assoc]

private theorem sum_bernoulliWeight_mul_card (U : Finset γ) (w : γ → ℝ) :
    ∑ T ∈ U.powerset, bernoulliWeight U w T * (T.card : ℝ) = ∑ i ∈ U, w i := by
  calc ∑ T ∈ U.powerset, bernoulliWeight U w T * (T.card : ℝ)
      = ∑ T ∈ U.powerset, ∑ i ∈ U, if i ∈ T then bernoulliWeight U w T else 0 :=
          Finset.sum_congr rfl fun T hT => by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hT), Finset.sum_const,
              nsmul_eq_mul, mul_comm]
    _ = ∑ i ∈ U, ∑ T ∈ U.powerset.filter ({i} ⊆ ·), bernoulliWeight U w T := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => by simp [Finset.sum_filter]
    _ = ∑ i ∈ U, w i := Finset.sum_congr rfl fun i hi => by
          rw [sum_bernoulliWeight_subset U {i} (Finset.singleton_subset_iff.mpr hi) w,
            Finset.prod_singleton]

end BernoulliPowerset

/-! ### Part 2: Elementary dyadic summation helpers -/

private theorem sum_two_pow_range_le_nat (j : ℕ) :
    ∑ k ∈ Finset.range (j + 1), 2 ^ k ≤ 2 * 2 ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private theorem sum_inv_two_pow_Ico_le (j n : ℕ) :
    ∑ k ∈ Finset.Ico (j + 1) (n + 1), ((2 : ℝ) ^ k)⁻¹ ≤ ((2 : ℝ) ^ j)⁻¹ := by
  simp_rw [← inv_pow]
  by_cases hjn : j ≤ n
  · rw [geom_sum_Ico' (by norm_num : (2 : ℝ)⁻¹ ≠ 1) (by omega), pow_succ, pow_succ]
    linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n by positivity,
      show ((2 : ℝ)⁻¹ ^ j * 2⁻¹ - (2 : ℝ)⁻¹ ^ n * 2⁻¹) / (1 - 2⁻¹) =
        (2 : ℝ)⁻¹ ^ j - (2 : ℝ)⁻¹ ^ n by ring]
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity

private theorem mul_le_two_pow_mul_add_of_max_lt {a b j : ℕ}
    (h : max a b < 2 ^ (j + 1)) : a * b ≤ 2 ^ j * (a + b) := by
  rw [pow_succ'] at h
  rcases le_total a b with hab | hba <;> nlinarith [le_max_left a b, le_max_right a b]

/-! ### Part 3: Extracting a nonzero-filtered rank-1 family from a spiky decomposition -/

private theorem sum_card_filter_block_le {N : ℕ} (blk : Fin N → ℕ) (scale : Fin N → ℝ)
    (s : Finset ℕ) :
    ∑ b ∈ s, (Finset.univ.filter fun i : Fin N =>
      (if blk i = b then scale i else 0) ≠ 0).card ≤ N := by
  rw [← Finset.card_biUnion fun b₁ _ b₂ _ hne => Finset.disjoint_left.mpr fun i h₁ h₂ => by
    have h1 := (Finset.mem_filter.mp h₁).2
    have h2 := (Finset.mem_filter.mp h₂).2
    split_ifs at h1 h2
    · exact hne (by omega)
    all_goals contradiction]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)

/-- From a spiky decomposition of `H : Matrix (Fin N) (Fin N) ℝ` with `spikyRank H ≤ r`,
extract a finite nonzero-filtered rank-1 family with total wire weight `≤ 2 * r * N`. -/
theorem exists_rankOne_of_spikyRank_le {N r : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hr : spikyRank H ≤ r) :
    ∃ (I : Finset (Fin (spikyRank H) × ℕ))
      (rowVec colVec : (Fin (spikyRank H) × ℕ) → Fin N → ℝ),
      (∀ e ∈ I, (Finset.univ.filter fun i => rowVec e i ≠ 0).Nonempty) ∧
      (∀ e ∈ I, (Finset.univ.filter fun j => colVec e j ≠ 0).Nonempty) ∧
      (∀ i j, H i j = ∑ e ∈ I, rowVec e i * colVec e j) ∧
      (∑ e ∈ I, ((Finset.univ.filter fun i => rowVec e i ≠ 0).card +
                 (Finset.univ.filter fun j => colVec e j ≠ 0).card)) ≤ 2 * r * N := by
  classical
  obtain ⟨S, hsum⟩ := exists_spikyDecomp_of_spikyRank_eq H
  let B_all : Finset ℕ := Finset.univ.biUnion fun t : Fin (spikyRank H) =>
    Finset.univ.image (S t).rowBlock
  let rowVec (e : Fin (spikyRank H) × ℕ) (i : Fin N) : ℝ :=
    if (S e.1).rowBlock i = e.2 then (S e.1).rowScale i else 0
  let colVec (e : Fin (spikyRank H) × ℕ) (j : Fin N) : ℝ :=
    if (S e.1).colBlock j = e.2 then (S e.1).colScale j else 0
  let I : Finset (Fin (spikyRank H) × ℕ) := (Finset.univ ×ˢ B_all).filter fun e =>
    (Finset.univ.filter fun i => rowVec e i ≠ 0).Nonempty ∧
      (Finset.univ.filter fun j => colVec e j ≠ 0).Nonempty
  refine ⟨I, rowVec, colVec, fun _ he => (Finset.mem_filter.mp he).2.1,
    fun _ he => (Finset.mem_filter.mp he).2.2, ?_, ?_⟩
  · intro i j
    have hH : H i j = ∑ t : Fin (spikyRank H), (S t).toMatrix i j := by
      simpa only [_root_.Matrix.sum_apply] using congrFun (congrFun hsum.symm i) j
    rw [hH, Finset.sum_subset (Finset.filter_subset _ _) fun e he₀ heI =>
        by_contra fun hmul => heI (Finset.mem_filter.mpr ⟨he₀,
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, left_ne_zero_of_mul hmul⟩⟩,
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, right_ne_zero_of_mul hmul⟩⟩⟩),
      Finset.sum_product]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [SpikyMatrix.toMatrix_apply, Finset.sum_eq_single ((S t).rowBlock i)]
    · simp only [rowVec, colVec, ite_true, eq_comm (a := (S t).colBlock j), mul_ite, mul_zero]
    · intro b _ hne
      simp [rowVec, Ne.symm hne]
    · exact fun hnot => absurd (Finset.mem_biUnion.mpr
        ⟨t, Finset.mem_univ _, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) hnot
  · refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ?_
    rw [Finset.sum_product]
    refine (Finset.sum_le_sum (g := fun _ => N + N) fun t _ => by
      rw [Finset.sum_add_distrib]
      exact Nat.add_le_add (sum_card_filter_block_le (S t).rowBlock (S t).rowScale _)
        (sum_card_filter_block_le (S t).colBlock (S t).colScale _)).trans ?_
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
    nlinarith

/-! ### Part 4: Modular steps of the Core Block-Sampling Bound -/

private theorem log_max_card_mem_range {ι : Type*} {n : ℕ}
    (A B : ι → Finset (Fin (2 ^ n))) (e : ι) :
    Nat.log 2 (max (A e).card (B e).card) ∈ Finset.range (n + 1) := by
  have hs_le : max (A e).card (B e).card ≤ 2 ^ n :=
    max_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le
    ((Nat.log_mono_right (b := 2) hs_le).trans_eq (Nat.log_pow one_lt_two n)))

private theorem sum_dyadic_fibers_eq_wires {ι : Type*} {n : ℕ}
    (I : Finset ι) (A B : ι → Finset (Fin (2 ^ n))) :
    let sc (e : ι) : ℕ := Nat.log 2 (max (A e).card (B e).card)
    ∑ j ∈ Finset.range (n + 1),
      ∑ e ∈ I.filter (fun e => sc e = j), ((A e).card + (B e).card) =
      ∑ e ∈ I, ((A e).card + (B e).card) :=
  Finset.sum_fiberwise_of_maps_to (fun e _ => log_max_card_mem_range A B e) _

private theorem dyadic_large_count_sum_le {ι : Type*} {n : ℕ}
    (I : Finset ι) (A B : ι → Finset (Fin (2 ^ n)))
    (hA_ne : ∀ e ∈ I, (A e).Nonempty) :
    let sc (e : ι) : ℕ := Nat.log 2 (max (A e).card (B e).card)
    let Bj (j : ℕ) : Finset ι := I.filter fun e => sc e = j
    let mk (k : ℕ) : ℕ := ∑ j ∈ (Finset.range (n + 1)).filter (fun j => k ≤ j), (Bj j).card
    ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (mk k : ℝ) ≤
      2 * ((∑ e ∈ I, ((A e).card + (B e).card) : ℕ) : ℝ) := by
  classical
  intro sc Bj mk
  have hswap : ∑ k ∈ Finset.range (n + 1), 2 ^ k * mk k =
      ∑ j ∈ Finset.range (n + 1), (Bj j).card * ∑ k ∈ Finset.range (j + 1), 2 ^ k := by
    simp only [mk, Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hfilt : (Finset.range (n + 1)).filter (· ≤ j) = Finset.range (j + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      have := Finset.mem_range.mp hj
      omega
    rw [← Finset.sum_filter, hfilt]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hnat : ∑ k ∈ Finset.range (n + 1), 2 ^ k * mk k ≤
      2 * ∑ e ∈ I, ((A e).card + (B e).card) := by
    rw [hswap, ← sum_dyadic_fibers_eq_wires I A B, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hpow_le : 2 ^ j * (Bj j).card ≤ ∑ e ∈ Bj j, ((A e).card + (B e).card) := by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun e he => ?_
      obtain ⟨heI, hsc⟩ := Finset.mem_filter.mp he
      have hpos : 0 < max (A e).card (B e).card :=
        (Finset.card_pos.mpr (hA_ne e heI)).trans_le (le_max_left _ _)
      have h2j : 2 ^ j ≤ max (A e).card (B e).card := hsc ▸ Nat.pow_log_le_self 2 hpos.ne'
      omega
    change (Bj j).card * ∑ k ∈ Finset.range (j + 1), 2 ^ k ≤
      2 * ∑ e ∈ Bj j, ((A e).card + (B e).card)
    nlinarith [sum_two_pow_range_le_nat j]
  exact_mod_cast hnat

private theorem dyadic_small_area_sum_le {ι : Type*} {n : ℕ}
    (I : Finset ι) (A B : ι → Finset (Fin (2 ^ n))) :
    let sc (e : ι) : ℕ := Nat.log 2 (max (A e).card (B e).card)
    let Bj (j : ℕ) : Finset ι := I.filter fun e => sc e = j
    let Sk (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, ∑ e ∈ Bj j, (A e).card * (B e).card
    ∑ k ∈ Finset.range (n + 1), (Sk k : ℝ) / (2 : ℝ) ^ k ≤
      ((∑ e ∈ I, ((A e).card + (B e).card) : ℕ) : ℝ) := by
  classical
  intro sc Bj Sk
  let wj (j : ℕ) : ℕ := ∑ e ∈ Bj j, ((A e).card + (B e).card)
  let aj (j : ℕ) : ℝ := ((∑ e ∈ Bj j, (A e).card * (B e).card : ℕ) : ℝ)
  have haj_le (j : ℕ) : aj j ≤ (2 : ℝ) ^ j * (wj j : ℝ) := by
    have hnat : ∑ e ∈ Bj j, (A e).card * (B e).card ≤ 2 ^ j * wj j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e he => mul_le_two_pow_mul_add_of_max_lt
        ((Finset.mem_filter.mp he).2 ▸ Nat.lt_pow_succ_log_self one_lt_two _)
    dsimp only [aj]
    exact_mod_cast hnat
  have hswap : ∑ k ∈ Finset.range (n + 1), (Sk k : ℝ) / (2 : ℝ) ^ k =
      ∑ j ∈ Finset.range (n + 1),
        aj j * ∑ k ∈ Finset.Ico (j + 1) (n + 1), ((2 : ℝ) ^ k)⁻¹ := by
    have h1 : ∑ k ∈ Finset.range (n + 1), (Sk k : ℝ) / (2 : ℝ) ^ k =
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          if j < k then aj j * ((2 : ℝ) ^ k)⁻¹ else 0 :=
      Finset.sum_congr rfl fun k hk => by
        have hfilt : (Finset.range (n + 1)).filter (· < k) = Finset.range k := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          have := Finset.mem_range.mp hk
          omega
        rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, div_eq_mul_inv]
        simp only [Sk, aj, Nat.cast_sum]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfilt : (Finset.range (n + 1)).filter (j < ·) = Finset.Ico (j + 1) (n + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [← Finset.sum_filter, hfilt, ← Finset.mul_sum]
  rw [hswap]
  calc ∑ j ∈ Finset.range (n + 1), aj j * ∑ k ∈ Finset.Ico (j + 1) (n + 1), ((2 : ℝ) ^ k)⁻¹
      ≤ ∑ j ∈ Finset.range (n + 1), ((2 : ℝ) ^ j * (wj j : ℝ)) * ((2 : ℝ) ^ j)⁻¹ :=
        Finset.sum_le_sum fun j _ => mul_le_mul (haj_le j) (sum_inv_two_pow_Ico_le j n)
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = ∑ j ∈ Finset.range (n + 1), (wj j : ℝ) :=
        Finset.sum_congr rfl fun j _ => by
          rw [mul_right_comm, mul_inv_cancel₀ (by positivity), one_mul]
    _ = ((∑ e ∈ I, ((A e).card + (B e).card) : ℕ) : ℝ) := by
        exact_mod_cast sum_dyadic_fibers_eq_wires I A B

private theorem sum_Icc_shift_le_range {k_min k_max t n : ℕ} (ht : k_max + t ≤ n)
    (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ∑ k ∈ Finset.Icc k_min k_max, f (k + t) ≤ ∑ j ∈ Finset.range (n + 1), f j := by
  rw [← Finset.sum_image (f := f) (g := (· + t)) (fun a _ b _ (h : a + t = b + t) => by omega)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => hf j)
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
  have := (Finset.mem_Icc.mp hk).2
  exact Finset.mem_range.mpr (by omega)

private theorem sum_filter_eq_sum_fiber {ι : Type*} (I : Finset ι)
    (sc : ι → ℕ) (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (f : ι → ℕ)
    (hiff : ∀ e ∈ I, P (sc e) ↔ sc e ∈ S) :
    ∑ e ∈ I.filter (fun e => P (sc e)), f e =
      ∑ j ∈ S, ∑ e ∈ I.filter (fun e => sc e = j), f e := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun e he => (hiff e (Finset.mem_filter.mp he).1).mp (Finset.mem_filter.mp he).2) f]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr ?_ fun _ _ => rfl
  ext e
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨heI, _⟩, h⟩ => ⟨heI, h⟩, fun ⟨heI, h⟩ => ⟨⟨heI, (hiff e heI).mpr (h ▸ hj)⟩, h⟩⟩

private theorem exists_good_scale_index {ι : Type*} {n L : ℕ} {ρ' : ℝ}
    (I : Finset ι) (A B : ι → Finset (Fin (2 ^ n)))
    (hA_ne : ∀ e ∈ I, (A e).Nonempty)
    (hL : 1 ≤ L) (hHyp1 : n / 6 + L ≤ n / 3)
    (hHyp2 : ((∑ e ∈ I, ((A e).card + (B e).card) : ℕ) : ℝ) ≤
      ρ' * ((2 ^ n : ℕ) : ℝ) * (((n / 3 - L) - n / 6 + 1 : ℕ) : ℝ)) :
    let sc (e : ι) : ℕ := Nat.log 2 (max (A e).card (B e).card)
    let Bj (j : ℕ) : Finset ι := I.filter fun e => sc e = j
    let wj (j : ℕ) : ℕ := ∑ e ∈ Bj j, ((A e).card + (B e).card)
    let mk (k : ℕ) : ℕ := ∑ j ∈ (Finset.range (n + 1)).filter (fun j => k ≤ j), (Bj j).card
    let Sk (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, ∑ e ∈ Bj j, (A e).card * (B e).card
    ∃ k : ℕ, n / 6 ≤ k ∧ k ≤ n / 3 - L ∧
      (2 : ℝ) ^ (k + L) * (mk (k + L) : ℝ) ≤ 6 * ρ' * ((2 ^ n : ℕ) : ℝ) ∧
      (Sk k : ℝ) ≤ 3 * ρ' * ((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ k ∧
      ∑ j ∈ Finset.Ico k (k + L), (wj j : ℝ) ≤ 3 * (L : ℝ) * ρ' * ((2 ^ n : ℕ) : ℝ) := by
  classical
  intro sc Bj wj mk Sk
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let W : ℕ := ∑ e ∈ I, ((A e).card + (B e).card)
  let win : Finset ℕ := Finset.Icc (n / 6) (n / 3 - L)
  let Ak (k : ℕ) : ℝ := (2 : ℝ) ^ (k + L) * (mk (k + L) : ℝ)
  let Bk (k : ℕ) : ℝ := (Sk k : ℝ) / (2 : ℝ) ^ k
  let Wmid (k : ℕ) : ℝ := ∑ j ∈ Finset.Ico k (k + L), (wj j : ℝ)
  let Ψ (k : ℕ) : ℝ := (L : ℝ) * Ak k + 2 * (L : ℝ) * Bk k + 2 * Wmid k
  have hsum_Ak : ∑ k ∈ win, Ak k ≤ 2 * (W : ℝ) :=
    (sum_Icc_shift_le_range (by omega : n / 3 - L + L ≤ n)
      (fun t => (2 : ℝ) ^ t * (mk t : ℝ)) (fun _ => by positivity)).trans
      (dyadic_large_count_sum_le I A B hA_ne)
  have hsum_Bk : ∑ k ∈ win, Bk k ≤ (W : ℝ) :=
    (sum_Icc_shift_le_range (by omega : n / 3 - L + 0 ≤ n) Bk (fun _ => by positivity)).trans
      (dyadic_small_area_sum_le I A B)
  have hsum_Wmid : ∑ k ∈ win, Wmid k ≤ (L : ℝ) * (W : ℝ) := by
    have hshift : ∑ k ∈ win, Wmid k = ∑ t ∈ Finset.range L, ∑ k ∈ win, (wj (k + t) : ℝ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => by
        dsimp only [Wmid]
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    rw [hshift]
    refine (Finset.sum_le_sum (g := fun _ => (W : ℝ)) fun t ht =>
      (sum_Icc_shift_le_range
        ((Nat.add_le_add_left (Finset.mem_range.mp ht).le _).trans (by omega) :
          n / 3 - L + t ≤ n)
        (fun j => (wj j : ℝ)) (fun _ => Nat.cast_nonneg _)).trans
        (by exact_mod_cast (sum_dyadic_fibers_eq_wires I A B).le)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsum_Ψ : ∑ k ∈ win, Ψ k ≤ ∑ _k ∈ win, (6 * (L : ℝ) * ρ' * ((2 ^ n : ℕ) : ℝ)) := by
    have h1 : ∑ k ∈ win, Ψ k =
        (L : ℝ) * ∑ k ∈ win, Ak k + 2 * (L : ℝ) * ∑ k ∈ win, Bk k + 2 * ∑ k ∈ win, Wmid k := by
      sum_ring [Ψ]
    have h3 : ∑ _k ∈ win, (6 * (L : ℝ) * ρ' * ((2 ^ n : ℕ) : ℝ)) =
        6 * (L : ℝ) * (ρ' * ((2 ^ n : ℕ) : ℝ) * (((n / 3 - L) - n / 6 + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
        show n / 3 - L + 1 - n / 6 = n / 3 - L - n / 6 + 1 by omega]
      ring
    rw [h1, h3]
    nlinarith [hsum_Ak, hsum_Bk, hsum_Wmid, hHyp2, hL_pos]
  obtain ⟨k, hk_win, hΨk⟩ :=
    Finset.exists_le_of_sum_le ⟨n / 6, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ hsum_Ψ
  have hAk_nn : 0 ≤ Ak k := by positivity
  have hBk_nn : 0 ≤ Bk k := by positivity
  have hWmid_nn : 0 ≤ Wmid k := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  dsimp only [Ψ] at hΨk
  refine ⟨k, (Finset.mem_Icc.mp hk_win).1, (Finset.mem_Icc.mp hk_win).2,
    by nlinarith, (div_le_iff₀ (by positivity)).mp (by nlinarith), by nlinarith⟩

/-- Steps 1 & 2: Dyadic scale partition, wire identities, and window averaging. -/
private theorem exists_good_scale_partition {ι : Type*} [DecidableEq ι]
    {n L : ℕ} {ρ' : ℝ}
    (I : Finset ι) (A B : ι → Finset (Fin (2 ^ n)))
    (hA_ne : ∀ e ∈ I, (A e).Nonempty)
    (hL : 1 ≤ L) (hHyp1 : n / 6 + L ≤ n / 3)
    (hHyp2 : ((∑ e ∈ I, ((A e).card + (B e).card) : ℕ) : ℝ) ≤
      ρ' * ((2 ^ n : ℕ) : ℝ) * (((n / 3 - L) - n / 6 + 1 : ℕ) : ℝ)) :
    ∃ (k : ℕ) (Small Mid Large : Finset ι),
      n / 6 ≤ k ∧ k ≤ n / 3 - L ∧
      I = Small ∪ (Mid ∪ Large) ∧
      Disjoint Small (Mid ∪ Large) ∧ Disjoint Mid Large ∧
      (2 : ℝ) ^ (k + L) * (Large.card : ℝ) ≤ 6 * ρ' * ((2 ^ n : ℕ) : ℝ) ∧
      ((∑ e ∈ Small, (A e).card * (B e).card : ℕ) : ℝ) ≤
        3 * ρ' * ((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ k ∧
      ((∑ e ∈ Mid, ((A e).card + (B e).card) : ℕ) : ℝ) ≤
        3 * (L : ℝ) * ρ' * ((2 ^ n : ℕ) : ℝ) ∧
      (Mid.card : ℝ) * (2 : ℝ) ^ k ≤ 3 * (L : ℝ) * ρ' * ((2 ^ n : ℕ) : ℝ) ∧
      (∀ e ∈ Mid, (A e).card ≤ 2 ^ (k + L)) := by
  classical
  let sc (e : ι) : ℕ := Nat.log 2 (max (A e).card (B e).card)
  let Bj (j : ℕ) : Finset ι := I.filter fun e => sc e = j
  obtain ⟨k, hk_lo, hk_hi, hAk_le, hSk_le, hWmid_le⟩ :=
    exists_good_scale_index I A B hA_ne hL hHyp1 hHyp2
  let Small : Finset ι := I.filter fun e => sc e < k
  let Mid : Finset ι := I.filter fun e => k ≤ sc e ∧ sc e < k + L
  let Large : Finset ι := I.filter fun e => k + L ≤ sc e
  have hLarge_card : Large.card =
      ∑ j ∈ (Finset.range (n + 1)).filter (k + L ≤ ·), (Bj j).card := by
    rw [Finset.card_eq_sum_ones,
      sum_filter_eq_sum_fiber I sc ((Finset.range (n + 1)).filter (k + L ≤ ·)) (k + L ≤ ·)
        (fun _ => 1) fun e _ =>
          ⟨fun h => Finset.mem_filter.mpr ⟨log_max_card_mem_range A B e, h⟩,
           fun h => (Finset.mem_filter.mp h).2⟩]
    exact Finset.sum_congr rfl fun j _ => by simp [Bj]
  have hSmall_sum : ∑ e ∈ Small, (A e).card * (B e).card =
      ∑ j ∈ Finset.range k, ∑ e ∈ Bj j, (A e).card * (B e).card :=
    sum_filter_eq_sum_fiber I sc (Finset.range k) (· < k) _ fun _ _ => Finset.mem_range.symm
  have hMid_wires : ((∑ e ∈ Mid, ((A e).card + (B e).card) : ℕ) : ℝ) =
      ∑ j ∈ Finset.Ico k (k + L), ((∑ e ∈ Bj j, ((A e).card + (B e).card) : ℕ) : ℝ) := by
    rw [sum_filter_eq_sum_fiber I sc (Finset.Ico k (k + L)) (fun x => k ≤ x ∧ x < k + L) _
      fun _ _ => Finset.mem_Ico.symm, Nat.cast_sum]
  have hMid_card_le : (Mid.card : ℝ) * (2 : ℝ) ^ k ≤ 3 * (L : ℝ) * ρ' * ((2 ^ n : ℕ) : ℝ) := by
    have hnat : Mid.card * 2 ^ k ≤ ∑ e ∈ Mid, ((A e).card + (B e).card) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun e he => ?_
      have hm := Finset.mem_filter.mp he
      have hpos : 0 < max (A e).card (B e).card :=
        (Finset.card_pos.mpr (hA_ne e hm.1)).trans_le (le_max_left _ _)
      have h1 := (Nat.pow_le_pow_right (by norm_num) hm.2.1).trans (Nat.pow_log_le_self 2 hpos.ne')
      omega
    cast_linarith [hnat, hMid_wires, hWmid_le]
  refine ⟨k, Small, Mid, Large, hk_lo, hk_hi, ?_, ?_, ?_, hLarge_card.symm ▸ hAk_le,
    hSmall_sum.symm ▸ hSk_le, hMid_wires.symm ▸ hWmid_le, hMid_card_le, fun e he => ?_⟩
  · ext e
    simp only [Small, Mid, Large, Finset.mem_union, Finset.mem_filter]
    grind
  · exact Finset.disjoint_left.mpr fun e h1 h2 => by
      simp only [Small, Mid, Large, Finset.mem_union, Finset.mem_filter] at h1 h2
      omega
  · exact Finset.disjoint_left.mpr fun e h1 h2 => by
      simp only [Mid, Large, Finset.mem_filter] at h1 h2
      omega
  · have hm := (Finset.mem_filter.mp he).2
    dsimp only [sc] at hm
    exact (le_max_left (A e).card (B e).card).trans <|
      (Nat.lt_pow_succ_log_self one_lt_two (max (A e).card (B e).card)).le.trans <|
      Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Step 3: Row-degree pruning produces `A₀ ⊆ Fin N` of size `≥ N / 2` with `d(x) ≤ D`. -/
private theorem row_degree_pruning {ι : Type*} {N L D : ℕ} {ρ' : ℝ}
    (Mid : Finset ι) (A B : ι → Finset (Fin N))
    (hN_pos : 0 < N)
    (hMid_wires : ((∑ e ∈ Mid, ((A e).card + (B e).card) : ℕ) : ℝ) ≤
      3 * (L : ℝ) * ρ' * (N : ℝ))
    (hHyp3 : 6 * (L : ℝ) * ρ' < (D : ℝ) + 1) :
    (N : ℝ) / 2 ≤ ((Finset.univ.filter fun x : Fin N =>
      (Mid.filter fun e => x ∈ A e).card ≤ D).card : ℝ) := by
  classical
  let d (x : Fin N) : ℕ := (Mid.filter fun e => x ∈ A e).card
  let A₀ : Finset (Fin N) := Finset.univ.filter fun x : Fin N => d x ≤ D
  have hsum_d : ∑ x : Fin N, d x ≤ ∑ e ∈ Mid, ((A e).card + (B e).card) := by
    have hdc : ∑ x : Fin N, d x = ∑ e ∈ Mid, (A e).card := by
      simp_rw [d, Finset.card_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ => by simp
    exact hdc.le.trans (Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _)
  have hcompl_sum : (Finset.univ \ A₀).card * (D + 1) ≤ ∑ x : Fin N, d x := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun x hx => ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    have hnot : ¬ d x ≤ D := fun h =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    omega
  have hcompl_R : ((Finset.univ \ A₀).card : ℝ) * ((D : ℝ) + 1) ≤ 3 * (L : ℝ) * ρ' * (N : ℝ) :=
    (by exact_mod_cast hcompl_sum.trans hsum_d :
      ((Finset.univ \ A₀).card : ℝ) * ((D : ℝ) + 1) ≤ _).trans hMid_wires
  have hpart : A₀.card + (Finset.univ \ A₀).card = N := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A₀)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hcompl_lt : ((Finset.univ \ A₀).card : ℝ) < (N : ℝ) / 2 :=
    lt_of_mul_lt_mul_right (by nlinarith [hHyp3, hNR_pos] :
      ((Finset.univ \ A₀).card : ℝ) * ((D : ℝ) + 1) < ((N : ℝ) / 2) * ((D : ℝ) + 1))
      (by positivity)
  cast_linarith [hpart, hcompl_lt]

private theorem bernoulli_subset_prob {ι : Type*} [DecidableEq ι] {N D : ℕ} {p α : ℝ}
    (Mid : Finset ι) (A : ι → Finset (Fin N)) (A₀ S : Finset (Fin N))
    (hA₀_deg : ∀ x ∈ A₀, (Mid.filter fun e => x ∈ A e).card ≤ D)
    (hα_pow_D : α ^ D = p) (hSA₀ : S ⊆ A₀)
    (hdisj : (S : Set (Fin N)).PairwiseDisjoint fun u => Mid.filter fun e => u ∈ A e) :
    let M (u : Fin N) : Finset ι := Mid.filter fun e => u ∈ A e
    let q (u : Fin N) : ℝ := α ^ (D - (M u).card)
    ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
      bernoulliWeight Mid (fun _ => α) Z * bernoulliWeight A₀ q Wset *
        (if S ⊆ Wset.filter (fun u => M u ⊆ Z) then (1 : ℝ) else 0) = p ^ S.card := by
  intro M q
  have hfactor (Z : Finset ι) (Wset : Finset (Fin N)) :
      bernoulliWeight Mid (fun _ => α) Z * bernoulliWeight A₀ q Wset *
        (if S ⊆ Wset.filter (fun u => M u ⊆ Z) then (1 : ℝ) else 0) =
      (if S.biUnion M ⊆ Z then bernoulliWeight Mid (fun _ => α) Z else 0) *
        (if S ⊆ Wset then bernoulliWeight A₀ q Wset else 0) := by
    have hiff : S ⊆ Wset.filter (fun u => M u ⊆ Z) ↔ S.biUnion M ⊆ Z ∧ S ⊆ Wset := by
      simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun h => ⟨fun _ ⟨_, hu, he⟩ => (h hu).2 he, fun _ hu => (h hu).1⟩,
        fun ⟨h1, h2⟩ _ hu => ⟨h2 hu, fun _ he => h1 ⟨_, hu, he⟩⟩⟩
    simp only [hiff]
    by_cases h1 : S.biUnion M ⊆ Z <;> by_cases h2 : S ⊆ Wset <;> simp [h1, h2]
  simp_rw [hfactor]
  rw [← Finset.sum_mul_sum, ← Finset.sum_filter, ← Finset.sum_filter,
    sum_bernoulliWeight_subset Mid (S.biUnion M)
      (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _) _,
    sum_bernoulliWeight_subset A₀ S hSA₀ q, Finset.prod_biUnion hdisj, ← Finset.prod_mul_distrib,
    ← Finset.prod_const]
  refine Finset.prod_congr rfl fun u hu => ?_
  rw [Finset.prod_const, mul_comm]
  dsimp only [q]
  rw [← pow_add, Nat.sub_add_cancel (hA₀_deg u (hSA₀ hu)), hα_pow_D]

private theorem expected_product_eq_sub_bad {ι : Type*} [DecidableEq ι] {N D : ℕ} {p α : ℝ}
    (Small Mid : Finset ι) (A B : ι → Finset (Fin N)) (A₀ : Finset (Fin N))
    (hA₀_deg : ∀ x ∈ A₀, (Mid.filter fun e => x ∈ A e).card ≤ D)
    (hα_pow_D : α ^ D = p) :
    let M (x : Fin N) : Finset ι := Mid.filter fun e => x ∈ A e
    let q (x : Fin N) : ℝ := α ^ (D - (M x).card)
    let μZ (Z : Finset ι) : ℝ := bernoulliWeight Mid (fun _ => α) Z
    let μW (Wset : Finset (Fin N)) : ℝ := bernoulliWeight A₀ q Wset
    let X (Z : Finset ι) (Wset : Finset (Fin N)) : Finset (Fin N) :=
      Wset.filter fun x => M x ⊆ Z
    let Y (Z : Finset ι) (Wset : Finset (Fin N)) : Finset (Fin N) :=
      Finset.univ.filter fun y => ∀ e ∈ Small, y ∈ B e → Disjoint (A e) (X Z Wset)
    (∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
        μZ Z * μW Wset * ((X Z Wset).card : ℝ) * ((Y Z Wset).card : ℝ)) =
      p * (A₀.card : ℝ) * (N : ℝ) -
      ∑ x ∈ A₀, ∑ y : Fin N, ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
        μZ Z * μW Wset * (if x ∈ X Z Wset ∧ y ∉ Y Z Wset then (1 : ℝ) else 0) := by
  intro M q μZ μW X Y
  have hX_sum (Z : Finset ι) {Wset : Finset (Fin N)} (hW : Wset ∈ A₀.powerset) :
      ∑ x ∈ A₀, (if x ∈ X Z Wset then (1 : ℝ) else 0) = ((X Z Wset).card : ℝ) := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr ((Finset.filter_subset _ _).trans (Finset.mem_powerset.mp hW))]
  have hcard_prod (Z : Finset ι) {Wset : Finset (Fin N)} (hW : Wset ∈ A₀.powerset) :
      ((X Z Wset).card : ℝ) * ((Y Z Wset).card : ℝ) = ((X Z Wset).card : ℝ) * (N : ℝ) -
        ∑ x ∈ A₀, ∑ y : Fin N, if x ∈ X Z Wset ∧ y ∉ Y Z Wset then (1 : ℝ) else 0 := by
    have hYc : ∑ y : Fin N, (if y ∉ Y Z Wset then (1 : ℝ) else 0) = (((Y Z Wset)ᶜ).card : ℝ) := by
      simp only [← Finset.mem_compl, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    have hbad : ∑ x ∈ A₀, ∑ y : Fin N, (if x ∈ X Z Wset ∧ y ∉ Y Z Wset then (1 : ℝ) else 0) =
        ((X Z Wset).card : ℝ) * (((Y Z Wset)ᶜ).card : ℝ) := by
      rw [← hX_sum Z hW, ← hYc, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun _ _ => by
        by_cases hx : x ∈ X Z Wset <;> simp [hx]
    have hYR : ((Y Z Wset).card : ℝ) + (((Y Z Wset)ᶜ).card : ℝ) = (N : ℝ) := by
      exact_mod_cast (Finset.card_add_card_compl (Y Z Wset)).trans (Fintype.card_fin N)
    rw [hbad, ← hYR]
    ring
  have hmain : ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
        μZ Z * μW Wset * ((X Z Wset).card : ℝ) * (N : ℝ) = p * (A₀.card : ℝ) * (N : ℝ) := by
    have h1 : ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset, μZ Z * μW Wset * ((X Z Wset).card : ℝ) =
        ∑ x ∈ A₀, ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
          μZ Z * μW Wset * (if x ∈ X Z Wset then (1 : ℝ) else 0) := by
      trans ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset, ∑ x ∈ A₀,
          μZ Z * μW Wset * (if x ∈ X Z Wset then (1 : ℝ) else 0)
      · exact Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun Wset hW => by
          rw [← Finset.mul_sum, hX_sum Z hW]
      · sum_ring
    simp_rw [← Finset.sum_mul]
    rw [h1]
    congr 1
    trans ∑ _x ∈ A₀, p
    · exact Finset.sum_congr rfl fun x hx => by
        simpa only [Finset.singleton_subset_iff, Finset.card_singleton, pow_one] using
          bernoulli_subset_prob Mid A A₀ {x} hA₀_deg hα_pow_D
            (Finset.singleton_subset_iff.mpr hx) (by simp)
    · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← hmain]
  trans ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
      (μZ Z * μW Wset * ((X Z Wset).card : ℝ) * (N : ℝ) -
        μZ Z * μW Wset * ∑ x ∈ A₀, ∑ y : Fin N, if x ∈ X Z Wset ∧ y ∉ Y Z Wset then (1 : ℝ) else 0)
  · exact Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun Wset hW => by
      rw [mul_assoc, hcard_prod Z hW, mul_sub, ← mul_assoc]
  · sum_ring

private theorem bad_indicator_le_sum_pairs {ι : Type*} {N : ℕ}
    (Small : Finset ι) (A B : ι → Finset (Fin N)) (A₀ : Finset (Fin N))
    (X : Finset (Fin N)) (hXA₀ : X ⊆ A₀) (x y : Fin N) :
    let Y : Finset (Fin N) :=
      Finset.univ.filter fun u => ∀ e ∈ Small, u ∈ B e → Disjoint (A e) X
    (if x ∈ X ∧ y ∉ Y then (1 : ℝ) else 0) ≤
      ∑ e ∈ Small.filter (fun e => y ∈ B e), ∑ x' ∈ A e ∩ A₀,
        (if x ∈ X ∧ x' ∈ X then (1 : ℝ) else 0) := by
  intro Y
  split_ifs with hxy
  · have hnotY : ¬ (∀ e ∈ Small, y ∈ B e → Disjoint (A e) X) := fun hall =>
      hxy.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
    push Not at hnotY
    obtain ⟨e, heS, hyB, hnotDisj⟩ := hnotY
    obtain ⟨x', hx'A, hx'X⟩ := Finset.not_disjoint_iff.mp hnotDisj
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun e' => ∑ x'' ∈ A e' ∩ A₀, if x ∈ X ∧ x'' ∈ X then (1 : ℝ) else 0)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_filter.mpr ⟨heS, hyB⟩))
    exact (by simp [hxy.1, hx'X] : (1 : ℝ) = if x ∈ X ∧ x' ∈ X then 1 else 0).trans_le
      (Finset.single_le_sum (f := fun x'' => if x ∈ X ∧ x'' ∈ X then (1 : ℝ) else 0)
        (fun _ _ => by positivity) (Finset.mem_inter.mpr ⟨hx'A, hXA₀ hx'X⟩))
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

private theorem bernoulliWeight_prod_nonneg {ι : Type*} [DecidableEq ι] {N D : ℕ} {α : ℝ}
    (Mid : Finset ι) (A : ι → Finset (Fin N)) (A₀ : Finset (Fin N))
    (hα_pos : 0 < α) (hα_le_one : α ≤ 1)
    {Z : Finset ι} (hZ : Z ∈ Mid.powerset) {Wset : Finset (Fin N)} (hW : Wset ∈ A₀.powerset) :
    0 ≤ bernoulliWeight Mid (fun _ => α) Z *
      bernoulliWeight A₀ (fun x => α ^ (D - (Mid.filter fun e => x ∈ A e).card)) Wset :=
  mul_nonneg
    (bernoulliWeight_nonneg (fun _ _ => ⟨hα_pos.le, hα_le_one⟩) (Finset.mem_powerset.mp hZ))
    (bernoulliWeight_nonneg
      (fun _ _ => ⟨pow_nonneg hα_pos.le _, pow_le_one₀ hα_pos.le hα_le_one⟩)
      (Finset.mem_powerset.mp hW))

private theorem sum_bernoulli_pair_prob_le {ι : Type*} [DecidableEq ι] {N k L D : ℕ} {p α : ℝ}
    (Mid : Finset ι) (A : ι → Finset (Fin N)) (A₀ : Finset (Fin N))
    (hA₀_deg : ∀ x ∈ A₀, (Mid.filter fun e => x ∈ A e).card ≤ D)
    (hMid_row_le : ∀ e ∈ Mid, (A e).card ≤ 2 ^ (k + L))
    (hp_pos : 0 < p) (hα_pos : 0 < α) (hα_le_one : α ≤ 1) (hα_pow_D : α ^ D = p)
    {x' : Fin N} (hx' : x' ∈ A₀) :
    let M (x : Fin N) : Finset ι := Mid.filter fun e => x ∈ A e
    let q (x : Fin N) : ℝ := α ^ (D - (M x).card)
    let X (Z : Finset ι) (Wset : Finset (Fin N)) : Finset (Fin N) :=
      Wset.filter fun x => M x ⊆ Z
    ∑ x ∈ A₀, ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
      bernoulliWeight Mid (fun _ => α) Z * bernoulliWeight A₀ q Wset *
        (if x ∈ X Z Wset ∧ x' ∈ X Z Wset then (1 : ℝ) else 0) ≤
      (A₀.card : ℝ) * p ^ 2 + (1 + (D : ℝ) * (2 : ℝ) ^ (k + L)) * p := by
  intro M q X
  let P2 (x : Fin N) : ℝ := ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
    bernoulliWeight Mid (fun _ => α) Z * bernoulliWeight A₀ q Wset *
      (if x ∈ X Z Wset ∧ x' ∈ X Z Wset then (1 : ℝ) else 0)
  have hPr_pair_le (x : Fin N) : P2 x ≤ p := by
    have h1 := bernoulli_subset_prob Mid A A₀ {x'} hA₀_deg hα_pow_D
      (Finset.singleton_subset_iff.mpr hx') (by simp)
    simp only [Finset.singleton_subset_iff, Finset.card_singleton, pow_one] at h1
    rw [← h1]
    refine Finset.sum_le_sum fun Z hZ => Finset.sum_le_sum fun Wset hW =>
      mul_le_mul_of_nonneg_left ?_ (bernoulliWeight_prod_nonneg Mid A A₀ hα_pos hα_le_one hZ hW)
    by_cases h1 : x ∈ X Z Wset <;> by_cases h2 : x' ∈ X Z Wset <;> simp [X, M, h1, h2]
  let Bad : Finset (Fin N) := insert x' ((M x').biUnion A)
  have hBad_card : Bad.card ≤ 1 + D * 2 ^ (k + L) :=
    (Finset.card_insert_le _ _).trans <| Nat.add_le_add_right
      (Finset.card_biUnion_le.trans <|
        ((Finset.sum_le_card_nsmul _ _ _ fun e he =>
          hMid_row_le e (Finset.mem_filter.mp he).1).trans_eq (smul_eq_mul _ _)).trans
          (Nat.mul_le_mul_right _ (hA₀_deg x' hx'))) 1 |>.trans_eq (add_comm _ 1)
  change ∑ x ∈ A₀, P2 x ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not A₀ (· ∈ Bad)]
  have h1 : ∑ x ∈ A₀.filter (· ∈ Bad), P2 x ≤ (1 + (D : ℝ) * (2 : ℝ) ^ (k + L)) * p :=
    (Finset.sum_le_sum fun x _ => hPr_pair_le x).trans <| by
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hp_pos.le
      exact_mod_cast (Finset.card_le_card fun _ hx => (Finset.mem_filter.mp hx).2).trans hBad_card
  have h2 : ∑ x ∈ A₀.filter (· ∉ Bad), P2 x ≤ (A₀.card : ℝ) * p ^ 2 := by
    have heq : ∑ x ∈ A₀.filter (· ∉ Bad), P2 x = ((A₀.filter (· ∉ Bad)).card : ℝ) * p ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hxA₀, hxBad⟩ := Finset.mem_filter.mp hx
      have hne : x ≠ x' := fun h => hxBad (h ▸ Finset.mem_insert_self x' _)
      have hpd : (({x, x'} : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint M := by
        rw [Finset.coe_insert, Finset.coe_singleton, Set.pairwiseDisjoint_insert_of_notMem hne]
        refine ⟨Set.pairwiseDisjoint_singleton _ _, fun _ h => (Set.mem_singleton_iff.mp h) ▸
          Finset.disjoint_left.mpr fun e he₁ he₂ => hxBad (Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨e, he₂, (Finset.mem_filter.mp he₁).2⟩))⟩
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
        Finset.card_pair hne] using bernoulli_subset_prob Mid A A₀ {x, x'} hA₀_deg hα_pow_D
          (Finset.insert_subset_iff.mpr ⟨hxA₀, Finset.singleton_subset_iff.mpr hx'⟩) hpd
    rw [heq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le A₀ _) (sq_nonneg p)
  linarith only [h1, h2]

private theorem expected_bad_pair_sum_le {ι : Type*} [DecidableEq ι] {N k L D : ℕ} {p α : ℝ}
    (Small Mid : Finset ι) (A B : ι → Finset (Fin N)) (A₀ : Finset (Fin N))
    (hA₀_deg : ∀ x ∈ A₀, (Mid.filter fun e => x ∈ A e).card ≤ D)
    (hMid_row_le : ∀ e ∈ Mid, (A e).card ≤ 2 ^ (k + L))
    (hp_pos : 0 < p) (hα_pos : 0 < α) (hα_le_one : α ≤ 1) (hα_pow_D : α ^ D = p) :
    let M (x : Fin N) : Finset ι := Mid.filter fun e => x ∈ A e
    let q (x : Fin N) : ℝ := α ^ (D - (M x).card)
    let μZ (Z : Finset ι) : ℝ := bernoulliWeight Mid (fun _ => α) Z
    let μW (Wset : Finset (Fin N)) : ℝ := bernoulliWeight A₀ q Wset
    let X (Z : Finset ι) (Wset : Finset (Fin N)) : Finset (Fin N) :=
      Wset.filter fun x => M x ⊆ Z
    let Y (Z : Finset ι) (Wset : Finset (Fin N)) : Finset (Fin N) :=
      Finset.univ.filter fun y => ∀ e ∈ Small, y ∈ B e → Disjoint (A e) (X Z Wset)
    (∑ x ∈ A₀, ∑ y : Fin N, ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
      μZ Z * μW Wset * (if x ∈ X Z Wset ∧ y ∉ Y Z Wset then (1 : ℝ) else 0)) ≤
    ((∑ e ∈ Small, (A e).card * (B e).card : ℕ) : ℝ) *
      ((A₀.card : ℝ) * p ^ 2 + (1 + (D : ℝ) * (2 : ℝ) ^ (k + L)) * p) := by
  intro M q μZ μW X Y
  let P2 (x x' : Fin N) : ℝ := ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
    μZ Z * μW Wset * (if x ∈ X Z Wset ∧ x' ∈ X Z Wset then (1 : ℝ) else 0)
  calc _ ≤ ∑ x ∈ A₀, ∑ y : Fin N, ∑ e ∈ Small.filter (y ∈ B ·), ∑ x' ∈ A e ∩ A₀, P2 x x' :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          (Finset.sum_le_sum fun Z hZ => Finset.sum_le_sum fun Wset hW =>
            mul_le_mul_of_nonneg_left
              (bad_indicator_le_sum_pairs Small A B A₀ (X Z Wset)
                ((Finset.filter_subset _ _).trans (Finset.mem_powerset.mp hW)) x y)
              (bernoulliWeight_prod_nonneg Mid A A₀ hα_pos hα_le_one hZ hW)).trans_eq
            (by sum_ring [P2])
    _ = ∑ e ∈ Small, ((B e).card : ℝ) * ∑ x' ∈ A e ∩ A₀, ∑ x ∈ A₀, P2 x x' := by
        have h1 (x) :
            (∑ y : Fin N, ∑ e ∈ Small.filter (y ∈ B ·), ∑ x' ∈ A e ∩ A₀, P2 x x') =
            ∑ e ∈ Small, ((B e).card : ℝ) * ∑ x' ∈ A e ∩ A₀, P2 x x' := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun e _ => by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul]
        simp_rw [h1]
        sum_ring
    _ ≤ ∑ e ∈ Small, ((B e).card : ℝ) *
          (((A e).card : ℝ) * ((A₀.card : ℝ) * p ^ 2 + (1 + (D : ℝ) * (2 : ℝ) ^ (k + L)) * p)) :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (by
          refine (Finset.sum_le_sum fun x' hx' => sum_bernoulli_pair_prob_le Mid A A₀ hA₀_deg
            hMid_row_le hp_pos hα_pos hα_le_one hα_pow_D (Finset.mem_inter.mp hx').2).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left) (by positivity))
          (Nat.cast_nonneg _)
    _ = _ := by sum_ring [Nat.cast_sum, Nat.cast_mul]

/-- Steps 4 & 5: Two-stage Bernoulli sampling lower bound on `E[|X| · |Y|]`. -/
private theorem expected_product_lower_bound {ι : Type*} [DecidableEq ι]
    {n k L D : ℕ} {ρ' p α : ℝ}
    (Small Mid : Finset ι) (A B : ι → Finset (Fin (2 ^ n)))
    (A₀ : Finset (Fin (2 ^ n)))
    (hA₀_deg : ∀ x ∈ A₀, (Mid.filter fun e => x ∈ A e).card ≤ D)
    (hA₀_card : ((2 ^ n : ℕ) : ℝ) / 2 ≤ (A₀.card : ℝ))
    (hSmall_le : ((∑ e ∈ Small, (A e).card * (B e).card : ℕ) : ℝ) ≤
      3 * ρ' * ((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ k)
    (hMid_row_le : ∀ e ∈ Mid, (A e).card ≤ 2 ^ (k + L))
    (hk_exp : 2 * k + L ≤ 2 * (n / 3))
    (hHyp5 : 48 * ρ' * (1 + (D : ℝ)) * (2 : ℝ) ^ (2 * (n / 3)) ≤ (2 : ℝ) ^ n)
    (hp_def : p = 1 / (24 * ρ' * (2 : ℝ) ^ k))
    (hp_pos : 0 < p) (hα_pos : 0 < α) (hα_le_one : α ≤ 1) (hα_pow_D : α ^ D = p)
    (hρ_pos : 0 < ρ') :
    let M (x : Fin (2 ^ n)) : Finset ι := Mid.filter fun e => x ∈ A e
    let q (x : Fin (2 ^ n)) : ℝ := α ^ (D - (M x).card)
    let μZ (Z : Finset ι) : ℝ := bernoulliWeight Mid (fun _ => α) Z
    let μW (Wset : Finset (Fin (2 ^ n))) : ℝ := bernoulliWeight A₀ q Wset
    let X (Z : Finset ι) (Wset : Finset (Fin (2 ^ n))) : Finset (Fin (2 ^ n)) :=
      Wset.filter fun x => M x ⊆ Z
    let Y (Z : Finset ι) (Wset : Finset (Fin (2 ^ n))) : Finset (Fin (2 ^ n)) :=
      Finset.univ.filter fun y => ∀ e ∈ Small, y ∈ B e → Disjoint (A e) (X Z Wset)
    ((2 ^ n : ℕ) : ℝ) ^ 2 / (64 * ρ' * (2 : ℝ) ^ k) ≤
      ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
        μZ Z * μW Wset * ((X Z Wset).card : ℝ) * ((Y Z Wset).card : ℝ) := by
  intro M q μZ μW X Y
  let N : ℕ := 2 ^ n
  let Sk_val : ℕ := ∑ e ∈ Small, (A e).card * (B e).card
  have hterm1 : (Sk_val : ℝ) * ((A₀.card : ℝ) * p ^ 2) ≤ p * (A₀.card : ℝ) * ((N : ℝ) / 8) := by
    have hSp : (Sk_val : ℝ) * p ≤ (N : ℝ) / 8 := by
      rw [hp_def, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hSmall_le]
    nlinarith [mul_nonneg hp_pos.le (Nat.cast_nonneg (α := ℝ) A₀.card)]
  have hterm2 : (Sk_val : ℝ) * ((1 + (D : ℝ) * (2 : ℝ) ^ (k + L)) * p) ≤
      p * (A₀.card : ℝ) * ((N : ℝ) / 8) := by
    have hT₂ : (1 : ℝ) ≤ (2 : ℝ) ^ (k + L) := one_le_pow₀ (by norm_num)
    have hpow_le : (2 : ℝ) ^ k * (2 : ℝ) ^ (k + L) ≤ (2 : ℝ) ^ (2 * (n / 3)) := by
      rw [← pow_add, show k + (k + L) = 2 * k + L by omega]
      exact pow_le_pow_right₀ (by norm_num) hk_exp
    have hS_bound : (Sk_val : ℝ) * (1 + (D : ℝ) * (2 : ℝ) ^ (k + L)) ≤
        (A₀.card : ℝ) * ((N : ℝ) / 8) :=
      calc (Sk_val : ℝ) * (1 + (D : ℝ) * (2 : ℝ) ^ (k + L))
          ≤ (3 * ρ' * (N : ℝ) * (2 : ℝ) ^ k) * ((1 + (D : ℝ)) * (2 : ℝ) ^ (k + L)) :=
            mul_le_mul hSmall_le (by nlinarith) (by positivity) (by positivity)
        _ = (N : ℝ) * (3 * ρ' * (1 + (D : ℝ)) * ((2 : ℝ) ^ k * (2 : ℝ) ^ (k + L))) := by ring
        _ ≤ (N : ℝ) * (3 * ρ' * (1 + (D : ℝ)) * (2 : ℝ) ^ (2 * (n / 3))) := by gcongr
        _ ≤ (N : ℝ) * ((N : ℝ) / 16) := by
            have hN_eq : (N : ℝ) = (2 : ℝ) ^ n := by simp only [N, Nat.cast_pow, Nat.cast_ofNat]
            nlinarith [hHyp5, Nat.cast_nonneg (α := ℝ) N]
        _ ≤ (A₀.card : ℝ) * ((N : ℝ) / 8) := by nlinarith [hA₀_card]
    nlinarith
  rw [expected_product_eq_sub_bad Small Mid A B A₀ hA₀_deg hα_pow_D]
  have h2 : (N : ℝ) ^ 2 / (64 * ρ' * (2 : ℝ) ^ k) ≤ p * (A₀.card : ℝ) * (3 * (N : ℝ) / 4) :=
    calc (N : ℝ) ^ 2 / (64 * ρ' * (2 : ℝ) ^ k)
        = p * ((N : ℝ) / 2) * (3 * (N : ℝ) / 4) := by
          rw [hp_def]
          field_simp [hρ_pos.ne', (by positivity : (2 : ℝ) ^ k ≠ 0)]
          ring
      _ ≤ p * (A₀.card : ℝ) * (3 * (N : ℝ) / 4) := by gcongr
  linarith only [h2, expected_bad_pair_sum_le Small Mid A B A₀ hA₀_deg hMid_row_le
    hp_pos hα_pos hα_le_one hα_pow_D, hterm1, hterm2]

/-- Step 6: Pointwise Hadamard submatrix rank bound averaged over `(Z, W)`. -/
private theorem expected_product_upper_bound {ι : Type*} [DecidableEq ι]
    {N : ℕ} {α : ℝ}
    {H : Matrix (Fin N) (Fin N) ℝ} (hH : H.IsHadamard)
    (I Small Mid Large : Finset ι)
    (rowVec colVec : ι → Fin N → ℝ)
    (hH_eq : ∀ i j, H i j = ∑ e ∈ I, rowVec e i * colVec e j)
    (hpartI : I = Small ∪ (Mid ∪ Large))
    (hd1 : Disjoint Small (Mid ∪ Large)) (hd2 : Disjoint Mid Large)
    (A₀ : Finset (Fin N)) (q : Fin N → ℝ)
    (hα_pos : 0 ≤ α) (hα_le_one : α ≤ 1)
    (hq_bounds : ∀ x ∈ A₀, 0 ≤ q x ∧ q x ≤ 1) :
    let A (e : ι) : Finset (Fin N) := Finset.univ.filter fun i => rowVec e i ≠ 0
    let B (e : ι) : Finset (Fin N) := Finset.univ.filter fun j => colVec e j ≠ 0
    let M (x : Fin N) : Finset ι := Mid.filter fun e => x ∈ A e
    let μZ (Z : Finset ι) : ℝ := bernoulliWeight Mid (fun _ => α) Z
    let μW (Wset : Finset (Fin N)) : ℝ := bernoulliWeight A₀ q Wset
    let X (Z : Finset ι) (Wset : Finset (Fin N)) : Finset (Fin N) :=
      Wset.filter fun x => M x ⊆ Z
    let Y (Z : Finset ι) (Wset : Finset (Fin N)) : Finset (Fin N) :=
      Finset.univ.filter fun y => ∀ e ∈ Small, y ∈ B e → Disjoint (A e) (X Z Wset)
    ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
        μZ Z * μW Wset * ((X Z Wset).card : ℝ) * ((Y Z Wset).card : ℝ) ≤
      (N : ℝ) * ((Large.card : ℝ) + α * (Mid.card : ℝ)) := by
  intro A B M μZ μW X Y
  have hpt_rank (Z : Finset ι) (hZ : Z ∈ Mid.powerset) (Wset : Finset (Fin N)) :
      ((X Z Wset).card : ℝ) * ((Y Z Wset).card : ℝ) ≤
        (N : ℝ) * ((Large.card : ℝ) + (Z.card : ℝ)) := by
    let R_e (e : ι) : Matrix (X Z Wset) (Y Z Wset) ℝ :=
      of fun i j => rowVec e i.val * colVec e j.val
    have hMsub_eq : H.submatrix (Subtype.val : X Z Wset → Fin N) (Subtype.val : Y Z Wset → Fin N) =
        (∑ e ∈ Large, R_e e) + (∑ e ∈ Z, R_e e) := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp only [submatrix_apply, _root_.Matrix.add_apply, _root_.Matrix.sum_apply, R_e, of_apply,
        hH_eq i j, hpartI, Finset.sum_union hd1, Finset.sum_union hd2]
      have hSmall_zero : ∑ e ∈ Small, rowVec e i * colVec e j = 0 :=
        Finset.sum_eq_zero fun e he => by_contra fun hne =>
          Finset.disjoint_right.mp ((Finset.mem_filter.mp hj).2 e he
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, right_ne_zero_of_mul hne⟩)) hi
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, left_ne_zero_of_mul hne⟩)
      have hMid_eq_Z : ∑ e ∈ Mid, rowVec e i * colVec e j = ∑ e ∈ Z, rowVec e i * colVec e j :=
        (Finset.sum_subset (Finset.mem_powerset.mp hZ) fun e heM heZ => by_contra fun hne =>
          heZ ((Finset.mem_filter.mp hi).2 (Finset.mem_filter.mpr
            ⟨heM, Finset.mem_filter.mpr ⟨Finset.mem_univ _, left_ne_zero_of_mul hne⟩⟩))).symm
      rw [hSmall_zero, zero_add, hMid_eq_Z, add_comm]
    have hrank_sum (S : Finset ι) : (∑ e ∈ S, R_e e).rank ≤ S.card :=
      (rank_finset_sum_le _ _).trans <| by
        simpa using Finset.sum_le_sum fun e (_ : e ∈ S) => rank_outer_le_one
          (fun i : X Z Wset => rowVec e i.val) (fun j : Y Z Wset => colVec e j.val)
    have hHad := hH.card_mul_le_rank_submatrix
      (f := (Subtype.val : X Z Wset → Fin N)) (g := (Subtype.val : Y Z Wset → Fin N))
      Subtype.val_injective Subtype.val_injective
    simp only [Fintype.card_coe, Fintype.card_fin] at hHad
    exact_mod_cast hHad.trans (Nat.mul_le_mul_left N (hMsub_eq ▸
      (rank_add_le _ _).trans
        (Nat.add_le_add (hrank_sum Large) (hrank_sum Z))))
  calc ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
        μZ Z * μW Wset * ((X Z Wset).card : ℝ) * ((Y Z Wset).card : ℝ)
      ≤ ∑ Z ∈ Mid.powerset, ∑ Wset ∈ A₀.powerset,
          (μZ Z * μW Wset) * ((N : ℝ) * ((Large.card : ℝ) + (Z.card : ℝ))) :=
        Finset.sum_le_sum fun Z hZ => Finset.sum_le_sum fun Wset hW => by
          rw [mul_assoc (μZ Z * μW Wset)]
          exact mul_le_mul_of_nonneg_left (hpt_rank Z hZ Wset) (mul_nonneg
            (bernoulliWeight_nonneg (fun _ _ => ⟨hα_pos, hα_le_one⟩) (Finset.mem_powerset.mp hZ))
            (bernoulliWeight_nonneg hq_bounds (Finset.mem_powerset.mp hW)))
    _ = ∑ Z ∈ Mid.powerset, μZ Z * ((N : ℝ) * ((Large.card : ℝ) + (Z.card : ℝ))) :=
        Finset.sum_congr rfl fun Z _ => by
          rw [show ∑ Wset ∈ A₀.powerset,
                (μZ Z * μW Wset) * ((N : ℝ) * ((Large.card : ℝ) + (Z.card : ℝ))) =
              (∑ Wset ∈ A₀.powerset, μW Wset) *
                (μZ Z * ((N : ℝ) * ((Large.card : ℝ) + (Z.card : ℝ)))) by sum_ring,
            sum_bernoulliWeight A₀ q, one_mul]
    _ = (N : ℝ) * ((Large.card : ℝ) * (∑ Z ∈ Mid.powerset, μZ Z) +
          ∑ Z ∈ Mid.powerset, μZ Z * (Z.card : ℝ)) := by sum_ring
    _ = (N : ℝ) * ((Large.card : ℝ) + α * (Mid.card : ℝ)) := by
        rw [sum_bernoulliWeight Mid _, mul_one, sum_bernoulliWeight_mul_card Mid (fun _ => α)]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Core Block-Sampling Bound.** No `2 ^ n × 2 ^ n` real Hadamard matrix `H` admits a finite
nonzero-filtered rank-1 decomposition of wire count `W ≤ ρ' * 2 ^ n * K` under the six parameter
hypotheses (with `n / 6 + L ≤ n / 3`). -/
theorem core_block_sampling_contradiction {ι : Type*}
    {n L D : ℕ} {ρ' : ℝ}
    {H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ} (hH : H.IsHadamard)
    (I : Finset ι) (rowVec colVec : ι → Fin (2 ^ n) → ℝ)
    (hA_ne : ∀ e ∈ I, (Finset.univ.filter fun i => rowVec e i ≠ 0).Nonempty)
    (hH_eq : ∀ i j, H i j = ∑ e ∈ I, rowVec e i * colVec e j)
    (hL : 1 ≤ L) (hD : 1 ≤ D) (hρ : 1 ≤ ρ')
    (hHyp1 : n / 6 + L ≤ n / 3)
    (hHyp2 : ((∑ e ∈ I, ((Finset.univ.filter fun i => rowVec e i ≠ 0).card +
                         (Finset.univ.filter fun j => colVec e j ≠ 0).card) : ℕ) : ℝ) ≤
      ρ' * ((2 ^ n : ℕ) : ℝ) * (((n / 3 - L) - n / 6 + 1 : ℕ) : ℝ))
    (hHyp3 : 6 * (L : ℝ) * ρ' < (D : ℝ) + 1)
    (hHyp4 : 768 * ρ' ^ 2 ≤ (2 : ℝ) ^ L)
    (hHyp5 : 48 * ρ' * (1 + (D : ℝ)) * (2 : ℝ) ^ (2 * (n / 3)) ≤ (2 : ℝ) ^ n)
    (hHyp6 : (384 * (L : ℝ) * ρ' ^ 2) ^ D < 24 * ρ' * (2 : ℝ) ^ (n / 6)) :
    False := by
  classical
  let N : ℕ := 2 ^ n
  have hN_pos : 0 < N := pow_pos (by norm_num) n
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hρ_pos : (0 : ℝ) < ρ' := by linarith only [hρ]
  let A (e : ι) : Finset (Fin N) := Finset.univ.filter fun i => rowVec e i ≠ 0
  let B (e : ι) : Finset (Fin N) := Finset.univ.filter fun j => colVec e j ≠ 0
  obtain ⟨k, Small, Mid, Large, hk_lo, hk_hi, hpartI, hd1, hd2,
      hLarge_le, hSmall_le, hMid_wires, hMid_card_le, hMid_row_le⟩ :=
    exists_good_scale_partition I A B hA_ne hL hHyp1 hHyp2
  let M (x : Fin N) : Finset ι := Mid.filter fun e => x ∈ A e
  let A₀ : Finset (Fin N) := Finset.univ.filter fun x : Fin N => (M x).card ≤ D
  let T₁ : ℝ := (2 : ℝ) ^ k
  have hT₁_ge_one : 1 ≤ T₁ := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  let p : ℝ := 1 / (24 * ρ' * T₁)
  have hp_pos : 0 < p := by positivity
  have hp_lt_one : p < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  let α : ℝ := p ^ (1 / (D : ℝ))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hp_pos _
  have hα_le_one : α ≤ 1 := (Real.rpow_lt_one hp_pos.le hp_lt_one (by positivity)).le
  have hα_pow_D : α ^ D = p := by
    dsimp only [α]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
      one_div_mul_cancel (Nat.cast_pos.mpr hD).ne', Real.rpow_one]
  have hE_LB := expected_product_lower_bound Small Mid A B A₀
    (fun _ hx => (Finset.mem_filter.mp hx).2) (row_degree_pruning Mid A B hN_pos hMid_wires hHyp3)
    hSmall_le hMid_row_le (by omega) hHyp5 rfl hp_pos hα_pos hα_le_one hα_pow_D hρ_pos
  have hE_UB := expected_product_upper_bound hH I Small Mid Large rowVec colVec hH_eq
    hpartI hd1 hd2 A₀ (fun x => α ^ (D - (M x).card)) hα_pos.le hα_le_one
    (fun _ _ => ⟨pow_nonneg hα_pos.le _, pow_le_one₀ hα_pos.le hα_le_one⟩)
  have hcomb : (N : ℝ) ≤ 64 * ρ' * T₁ * (Large.card : ℝ) +
      64 * ρ' * T₁ * (α * (Mid.card : ℝ)) := by
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 64 * ρ' * T₁)).mp (hE_LB.trans hE_UB)
    exact le_of_mul_le_mul_left (by nlinarith only [h1]) hNR_pos
  have hLarge_term : 128 * ρ' * T₁ * (Large.card : ℝ) ≤ (N : ℝ) :=
    le_of_mul_le_mul_left
      (calc (6 * ρ') * (128 * ρ' * T₁ * (Large.card : ℝ))
            = T₁ * (768 * ρ' ^ 2) * (Large.card : ℝ) := by ring
          _ ≤ T₁ * (2 : ℝ) ^ L * (Large.card : ℝ) := by gcongr
          _ = (2 : ℝ) ^ (k + L) * (Large.card : ℝ) := by rw [pow_add]
          _ ≤ (6 * ρ') * (N : ℝ) := hLarge_le) (by positivity)
  have hMid_term : 128 * ρ' * T₁ * (α * (Mid.card : ℝ)) ≤
      384 * (L : ℝ) * ρ' ^ 2 * α * (N : ℝ) := by
    nlinarith [hMid_card_le, mul_pos hρ_pos hα_pos]
  have hα_mul : 1 ≤ 384 * (L : ℝ) * ρ' ^ 2 * α :=
    le_of_mul_le_mul_right (by linarith only [hcomb, hLarge_term, hMid_term] :
      1 * (N : ℝ) ≤ (384 * (L : ℝ) * ρ' ^ 2 * α) * (N : ℝ)) hNR_pos
  have hpowD : 1 ≤ (384 * (L : ℝ) * ρ' ^ 2) ^ D * p := by
    simpa only [one_pow, mul_pow, hα_pow_D] using pow_le_pow_left₀ zero_le_one hα_mul D
  rw [show p = 1 / (24 * ρ' * T₁) from rfl, mul_one_div, le_div_iff₀ (by positivity),
    one_mul] at hpowD
  have hcontra : 24 * ρ' * (2 : ℝ) ^ (n / 6) ≤ (384 * (L : ℝ) * ρ' ^ 2) ^ D :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk_lo) (by positivity)).trans hpowD
  linarith only [hHyp6, hcontra]

end Cslib.ForMathlib.Matrix
