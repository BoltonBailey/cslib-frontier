/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Andreev
public import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage.Khrapchenko
public import CslibFrontier.Computability.Circuit.Boolean.ReadOnce
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.Fin.ProdGraph
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Computability.Circuit.Boolean.Formula.FormulaApproxDegree
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeGranularity
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Tactic.FinIndex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tal's spectral switching lemma and `Ω(N ^ 3 / log ^ 4 N)` Andreev formula lower bound

Building on Reichardt's amplified approximate-degree bound `approxDegree_le_formulaSize`
(`CslibFrontier/Computability/Circuit/Boolean/Formula/FormulaApproxDegree.lean`) [Reichardt2011],
this module establishes Tal's exponential Fourier tail and spectral switching lemma [Tal2014]
directly for arbitrary Boolean functions in terms of `Boolean.formulaSize`, develops a
block-uniform `1`-per-block spectral switching variant and read-once macro-tree decomposition on
`DMFormula`, and derives an unconditional `Ω(N ^ 3 / log ^ 4 N)` De Morgan formula leaf-size lower
bound for Andreev's explicit function `Boolean.andreev` [Andreev1987]:

1. **Exponential Fourier tail (`sum_fourierCoeff_bitVal_sq_gt_le_formulaSize`):** Parseval converts
   Reichardt's degree-`20 * (2 * r + 1) * (⌊√L⌋ + 1)` uniform `(1 / 5) * (16 / 25) ^ r`
   polynomial approximation of `f : BooleanFunction n` (`L = formulaSize f`) into the explicit
   exponential high-degree Fourier tail
   `∑_{#S > m} f̂(S) ^ 2 ≤ 2 * (1 / 2) ^ (m / (40 * (Nat.sqrt (formulaSize f) + 1)))` [Tal2014].
2. **Spectral switching under `R_p` (`rpProb_totalDegree_eq_le_formulaSize`):** combining
   `BitString.expect_sum_fourierCoeff_piecewise_sq` with Pascal Abel summation and `2 ^ (-d)`
   Fourier granularity (`LowDegreeGranularity`) proves Tal's spectral switching bound
   ([Tal2014], Section 3, Theorem 3.2): for every `f : BooleanFunction n`, `p ∈ [0, 1]`, and
   `d : ℕ`,
   `Pr_{R_p}[deg(f ∘ ρ.fill) = d] ≤ 3 * (640 * p * (Nat.sqrt (formulaSize f) + 1)) ^ d`.
3. **Block-uniform `1`-per-block spectral switching
   (`expect_blockRestrict_base_pow_totalDegree_le_formulaSize`):** under the uniform distribution
   over `1`-free-variable-per-block restrictions `(t, z)` on `Fin (b * m)` (where every parity
   block survives automatically), every `A` of size `d` lies in
   `Cslib.ForMathlib.Fin.prodGraph t` with probability
   at most `(1 / m) ^ d`, giving `𝔼_{t, z}[β ^ deg(f ↾ (t, z))] ≤ 4` whenever
   `640 * (Nat.sqrt (formulaSize f) + 1) * β / m ≤ 1 / 2`.
4. **Read-once macro-tree decomposition and Hamming-ball Möbius counting
   (`exists_readOnce_macroTree_of_leafSize`, `card_filter_macroTree_degree_le_lt`,
   `andreev_mul_le_formulaSize`, `formulaSize_andreev_div_ge_pow_three_div_log_pow_four`):**
   decomposing a minimal `DMFormula` for `andreev b (2 ^ b / b)` (independent of the truth table
   `h`) into a fixed read-once `PosFormula` macro-tree of `K ≤ 3 L / s + 1` components of leaf
   size `≤ 2 s`, choosing `(t, z)` so that `∑_i (b + 1) ^ deg(g_i) ≤ 4 K`, and encoding each
   low-degree `b`-bit component via Boolean Möbius reconstruction
   (`BitString.lowDegree_reconstruction`) on the Hamming ball `{#U ≤ d}` yields `2 ^ b ≤ 12 K` and
   hence `c * N ^ 3 / (Real.log N) ^ 4 ≤ formulaSize (andreev b (2 ^ b / b))`.
   *Scope note:* [Tal2014] achieves the sharper `Ω(N ^ 3 / (log ^ 2 N * log log N))` bound via
   full `p ^ 2` formula shrinkage; the direct spectral-switching plus Hamming-ball Möbius counting
   argument formalized here gives `Ω(N ^ 3 / log ^ 4 N)` without invoking Håstad's combinatorial
   shrinkage.

## Main results

* `Cslib.Circuits.Boolean.sum_fourierCoeff_bitVal_sq_gt_le_formulaSize`: Tal's exponential Fourier
  tail for Boolean functions in terms of `formulaSize`.
* `Cslib.Circuits.Boolean.rpProb_totalDegree_eq_le_formulaSize`: Tal's spectral switching lemma
  under `R_p` ([Tal2014], Theorem 3.2).
* `Cslib.Circuits.Boolean.expect_blockRestrict_base_pow_totalDegree_le_formulaSize`: base-`β`
  exponential-degree moment bound under uniform `1`-per-block restrictions.
* `Cslib.Circuits.Boolean.exists_readOnce_macroTree_of_leafSize`: read-once binary `PosFormula`
  macro-tree decomposition of a `DMFormula n` into components of leaf size at most `2 * s`.
* `Cslib.Circuits.Boolean.card_filter_macroTree_degree_le_lt`: fewer than `2 ^ (3 * R + 1)`
  functions are computed by a fixed combiner `Φ : BooleanFunction K` with total degree cost at
  most `R`.
* `Cslib.Circuits.Boolean.andreev_mul_le_formulaSize`: finite-`(b, m, s)` Tal–Andreev lower bound
  `s * 2 ^ b ≤ 36 * formulaSize (andreev b m) + 12 * s`.
* `Cslib.Circuits.Boolean.formulaSize_andreev_div_ge_pow_three_div_log_pow_four`: unconditional
  `Ω(N ^ 3 / log ^ 4 N)` De Morgan formula leaf-size lower bound for `andreev b (2 ^ b / b)`.

## References

* [A. E. Andreev, *On a Method for Obtaining More Than Quadratic Effective Lower Bounds for the
  Complexity of π-Schemes*][Andreev1987]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapter 6][Jukna2012]
* [N. Nisan, M. Szegedy, *On the degree of Boolean functions as real polynomials*][NisanSzegedy1994]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [B. W. Reichardt, *Reflections for Quantum Query Algorithms*][Reichardt2011]
* [A. Tal, *Shrinkage of De Morgan Formulae by Spectral Techniques*][Tal2014]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Cslib.Circuits.Formula.Hastad
open Finset Function
open Cslib.ForMathlib.Fin (prodGraph mem_prodGraph_iff)
open scoped BigOperators NNReal

/-! ### Part 1: Parseval and Tal's exponential Fourier tail -/

/-- **Tal's exponential Fourier tail for De Morgan formulas** ([Tal2014], combining Parseval with
Reichardt's amplified approximate-degree bound `approxDegree_le_formulaSize` [Reichardt2011]):
for every Boolean function `f : BooleanFunction n` and every degree cutoff `m : ℕ`, the Fourier
weight of `bitVal ℝ ∘ f` strictly above degree `m` is at most
`2 * (1 / 2) ^ (m / (40 * (Nat.sqrt (formulaSize f) + 1)))`. -/
theorem sum_fourierCoeff_bitVal_sq_gt_le_formulaSize {n : ℕ} (f : BooleanFunction n) (m : ℕ) :
    ∑ S : Finset (Fin n) with m < #S,
        fourierCoeff (fun x => bitVal ℝ (f x)) S ^ 2 ≤
      2 * (1 / 2 : ℝ) ^ (m / (40 * (Nat.sqrt (formulaSize f) + 1))) := by
  set L : ℕ := Nat.sqrt (formulaSize f) + 1
  rcases hq : m / (40 * L) with _ | r
  · rw [pow_zero, mul_one]
    exact (sum_fourierCoeff_sq_le_one_of_abs_le_one
      (fun x => by cases f x <;> norm_num) _).trans one_le_two
  · let ε : ℝ≥0 := (1 / 5 : ℝ≥0) * (16 / 25 : ℝ≥0) ^ r
    obtain ⟨p, hp_deg, hp_approx⟩ :=
      QueryComplexity.exists_mem_lowDegree_approxDegree (f := f) (ε := ε)
    have hD_le : 20 * (2 * r + 1) * L ≤ m := by
      have hmul : (r + 1) * (40 * L) ≤ m := hq ▸ Nat.div_mul_le_self m (40 * L)
      calc 20 * (2 * r + 1) * L ≤ 40 * (r + 1) * L := Nat.mul_le_mul_right L (by omega)
        _ = (r + 1) * (40 * L) := by ring
        _ ≤ m := hmul
    have hp_mem : p ∈ lowDegree ℝ (Fin n) m :=
      lowDegree_mono ((approxDegree_le_formulaSize f r).trans hD_le) hp_deg
    let err : BitString n → ℝ := fun x => bitVal ℝ (f x) - p x
    have herr_le (x : BitString n) : |err x| ≤ (16 / 25 : ℝ) ^ r := by
      rw [show |err x| = |p x - bitVal ℝ (f x)| from abs_sub_comm _ _]
      refine (hp_approx x).trans ?_
      simp only [ε, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat]
      exact mul_le_of_le_one_left (pow_nonneg (by norm_num) r) (by norm_num)
    calc ∑ S : Finset (Fin n) with m < #S, fourierCoeff (fun x => bitVal ℝ (f x)) S ^ 2
        = ∑ S : Finset (Fin n) with m < #S, fourierCoeff err S ^ 2 :=
            Finset.sum_congr rfl fun S hS => by
              rw [fourierCoeff_sub (fun x => bitVal ℝ (f x)) p S,
                mem_lowDegree_iff_fourierCoeff_eq_zero.1 hp_mem S (mem_filter.1 hS).2, sub_zero]
      _ ≤ ∑ S : Finset (Fin n), fourierCoeff err S ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = 𝔼 x : BitString n, err x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq err).symm
      _ ≤ ((16 / 25 : ℝ) ^ r) ^ 2 := Finset.expect_le univ_nonempty fun x _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (herr_le x) 2
      _ = ((16 / 25 : ℝ) ^ 2) ^ r := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ r := pow_le_pow_left₀ (by positivity) (by norm_num) r
      _ = 2 * (1 / 2 : ℝ) ^ (r + 1) := by
            rw [pow_succ]
            ring

/-! ### Part 2: Pascal Abel summation and Fourier granularity -/

/-- Telescoping geometric sum identity `(1 - c) * ∑ i ∈ range n, c ^ i = 1 - c ^ n`. -/
private theorem one_sub_mul_sum_range_pow (c : ℝ) (n : ℕ) :
    (1 - c) * ∑ i ∈ range n, c ^ i = 1 - c ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- Hockey-stick / Pascal summation identity: `u.choose (r + 1) = ∑ k ∈ range u, k.choose r`. -/
private theorem choose_succ_eq_sum_range (u r : ℕ) :
    u.choose (r + 1) = ∑ k ∈ range u, k.choose r := by
  induction u with
  | zero => simp
  | succ u ih => rw [Nat.choose_succ_succ, sum_range_succ, ih, add_comm]

/-- Binomial upper bound `(k.choose r : ℝ) * lam ^ r ≤ (1 + lam) ^ k` for `lam ≥ 0`. -/
private theorem choose_le_one_add_pow_div {lam : ℝ} (hlam : 0 ≤ lam) (k r : ℕ) :
    (k.choose r : ℝ) * lam ^ r ≤ (1 + lam) ^ k := by
  by_cases hrk : r ≤ k
  · have h := Finset.single_le_sum
      (f := fun i => lam ^ i * 1 ^ (k - i) * (k.choose i : ℝ))
      (fun _ _ => by positivity) (mem_range.2 (by omega : r < k + 1))
    rwa [← add_pow, one_pow, mul_one, mul_comm, add_comm lam 1] at h
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    positivity

private theorem choose_mul_exp_tail_step {M r : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    (k.choose r : ℝ) * (2 * (1 / 2 : ℝ) ^ (k / M)) ≤
      3 * (4 * (M : ℝ)) ^ r * (3 / 4 : ℝ) ^ (k / M) := by
  have hMpos : (0 : ℝ) < M := by positivity
  set lam : ℝ := 1 / (4 * (M : ℝ))
  have h1lam_M : (1 + lam) ^ M ≤ (3 / 2 : ℝ) := by
    have hneg := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))] : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)))
      (Real.exp_pos (1 / 4)).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne'] at hneg
    refine (pow_le_pow_left₀ (by positivity) (add_comm lam 1 ▸ Real.add_one_le_exp lam) M).trans ?_
    rw [← Real.exp_natCast_mul, show (M : ℝ) * lam = 1 / 4 by
      dsimp only [lam]
      rw [one_div, mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ hMpos.ne', mul_one, one_div]]
    linarith
  set q := k / M
  have hk_le : k ≤ (q + 1) * M := by
    have : M * q + k % M = k := Nat.div_add_mod k M
    have := Nat.mod_lt k (by omega : 0 < M)
    rw [Nat.add_one_mul, mul_comm q M]
    omega
  have hchoose : (k.choose r : ℝ) ≤ (3 / 2 : ℝ) ^ (q + 1) * (4 * (M : ℝ)) ^ r := by
    rw [show (k.choose r : ℝ) = (k.choose r : ℝ) * lam ^ r * (4 * (M : ℝ)) ^ r by
      rw [mul_assoc, ← mul_pow, show lam * (4 * (M : ℝ)) = 1 from
        one_div_mul_cancel (by positivity), one_pow, mul_one]]
    refine mul_le_mul_of_nonneg_right ((choose_le_one_add_pow_div (by positivity) k r).trans ?_)
      (by positivity)
    refine (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hk_le).trans ?_
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h1lam_M _
  calc (k.choose r : ℝ) * (2 * (1 / 2 : ℝ) ^ q)
      ≤ ((3 / 2 : ℝ) ^ (q + 1) * (4 * (M : ℝ)) ^ r) * (2 * (1 / 2 : ℝ) ^ q) :=
        mul_le_mul_of_nonneg_right hchoose (by positivity)
    _ = 3 * (4 * (M : ℝ)) ^ r * ((3 / 2 : ℝ) ^ q * (1 / 2 : ℝ) ^ q) := by
        rw [pow_succ]
        ring
    _ = 3 * (4 * (M : ℝ)) ^ r * (3 / 4 : ℝ) ^ q := by
        rw [← mul_pow]
        norm_num

private theorem sum_range_three_fourths_div_eq {M : ℕ} (hM : 1 ≤ M) (R : ℕ) :
    ∑ k ∈ range (R * M), (3 / 4 : ℝ) ^ (k / M) = (M : ℝ) * ∑ q ∈ range R, (3 / 4 : ℝ) ^ q := by
  induction R with
  | zero => simp
  | succ R ihR =>
    rw [Nat.succ_mul, Finset.sum_range_add, ihR, Finset.sum_range_succ, mul_add]
    congr 1
    have hconst (t : ℕ) (ht : t ∈ range M) : (R * M + t) / M = R := by
      rw [mul_comm R M, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (mem_range.1 ht), add_zero]
    rw [Finset.sum_congr rfl fun t ht => by rw [hconst t ht], Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]

private theorem sum_range_three_fourths_div_le {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    ∑ k ∈ range n, (3 / 4 : ℝ) ^ (k / M) ≤ 4 * (M : ℝ) := by
  set Q : ℕ := n / M + 1
  have hn_le : n ≤ Q * M := by
    have := Nat.div_add_mod n M
    have := Nat.mod_lt n (by omega : 0 < M)
    rw [Nat.add_one_mul, mul_comm (n / M) M]
    omega
  have hgeom : ∑ q ∈ range Q, (3 / 4 : ℝ) ^ q ≤ 4 := by
    linarith [one_sub_mul_sum_range_pow (3 / 4 : ℝ) Q, pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) Q]
  calc _ ≤ (M : ℝ) * ∑ q ∈ range Q, (3 / 4 : ℝ) ^ q :=
          (Finset.sum_le_sum_of_subset_of_nonneg (range_mono hn_le)
            fun _ _ _ => by positivity).trans_eq (sum_range_three_fourths_div_eq hM Q)
    _ ≤ (M : ℝ) * 4 := mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg M)
    _ = 4 * (M : ℝ) := mul_comm _ _

/-- Granularity lower bound on the top-degree Fourier weight of a Boolean function: if
`totalDegree (fun x => bitVal ℝ (g x)) = d` with `1 ≤ d`, then the Fourier weight of
`bitVal ℝ ∘ g` on sets of size at least `d` is at least `(1 / 4) ^ d` [NisanSzegedy1994]. -/
private theorem one_div_four_pow_le_sum_fourierCoeff_sq_of_totalDegree_eq {n d : ℕ}
    (g : BooleanFunction n) (hd : 1 ≤ d)
    (hdeg : totalDegree (fun x => bitVal ℝ (g x)) = d) :
    (1 / 4 : ℝ) ^ d ≤
      ∑ S : Finset (Fin n) with d ≤ #S, fourierCoeff (fun x => bitVal ℝ (g x)) S ^ 2 := by
  obtain ⟨S, hScard, hSne⟩ := exists_card_eq_totalDegree_fourierCoeff_ne_zero (by omega :
    totalDegree (fun x => bitVal ℝ (g x)) ≠ 0)
  rw [hdeg] at hScard
  have hbit : (fun x => ((bitVal ℤ (g x) : ℤ) : ℝ)) = fun x => bitVal ℝ (g x) :=
    funext fun x => by cases g x <;> simp [bitVal]
  have hmem : (fun x => ((bitVal ℤ (g x) : ℤ) : ℝ)) ∈ lowDegree ℝ (Fin n) d := by
    rw [hbit, ← totalDegree_le_iff_mem_lowDegree, hdeg]
  obtain ⟨z, hz⟩ := exists_fourierCoeff_eq_intCast_div_two_pow_of_mem_lowDegree
    (fun x => bitVal ℤ (g x)) hmem S
  rw [hbit] at hz
  have hz_ne : z ≠ 0 := fun h0 => hSne (by rw [hz, h0, Int.cast_zero, zero_div])
  have hz_sq : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ z ^ 2 := (one_le_pow₀ (Int.one_le_abs hz_ne)).trans_eq (sq_abs z)
    exact_mod_cast h1
  have hS_sq : (1 / 4 : ℝ) ^ d ≤ fourierCoeff (fun x => bitVal ℝ (g x)) S ^ 2 := by
    rw [hz, div_pow, div_pow, one_pow, show ((2 : ℝ) ^ d) ^ 2 = (4 : ℝ) ^ d by
      rw [← pow_mul, mul_comm d 2, pow_mul]
      norm_num]
    exact div_le_div_of_nonneg_right hz_sq (by positivity)
  exact hS_sq.trans (Finset.single_le_sum (fun _ _ => sq_nonneg _)
    (mem_filter.2 ⟨mem_univ S, hScard.ge⟩))

private theorem sum_fourierCoeff_sq_mul_choose_eq_abel {n r : ℕ} (f : BitString n → ℝ) :
    ∑ U : Finset (Fin n), fourierCoeff f U ^ 2 * ((#U).choose (r + 1) : ℝ) =
      ∑ k ∈ range n, (k.choose r : ℝ) * ∑ U with k < #U, fourierCoeff f U ^ 2 := by
  have h1 (U : Finset (Fin n)) : fourierCoeff f U ^ 2 * ((#U).choose (r + 1) : ℝ) =
      ∑ k ∈ range n, if k < #U then (k.choose r : ℝ) * fourierCoeff f U ^ 2 else 0 := by
    rw [choose_succ_eq_sum_range, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr (ext fun k => ?_) fun _ _ => mul_comm _ _
    have hUn : #U ≤ n := by simpa using card_le_univ U
    simp only [mem_range, mem_filter]
    omega
  simp_rw [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum, Finset.sum_filter]

/-- **Pascal Abel summation on Fourier weights**: if `f` has exponential high-degree Fourier tail
`∑_{#U > m} f̂(U) ^ 2 ≤ 2 * (1 / 2) ^ (m / M)`, then
`∑ U, f̂(U) ^ 2 * ((#U).choose d * p ^ d) ≤ 3 * (4 * M * p) ^ d` for all `d ≥ 1` and `p ≥ 0`. -/
private theorem sum_fourierCoeff_sq_mul_choose_le {n M d : ℕ} (hM : 1 ≤ M) (hd : 1 ≤ d)
    {p : ℝ} (hp : 0 ≤ p) (f : BitString n → ℝ)
    (htail : ∀ m : ℕ,
      ∑ U : Finset (Fin n) with m < #U, fourierCoeff f U ^ 2 ≤ 2 * (1 / 2 : ℝ) ^ (m / M)) :
    ∑ U : Finset (Fin n), fourierCoeff f U ^ 2 * (((#U).choose d : ℝ) * p ^ d) ≤
      3 * (4 * (M : ℝ) * p) ^ d := by
  obtain ⟨r, rfl⟩ : ∃ r, d = r + 1 := ⟨d - 1, by omega⟩
  calc _ = p ^ (r + 1) * ∑ k ∈ range n, (k.choose r : ℝ) * ∑ U with k < #U,
            fourierCoeff f U ^ 2 := by
          rw [← sum_fourierCoeff_sq_mul_choose_eq_abel, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ p ^ (r + 1) * (3 * (4 * (M : ℝ)) ^ r * (4 * (M : ℝ))) :=
          mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun k _ =>
            (mul_le_mul_of_nonneg_left (htail k) (Nat.cast_nonneg _)).trans
              (choose_mul_exp_tail_step hM k)).trans <| (Finset.mul_sum _ _ _).symm.le.trans <|
            mul_le_mul_of_nonneg_left (sum_range_three_fourths_div_le hM n) (by positivity))
            (pow_nonneg hp _)
    _ = 3 * (4 * (M : ℝ) * p) ^ (r + 1) := by
          rw [mul_pow, pow_succ]
          ring

private theorem sum_filter_card_inter_ge_le {n d : ℕ} {ι : Type*} [Fintype ι] {p : ℝ}
    (μ : ι → ℝ) (hμ : ∀ a, 0 ≤ μ a) (J : ι → Finset (Fin n))
    (hsub : ∀ A : Finset (Fin n), #A = d → ∑ a with A ⊆ J a, μ a ≤ p ^ d)
    (U : Finset (Fin n)) :
    ∑ a with d ≤ #(U ∩ J a), μ a ≤ ((#U).choose d : ℝ) * p ^ d := by
  calc _ ≤ ∑ A ∈ U.powersetCard d, ∑ a with d ≤ #(U ∩ J a), if A ⊆ J a then μ a else 0 :=
          (Finset.sum_le_sum fun a ha => by
            obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (mem_filter.1 ha).2
            simpa only [ite_eq_left (hAsub.trans inter_subset_right)] using Finset.single_le_sum
              (f := fun A' => if A' ⊆ J a then μ a else 0)
              (fun _ _ => by split_ifs <;> [exact hμ a; exact le_rfl])
              (mem_powersetCard.2 ⟨hAsub.trans inter_subset_left, hAcard⟩)).trans_eq Finset.sum_comm
    _ ≤ ∑ A ∈ U.powersetCard d, ∑ a with A ⊆ J a, μ a := Finset.sum_le_sum fun A _ =>
          (Finset.sum_filter _ _).symm.le.trans <| Finset.sum_le_sum_of_subset_of_nonneg
            (fun a ha => mem_filter.2 ⟨mem_univ a, (mem_filter.1 ha).2⟩) fun a _ _ => hμ a
    _ ≤ ∑ _ ∈ U.powersetCard d, p ^ d :=
          Finset.sum_le_sum fun A hA => hsub A (mem_powersetCard.1 hA).2
    _ = ((#U).choose d : ℝ) * p ^ d := by
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

/-- Unified spectral switching master lemma: for any nonneg measure `μ` over subsets `J a ⊆ Fin n`
satisfying the `p`-bounded containment condition `∑_{A ⊆ J a} μ a ≤ p ^ d` on all `d`-sets `A`,
the `μ`-average probability that `f ↾ (J a, z)` has exact total degree `d ≥ 1` is at most
`3 * (640 * p * (Nat.sqrt (formulaSize f) + 1)) ^ d`. -/
private theorem sum_expect_totalDegree_eq_le_formulaSize {n d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 1 ≤ d) (f : BooleanFunction n) {p : ℝ} (hp : 0 ≤ p)
    (μ : ι → ℝ) (hμ : ∀ a, 0 ≤ μ a) (J : ι → Finset (Fin n))
    (hsub : ∀ A : Finset (Fin n), #A = d → ∑ a with A ⊆ J a, μ a ≤ p ^ d) :
    ∑ a : ι, μ a * 𝔼 z : BitString n,
        (if totalDegree (fun x => bitVal ℝ (f ((J a).piecewise x z))) = d then (1 : ℝ) else 0) ≤
      3 * (640 * p * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ)) ^ d := by
  set fr : BitString n → ℝ := fun x => bitVal ℝ (f x)
  set M : ℕ := 40 * (Nat.sqrt (formulaSize f) + 1)
  have hmarkov : (1 / 4 : ℝ) ^ d * ∑ a : ι, μ a * 𝔼 z : BitString n,
        (if totalDegree (fun x => fr ((J a).piecewise x z)) = d then (1 : ℝ) else 0) ≤
      ∑ a : ι, μ a * ∑ U with d ≤ #(U ∩ J a), fourierCoeff fr U ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← expect_sum_fourierCoeff_piecewise_sq fr (J a) d, ← mul_assoc, mul_comm ((1 / 4 : ℝ) ^ d),
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hμ a)
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun z _ => ?_
    split_ifs with hdeg
    · rw [mul_one]
      exact one_div_four_pow_le_sum_fourierCoeff_sq_of_totalDegree_eq
        (fun x => f ((J a).piecewise x z)) hd hdeg
    · rw [mul_zero]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hswap : ∑ a : ι, μ a * ∑ U with d ≤ #(U ∩ J a), fourierCoeff fr U ^ 2 =
      ∑ U : Finset (Fin n), fourierCoeff fr U ^ 2 * ∑ a with d ≤ #(U ∩ J a), μ a := by
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  have hbound : (1 / 4 : ℝ) ^ d * ∑ a : ι, μ a * 𝔼 z : BitString n,
        (if totalDegree (fun x => fr ((J a).piecewise x z)) = d then (1 : ℝ) else 0) ≤
      3 * (4 * (M : ℝ) * p) ^ d :=
    hmarkov.trans <| hswap.le.trans <| (Finset.sum_le_sum fun U _ =>
      mul_le_mul_of_nonneg_left (sum_filter_card_inter_ge_le μ hμ J hsub U) (sq_nonneg _)).trans <|
      sum_fourierCoeff_sq_mul_choose_le (by dsimp only [M]; omega) hd hp fr
        (sum_fourierCoeff_bitVal_sq_gt_le_formulaSize f)
  have h4 : (4 : ℝ) ^ d * ((1 / 4 : ℝ) ^ d * ∑ a : ι, μ a * 𝔼 z : BitString n,
      (if totalDegree (fun x => fr ((J a).piecewise x z)) = d then (1 : ℝ) else 0)) =
      ∑ a : ι, μ a * 𝔼 z : BitString n,
        (if totalDegree (fun x => fr ((J a).piecewise x z)) = d then (1 : ℝ) else 0) := by
    rw [← mul_assoc, ← mul_pow]
    norm_num
  rw [← h4]
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_
  have hMcast : (M : ℝ) = 40 * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ) := by
    dsimp only [M]
    push_cast
    ring
  rw [hMcast, ← mul_assoc, mul_comm ((4 : ℝ) ^ d) 3, mul_assoc, ← mul_pow]
  congr 2
  ring

/-! ### Part 3: Tal's spectral switching lemma under `R_p` -/

private theorem rpWeight_eq_pow_free {n : ℕ} (p : ℝ) (ρ : PartialAssignment (Fin n)) :
    rpWeight p ρ = p ^ #ρ.free * ((1 - p) / 2) ^ (n - #ρ.free) := by
  rw [rpWeight, ← Finset.prod_mul_prod_compl ρ.free]
  congr 1
  · rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi => by rw [PartialAssignment.mem_free.1 hi]; rfl
  · have hcard : #ρ.freeᶜ = n - #ρ.free := by rw [card_compl, Fintype.card_fin]
    rw [← hcard, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    cases h : ρ i with
    | none => exact absurd (PartialAssignment.mem_free.2 h) (mem_compl.1 hi)
    | some _ => rfl

/-- Rewriting an `R_p`-weighted expectation over `PartialAssignment (Fin n)` as a binomial average
over free sets `J` of the uniform expectation over fixed bits `z`. -/
private theorem sum_rpWeight_mul_eq_sum_expect {n : ℕ} (p : ℝ)
    (Φ : PartialAssignment (Fin n) → ℝ) :
    ∑ ρ : PartialAssignment (Fin n), rpWeight p ρ * Φ ρ =
      ∑ J : Finset (Fin n),
        p ^ #J * (1 - p) ^ (n - #J) * 𝔼 z : BitString n, Φ (PartialAssignment.outside J z) := by
  have hrhs :
      ∑ J : Finset (Fin n),
          p ^ #J * (1 - p) ^ (n - #J) * 𝔼 z : BitString n, Φ (PartialAssignment.outside J z) =
        ∑ ρ : PartialAssignment (Fin n),
          ∑ _z ∈ (univ : Finset (BitString n)).filter
              (fun z => PartialAssignment.outside ρ.free z = ρ),
            (p ^ #ρ.free * (1 - p) ^ (n - #ρ.free) / (2 : ℝ) ^ n) * Φ ρ := by
    have hstep (J : Finset (Fin n)) :
        p ^ #J * (1 - p) ^ (n - #J) * 𝔼 z : BitString n, Φ (PartialAssignment.outside J z) =
          ∑ ρ with ρ.free = J,
            ∑ _z ∈ (univ : Finset (BitString n)).filter
                (fun z => PartialAssignment.outside J z = ρ),
              (p ^ #J * (1 - p) ^ (n - #J) / (2 : ℝ) ^ n) * Φ ρ := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc', Finset.mul_sum, Finset.sum_div,
        ← Finset.sum_fiberwise_of_maps_to (g := PartialAssignment.outside J)
          (t := univ.filter fun ρ => ρ.free = J)
          (fun z _ => mem_filter.2 ⟨mem_univ _, PartialAssignment.free_outside J z⟩)]
      exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun z hz => by
        rw [(mem_filter.1 hz).2]
        ring
    simp_rw [hstep]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ρ : PartialAssignment (Fin n) => ρ.free)
      (s := univ) (t := univ) (fun _ _ => mem_univ _)]
    exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun ρ hρ => by
      rw [(mem_filter.1 hρ).2]
  rw [hrhs]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_const, PartialAssignment.card_filter_outside_eq ρ, nsmul_eq_mul,
    rpWeight_eq_pow_free, Nat.cast_pow, Nat.cast_ofNat]
  have h2pow : (2 : ℝ) ^ #ρ.free * (2 : ℝ) ^ (n - #ρ.free) = (2 : ℝ) ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' (by simpa using card_le_univ ρ.free)]
  rw [div_pow, ← h2pow, ← mul_assoc ((2 : ℝ) ^ #ρ.free), ← mul_div_assoc, ← mul_div_assoc,
    mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ #ρ.free ≠ 0)]

private theorem sum_binomial_subset_eq_pow {n : ℕ} (p : ℝ) (A : Finset (Fin n)) :
    ∑ J : Finset (Fin n) with A ⊆ J, p ^ #J * (1 - p) ^ (n - #J) = p ^ #A := by
  have h := Finset.prod_add (fun _ : Fin n => p) (fun i => if i ∈ A then 0 else 1 - p) univ
  have hlhs : ∏ i : Fin n, (p + if i ∈ A then 0 else 1 - p) = p ^ #A := by
    rw [← Finset.prod_mul_prod_compl A]
    have h1 : ∏ i ∈ A, (p + if i ∈ A then 0 else 1 - p) = p ^ #A := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => by simp [hi]
    have h2 : ∏ i ∈ Aᶜ, (p + if i ∈ A then 0 else 1 - p) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [mem_compl.1 hi]
    rw [h1, h2, mul_one]
  rw [hlhs, powerset_univ] at h
  rw [h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.prod_const]
  split_ifs with hAJ
  · congr 1
    have hcard : #(univ \ J) = n - #J := by
      rw [card_sdiff_of_subset (subset_univ J), card_univ, Fintype.card_fin]
    rw [← hcard, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i hi =>
      (ite_eq_right fun hiA => (mem_sdiff.1 hi).2 (hAJ hiA)).symm
  · obtain ⟨i, hiA, hiJ⟩ := Finset.not_subset.1 hAJ
    rw [Finset.prod_eq_zero (f := fun i => if i ∈ A then (0 : ℝ) else 1 - p)
      (mem_sdiff.2 ⟨mem_univ _, hiJ⟩) (ite_eq_left hiA), mul_zero]

/-- **Tal's spectral switching lemma under `R_p`** ([Tal2014], Section 3, Theorem 3.2, combined with
Reichardt's amplified approximate-degree bound `approxDegree_le_formulaSize` [Reichardt2011]): for
every Boolean function `f : BooleanFunction n`, `p ∈ [0, 1]`, and `d : ℕ`,
`Pr_{R_p}[totalDegree (bitVal ℝ ∘ f ∘ ρ.fill) = d] ≤ 3 * (640 * p * (√(formulaSize f) + 1)) ^ d`. -/
theorem rpProb_totalDegree_eq_le_formulaSize {n d : ℕ} (f : BooleanFunction n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    rpProb p (univ.filter fun ρ : PartialAssignment (Fin n) =>
      totalDegree (fun x => bitVal ℝ (f (ρ.fill x))) = d) ≤
      3 * (640 * p * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ)) ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [pow_zero, mul_one]
    exact (rpProb_le_one hp0 hp1 _).trans (by norm_num)
  have hrp :
      rpProb p (univ.filter fun ρ : PartialAssignment (Fin n) =>
          totalDegree (fun x => bitVal ℝ (f (ρ.fill x))) = d) =
        ∑ J : Finset (Fin n), p ^ #J * (1 - p) ^ (n - #J) * 𝔼 z : BitString n,
          (if totalDegree (fun x => bitVal ℝ (f (J.piecewise x z))) = d then (1 : ℝ) else 0) := by
    rw [rpProb, Finset.sum_filter,
      Finset.sum_congr rfl fun ρ _ => (by split_ifs <;> ring :
        (if totalDegree (fun x => bitVal ℝ (f (ρ.fill x))) = d then rpWeight p ρ else 0) =
          rpWeight p ρ * if totalDegree (fun x => bitVal ℝ (f (ρ.fill x))) = d then 1 else 0),
      sum_rpWeight_mul_eq_sum_expect]
    simp_rw [PartialAssignment.fill_outside]
  rw [hrp]
  exact sum_expect_totalDegree_eq_le_formulaSize hd f hp0
    (fun J => p ^ #J * (1 - p) ^ (n - #J))
    (fun _ => mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.2 hp1) _))
    id fun A hA => ((sum_binomial_subset_eq_pow p A).trans (by rw [hA])).le

/-! ### Part 4: Block-uniform `1`-per-block spectral switching and parity embedding -/

/-- Restricting along `blockEmbed t z` cannot increase the Fourier/total degree. -/
private theorem totalDegree_comp_blockEmbed_le {b m : ℕ} (g : BooleanFunction (b * m))
    (t : Fin b → Fin m) (z : BitString (b * m)) :
    totalDegree (fun x : BitString b => bitVal ℝ (g (blockEmbed t z x))) ≤
      totalDegree (fun y : BitString (b * m) =>
        bitVal ℝ (g ((prodGraph t).piecewise y z))) := by
  let φ : BitString b → BitString (b * m) := fun x u =>
    x (finProdFinEquiv.symm u).1 ^^ blockRestParity t z (finProdFinEquiv.symm u).1
  rw [totalDegree_le_iff_mem_lowDegree]
  refine (Submodule.span_le.2 ?_ : lowDegree ℝ (Fin (b * m)) _ ≤
    (lowDegree ℝ (Fin b) _).comap (LinearMap.funLeft ℝ ℝ φ))
      (mem_lowDegree_totalDegree fun y : BitString (b * m) =>
        bitVal ℝ (g ((prodGraph t).piecewise y z)))
  rintro _ ⟨S, hS, rfl⟩
  have hfun : (fun x : BitString b => monomial ℝ S (φ x)) =
      ∏ u ∈ S, fun x => bitVal ℝ (φ x u) := funext fun _ => by simp [monomial, Finset.prod_apply]
  change (fun x : BitString b => monomial ℝ S (φ x)) ∈ lowDegree ℝ (Fin b) _
  rw [hfun]
  refine lowDegree_mono (by simpa using hS) (prod_mem_lowDegree S (a := 1) fun u _ => ?_)
  dsimp only [φ]
  cases blockRestParity t z (finProdFinEquiv.symm u).1
  · simpa using bitVal_mem_lowDegree (R := ℝ) (finProdFinEquiv.symm u).1
  · convert one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) (finProdFinEquiv.symm u).1) using 1
    funext x
    simpa only [Bool.xor_true, Pi.sub_apply, Pi.one_apply] using
      bitVal_not (R := ℝ) (x (finProdFinEquiv.symm u).1)

private theorem card_filter_subset_prodGraph_le {b m : ℕ} (A : Finset (Fin (b * m)))
    (hvalid : ∀ u ∈ A, ∀ v ∈ A,
      (finProdFinEquiv.symm u).1 = (finProdFinEquiv.symm v).1 → u = v) :
    #(univ.filter fun t : Fin b → Fin m => A ⊆ prodGraph t) ≤ m ^ (b - #A) := by
  let blocks : Finset (Fin b) := A.image fun u => (finProdFinEquiv.symm u).1
  have hblocks : #blocks = #A := card_image_of_injOn fun u hu v hv => hvalid u hu v hv
  let allowed : Fin b → Finset (Fin m) := fun j =>
    univ.filter fun r => ∀ u ∈ A, (finProdFinEquiv.symm u).1 = j → (finProdFinEquiv.symm u).2 = r
  have hsub : (univ.filter fun t : Fin b → Fin m => A ⊆ prodGraph t) ⊆
      Fintype.piFinset allowed := fun t ht => Fintype.mem_piFinset.2 fun j =>
    mem_filter.2 ⟨mem_univ _, fun u hu hblk => by
      rw [(mem_prodGraph_iff t u).1 ((mem_filter.1 ht).2 hu), hblk]⟩
  calc #(univ.filter fun t : Fin b → Fin m => A ⊆ prodGraph t)
      ≤ ∏ j : Fin b, #(allowed j) := (card_le_card hsub).trans_eq (Fintype.card_piFinset _)
    _ ≤ ∏ j : Fin b, if j ∈ blocks then 1 else m := Finset.prod_le_prod fun j _ => by
        split_ifs with hj
        · obtain ⟨u, huA, rfl⟩ := mem_image.1 hj
          exact (card_le_card fun r hr => mem_singleton.2
            ((mem_filter.1 hr).2 u huA rfl).symm).trans_eq (card_singleton _)
        · exact (card_le_univ _).trans_eq (Fintype.card_fin m)
    _ = m ^ (b - #A) := by
        simp only [Finset.prod_ite, Finset.prod_const, one_pow, one_mul, Finset.filter_not,
          card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
          Finset.filter_mem_eq_inter, univ_inter, hblocks]

private theorem expect_indicator_subset_prodGraph_le {b m : ℕ} (hm : 1 ≤ m)
    (A : Finset (Fin (b * m))) :
    ∑ _t ∈ (univ : Finset (Fin b → Fin m)).filter (fun t => A ⊆ prodGraph t),
        ((m : ℝ) ^ b)⁻¹ ≤ (1 / (m : ℝ)) ^ #A := by
  have hm_pos : (0 : ℝ) < m := by positivity
  rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
  by_cases hvalid : ∀ u ∈ A, ∀ v ∈ A,
      (finProdFinEquiv.symm u).1 = (finProdFinEquiv.symm v).1 → u = v
  · have hA_le_b : #A ≤ b := by
      rw [← card_image_of_injOn (fun u hu v hv => hvalid u hu v hv)]
      simpa using card_le_univ (A.image fun u => (finProdFinEquiv.symm u).1)
    have hcard_r : (#(univ.filter fun t : Fin b → Fin m => A ⊆ prodGraph t) : ℝ) ≤
        (m : ℝ) ^ (b - #A) := by exact_mod_cast card_filter_subset_prodGraph_le A hvalid
    calc (#(univ.filter fun t : Fin b → Fin m => A ⊆ prodGraph t) : ℝ) / (m : ℝ) ^ b
        ≤ (m : ℝ) ^ (b - #A) / (m : ℝ) ^ b := div_le_div_of_nonneg_right hcard_r (by positivity)
      _ = (1 / (m : ℝ)) ^ #A := by
          rw [one_div, inv_pow, ← one_div, div_eq_div_iff (by positivity) (by positivity), one_mul,
            ← pow_add, Nat.sub_add_cancel hA_le_b]
  · push Not at hvalid
    obtain ⟨u, hu, v, hv, hblk, hne⟩ := hvalid
    have hemp : (univ.filter fun t : Fin b → Fin m => A ⊆ prodGraph t) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun t ht => by
        have hsub := (mem_filter.1 ht).2
        have hsnd : (finProdFinEquiv.symm u).2 = (finProdFinEquiv.symm v).2 := by
          rw [(mem_prodGraph_iff t u).1 (hsub hu), (mem_prodGraph_iff t v).1 (hsub hv),
            hblk]
        exact hne (finProdFinEquiv.symm.injective (Prod.ext hblk hsnd))
    rw [hemp, card_empty, Nat.cast_zero, zero_div]
    positivity

/-- **Block-uniform `1`-per-block exponential-degree expectation bound with an arbitrary base**:
for every real base `β ≥ 0` and Boolean function `f : BooleanFunction (b * m)` (`1 ≤ m`) satisfying
`640 * (Nat.sqrt (formulaSize f) + 1) * β / m ≤ 1 / 2`, the expected value of
`β ^ totalDegree (f ↾ (t, z))` over uniform `(t, z)` is at most `4`. -/
theorem expect_blockRestrict_base_pow_totalDegree_le_formulaSize {b m : ℕ} (hm : 1 ≤ m)
    {β : ℝ} (hβ : 0 ≤ β) (f : BooleanFunction (b * m))
    (hsmall : (640 * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ) * β) / (m : ℝ) ≤ 1 / 2) :
    𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
        β ^ totalDegree (fun y : BitString (b * m) =>
          bitVal ℝ (f ((prodGraph t).piecewise y z))) ≤ 4 := by
  let deg : (Fin b → Fin m) → BitString (b * m) → ℕ := fun t z =>
    totalDegree (fun y : BitString (b * m) => bitVal ℝ (f ((prodGraph t).piecewise y z)))
  have hexpand : 𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m), β ^ deg t z =
      ∑ d ∈ range (b * m + 1), β ^ d * 𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
        (if deg t z = d then (1 : ℝ) else 0) := by
    have hpt (t : Fin b → Fin m) (z : BitString (b * m)) :
        β ^ deg t z = ∑ d ∈ range (b * m + 1), β ^ d * (if deg t z = d then (1 : ℝ) else 0) := by
      have hle : deg t z < b * m + 1 := Nat.lt_succ_of_le <| by
        simpa using totalDegree_le_card (fun y : BitString (b * m) =>
          bitVal ℝ (f ((prodGraph t).piecewise y z)))
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_range, hle, ↓reduceIte]
    simp_rw [hpt, Finset.expect_sum_comm, ← Finset.mul_expect]
  rw [hexpand, Finset.sum_range_succ']
  have h0 : β ^ 0 * 𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
      (if deg t z = 0 then (1 : ℝ) else 0) ≤ 1 := by
    rw [pow_zero, one_mul]
    refine Finset.expect_le ⟨fun _ => ⟨0, hm⟩, mem_univ _⟩ fun _ _ =>
      Finset.expect_le univ_nonempty fun _ _ => by split_ifs <;> [exact le_rfl; exact zero_le_one]
  have hstep (d : ℕ) : β ^ (d + 1) * 𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
      (if deg t z = d + 1 then (1 : ℝ) else 0) ≤ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ d := by
    have hprob : 𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
        (if deg t z = d + 1 then (1 : ℝ) else 0) ≤
        3 * (640 * (1 / (m : ℝ)) * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ)) ^ (d + 1) := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Nat.cast_pow, div_eq_inv_mul, Finset.mul_sum]
      exact sum_expect_totalDegree_eq_le_formulaSize (Nat.succ_pos d) f (by positivity)
        (fun _ => ((m : ℝ) ^ b)⁻¹) (fun _ => by positivity) prodGraph
        fun A hA => hA ▸ expect_indicator_subset_prodGraph_le hm A
    calc β ^ (d + 1) * 𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
            (if deg t z = d + 1 then (1 : ℝ) else 0)
        ≤ β ^ (d + 1) * (3 * (640 * (1 / (m : ℝ)) *
            ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ)) ^ (d + 1)) :=
          mul_le_mul_of_nonneg_left hprob (pow_nonneg hβ _)
      _ = 3 * ((640 * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ) * β) / (m : ℝ)) ^ (d + 1) := by
          rw [← mul_assoc, mul_comm (β ^ (d + 1)) 3, mul_assoc, ← mul_pow]
          congr 2
          ring
      _ ≤ 3 * (1 / 2 : ℝ) ^ (d + 1) := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hsmall _) (by norm_num)
      _ = (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ d := by
          rw [pow_succ']
          ring
  have htail : ∑ d ∈ range (b * m), (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ d ≤ 3 := by
    have hgeom := one_sub_mul_sum_range_pow (1 / 2 : ℝ) (b * m)
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (b * m) := by positivity
    rw [← Finset.mul_sum]
    linarith
  exact (add_le_add ((Finset.sum_le_sum fun d _ => hstep d).trans htail) h0).trans_eq (by norm_num)

/-- Simultaneous `1`-per-block spectral switching across `K` Boolean functions of formula size at
most `2 * s`: some block restriction `(t, z)` keeps
`∑ i, (b + 1) ^ totalDegree (g i ↾ (t, z)) ≤ 4 * K` whenever
`640 * (Nat.sqrt (2 * s) + 1) * (b + 1) / m ≤ 1 / 2`. -/
private theorem exists_blockRestrict_sum_pow_totalDegree_le {K b m s : ℕ} (hm : 1 ≤ m)
    (g : Fin K → BooleanFunction (b * m)) (hg : ∀ i : Fin K, formulaSize (g i) ≤ 2 * s)
    (hsmall : (640 * ((Nat.sqrt (2 * s) + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ)) / (m : ℝ) ≤ 1 / 2) :
    ∃ (t : Fin b → Fin m) (z : BitString (b * m)),
      ∑ i : Fin K, (b + 1) ^
        totalDegree (fun y : BitString (b * m) =>
          bitVal ℝ (g i ((prodGraph t).piecewise y z))) ≤ 4 * K := by
  let deg (i : Fin K) (t : Fin b → Fin m) (z : BitString (b * m)) : ℕ :=
    totalDegree (fun y : BitString (b * m) => bitVal ℝ (g i ((prodGraph t).piecewise y z)))
  have hsum_exp : 𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
      ∑ i : Fin K, ((b + 1 : ℕ) : ℝ) ^ deg i t z ≤ 4 * (K : ℝ) := by
    simp_rw [Finset.expect_sum_comm]
    calc ∑ i : Fin K, 𝔼 t : Fin b → Fin m, 𝔼 z : BitString (b * m),
            ((b + 1 : ℕ) : ℝ) ^ deg i t z
        ≤ ∑ _ : Fin K, (4 : ℝ) := Finset.sum_le_sum fun i _ => by
            have hsqrt : ((Nat.sqrt (formulaSize (g i)) + 1 : ℕ) : ℝ) ≤
                ((Nat.sqrt (2 * s) + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.add_le_add_right (Nat.sqrt_le_sqrt (hg i)) 1
            refine expect_blockRestrict_base_pow_totalDegree_le_formulaSize hm (Nat.cast_nonneg _)
              (g i) (le_trans ?_ hsmall)
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt (by norm_num))
                (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _ = 4 * (K : ℝ) := by
            rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  obtain ⟨t, -, ht⟩ := Finset.exists_le_of_expect_le
    (⟨fun _ => ⟨0, hm⟩, mem_univ _⟩ : (univ : Finset (Fin b → Fin m)).Nonempty) hsum_exp
  obtain ⟨z, -, hz⟩ := Finset.exists_le_of_expect_le
    (univ_nonempty : (univ : Finset (BitString (b * m))).Nonempty) ht
  refine ⟨t, z, ?_⟩
  have hz' : ((∑ i : Fin K, (b + 1) ^ deg i t z : ℕ) : ℝ) ≤ ((4 * K : ℕ) : ℝ) := by
    simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hz
  exact_mod_cast hz'

/-! ### Part 5: Read-once macro-tree decomposition via `DMContext` -/

private def HeavySplit {n : ℕ} (k : ℕ) (F : DMFormula n) : Prop :=
  (∃ (C' : DMContext n) (u₁ u₂ : DMFormula n) (isOr : Bool),
    F = C'.plug (if isOr then .or u₁ u₂ else .and u₁ u₂) ∧
    C'.leafSize ≤ k ∧ k < u₁.leafSize ∧ k < u₂.leafSize) ∨
  (∃ (C' : DMContext n) (v : DMFormula n),
    F = C'.plug v ∧ k < C'.leafSize ∧ C'.leafSize ≤ 2 * k)

private theorem heavy_spine_descend {n k : ℕ} {node heavy : DMFormula n} {C C1 : DMContext n}
    (hC1_le : C1.leafSize ≤ 2 * k) (hbig : 2 * k < C1.leafSize + heavy.leafSize)
    (hplug : C1.plug heavy = C.plug node)
    (ih : ∀ D : DMContext n, D.leafSize ≤ k → 2 * k < D.leafSize + heavy.leafSize →
      HeavySplit k (D.plug heavy)) : HeavySplit k (C.plug node) := by
  by_cases hsum : C1.leafSize ≤ k
  · exact hplug ▸ ih C1 hsum hbig
  · exact Or.inr ⟨C1, heavy, hplug.symm, by omega, hC1_le⟩

private theorem heavy_spine_bin_step {n k : ℕ} (isOr : Bool) (u₁ u₂ : DMFormula n)
    (ih₁ : ∀ C : DMContext n, C.leafSize ≤ k → 2 * k < C.leafSize + u₁.leafSize →
      HeavySplit k (C.plug u₁))
    (ih₂ : ∀ C : DMContext n, C.leafSize ≤ k → 2 * k < C.leafSize + u₂.leafSize →
      HeavySplit k (C.plug u₂))
    (C : DMContext n) (hC : C.leafSize ≤ k)
    (hbig : 2 * k < C.leafSize + (u₁.leafSize + u₂.leafSize)) :
    HeavySplit k (C.plug (if isOr then .or u₁ u₂ else .and u₁ u₂)) := by
  by_cases hboth : k < u₁.leafSize ∧ k < u₂.leafSize
  · exact Or.inl ⟨C, u₁, u₂, isOr, rfl, hC, hboth.1, hboth.2⟩
  · by_cases h1 : u₁.leafSize ≤ k
    · exact heavy_spine_descend
        (C1 := C.comp (if isOr then .orRight u₁ .hole else .andRight u₁ .hole))
        (by cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte, DMContext.leafSize_comp,
          DMContext.leafSize] <;> omega)
        (by cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte, DMContext.leafSize_comp,
          DMContext.leafSize] <;> omega)
        (by cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte, DMContext.plug_comp,
          DMContext.plug]) ih₂
    · exact heavy_spine_descend
        (C1 := C.comp (if isOr then .orLeft .hole u₂ else .andLeft .hole u₂))
        (by cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte, DMContext.leafSize_comp,
          DMContext.leafSize] <;> omega)
        (by cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte, DMContext.leafSize_comp,
          DMContext.leafSize] <;> omega)
        (by cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte, DMContext.plug_comp,
          DMContext.plug]) ih₁

private theorem heavy_spine_split {n k : ℕ} (hk : 1 ≤ k) :
    ∀ (u : DMFormula n) (C : DMContext n),
      C.leafSize ≤ k → 2 * k < C.leafSize + u.leafSize → HeavySplit k (C.plug u) := by
  intro u
  induction u with
  | const _ | lit _ _ =>
    intro C hC hbig
    simp only [DMFormula.leafSize_const, DMFormula.leafSize_lit] at hbig
    omega
  | and u₁ u₂ ih₁ ih₂ => exact heavy_spine_bin_step false u₁ u₂ ih₁ ih₂
  | or u₁ u₂ ih₁ ih₂ => exact heavy_spine_bin_step true u₁ u₂ ih₁ ih₂

private def posFormulaMap {a c : ℕ} (f : Fin a → Fin c) : PosFormula a → PosFormula c
  | .var i => .var (f i)
  | .and L R => .and (posFormulaMap f L) (posFormulaMap f R)
  | .or L R => .or (posFormulaMap f L) (posFormulaMap f R)

private theorem eval_posFormulaMap {a c : ℕ} (f : Fin a → Fin c) (F : PosFormula a)
    (x : BitString c) : (posFormulaMap f F).eval x = F.eval (x ∘ f) := by
  induction F <;> simp [posFormulaMap, *]

private theorem leafSupport_posFormulaMap {a c : ℕ} (f : Fin a → Fin c) (F : PosFormula a) :
    (posFormulaMap f F).leafSupport = F.leafSupport.image f := by
  induction F <;> simp [posFormulaMap, image_union, *]

private theorem isReadOnce_posFormulaMap {a c : ℕ} {f : Fin a → Fin c} (hf : Injective f)
    {F : PosFormula a} (hF : F.IsReadOnce) : (posFormulaMap f F).IsReadOnce := by
  have hdisj {A B : Finset (Fin a)} (h : Disjoint A B) : Disjoint (A.image f) (B.image f) :=
    Finset.disjoint_left.2 fun _ h1 h2 => by
      obtain ⟨u, hu, rfl⟩ := mem_image.1 h1
      obtain ⟨v, hv, huv⟩ := mem_image.1 h2
      exact Finset.disjoint_left.1 h hu (hf huv.symm ▸ hv)
  induction F with
  | var _ => trivial
  | and L R ihL ihR =>
    exact ⟨ihL hF.1, ihR hF.2.1, by
      simpa only [leafSupport_posFormulaMap] using hdisj hF.2.2⟩
  | or L R ihL ihR =>
    exact ⟨ihL hF.1, ihR hF.2.1, by
      simpa only [leafSupport_posFormulaMap] using hdisj hF.2.2⟩

/-- Wrap a read-once macro-tree for `v` with a one-hole context `C'` of leaf size at most `2 * s`,
adding two mux components `C'.plug (.const false)` and `C'.plug (.const true)`. -/
private theorem macroTree_plug_step {n s Kv : ℕ} {v : DMFormula n} {C' : DMContext n}
    (hC' : C'.leafSize ≤ 2 * s) {Tv : PosFormula Kv} {compv : Fin Kv → DMFormula n}
    (hrov : Tv.IsReadOnce) (hszv : ∀ i, (compv i).leafSize ≤ 2 * s)
    (hevv : ∀ x, Tv.eval (fun i => (compv i).eval x) = v.eval x) :
    ∃ (T : PosFormula (2 + Kv)) (comp : Fin (2 + Kv) → DMFormula n),
      T.IsReadOnce ∧ (∀ i, (comp i).leafSize ≤ 2 * s) ∧
      (∀ x, T.eval (fun i => (comp i).eval x) = (C'.plug v).eval x) := by
  let B0 := C'.plug (.const false)
  let B1 := C'.plug (.const true)
  let comp : Fin (2 + Kv) → DMFormula n :=
    Fin.addCases (fun i : Fin 2 => if i.val = 0 then B0 else B1) compv
  let Tv' : PosFormula (2 + Kv) := posFormulaMap (Fin.natAdd 2) Tv
  let idx0 : Fin (2 + Kv) := Fin.castAdd Kv ⟨0, by omega⟩
  let idx1 : Fin (2 + Kv) := Fin.castAdd Kv ⟨1, by omega⟩
  let T : PosFormula (2 + Kv) := .or (.and Tv' (.var idx1)) (.var idx0)
  have hge2 (x : Fin (2 + Kv)) (hx : x ∈ Tv'.leafSupport) : 2 ≤ x.val := by
    rw [leafSupport_posFormulaMap, mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    fin_index
  have hro : T.IsReadOnce := by
    refine ⟨⟨isReadOnce_posFormulaMap (Fin.natAdd_injective _ _) hrov, trivial, ?_⟩, trivial, ?_⟩
    · rw [PosFormula.leafSupport_var, disjoint_singleton_right]
      intro h1
      have := hge2 idx1 h1
      fin_index [idx1]
    · rw [PosFormula.leafSupport_and, PosFormula.leafSupport_var, PosFormula.leafSupport_var,
        disjoint_singleton_right, mem_union, mem_singleton]
      rintro (h0 | h01)
      · have := hge2 idx0 h0
        fin_index [idx0]
      · fin_index [idx0, idx1]
  refine ⟨T, comp, hro, fun i => ?_, fun x => ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [comp, Fin.addCases_left]
      split_ifs <;>
        simp only [B0, B1, DMContext.leafSize_plug, DMFormula.leafSize_const] <;> omega
    · simp only [comp, Fin.addCases_right]
      exact hszv j
  · rw [C'.eval_plug_eq_or_and]
    have h0 : comp idx0 = B0 := by
      simp only [comp, idx0, Fin.addCases_left]
      rfl
    have h1 : comp idx1 = B1 := by
      simp only [comp, idx1, Fin.addCases_left]
      rfl
    have hevTv : Tv'.eval (fun i => (comp i).eval x) = v.eval x := by
      rw [eval_posFormulaMap]
      convert hevv x using 2
      funext i
      simp [comp]
    simp only [T, PosFormula.eval_or, PosFormula.eval_and, PosFormula.eval_var, h0, h1, hevTv,
      B0, B1]

private theorem macroTree_branch_step {n s K₁ K₂ : ℕ} (isOr : Bool) {F u₁ u₂ : DMFormula n}
    {C' : DMContext n} (heq : F = C'.plug (if isOr then .or u₁ u₂ else .and u₁ u₂))
    (hC' : C'.leafSize ≤ s) (hu₁ : s < u₁.leafSize) {T₁ : PosFormula K₁} {T₂ : PosFormula K₂}
    {comp₁ : Fin K₁ → DMFormula n} {comp₂ : Fin K₂ → DMFormula n}
    (hro₁ : T₁.IsReadOnce) (hro₂ : T₂.IsReadOnce)
    (hsz₁ : ∀ i, (comp₁ i).leafSize ≤ 2 * s) (hsz₂ : ∀ i, (comp₂ i).leafSize ≤ 2 * s)
    (hev₁ : ∀ x, T₁.eval (fun i => (comp₁ i).eval x) = u₁.eval x)
    (hev₂ : ∀ x, T₂.eval (fun i => (comp₂ i).eval x) = u₂.eval x)
    (hlen₁ : 2 * s * (K₁ + 2) ≤ 6 * u₁.leafSize) (hlen₂ : 2 * s * (K₂ + 2) ≤ 6 * u₂.leafSize) :
    ∃ (K : ℕ) (T : PosFormula K) (comp : Fin K → DMFormula n),
      T.IsReadOnce ∧ (∀ i, (comp i).leafSize ≤ 2 * s) ∧
      (∀ x, T.eval (fun i => (comp i).eval x) = F.eval x) ∧
      (F.leafSize ≤ s → K ≤ 1) ∧ (s < F.leafSize → 2 * s * (K + 2) ≤ 6 * F.leafSize) := by
  have hFleaf : F.leafSize = C'.leafSize + u₁.leafSize + u₂.leafSize := by
    rw [heq, DMContext.leafSize_plug]
    cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte, DMFormula.leafSize_or,
      DMFormula.leafSize_and] <;> omega
  let T1' : PosFormula (K₁ + K₂) := posFormulaMap (Fin.castAdd K₂) T₁
  let T2' : PosFormula (K₁ + K₂) := posFormulaMap (Fin.natAdd K₁) T₂
  let Tmid : PosFormula (K₁ + K₂) := if isOr then .or T1' T2' else .and T1' T2'
  let compMid : Fin (K₁ + K₂) → DMFormula n := Fin.addCases comp₁ comp₂
  have hdisj : Disjoint T1'.leafSupport T2'.leafSupport :=
    Finset.disjoint_left.2 fun x hx1 hx2 => by
      rw [leafSupport_posFormulaMap, mem_image] at hx1 hx2
      obtain ⟨i, -, rfl⟩ := hx1
      obtain ⟨j, -, hji⟩ := hx2
      have := congrArg Fin.val hji
      fin_index
  have hroMid : Tmid.IsReadOnce := by
    dsimp only [Tmid]
    split_ifs <;> exact ⟨isReadOnce_posFormulaMap (Fin.castAdd_injective _ _) hro₁,
      isReadOnce_posFormulaMap (Fin.natAdd_injective _ _) hro₂, hdisj⟩
  have hszMid (i : Fin (K₁ + K₂)) : (compMid i).leafSize ≤ 2 * s :=
    Fin.addCases (fun j => by simpa [compMid] using hsz₁ j)
      (fun j => by simpa [compMid] using hsz₂ j) i
  have hevMid (x : BitString n) :
      Tmid.eval (fun i => (compMid i).eval x) =
        (if isOr then DMFormula.or u₁ u₂ else .and u₁ u₂).eval x := by
    have h1 : T1'.eval (fun i => (compMid i).eval x) = u₁.eval x := by
      rw [eval_posFormulaMap]
      convert hev₁ x using 2
      funext i
      simp [compMid]
    have h2 : T2'.eval (fun i => (compMid i).eval x) = u₂.eval x := by
      rw [eval_posFormulaMap]
      convert hev₂ x using 2
      funext i
      simp [compMid]
    cases isOr <;> simp [Tmid, h1, h2]
  obtain ⟨T, comp, hro, hsz, hev⟩ :=
    macroTree_plug_step (C' := C') (by omega) hroMid hszMid hevMid
  refine ⟨2 + (K₁ + K₂), T, comp, hro, hsz, fun x => (hev x).trans (heq ▸ rfl),
    fun hle => by omega, fun _ => ?_⟩
  have : 2 * s * (2 + (K₁ + K₂) + 2) = 2 * s * (K₁ + 2) + 2 * s * (K₂ + 2) := by ring
  omega

private theorem exists_macroTree_strong {n s : ℕ} (hs : 1 ≤ s) :
    ∀ N : ℕ, ∀ F : DMFormula n, F.leafSize ≤ N →
      ∃ (K : ℕ) (T : PosFormula K) (comp : Fin K → DMFormula n),
        T.IsReadOnce ∧
        (∀ i : Fin K, (comp i).leafSize ≤ 2 * s) ∧
        (∀ x : BitString n, T.eval (fun i => (comp i).eval x) = F.eval x) ∧
        (F.leafSize ≤ s → K ≤ 1) ∧
        (s < F.leafSize → 2 * s * (K + 2) ≤ 6 * F.leafSize) := by
  intro N
  induction N with
  | zero =>
    intro F hF
    refine ⟨1, .var 0, fun _ => F, trivial, fun _ => Nat.le_trans hF (Nat.zero_le _),
      fun _ => PosFormula.eval_var _ _, fun _ => le_rfl, fun hlt => by omega⟩
  | succ N ih =>
    intro F hFN
    by_cases hsmall : F.leafSize ≤ 2 * s
    · refine ⟨1, .var 0, fun _ => F, trivial, fun _ => hsmall, fun _ => PosFormula.eval_var _ _,
        fun _ => le_rfl, fun hlt => by omega⟩
    · rcases heavy_spine_split hs F .hole (by simp) (by simpa using Nat.lt_of_not_ge hsmall) with
        ⟨C', u₁, u₂, isOr, heq, hC', hu₁, hu₂⟩ | ⟨C', v, heq, hClo, hChi⟩
      · change F = _ at heq
        have hFleaf : F.leafSize = C'.leafSize + u₁.leafSize + u₂.leafSize := by
          rw [heq, DMContext.leafSize_plug]
          cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte, DMFormula.leafSize_or,
            DMFormula.leafSize_and] <;> omega
        obtain ⟨K₁, T₁, comp₁, hro₁, hsz₁, hev₁, -, hlen₁⟩ := ih u₁ (by omega)
        obtain ⟨K₂, T₂, comp₂, hro₂, hsz₂, hev₂, -, hlen₂⟩ := ih u₂ (by omega)
        exact macroTree_branch_step isOr heq hC' hu₁ hro₁ hro₂ hsz₁ hsz₂ hev₁ hev₂
          (hlen₁ hu₁) (hlen₂ hu₂)
      · change F = _ at heq
        have hFleaf : F.leafSize = C'.leafSize + v.leafSize := by rw [heq, DMContext.leafSize_plug]
        obtain ⟨Kv, Tv, compv, hrov, hszv, hevv, hlenv_le, hlenv_gt⟩ := ih v (by omega)
        obtain ⟨T, comp, hro, hsz, hev⟩ := macroTree_plug_step hChi hrov hszv hevv
        refine ⟨2 + Kv, T, comp, hro, hsz, fun x => (hev x).trans (heq ▸ rfl),
          fun hle => by omega, fun _ => ?_⟩
        by_cases hvgt : s < v.leafSize
        · have := hlenv_gt hvgt
          have : 2 * s * (2 + Kv + 2) = 4 * s + 2 * s * (Kv + 2) := by ring
          omega
        · have := hlenv_le (by omega)
          have : 2 * s * (2 + Kv + 2) ≤ 2 * s * 5 := Nat.mul_le_mul_left (2 * s) (by omega)
          omega

/-- **Read-once macro-tree component decomposition**: every `F : DMFormula n` decomposes into a
read-once binary macro-tree `T : PosFormula K` of `K` components `comp : Fin K → DMFormula n` of
leaf size at most `2 * s` with `s * K ≤ 3 * F.leafSize + s` and
`T.eval (fun i => (comp i).eval x) = F.eval x`. -/
theorem exists_readOnce_macroTree_of_leafSize {n s : ℕ} (hs : 1 ≤ s) (F : DMFormula n) :
    ∃ (K : ℕ) (T : PosFormula K) (comp : Fin K → DMFormula n),
      T.IsReadOnce ∧
      (∀ i : Fin K, (comp i).leafSize ≤ 2 * s) ∧
      (∀ x : BitString n, T.eval (fun i => (comp i).eval x) = F.eval x) ∧
      s * K ≤ 3 * F.leafSize + s := by
  obtain ⟨K, T, comp, hro, hsz, hev, hle, hgt⟩ := exists_macroTree_strong hs F.leafSize F le_rfl
  refine ⟨K, T, comp, hro, hsz, hev, ?_⟩
  by_cases h : s < F.leafSize
  · have := hgt h
    have : 2 * s * (K + 2) = 2 * (s * K) + 4 * s := by ring
    omega
  · have : s * K ≤ s * 1 := Nat.mul_le_mul_left s (hle (by omega))
    omega

private def dmCompileAppend {a c : ℕ} (x : BitString a) : DMFormula (a + c) → Formula signature c
  | .const b => Formula.const b
  | .lit i neg =>
      Fin.addCases (fun j => Formula.const (x j != neg))
        (fun u => if neg then (Formula.input u).not else Formula.input u) i
  | .and A B => (dmCompileAppend x A).and (dmCompileAppend x B)
  | .or A B => (dmCompileAppend x A).or (dmCompileAppend x B)

/-- Hard-wiring the first `a` inputs of a `DMFormula (a + c)` to `x : BitString a` yields a
function on `BitString c` of De Morgan `formulaSize` at most `F.leafSize`. -/
private theorem formulaSize_dmFormula_append_le {a c : ℕ} (x : BitString a)
    (F : DMFormula (a + c)) :
    formulaSize (fun y : BitString c => F.eval (Fin.append x y)) ≤ F.leafSize := by
  have hcomp : ∀ G : DMFormula (a + c),
      (dmCompileAppend x G).Computes interpretation (fun y => G.eval (Fin.append x y)) ∧
        (dmCompileAppend x G).leafSize ≤ G.leafSize := by
    intro G
    induction G with
    | const b => exact ⟨fun _ => rfl, le_rfl⟩
    | lit i neg =>
      refine Fin.addCases (fun j => ?_) (fun u => ?_) i
      · exact ⟨fun _ => by simp [dmCompileAppend, Fin.append], by simp [dmCompileAppend]⟩
      · cases neg <;>
          exact ⟨fun _ => by simp [dmCompileAppend, Fin.append], by simp [dmCompileAppend]⟩
    | and A B ihA ihB =>
      exact ⟨fun y => by simp [dmCompileAppend, ihA.1 y, ihB.1 y], by
        simp only [dmCompileAppend, Formula.leafSize_and, DMFormula.leafSize_and]; omega⟩
    | or A B ihA ihB =>
      exact ⟨fun y => by simp [dmCompileAppend, ihA.1 y, ihB.1 y], by
        simp only [dmCompileAppend, Formula.leafSize_or, DMFormula.leafSize_or]; omega⟩
  exact (formulaSize_le (hcomp F).1).trans (hcomp F).2

/-! ### Part 6: Hamming-ball Möbius counting and the `Ω(N ^ 3 / log ^ 4 N)` Andreev lower bound -/

private theorem eq_of_agree_on_card_le {b d : ℕ} {g₁ g₂ : BooleanFunction b}
    (h₁ : totalDegree (fun x => bitVal ℝ (g₁ x)) ≤ d)
    (h₂ : totalDegree (fun x => bitVal ℝ (g₂ x)) ≤ d)
    (hagree : ∀ U : Finset (Fin b), #U ≤ d →
      g₁ (fun i => decide (i ∈ U)) = g₂ (fun i => decide (i ∈ U))) :
    g₁ = g₂ := by
  funext x
  have hreal : bitVal ℝ (g₁ x) = bitVal ℝ (g₂ x) := by
    rw [lowDegree_reconstruction (totalDegree_le_iff_mem_lowDegree.1 h₁) x,
      lowDegree_reconstruction (totalDegree_le_iff_mem_lowDegree.1 h₂) x]
    refine Finset.sum_congr rfl fun E hE => ?_
    split_ifs
    · refine Finset.sum_congr rfl fun U hU => ?_
      congr 2
      convert hagree U ((card_le_card (mem_powerset.1 hU)).trans (mem_filter.1 hE).2)
    · rfl
  cases h1 : g₁ x <;> cases h2 : g₂ x <;> simp only [h1, h2, bitVal_true, bitVal_false] at hreal <;>
    first | rfl | norm_num at hreal

open Classical in
private theorem card_filter_totalDegree_le_two_pow (b d : ℕ) :
    #{g : BooleanFunction b | totalDegree (fun x => bitVal ℝ (g x)) ≤ d} ≤
      2 ^ ((b + 1) ^ d) := by
  let B : Finset (Finset (Fin b)) := univ.filter fun U => #U ≤ d
  let restrict (g : {g : BooleanFunction b // totalDegree (fun x => bitVal ℝ (g x)) ≤ d}) :
      B → Bool := fun U => g.val fun i => decide (i ∈ U.val)
  have hinj : Injective restrict := fun g₁ g₂ h => Subtype.ext <|
    eq_of_agree_on_card_le g₁.property g₂.property fun U hU =>
      congrFun h ⟨U, mem_filter.2 ⟨mem_univ U, hU⟩⟩
  calc #{g : BooleanFunction b | totalDegree (fun x => bitVal ℝ (g x)) ≤ d}
      = Fintype.card {g : BooleanFunction b // totalDegree (fun x => bitVal ℝ (g x)) ≤ d} := by
        rw [Fintype.card_subtype]
    _ ≤ Fintype.card (B → Bool) := Fintype.card_le_of_injective restrict hinj
    _ = 2 ^ #B := by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    _ ≤ 2 ^ ((b + 1) ^ d) := Nat.pow_le_pow_right (by omega) <| by
        simpa [B] using card_filter_card_le_le_pow (ι := Fin b) d

private theorem sum_range_two_pow_lt (m : ℕ) : ∑ j ∈ range m, 2 ^ j < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    omega

private theorem sum_two_pow_sub_two_mul_pow_le {b R : ℕ} (hb : 1 ≤ b) (D : Finset ℕ)
    (hD : ∀ d ∈ D, (b + 1) ^ d ≤ R) :
    ∑ d ∈ D, 2 ^ (3 * R - 2 * (b + 1) ^ d) ≤ 2 ^ (3 * R) := by
  let e (d : ℕ) : ℕ := 3 * R - 2 * (b + 1) ^ d
  have hinj : Set.InjOn e (D : Set ℕ) := fun d₁ hd₁ d₂ hd₂ heq => by
    have h1 := hD d₁ hd₁
    have h2 := hD d₂ hd₂
    exact Nat.pow_right_injective (by omega : 2 ≤ b + 1)
      (show (b + 1) ^ d₁ = (b + 1) ^ d₂ by dsimp only [e] at heq; omega)
  have himg : D.image e ⊆ range (3 * R) := fun j hj => by
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hj
    have h1 := hD d hd
    have h2 := Nat.one_le_pow d (b + 1) (by omega)
    exact mem_range.2 (Nat.sub_lt (by omega) (by omega))
  rw [← Finset.sum_image (f := fun j => 2 ^ j) hinj]
  exact (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => Nat.zero_le _).trans
    (sum_range_two_pow_lt (3 * R)).le

open Classical in
private theorem card_filter_sum_pow_zero_le (K R : ℕ) :
    #{g : Fin K → BooleanFunction 0 |
        ∑ i : Fin K, (0 + 1) ^ totalDegree (fun x => bitVal ℝ (g i x)) ≤ R} ≤ 2 ^ (3 * R) := by
  simp only [zero_add, one_pow, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  by_cases hKR : K ≤ R
  · refine (card_le_univ _).trans ?_
    have hcard : Fintype.card (Fin K → BooleanFunction 0) = 2 ^ K := by
      change Fintype.card (Fin K → (Fin 0 → Bool) → Bool) = 2 ^ K
      simp
    exact hcard.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  · simp [hKR]

open Classical in
/-- **Macro-tree pool counting bound**: for a fixed combiner `Φ : BooleanFunction K` and any
`b : ℕ`, fewer than `2 ^ (3 * R + 1)` Boolean functions `f : BooleanFunction b` can be written as
`Φ (fun i => g_i x)` with `∑ i : Fin K, (b + 1) ^ totalDegree (bitVal ℝ ∘ g_i) ≤ R`. -/
theorem card_filter_macroTree_degree_le_lt {b K R : ℕ} (Φ : BooleanFunction K) :
    #{f : BooleanFunction b | ∃ g : Fin K → BooleanFunction b,
        (∀ x : BitString b, Φ (fun i => g i x) = f x) ∧
        ∑ i : Fin K, (b + 1) ^ totalDegree (fun x => bitVal ℝ (g i x)) ≤ R} < 2 ^ (3 * R + 1) := by
  let deg (g : BooleanFunction b) : ℕ := totalDegree (fun x => bitVal ℝ (g x))
  have hcount : ∀ K R : ℕ,
      #{g : Fin K → BooleanFunction b | ∑ i : Fin K, (b + 1) ^ deg (g i) ≤ R} ≤ 2 ^ (3 * R) := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact card_filter_sum_pow_zero_le
    · intro K
      induction K with
      | zero =>
        intro R
        exact (card_le_univ _).trans (by simp [Nat.one_le_two_pow])
      | succ K ih =>
        intro R
        let D := (range (b + 1)).filter fun d => (b + 1) ^ d ≤ R
        let slice (d : ℕ) : Finset (Fin (K + 1) → BooleanFunction b) :=
          (((univ.filter fun h : BooleanFunction b => deg h ≤ d) ×ˢ
            (univ.filter fun g' : Fin K → BooleanFunction b =>
              ∑ i : Fin K, (b + 1) ^ deg (g' i) ≤ R - (b + 1) ^ d)).image
            fun p => Fin.cons (α := fun _ => BooleanFunction b) p.1 p.2)
        have hsub : (univ.filter fun g : Fin (K + 1) → BooleanFunction b =>
            ∑ i : Fin (K + 1), (b + 1) ^ deg (g i) ≤ R) ⊆ D.biUnion slice := fun g hg => by
          have hsum := (mem_filter.1 hg).2
          rw [Fin.sum_univ_succ] at hsum
          have hd_le : deg (g 0) ≤ b := by
            simpa using totalDegree_le_card (fun x => bitVal ℝ (g 0 x))
          refine mem_biUnion.2 ⟨deg (g 0),
            mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩,
            mem_image.2 ⟨(g 0, Fin.tail g), mem_product.2
              ⟨mem_filter.2 ⟨mem_univ _, le_rfl⟩,
                mem_filter.2 ⟨mem_univ _, by dsimp only [Fin.tail]; omega⟩⟩,
              Fin.cons_self_tail g⟩⟩
        have hslice (d : ℕ) (hd : d ∈ D) : #(slice d) ≤ 2 ^ (3 * R - 2 * (b + 1) ^ d) := by
          have hdR : (b + 1) ^ d ≤ R := (mem_filter.1 hd).2
          calc #(slice d)
              ≤ #(univ.filter fun h : BooleanFunction b => deg h ≤ d) *
                  #(univ.filter fun g' : Fin K → BooleanFunction b =>
                    ∑ i : Fin K, (b + 1) ^ deg (g' i) ≤ R - (b + 1) ^ d) :=
                card_image_le.trans_eq (card_product _ _)
            _ ≤ 2 ^ ((b + 1) ^ d) * 2 ^ (3 * (R - (b + 1) ^ d)) :=
                Nat.mul_le_mul (card_filter_totalDegree_le_two_pow b d) (ih _)
            _ = 2 ^ (3 * R - 2 * (b + 1) ^ d) := by
                rw [← pow_add]
                congr 1
                omega
        exact ((card_le_card hsub).trans card_biUnion_le).trans <|
          (Finset.sum_le_sum hslice).trans
            (sum_two_pow_sub_two_mul_pow_le hb D fun _ hd => (mem_filter.1 hd).2)
  have hsub : (univ.filter fun f : BooleanFunction b => ∃ g : Fin K → BooleanFunction b,
        (∀ x : BitString b, Φ (fun i => g i x) = f x) ∧
        ∑ i : Fin K, (b + 1) ^ deg (g i) ≤ R) ⊆
      (univ.filter fun g : Fin K → BooleanFunction b =>
        ∑ i : Fin K, (b + 1) ^ deg (g i) ≤ R).image (fun g x => Φ (fun i => g i x)) := by
    intro f hf
    obtain ⟨g, hev, hdeg⟩ := (mem_filter.1 hf).2
    exact mem_image.2 ⟨g, mem_filter.2 ⟨mem_univ g, hdeg⟩, funext hev⟩
  exact ((card_le_card hsub).trans card_image_le |>.trans (hcount K R)).trans_lt
    (Nat.pow_lt_pow_right one_lt_two (by omega))

/-- **Finite `(b, m, s)` Tal–Andreev lower bound**: for every `b s : ℕ` and `1 ≤ m` satisfying
`640 * (Nat.sqrt (2 * s) + 1) * (b + 1) / m ≤ 1 / 2`,
`s * 2 ^ b ≤ 36 * formulaSize (andreev b m) + 12 * s`. -/
theorem andreev_mul_le_formulaSize {b m s : ℕ} (hm : 1 ≤ m)
    (hsmall : (640 * ((Nat.sqrt (2 * s) + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ)) / (m : ℝ) ≤ 1 / 2) :
    s * 2 ^ b ≤ 36 * formulaSize (andreev b m) + 12 * s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  obtain ⟨F₀, hF₀comp, hF₀L⟩ := exists_computes_leafSize_eq (andreev b m)
  let F : DMFormula (2 ^ b + b * m) := DMFormula.ofFormula F₀
  have hFeval (w : BitString (2 ^ b + b * m)) : F.eval w = andreev b m w :=
    (DMFormula.eval_ofFormula F₀ w).trans (hF₀comp w)
  have hFL : F.leafSize ≤ formulaSize (andreev b m) :=
    (DMFormula.leafSize_ofFormula_le F₀).trans_eq hF₀L
  obtain ⟨K, T, comp, -, hcomp_sz, hcomp_ev, hK_bound⟩ :=
    exists_readOnce_macroTree_of_leafSize hs F
  have hcover (h : BooleanFunction b) :
      ∃ g : Fin K → BooleanFunction b,
        (∀ x : BitString b, T.eval (fun i => g i x) = h x) ∧
        ∑ i : Fin K, (b + 1) ^ totalDegree (fun x => bitVal ℝ (g i x)) ≤ 4 * K := by
    let hTbl : BitString (2 ^ b) := (BitString.equivFin b).arrowCongr (Equiv.refl Bool) h
    let G : Fin K → BooleanFunction (b * m) := fun i y => (comp i).eval (Fin.append hTbl y)
    obtain ⟨t, z, hz_nat⟩ := exists_blockRestrict_sum_pow_totalDegree_le hm G
      (fun i => (formulaSize_dmFormula_append_le hTbl (comp i)).trans (hcomp_sz i)) hsmall
    refine ⟨fun i x => G i (blockEmbed t z x), fun x => ?_, ?_⟩
    · change T.eval (fun i => (comp i).eval (Fin.append hTbl (blockEmbed t z x))) = h x
      rw [hcomp_ev, hFeval]
      exact andreev_append_blockEmbed h t z x
    · exact (Finset.sum_le_sum fun i _ =>
        Nat.pow_le_pow_right (by omega) (totalDegree_comp_blockEmbed_le (G i) t z)).trans hz_nat
  have h2b : 2 ^ b ≤ 12 * K := by
    classical
    have hlt := card_filter_macroTree_degree_le_lt (b := b) (R := 4 * K) T.eval
    rw [filter_true_of_mem fun h _ => hcover h, card_univ] at hlt
    have hcard_bf : Fintype.card (BooleanFunction b) = 2 ^ (2 ^ b) := by
      change Fintype.card ((Fin b → Bool) → Bool) = 2 ^ (2 ^ b)
      simp
    rw [hcard_bf] at hlt
    have := (Nat.pow_lt_pow_iff_right one_lt_two).1 hlt
    omega
  have hmul : s * 2 ^ b ≤ 12 * (s * K) := by
    calc s * 2 ^ b ≤ s * (12 * K) := Nat.mul_le_mul_left s h2b
      _ = 12 * (s * K) := by ring
  omega

private theorem andreev_div_combine_bound {b m D q L : ℕ} (hDpos : 1 ≤ D) (hD_le : D ≤ 2560 * b)
    (hq4 : 4 ≤ q) (h2b_le_2bm : 2 ^ b ≤ 2 * b * m) (hq_def : q = m / D)
    (hs2b_le : (q - 1) ^ 2 / 2 * 2 ^ b ≤ 72 * L) :
    2 ^ (3 * b) ≤ 216 * 10240 ^ 2 * b ^ 4 * L := by
  set t : ℕ := q - 1
  set s : ℕ := t ^ 2 / 2
  have hm_le : m ≤ 2 * D * t := by
    have := hq_def ▸ Nat.div_add_mod m D
    have := Nat.mod_lt m hDpos
    have : D * (q + 1) ≤ D * (2 * t) := Nat.mul_le_mul_left D (by omega)
    have : D * (q + 1) = D * q + D := by ring
    have : D * (2 * t) = 2 * D * t := by ring
    omega
  have h2b_le_t : 2 ^ b ≤ 10240 * b ^ 2 * t := by
    calc 2 ^ b ≤ 2 * b * m := h2b_le_2bm
      _ ≤ 2 * b * (2 * D * t) := Nat.mul_le_mul_left _ hm_le
      _ = 4 * b * D * t := by ring
      _ ≤ 4 * b * (2560 * b) * t := Nat.mul_le_mul_right t (Nat.mul_le_mul_left (4 * b) hD_le)
      _ = 10240 * b ^ 2 * t := by ring
  have ht2_le_3s : t ^ 2 ≤ 3 * s := by
    have := Nat.div_add_mod (t ^ 2) 2
    have := Nat.mod_lt (t ^ 2) (by decide : 0 < 2)
    have hs1 : 1 ≤ s := (Nat.le_div_iff_mul_le (by decide)).2 <|
      (show 2 ≤ 3 ^ 2 by decide).trans (Nat.pow_le_pow_left (by omega : 3 ≤ t) 2)
    omega
  calc 2 ^ (3 * b) = (2 ^ b) ^ 2 * 2 ^ b := by
        rw [← pow_mul, ← pow_add, show b * 2 + b = 3 * b by omega]
    _ ≤ (10240 * b ^ 2 * t) ^ 2 * 2 ^ b :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2b_le_t 2)
    _ = 10240 ^ 2 * b ^ 4 * t ^ 2 * 2 ^ b := by ring
    _ ≤ 10240 ^ 2 * b ^ 4 * (3 * s) * 2 ^ b :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht2_le_3s)
    _ = 3 * 10240 ^ 2 * b ^ 4 * (s * 2 ^ b) := by ring
    _ ≤ 3 * 10240 ^ 2 * b ^ 4 * (72 * L) := Nat.mul_le_mul_left _ hs2b_le
    _ = 216 * 10240 ^ 2 * b ^ 4 * L := by ring

private theorem andreev_div_param_step {b : ℕ} (hb5 : 5 ≤ b)
    (hdom : 10240 * (b + 1) ^ 2 ≤ 2 ^ b) :
    2 ^ (3 * b) ≤ 216 * 10240 ^ 2 * b ^ 4 * formulaSize (andreev b (2 ^ b / b)) := by
  set m : ℕ := 2 ^ b / b
  have hm1 : 1 ≤ m := (Nat.le_div_iff_mul_le (by omega)).2 (by simpa using Nat.lt_two_pow_self.le)
  have h2b_le_2bm : 2 ^ b ≤ 2 * b * m := by
    have : b * m + 2 ^ b % b = 2 ^ b := Nat.div_add_mod (2 ^ b) b
    have := Nat.mod_lt (2 ^ b) (by omega : 0 < b)
    have := Nat.le_mul_of_pos_right b hm1
    have : 2 * b * m = b * m + b * m := by ring
    omega
  set D : ℕ := 1280 * (b + 1)
  have hDpos : 1 ≤ D := by dsimp only [D]; omega
  set q : ℕ := m / D
  have hq4 : 4 ≤ q := by
    have hstepD : 2 * b * (4 * D) ≤ 10240 * (b + 1) ^ 2 := by
      calc 2 * b * (4 * D) = 10240 * (b + 1) * b := by dsimp only [D]; ring
        _ ≤ 10240 * (b + 1) * (b + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = 10240 * (b + 1) ^ 2 := by ring
    have h4D : 4 * D ≤ m :=
      Nat.le_of_mul_le_mul_left (hstepD.trans (hdom.trans h2b_le_2bm)) (by omega)
    exact (Nat.le_div_iff_mul_le hDpos).2 h4D
  set t : ℕ := q - 1
  set s : ℕ := t ^ 2 / 2
  have hsqrt_le : Nat.sqrt (2 * s) + 1 ≤ q := by
    have h2s : 2 * s ≤ t * t := by
      rw [← sq]
      exact Nat.mul_div_le (t ^ 2) 2
    have := (Nat.sqrt_le_sqrt h2s).trans_eq (Nat.sqrt_eq t)
    omega
  have hsmall :
      (640 * ((Nat.sqrt (2 * s) + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ)) / (m : ℝ) ≤ 1 / 2 := by
    have hnat : 1280 * (Nat.sqrt (2 * s) + 1) * (b + 1) ≤ m :=
      (calc 1280 * (Nat.sqrt (2 * s) + 1) * (b + 1)
          = D * (Nat.sqrt (2 * s) + 1) := by dsimp only [D]; ring
        _ ≤ D * q := Nat.mul_le_mul_left D hsqrt_le).trans (Nat.mul_div_le m D)
    have hreal : 1280 * ((Nat.sqrt (2 * s) + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hnat
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < m)]
    linarith
  have hstep := andreev_mul_le_formulaSize hm1 hsmall
  have h2b_ge24 : 24 ≤ 2 ^ b := (show 24 ≤ 2 ^ 5 by decide).trans
    (Nat.pow_le_pow_right (by norm_num) hb5)
  have hs2b_le : s * 2 ^ b ≤ 72 * formulaSize (andreev b m) := by
    have : 24 * s ≤ s * 2 ^ b := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left s h2b_ge24
    omega
  exact andreev_div_combine_bound hDpos (by dsimp only [D]; omega) hq4 h2b_le_2bm rfl hs2b_le

private theorem mul_pow_three_div_log_pow_four_le_of_mul_two_pow_le {b : ℕ} (hb : 1 ≤ b) {c x : ℝ}
    (hc : 0 ≤ c) (h : c * (2 : ℝ) ^ (3 * b) / (b : ℝ) ^ 4 ≤ x) :
    c * Real.log 2 ^ 4 / 8 * ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ^ 3 /
        Real.log ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ^ 4 ≤ x := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  set N : ℕ := 2 ^ b + b * (2 ^ b / b)
  have hN_le_2 : (N : ℝ) ≤ 2 * (2 : ℝ) ^ b := by
    have hbm : b * (2 ^ b / b) ≤ 2 ^ b := Nat.mul_div_le (2 ^ b) b
    exact_mod_cast (show N ≤ 2 * 2 ^ b by dsimp only [N]; omega)
  have hN3_le : (N : ℝ) ^ 3 ≤ 8 * (2 : ℝ) ^ (3 * b) := by
    calc (N : ℝ) ^ 3 ≤ (2 * (2 : ℝ) ^ b) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le_2 3
      _ = 8 * (2 : ℝ) ^ (3 * b) := by rw [mul_pow, ← pow_mul, mul_comm b 3]; norm_num
  have hlogN_ge : (b : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h2b_le_N : (2 : ℝ) ^ b ≤ (N : ℝ) := by exact_mod_cast Nat.le_add_right (2 ^ b) _
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) h2b_le_N
  have hlogN4_ge : (b : ℝ) ^ 4 * Real.log 2 ^ 4 ≤ Real.log (N : ℝ) ^ 4 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hlogN_ge 4
  calc c * Real.log 2 ^ 4 / 8 * (N : ℝ) ^ 3 / Real.log (N : ℝ) ^ 4
      ≤ c * Real.log 2 ^ 4 / 8 * (8 * (2 : ℝ) ^ (3 * b)) / Real.log (N : ℝ) ^ 4 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hN3_le (by positivity)) (by positivity)
    _ ≤ c * Real.log 2 ^ 4 / 8 * (8 * (2 : ℝ) ^ (3 * b)) / ((b : ℝ) ^ 4 * Real.log 2 ^ 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlogN4_ge
    _ = c * (2 : ℝ) ^ (3 * b) / (b : ℝ) ^ 4 := by
        rw [show c * Real.log 2 ^ 4 / 8 * (8 * (2 : ℝ) ^ (3 * b)) =
          c * (2 : ℝ) ^ (3 * b) * Real.log 2 ^ 4 by ring,
          mul_div_mul_right _ _ (pow_ne_zero 4 hlog2_pos.ne')]
    _ ≤ x := h

/-- **Unconditional `Ω(N ^ 3 / log ^ 4 N)` De Morgan formula lower bound for Andreev's function**
via Tal's spectral switching lemma and Hamming-ball Möbius counting ([Tal2014], [Andreev1987];
note that [Tal2014] sharpens the polylogarithmic factor to `Ω(N ^ 3 / (log ^ 2 N * log log N))`
via full `p ^ 2` formula shrinkage): there exist `c > 0` and `B` such that for all `b ≥ B`,
writing `N = 2 ^ b + b * (2 ^ b / b)` for the input length of `andreev b (2 ^ b / b)`,
`c * N ^ 3 / (Real.log N) ^ 4 ≤ formulaSize (andreev b (2 ^ b / b))`. -/
theorem formulaSize_andreev_div_ge_pow_three_div_log_pow_four :
    ∃ c : ℝ, 0 < c ∧ ∃ B : ℕ, ∀ b : ℕ, B ≤ b →
      c * ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ^ 3 /
          Real.log ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ^ 4 ≤
        (formulaSize (andreev b (2 ^ b / b)) : ℝ) := by
  obtain ⟨B₁, hB₁⟩ := Filter.eventually_atTop.mp
    (Nat.eventually_mul_add_one_pow_le_pow 10240 2 one_lt_two)
  let c₁ : ℝ := 1 / (216 * (10240 : ℝ) ^ 2)
  have hc₁ : 0 < c₁ := by positivity
  refine ⟨c₁ * Real.log 2 ^ 4 / 8, by positivity, max 5 B₁, fun b hb => ?_⟩
  have hb5 : 5 ≤ b := le_trans (le_max_left _ _) hb
  have hreal : (2 : ℝ) ^ (3 * b) ≤
      216 * (10240 : ℝ) ^ 2 * (b : ℝ) ^ 4 * (formulaSize (andreev b (2 ^ b / b)) : ℝ) := by
    exact_mod_cast andreev_div_param_step hb5 (hB₁ b (le_trans (le_max_right _ _) hb))
  have h2b : c₁ * (2 : ℝ) ^ (3 * b) / (b : ℝ) ^ 4 ≤ (formulaSize (andreev b (2 ^ b / b)) : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (b : ℝ) ^ 4)]
    have hc_cancel : c₁ * (216 * (10240 : ℝ) ^ 2) = 1 := by
      dsimp only [c₁]
      norm_num
    calc c₁ * (2 : ℝ) ^ (3 * b)
        ≤ c₁ * (216 * (10240 : ℝ) ^ 2 * (b : ℝ) ^ 4 *
            (formulaSize (andreev b (2 ^ b / b)) : ℝ)) :=
          mul_le_mul_of_nonneg_left hreal hc₁.le
      _ = (c₁ * (216 * (10240 : ℝ) ^ 2)) *
            ((formulaSize (andreev b (2 ^ b / b)) : ℝ) * (b : ℝ) ^ 4) := by ring
      _ = (formulaSize (andreev b (2 ^ b / b)) : ℝ) * (b : ℝ) ^ 4 := by rw [hc_cancel, one_mul]
  exact mul_pow_three_div_log_pow_four_le_of_mul_two_pow_le (by omega) hc₁.le h2b

end Cslib.Circuits.Boolean
