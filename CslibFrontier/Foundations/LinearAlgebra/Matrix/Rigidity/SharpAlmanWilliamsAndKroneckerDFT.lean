/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.WalshRigidity
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.MvPolynomial.ConsecutiveLayers
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.AlmanWilliams
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.UniformBridge
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Explicit `Θ(ε² / log²(1 / ε))` Alman–Williams non-rigidity and Kronecker DFT rigidity

This module refines the Sylvester–Hadamard non-rigidity analysis of `AlmanWilliams.lean`, proves an
exact characteristic-zero central-slice overlap-polynomial barrier, and extends polynomial-band
non-rigidity to Kronecker powers of `q × q` discrete Fourier transform (DFT) matrices
`Cslib.ForMathlib.Matrix.kroneckerDFTMatrix` for arbitrary integers `q ≥ 2` (both prime and
composite), complementing
the polynomial-method non-rigidity line for structured bilinear and group-indexed matrices in
[AlmanWilliams2017] and [DvirEdelman2019]:

* **Explicit `Θ(ε² / log²(1 / ε))` Sylvester–Hadamard rank drop:**
  `Cslib.ForMathlib.Matrix.explicitAlmanWilliamsDrop ε` scales as `Θ(ε² / log²(1 / ε))` as `ε → 0⁺`
  above an
  explicit finite dimension threshold `Cslib.ForMathlib.Matrix.explicitAlmanWilliamsThreshold ε`.
  This upgrades the
  `Θ(ε⁴)` exponent of `Cslib.ForMathlib.Matrix.almanWilliamsRankDrop` in `AlmanWilliams.lean`,
  while remaining **one `log (1 / ε)` factor weaker** than the `Θ(ε² / log (1 / ε))` exponent of
  [AlmanWilliams2017].
* **Small-bandwidth / subpolynomial-regime rigidity upper bounds:** In both
  `Cslib.ForMathlib.Matrix.rigidity_sylvesterHadamard_subpoly_le` and
  `Cslib.ForMathlib.Matrix.rigidity_kroneckerDFTMatrix_subpoly_le`, any **fixed** constant `τ > 0`
  yields polynomial
  rank `N ^ {Θ(τ log (1 / τ))}` in the matrix side `N`, whereas instantiating a decaying schedule
  `τ = τ(n) → 0` with `ω(1 / √n) ≤ τ(n) ≤ o(1)` achieves subpolynomial rank `N ^ {o(1)}` with
  vanishing error density `O(exp (-Ω(τ(n)² n))) = o(1)` (for example, subexponential
  `exp (-Ω(√n))` at `τ(n) = n ^ (-1 / 4)`).
* **Exact central-slice univariate overlap barrier:** Over any characteristic-zero field, an
  elementary root-counting bound shows every degree-`≤ d` univariate polynomial in `|x ∩ y|` incurs
  at least the sum of the `s = min ((m + 1) / 2) (m + 1 - 2 * d)` smallest squared binomial
  coefficients `C(m, j) ^ 2` row errors on any weight-`m` row of the central slice of `Fin (2 * m)`.
* **Kronecker-power DFT full rank and non-rigidity for prime and composite `q ≥ 2`:** Establishes
  full rank `q ^ n` when `ζ` is a primitive `q`-th root of unity with `(q : K) ≠ 0`, together with
  residue-band low-rank approximation, unconditional exponential rank-drop / per-row error bounds,
  and `q`-ary entropy small-bandwidth rigidity upper bounds over any field.

## Main definitions

* `Cslib.ForMathlib.Matrix.explicitAlmanWilliamsEta`: explicit overlap-band width parameter
  `Θ(ε / log (1 / ε))`.
* `Cslib.ForMathlib.Matrix.explicitAlmanWilliamsDrop`: explicit positive rank-drop exponent
  `Θ(ε² / log²(1 / ε))`
  (improving `Cslib.ForMathlib.Matrix.almanWilliamsRankDrop`'s `Θ(ε⁴)`, one `log (1 / ε)` factor
  below [AlmanWilliams2017]'s `Θ(ε² / log (1 / ε))`).
* `Cslib.ForMathlib.Matrix.explicitAlmanWilliamsThreshold`: explicit finite dimension threshold
  `N(ε)`.
* `Cslib.ForMathlib.Matrix.kroneckerDFTMatrix`: the `q ^ n × q ^ n` Kronecker-power DFT matrix with
  `(x, y)`-entry
  `ζ ^ (∑ i, x i * y i)`.

## Main results

* `Cslib.ForMathlib.Matrix.explicitAlmanWilliamsDrop_pos`: `0 < explicitAlmanWilliamsDrop ε < 1 / 2`
  for `ε > 0`.
* `Cslib.ForMathlib.Matrix.exists_rank_le_sylvesterHadamard_explicit_row_edits`: explicit-threshold
  per-row low-rank
  approximation and rigidity bound for `Matrix.sylvesterHadamard` with `Θ(ε² / log²(1 / ε))` rank
  drop `explicitAlmanWilliamsDrop ε` over any field.
* `Cslib.ForMathlib.Matrix.rigidity_sylvesterHadamard_subpoly_le`: binary-entropy rank and rigidity
  upper bound for
  `Matrix.sylvesterHadamard` (polynomial rank `N ^ {Θ(τ log (1 / τ))}` at fixed `τ`, subpolynomial
  rank `N ^ {o(1)}` as `τ(n) → 0`).
* `Cslib.ForMathlib.Matrix.walsh_centralSlice_poly_row_errors_ge`: exact lower bound on
  central-slice row errors for
  any univariate overlap polynomial over a field of characteristic zero.
* `Cslib.ForMathlib.Matrix.rank_kroneckerDFTMatrix_eq`:
  `Cslib.ForMathlib.Matrix.kroneckerDFTMatrix K q ζ n` has full rank `q ^ n`
  whenever `IsPrimitiveRoot ζ q` and `(q : K) ≠ 0`.
* `Cslib.ForMathlib.Matrix.exists_rank_le_kroneckerDFTMatrix_band`: polynomial-method low-rank band
  approximation
  for `Cslib.ForMathlib.Matrix.kroneckerDFTMatrix` over any field and any `q ≥ 2`.
* `Cslib.ForMathlib.Matrix.exists_rank_le_kroneckerDFTMatrix_expDrop`: exponential rank-drop and
  per-row error
  approximation for `Cslib.ForMathlib.Matrix.kroneckerDFTMatrix` for all `q ≥ 2` and `n : ℕ`.
* `Cslib.ForMathlib.Matrix.rigidity_kroneckerDFTMatrix_subpoly_le`: `q`-ary entropy rank and
  rigidity upper bound
  for `Cslib.ForMathlib.Matrix.kroneckerDFTMatrix` for all `q ≥ 2` (polynomial rank at fixed `τ`,
  subpolynomial rank
  `N ^ {o(1)}` as `τ(n) → 0`).

## References

* [AlmanWilliams2017]
* [DvirEdelman2019]
* [Hoeffding1963]
* [Lokam2009]
* [Valiant1977]
-/

public section

open Finset Matrix
open scoped BigOperators

namespace Cslib.ForMathlib.Matrix

/-- Explicit overlap-band width parameter `η(ε) = Θ(ε / log (1 / ε))` for the explicit-threshold
`Θ(ε² / log²(1 / ε))` Alman–Williams construction on `Matrix.sylvesterHadamard`. -/
@[expose] noncomputable def explicitAlmanWilliamsEta (ε : ℝ) : ℝ :=
  let e₀ := min ε (1 / 2)
  e₀ * Real.log 2 / (16 * Real.log (8 / e₀))

/-- Explicit rank-drop exponent `Θ(ε² / log²(1 / ε))` for `Matrix.sylvesterHadamard` over any
field. This improves the `Θ(ε⁴)` exponent of `Cslib.ForMathlib.Matrix.almanWilliamsRankDrop`
(`AlmanWilliams.lean`), while remaining one `log (1 / ε)` factor weaker than the
`Θ(ε² / log (1 / ε))` exponent of [AlmanWilliams2017]. -/
@[expose] noncomputable def explicitAlmanWilliamsDrop (ε : ℝ) : ℝ :=
  (explicitAlmanWilliamsEta ε) ^ 2 / (16 * Real.log 2)

/-- Explicit finite dimension threshold `N(ε)` above which
`Cslib.ForMathlib.Matrix.exists_rank_le_sylvesterHadamard_explicit_row_edits` holds. -/
@[expose] noncomputable def explicitAlmanWilliamsThreshold (ε : ℝ) : ℕ :=
  ⌈16 * Real.log 5 / (explicitAlmanWilliamsEta ε) ^ 2⌉₊

/-- The `q ^ n × q ^ n` Kronecker power of the `q × q` DFT matrix with root `ζ`, indexed by
`Fin n → Fin q`. -/
@[expose] def kroneckerDFTMatrix (K : Type*) [CommRing K] (q : ℕ) (ζ : K) (n : ℕ) :
    Matrix (Fin n → Fin q) (Fin n → Fin q) K :=
  Matrix.of fun x y => ζ ^ (∑ i : Fin n, (x i).val * (y i).val)

/-- Entry unfolding lemma for `Cslib.ForMathlib.Matrix.kroneckerDFTMatrix`. -/
@[simp]
theorem kroneckerDFTMatrix_apply (K : Type*) [CommRing K] (q : ℕ) (ζ : K) (n : ℕ)
    (x y : Fin n → Fin q) :
    kroneckerDFTMatrix K q ζ n x y = ζ ^ (∑ i : Fin n, (x i).val * (y i).val) :=
  rfl

/-! ### Elementary analytic bounds for the explicit Alman–Williams parameters -/

private theorem log_le_div_four_of_sixteen_le {u : ℝ} (hu : 16 ≤ u) :
    Real.log u ≤ u / 4 := by
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog16 : Real.log 16 ≤ 4 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    cast_linarith
  have hdiv : Real.log (u / 16) ≤ u / 16 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hsplit : Real.log u = Real.log (u / 16) + Real.log 16 := by
    rw [← Real.log_mul (by positivity) (by norm_num), div_mul_cancel₀ _ (by norm_num)]
  linarith

private theorem explicitAlmanWilliamsEta_bounds {ε : ℝ} (hε : 0 < ε) :
    0 < explicitAlmanWilliamsEta ε ∧ explicitAlmanWilliamsEta ε ≤ 1 / 128 := by
  unfold explicitAlmanWilliamsEta
  dsimp only
  set e₀ : ℝ := min ε (1 / 2)
  have he₀_pos : 0 < e₀ := lt_min hε (by norm_num)
  have he₀_le : e₀ ≤ 1 / 2 := min_le_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu_ge : (16 : ℝ) ≤ 8 / e₀ := (le_div_iff₀ he₀_pos).mpr (by linarith)
  have hlog_ge : 4 * Real.log 2 ≤ Real.log (8 / e₀) := by
    calc 4 * Real.log 2 = Real.log ((2 : ℝ) ^ 4) := by rw [Real.log_pow]; push_cast; ring
      _ = Real.log 16 := by norm_num
      _ ≤ Real.log (8 / e₀) := Real.log_le_log (by norm_num) hu_ge
  have hlog_pos : 0 < Real.log (8 / e₀) := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < 16 * Real.log (8 / e₀))]
  nlinarith

/-- The `Θ(ε² / log²(1 / ε))` rank-drop exponent
`Cslib.ForMathlib.Matrix.explicitAlmanWilliamsDrop ε` lies strictly
between `0` and `1 / 2` for every `ε > 0`. -/
theorem explicitAlmanWilliamsDrop_pos {ε : ℝ} (hε : 0 < ε) :
    0 < explicitAlmanWilliamsDrop ε ∧ explicitAlmanWilliamsDrop ε < 1 / 2 := by
  unfold explicitAlmanWilliamsDrop
  obtain ⟨hη_pos, hη_le⟩ := explicitAlmanWilliamsEta_bounds hε
  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity : 0 < 16 * Real.log 2)]
  have hsq : explicitAlmanWilliamsEta ε ^ 2 ≤ (1 / 128 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hη_pos.le hη_le 2
  nlinarith

private theorem binEntropy_four_mul_eta_le {ε : ℝ} (hε : 0 < ε) :
    Real.binEntropy (4 * explicitAlmanWilliamsEta ε) ≤ (min ε (1 / 2) / 2) * Real.log 2 := by
  set e₀ : ℝ := min ε (1 / 2)
  set η : ℝ := explicitAlmanWilliamsEta ε
  set u : ℝ := 8 / e₀
  have he₀_pos : 0 < e₀ := lt_min hε (by norm_num)
  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  obtain ⟨hη_pos, hη_le⟩ := explicitAlmanWilliamsEta_bounds hε
  have hu_ge : (16 : ℝ) ≤ u := (le_div_iff₀ he₀_pos).mpr (by linarith [min_le_right ε (1 / 2)])
  have hlog_u_pos : 0 < Real.log u := Real.log_pos (by linarith)
  have h4η_pos : 0 < 4 * η := by positivity
  have hη_def : η = e₀ * Real.log 2 / (16 * Real.log u) := rfl
  have hexp_div : Real.exp 1 / (4 * η) ≤ u ^ 2 := by
    have heq : Real.exp 1 / (4 * η) = (Real.exp 1 / (2 * Real.log 2)) * (u * Real.log u) := by
      rw [hη_def]
      dsimp only [u]
      field_simp [he₀_pos.ne', (by linarith : (0 : ℝ) < Real.log 2).ne', hlog_u_pos.ne']
      ring
    have hc : Real.exp 1 / (2 * Real.log 2) ≤ 4 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith [Real.exp_one_lt_three])
    have hlu : Real.log u ≤ u / 4 := log_le_div_four_of_sixteen_le hu_ge
    rw [heq]
    calc (Real.exp 1 / (2 * Real.log 2)) * (u * Real.log u)
        ≤ 4 * (u * (u / 4)) := by gcongr
      _ = u ^ 2 := by ring
  have hlog_le : Real.log (Real.exp 1 / (4 * η)) ≤ 2 * Real.log u := by
    calc Real.log (Real.exp 1 / (4 * η)) ≤ Real.log (u ^ 2) :=
          Real.log_le_log (by positivity) hexp_div
      _ = 2 * Real.log u := by
          rw [Real.log_pow]
          push_cast
          ring
  calc Real.binEntropy (4 * η)
      ≤ (4 * η) * Real.log (Real.exp 1 / (4 * η)) :=
        Cslib.binEntropy_le_mul_log_exp_one_div h4η_pos (by linarith)
    _ ≤ (4 * η) * (2 * Real.log u) := mul_le_mul_of_nonneg_left hlog_le h4η_pos.le
    _ = (e₀ / 2) * Real.log 2 := by
        rw [hη_def]
        field_simp [hlog_u_pos.ne']
        ring

/-! ### Explicit `Θ(ε² / log²(1 / ε))` Sylvester–Hadamard row-edit and small-bandwidth rigidity -/

/-- **Explicit-threshold `Θ(ε² / log²(1 / ε))` per-row low-rank approximation for
Sylvester–Hadamard matrices** (after [AlmanWilliams2017]): over any field `K` and for every `ε > 0`
and `n ≥ explicitAlmanWilliamsThreshold ε`, there exists `B` of rank at most
`2 ^ ((1 - explicitAlmanWilliamsDrop ε) * n)` differing from `Matrix.sylvesterHadamard K n` in at
most `2 ^ (ε * n)` entries in every row, yielding rigidity at most `2 ^ ((1 + ε) * n)`. Here
`explicitAlmanWilliamsDrop ε = Θ(ε² / log²(1 / ε))` improves
`Cslib.ForMathlib.Matrix.almanWilliamsRankDrop`'s `Θ(ε⁴)` exponent while remaining one
`log (1 / ε)` factor weaker than [AlmanWilliams2017]'s `Θ(ε² / log (1 / ε))` exponent. -/
theorem exists_rank_le_sylvesterHadamard_explicit_row_edits (K : Type*) [Field K] {ε : ℝ}
    (hε : 0 < ε) {n : ℕ} (hn : explicitAlmanWilliamsThreshold ε ≤ n) :
    let H := sylvesterHadamard K n
    ∃ B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) K,
      (B.rank : ℝ) ≤ (2 : ℝ) ^ ((1 - explicitAlmanWilliamsDrop ε) * (n : ℝ)) ∧
      (∀ x : Fin (2 ^ n),
        (({y | H x y ≠ B x y} : Set (Fin (2 ^ n))).ncard : ℝ) ≤ (2 : ℝ) ^ (ε * (n : ℝ))) ∧
      ((H.rigidity ⌊(2 : ℝ) ^ ((1 - explicitAlmanWilliamsDrop ε) * (n : ℝ))⌋₊ : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((1 + ε) * (n : ℝ)) := by
  dsimp only
  set η : ℝ := explicitAlmanWilliamsEta ε
  obtain ⟨hη_pos, hη_le128⟩ := explicitAlmanWilliamsEta_bounds hε
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hent : Real.binEntropy (4 * η) ≤ (ε / 2) * Real.log 2 :=
    (binEntropy_four_mul_eta_le hε).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
        hlog2.le)
  have hdrop_eq : (η / 4) ^ 2 / Real.log 2 = explicitAlmanWilliamsDrop ε := by
    unfold explicitAlmanWilliamsDrop; dsimp only [η]; ring
  obtain ⟨hrig, B, hBrank, hBrows⟩ :=
    exists_rank_le_sylvesterHadamard_row_edits_of_binEntropy_le K hη_pos (by linarith) hent
      (Nat.ceil_le.mp hn)
  rw [hdrop_eq] at hrig hBrank
  refine ⟨B, hBrank, hBrows, ?_⟩
  exact (by exact_mod_cast hrig : _ ≤ (⌊(2 : ℝ) ^ ((1 + ε) * (n : ℝ))⌋₊ : ℝ)).trans
    (Nat.floor_le (by positivity))

private theorem sum_choose_mul_choose_mul_two_pow {n j : ℕ} (hjn : j ≤ n) :
    ∑ a ∈ range (n + 1), n.choose a * a.choose j * 2 ^ (n - a) = n.choose j * 3 ^ (n - j) := by
  have hfilt : (∑ a ∈ range (n + 1), n.choose a * a.choose j * 2 ^ (n - a)) =
      ∑ a ∈ (range (n + 1)).filter (j ≤ ·), n.choose a * a.choose j * 2 ^ (n - a) := by
    rw [sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases hja : j ≤ a
    · simp [hja]
    · simp [hja, Nat.choose_eq_zero_of_lt (by omega : a < j)]
  rw [hfilt]
  have hbij : (∑ a ∈ (range (n + 1)).filter (j ≤ ·), n.choose a * a.choose j * 2 ^ (n - a)) =
      ∑ u ∈ range (n - j + 1), n.choose j * ((n - j).choose u * 2 ^ ((n - j) - u)) := by
    refine (sum_nbij (fun u => j + u) ?_ ?_ ?_ ?_).symm
    · intro u hu; simp only [mem_range, mem_filter] at hu ⊢; omega
    · intro u₁ _ u₂ _ h; dsimp only at h; omega
    · intro a ha
      simp only [mem_coe, mem_filter, mem_range] at ha
      exact ⟨a - j, by simp only [mem_coe, mem_range]; omega, by dsimp only; omega⟩
    · intro u hu
      have hch := Nat.choose_mul (n := n) (Nat.le_add_right j u)
      rw [Nat.add_sub_cancel_left] at hch
      rw [hch, show n - (j + u) = n - j - u by omega, mul_assoc]
  rw [hbij, ← mul_sum]
  congr 1
  have hpow := add_pow (1 : ℕ) 2 (n - j)
  rw [show (1 : ℕ) + 2 = 3 by norm_num] at hpow
  rw [hpow]
  exact sum_congr rfl fun u _ => by simp [mul_comm]

private theorem walsh_off_band_pair_sum_eq (n k t : ℕ) :
    (∑ a ∈ range (n + 1),
      n.choose a * ∑ j ∈ range (a + 1), ∑ b ∈ range (n - a + 1),
        if j < k ∨ k + t ≤ j then a.choose j * (n - a).choose b else 0) =
    ∑ j ∈ (range (n + 1)).filter (fun j => j < k ∨ k + t ≤ j), n.choose j * 3 ^ (n - j) := by
  have hinner : ∀ a ∈ range (n + 1),
      n.choose a * (∑ j ∈ range (a + 1), ∑ b ∈ range (n - a + 1),
        if j < k ∨ k + t ≤ j then a.choose j * (n - a).choose b else 0) =
      ∑ j ∈ range (n + 1),
        if j < k ∨ k + t ≤ j then n.choose a * a.choose j * 2 ^ (n - a) else 0 := by
    intro a ha
    have han : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
    have hstep : (∑ j ∈ range (a + 1), ∑ b ∈ range (n - a + 1),
        if j < k ∨ k + t ≤ j then a.choose j * (n - a).choose b else 0) =
        ∑ j ∈ range (a + 1), if j < k ∨ k + t ≤ j then a.choose j * 2 ^ (n - a) else 0 := by
      refine sum_congr rfl fun j _ => ?_
      by_cases h : j < k ∨ k + t ≤ j
      · simp only [h, ↓reduceIte, ← mul_sum, Nat.sum_range_choose]
      · simp [h]
    rw [hstep, mul_sum, ← sum_subset (range_subset_range.mpr (by omega : a + 1 ≤ n + 1))]
    · exact sum_congr rfl fun j _ => by split_ifs <;> ring
    · intro j hj hja
      simp only [mem_range] at hj hja
      simp [Nat.choose_eq_zero_of_lt (by omega : a < j)]
  rw [sum_congr rfl hinner, sum_comm, sum_filter]
  refine sum_congr rfl fun j hj => ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  by_cases h : j < k ∨ k + t ≤ j
  · simp only [h, ↓reduceIte, sum_choose_mul_choose_mul_two_pow hjn]
  · simp [h]

private theorem walsh_off_band_hoeffding_le {n : ℕ} {τ : ℝ} (hτ0 : 0 < τ) (hn_pos : (0 : ℝ) < n) :
    let k := ⌈(1 / 4 - 2 * τ) * (n : ℝ)⌉₊
    let t := ⌊4 * τ * (n : ℝ)⌋₊ + 2
    ((∑ j ∈ (range (n + 1)).filter (fun j => j < k ∨ k + t ≤ j),
      n.choose j * 3 ^ (n - j) : ℕ) : ℝ) ≤
      2 * (4 : ℝ) ^ n * Real.exp (-2 * τ ^ 2 * (n : ℝ)) := by
  dsimp only
  set k := ⌈(1 / 4 - 2 * τ) * (n : ℝ)⌉₊
  set t := ⌊4 * τ * (n : ℝ)⌋₊ + 2
  rw [Nat.cast_sum]
  have hfactor : ∀ j ∈ (range (n + 1)).filter (fun j => j < k ∨ k + t ≤ j),
      ((n.choose j * 3 ^ (n - j) : ℕ) : ℝ) =
      (4 : ℝ) ^ n * ((n.choose j : ℝ) * (1 / 4 : ℝ) ^ j * (1 - 1 / 4 : ℝ) ^ (n - j)) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hj).1)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
      div_pow, div_pow, one_pow,
      show (4 : ℝ) ^ n = (4 : ℝ) ^ j * (4 : ℝ) ^ (n - j) by rw [← pow_add, Nat.add_sub_cancel' hjn]]
    field_simp
  have hsub : (range (n + 1)).filter (fun j => j < k ∨ k + t ≤ j) ⊆
      (range (n + 1)).filter (fun j => τ * (n : ℝ) ≤ |(j : ℝ) - (n : ℝ) * (1 / 4)|) := by
    intro j hj
    obtain ⟨hjr, hcond⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hjr, le_abs.mpr ?_⟩
    rcases hcond with hlt | hge
    · right
      have hj_lt : (j : ℝ) < (1 / 4 - 2 * τ) * (n : ℝ) := by
        by_contra! hle
        exact Nat.not_le_of_gt hlt (Nat.ceil_le.mpr hle)
      nlinarith
    · left
      have hk_lb : (1 / 4 - 2 * τ) * (n : ℝ) ≤ k := Nat.le_ceil _
      have ht_lb : 4 * τ * (n : ℝ) + 1 < t := by
        have := Nat.lt_floor_add_one (4 * τ * (n : ℝ))
        dsimp only [t]
        cast_linarith
      have hj_gt : (1 / 4 + 2 * τ) * (n : ℝ) < (j : ℝ) := by cast_linarith
      nlinarith
  have hhoeff := Cslib.sum_filter_le_abs_sub_choose_mul_pow_le n (Nat.cast_pos.mp hn_pos)
    (p := 1 / 4) (t := τ * n) (by norm_num) (by norm_num) (by positivity)
  rw [sum_congr rfl hfactor, ← mul_sum]
  have hbound := mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans hhoeff)
    (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ n)
  rw [show -2 * (τ * (n : ℝ)) ^ 2 / (n : ℝ) = -2 * τ ^ 2 * (n : ℝ) by field_simp [hn_pos.ne']]
    at hbound
  linarith

/-- **Small-bandwidth / subpolynomial-regime rigidity upper bound for Sylvester–Hadamard matrices**:
over any field `K`, for `0 < τ ≤ 1 / 10` and `⌈4 / τ⌉₊ ≤ n`, the rank cutoff
`r = ∑ j ≤ ⌊4 τ n⌋₊ + 1, C(n, j)` satisfies `r ≤ exp (n * binEntropy (17 τ / 4))` and
`(sylvesterHadamard K n).rigidity r ≤ 2 * 4 ^ n * exp (-2 τ² n)`. For any fixed constant `τ > 0`
this gives polynomial rank `N ^ {Θ(τ log (1 / τ))}` in `N = 2 ^ n`; subpolynomial rank `N ^ {o(1)}`
with nontrivial rigidity `< N ^ 2` arises by choosing `τ = τ(n) → 0` with
`ω(1 / √n) ≤ τ(n) ≤ o(1)`. -/
theorem rigidity_sylvesterHadamard_subpoly_le (K : Type*) [Field K] {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 10) {n : ℕ} (hn : ⌈4 / τ⌉₊ ≤ n) :
    let r := ∑ j ∈ range (⌊4 * τ * (n : ℝ)⌋₊ + 2), n.choose j
    (r : ℝ) ≤ Real.exp ((n : ℝ) * Real.binEntropy (17 / 4 * τ)) ∧
    (((sylvesterHadamard K n).rigidity r : ℕ) : ℝ) ≤
      2 * (4 : ℝ) ^ n * Real.exp (-2 * τ ^ 2 * (n : ℝ)) := by
  classical
  dsimp only
  have h4_le : (4 : ℝ) ≤ τ * (n : ℝ) := (div_le_iff₀' hτ0).mp (Nat.ceil_le.mp hn)
  have hn_pos : (0 : ℝ) < n := by nlinarith
  set t := ⌊4 * τ * (n : ℝ)⌋₊ + 2
  set r := ∑ j ∈ range t, n.choose j
  constructor
  · have hR : ((⌊4 * τ * (n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ (17 / 4 * τ) * (n : ℝ) := by
      have hfl : (⌊4 * τ * (n : ℝ)⌋₊ : ℝ) ≤ 4 * τ * (n : ℝ) := Nat.floor_le (by positivity)
      rw [Nat.cast_add, Nat.cast_one]; linarith
    simpa only [r, t, Nat.cast_sum] using
      Cslib.sum_choose_le_exp_mul_binEntropy (n := n) (r := ⌊4 * τ * (n : ℝ)⌋₊ + 1)
        (by positivity) (by linarith) hR
  · set k := ⌈(1 / 4 - 2 * τ) * (n : ℝ)⌉₊
    have hraw := rigidity_sylvesterHadamard_le K n 0 n k t
    dsimp only at hraw
    have hbad : (∑ a ∈ range (n + 1), if 0 ≤ a ∧ a ≤ n then 0 else n.choose a) = 0 :=
      sum_eq_zero fun a ha => by simp [Nat.lt_succ_iff.mp (mem_range.mp ha)]
    rw [show (∑ j : Fin t, n.choose j.val) + 2 *
        (∑ a ∈ range (n + 1), if 0 ≤ a ∧ a ≤ n then 0 else n.choose a) = r by
      rw [hbad, mul_zero, add_zero, Fin.sum_univ_eq_sum_range]] at hraw
    have hsimp : (∑ a ∈ range (n + 1), if 0 ≤ a ∧ a ≤ n then
        n.choose a * ∑ j ∈ range (a + 1), ∑ b ∈ range (n - a + 1),
          if 0 ≤ j + b ∧ j + b ≤ n ∧ (j < k ∨ k + t ≤ j)
          then a.choose j * (n - a).choose b else 0 else 0) =
        ∑ j ∈ (range (n + 1)).filter (fun j => j < k ∨ k + t ≤ j),
          n.choose j * 3 ^ (n - j) := by
      rw [← walsh_off_band_pair_sum_eq n k t]
      refine sum_congr rfl fun a ha => ?_
      have han : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
      rw [ite_eq_left ⟨Nat.zero_le a, han⟩]
      congr 1
      refine sum_congr rfl fun j hj => sum_congr rfl fun b hb => ?_
      have hja : j ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hbna : b ≤ n - a := Nat.lt_succ_iff.mp (mem_range.mp hb)
      simp [show j + b ≤ n by omega]
    rw [hsimp] at hraw
    exact (by exact_mod_cast hraw : _ ≤ _).trans (walsh_off_band_hoeffding_le hτ0 hn_pos)

/-! ### Exact central-slice overlap-polynomial barrier -/

private theorem card_inter_eq_fiber {m : ℕ} (x : Finset (Fin (2 * m))) (hx : x.card = m)
    {j : ℕ} (hj : j ≤ m) :
    #(univ.filter fun y : Finset (Fin (2 * m)) => y.card = m ∧ (x ∩ y).card = j) =
      (m.choose j) ^ 2 := by
  have hxc : xᶜ.card = m := by finset_card
  have hinter : ∀ u v : Finset (Fin (2 * m)), u ⊆ x → v ⊆ xᶜ → x ∩ (u ∪ v) = u :=
    fun u v hux hvx => by
      rw [inter_union_distrib_left, inter_eq_right.mpr hux,
        Finset.disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_right hvx), union_empty]
  have hsdiff : ∀ u v : Finset (Fin (2 * m)), u ⊆ x → v ⊆ xᶜ → (u ∪ v) \ x = v :=
    fun u v hux hvx => by
      rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hux, empty_union,
        (disjoint_compl_left.mono_left hvx).sdiff_eq_left]
  have hbij : #(x.powersetCard j ×ˢ xᶜ.powersetCard (m - j)) =
      #(univ.filter fun y : Finset (Fin (2 * m)) => y.card = m ∧ (x ∩ y).card = j) := by
    refine Finset.card_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      simp only [mem_product, mem_powersetCard] at hp
      obtain ⟨⟨hux, huc⟩, ⟨hvx, hvc⟩⟩ := hp
      have hdisj : Disjoint u v := disjoint_compl_right.mono hux hvx
      refine mem_filter.mpr ⟨mem_univ _, by finset_card, by rw [hinter u v hux hvx, huc]⟩
    · intro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
      simp only [mem_product, mem_powersetCard] at hp₁ hp₂
      exact Prod.ext
        (by rw [← hinter u₁ v₁ hp₁.1.1 hp₁.2.1, ← hinter u₂ v₂ hp₂.1.1 hp₂.2.1, heq])
        (by rw [← hsdiff u₁ v₁ hp₁.1.1 hp₁.2.1, ← hsdiff u₂ v₂ hp₂.1.1 hp₂.2.1, heq])
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      refine ⟨(x ∩ y, y \ x), ?_, ?_⟩
      · simp only [mem_product, mem_powersetCard]
        exact ⟨⟨inter_subset_left, hy.2⟩,
          ⟨fun a ha => mem_compl.mpr (mem_sdiff.mp ha).2, by finset_card⟩⟩
      · ext a
        simp only [mem_union, mem_inter, mem_sdiff]
        tauto
  rw [← hbij, card_product, card_powersetCard, card_powersetCard, hx, hxc, Nat.choose_symm hj, sq]

private def extremeChooseSet (m s : ℕ) : Finset ℕ :=
  let k := s / 2
  range k ∪ (range k).image (fun j => m - j) ∪ if s % 2 = 1 then {k} else ∅

private theorem extremeChooseSet_card_and_sum {m s : ℕ} (hs : s ≤ (m + 1) / 2) :
    (extremeChooseSet m s).card = s ∧
      ∑ j ∈ extremeChooseSet m s, (m.choose j) ^ 2 =
        2 * (∑ j ∈ range (s / 2), (m.choose j) ^ 2) + (s % 2) * (m.choose (s / 2)) ^ 2 := by
  dsimp only [extremeChooseSet]
  set k := s / 2
  set L : Finset ℕ := range k
  set R : Finset ℕ := (range k).image (fun j => m - j)
  set M : Finset ℕ := if s % 2 = 1 then {k} else ∅
  have hdisj_LR : Disjoint L R := disjoint_left.mpr fun a haL haR => by
    simp only [L, R, mem_range, mem_image] at haL haR
    obtain ⟨j, hj, rfl⟩ := haR
    omega
  have hdisj_M : Disjoint (L ∪ R) M := disjoint_left.mpr fun a haLR haM => by
    by_cases hodd : s % 2 = 1
    · simp only [M, hodd, ↓reduceIte, mem_singleton] at haM
      subst haM
      simp only [L, R, mem_union, mem_range, mem_image] at haLR
      rcases haLR with hlt | ⟨j, hj, heq⟩ <;> omega
    · simp [M, hodd] at haM
  have hinjR : Set.InjOn (fun j => m - j) (range k : Set ℕ) := fun a ha b hb hab => by
    simp only [mem_coe, mem_range] at ha hb
    dsimp only at hab
    omega
  constructor
  · have hL : L.card = k := card_range k
    have hR : R.card = k := (card_image_of_injOn hinjR).trans (card_range k)
    have hM : M.card = s % 2 := by
      rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [M, h]
    finset_card [L, R, M]
  · rw [sum_union hdisj_M, sum_union hdisj_LR, sum_image hinjR]
    have hR_sum : ∑ j ∈ range k, (m.choose (m - j)) ^ 2 = ∑ j ∈ range k, (m.choose j) ^ 2 :=
      sum_congr rfl fun j hj => by
        rw [Nat.choose_symm (by simp only [mem_range] at hj; omega)]
    have hM_sum : ∑ j ∈ M, (m.choose j) ^ 2 = (s % 2) * (m.choose k) ^ 2 := by
      rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [M, h]
    rw [hR_sum, hM_sum]
    ring

private theorem extremeChooseSet_bounds {m s : ℕ} (hs : s ≤ (m + 1) / 2) :
    (∀ a ∈ extremeChooseSet m s, (m.choose a) ^ 2 ≤ (m.choose (s / 2)) ^ 2) ∧
      (∀ b ∈ range (m + 1), b ∉ extremeChooseSet m s →
        (m.choose (s / 2)) ^ 2 ≤ (m.choose b) ^ 2) := by
  set k := s / 2
  have hk_half : k ≤ m / 2 := by omega
  constructor
  · intro a ha
    refine Nat.pow_le_pow_left ?_ 2
    rcases mem_union.mp ha with haLR | haM
    · rcases mem_union.mp haLR with haL | haR
      · exact Cslib.choose_le_choose_of_le_of_le_half (mem_range.mp haL).le hk_half
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp haR
        rw [Nat.choose_symm (by simp only [mem_range] at hj; omega)]
        exact Cslib.choose_le_choose_of_le_of_le_half (mem_range.mp hj).le hk_half
    · by_cases hodd : s % 2 = 1
      · simp only [hodd, ↓reduceIte, mem_singleton] at haM
        subst haM
        exact le_rfl
      · simp [hodd] at haM
  · intro b hb hbS
    have hbm : b ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hb)
    have hb_ge : k ≤ b := by
      by_contra! hlt
      exact hbS (mem_union_left _ (mem_union_left _ (mem_range.mpr hlt)))
    have hmb_ge : k ≤ m - b := by
      by_contra! hlt
      exact hbS (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨m - b, mem_range.mpr hlt, by omega⟩)))
    refine Nat.pow_le_pow_left ?_ 2
    rcases le_or_gt b (m / 2) with hleft | hright
    · exact Cslib.choose_le_choose_of_le_of_le_half hb_ge hleft
    · rw [← Nat.choose_symm hbm]
      exact Cslib.choose_le_choose_of_le_of_le_half hmb_ge (by omega)

private theorem sum_sq_choose_ge_of_card_ge {m s : ℕ} (hs : s ≤ (m + 1) / 2)
    {E : Finset ℕ} (hE : E ⊆ range (m + 1)) (hcard : s ≤ E.card) :
    2 * (∑ j ∈ range (s / 2), (m.choose j) ^ 2) + (s % 2) * (m.choose (s / 2)) ^ 2 ≤
      ∑ j ∈ E, (m.choose j) ^ 2 := by
  let S₀ : Finset ℕ := extremeChooseSet m s
  obtain ⟨hS₀_card, hS₀_sum⟩ := extremeChooseSet_card_and_sum hs
  obtain ⟨hle_k, hge_k⟩ := extremeChooseSet_bounds hs
  have hcard_diff : (S₀ \ E).card ≤ (E \ S₀).card := by finset_card
  have hsplit (A B : Finset ℕ) : ∑ j ∈ A, (m.choose j) ^ 2 =
      (∑ j ∈ A \ B, (m.choose j) ^ 2) + ∑ j ∈ A ∩ B, (m.choose j) ^ 2 := by
    rw [← sum_union (disjoint_sdiff_inter A B), sdiff_union_inter]
  rw [← hS₀_sum, hsplit S₀ E, hsplit E S₀, inter_comm E S₀]
  refine Nat.add_le_add_right ?_ _
  calc ∑ a ∈ S₀ \ E, (m.choose a) ^ 2
      ≤ ∑ _ ∈ S₀ \ E, (m.choose (s / 2)) ^ 2 :=
        sum_le_sum fun a ha => hle_k a (mem_sdiff.mp ha).1
    _ = (S₀ \ E).card * (m.choose (s / 2)) ^ 2 := by simp
    _ ≤ (E \ S₀).card * (m.choose (s / 2)) ^ 2 := Nat.mul_le_mul_right _ hcard_diff
    _ = ∑ _ ∈ E \ S₀, (m.choose (s / 2)) ^ 2 := by simp
    _ ≤ ∑ b ∈ E \ S₀, (m.choose b) ^ 2 :=
        sum_le_sum fun b hb => hge_k b (hE (mem_sdiff.mp hb).1) (mem_sdiff.mp hb).2

open Classical in
private theorem poly_alternating_sign_errors_ge {K : Type*} [Field K] [CharZero K]
    {m d : ℕ} (P : Polynomial K) (hdeg : P.natDegree ≤ d) :
    min ((m + 1) / 2) (m + 1 - 2 * d) ≤
      #((range (m + 1)).filter fun j : ℕ => P.eval (j : K) ≠ (-1 : K) ^ j) := by
  let E : Finset ℕ := (range (m + 1)).filter fun j : ℕ => P.eval (j : K) ≠ (-1 : K) ^ j
  have hone_ne : (1 : K) ≠ -1 := fun h => by
    have h2 : ((2 : ℕ) : K) = 0 := by
      push_cast
      linear_combination h
    exact (by norm_num : (2 : ℕ) ≠ 0) (Nat.cast_eq_zero.mp h2)
  have hconst_lb : ∀ (f : ℕ → ℕ), Function.Injective f →
      ((range ((m + 1) / 2)).image f ⊆ E) → min ((m + 1) / 2) (m + 1 - 2 * d) ≤ E.card :=
    fun f hinj hsub => (min_le_left _ _).trans <| by
      have hcr : (range ((m + 1) / 2)).card = (m + 1) / 2 := card_range _
      finset_card
  by_cases hP1 : P = Polynomial.C 1
  · refine hconst_lb (fun k => 2 * k + 1)
      (fun _ _ hab => Nat.eq_of_mul_eq_mul_left two_pos (Nat.succ.inj hab)) fun j hj => ?_
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    refine mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hk; omega), ?_⟩
    rw [hP1, Polynomial.eval_C, (odd_two_mul_add_one k).neg_one_pow]
    exact hone_ne
  · by_cases hPm1 : P = Polynomial.C (-1)
    · refine hconst_lb (fun k => 2 * k)
        (fun _ _ hab => Nat.eq_of_mul_eq_mul_left two_pos hab) fun j hj => ?_
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
      refine mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hk; omega), ?_⟩
      rw [hPm1, Polynomial.eval_C, (even_two_mul k).neg_one_pow]
      exact hone_ne.symm
    · set Q₁ : Polynomial K := P - Polynomial.C 1
      set Q₂ : Polynomial K := P + Polynomial.C 1
      have hQ₁_ne : Q₁ ≠ 0 := sub_ne_zero.mpr hP1
      have hQ₂_ne : Q₂ ≠ 0 := fun h =>
        hPm1 (by rw [Polynomial.C_neg]; exact eq_neg_of_add_eq_zero_left h)
      let M : Finset ℕ := (range (m + 1)).filter fun j : ℕ => P.eval (j : K) = (-1 : K) ^ j
      have hM_img : M.image (Nat.cast : ℕ → K) ⊆ Q₁.roots.toFinset ∪ Q₂.roots.toFinset := by
        intro a ha
        obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
        have heval : P.eval (j : K) = (-1 : K) ^ j := (mem_filter.mp hj).2
        rcases Nat.even_or_odd j with hev | hodd
        · refine mem_union_left _ (Multiset.mem_toFinset.mpr ?_)
          rw [Polynomial.mem_roots hQ₁_ne, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_C, heval, hev.neg_one_pow, sub_self]
        · refine mem_union_right _ (Multiset.mem_toFinset.mpr ?_)
          rw [Polynomial.mem_roots hQ₂_ne, Polynomial.IsRoot.def, Polynomial.eval_add,
            Polynomial.eval_C, heval, hodd.neg_one_pow, neg_add_cancel]
      have h1 : Q₁.roots.toFinset.card ≤ d :=
        (Polynomial.card_roots_toFinset_le _).trans (by nat_degree)
      have h2 : Q₂.roots.toFinset.card ≤ d :=
        (Polynomial.card_roots_toFinset_le _).trans (by nat_degree)
      have hcast_inj : Function.Injective (Nat.cast : ℕ → K) := Nat.cast_injective
      have hM_le : M.card ≤ 2 * d := by finset_card
      have hEM : E.card + M.card = m + 1 := by
        simpa only [E, M, not_not, card_range] using
          card_filter_add_card_filter_not (s := range (m + 1))
            (fun j : ℕ => P.eval (j : K) ≠ (-1 : K) ^ j)
      exact (min_le_right _ _).trans (show m + 1 - 2 * d ≤ E.card by omega)

open Classical in
/-- Exact central-slice overlap-polynomial error lower bound over every `[CharZero K]` field:
any univariate degree-`≤ d` polynomial `P` disagrees with `j ↦ (-1) ^ j` on at least
`s = min ((m + 1) / 2) (m + 1 - 2 * d)` overlap sizes `j ∈ [0, m]`, forcing at least the sum of the
`s` smallest squared binomial coefficients `C(m, j) ^ 2` row errors on any weight-`m` row of the
central slice of `Fin (2 * m)` (strictly positive whenever `1 ≤ m` and `2 * d ≤ m`). -/
theorem walsh_centralSlice_poly_row_errors_ge {K : Type*} [Field K] [CharZero K]
    {m d : ℕ} (P : Polynomial K) (hdeg : P.natDegree ≤ d)
    (x : Finset (Fin (2 * m))) (hx : x.card = m) :
    let s := min ((m + 1) / 2) (m + 1 - 2 * d)
    2 * (∑ j ∈ range (s / 2), (m.choose j) ^ 2) + (s % 2) * (m.choose (s / 2)) ^ 2 ≤
    #(univ.filter fun y : Finset (Fin (2 * m)) =>
      y.card = m ∧ P.eval (((x ∩ y).card : ℕ) : K) ≠ (-1 : K) ^ (x ∩ y).card) := by
  dsimp only
  let E : Finset ℕ := (range (m + 1)).filter fun j => P.eval (j : K) ≠ (-1 : K) ^ j
  have hcard_eq :
      #(univ.filter fun y : Finset (Fin (2 * m)) =>
        y.card = m ∧ P.eval (((x ∩ y).card : ℕ) : K) ≠ (-1 : K) ^ (x ∩ y).card) =
      ∑ j ∈ E, (m.choose j) ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun y : Finset (Fin (2 * m)) => (x ∩ y).card)
      (t := E)]
    · refine sum_congr rfl fun j hj => ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (filter_subset _ _ hj))
      have hje : P.eval (j : K) ≠ (-1 : K) ^ j := (mem_filter.mp hj).2
      rw [← card_inter_eq_fiber x hx hjm]
      congr 1; ext y; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨⟨hym, _⟩, hyj⟩ => ⟨hym, hyj⟩, fun ⟨hym, hyj⟩ => ⟨⟨hym, hyj ▸ hje⟩, hyj⟩⟩
    · intro y hy
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hy
      have hle : (x ∩ y).card ≤ m := (card_le_card inter_subset_left).trans_eq hx
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hy.2⟩)
  rw [hcard_eq]
  exact sum_sq_choose_ge_of_card_ge (min_le_left _ _) (filter_subset _ _)
    (poly_alternating_sign_errors_ge P hdeg)

/-! ### Full rank and band approximation for Kronecker powers of DFT matrices -/

private theorem primitiveRoot_sum_pow_eq_ite {K : Type*} [Field K] {q : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ q) (hq_pos : 0 < q) (a c : Fin q) :
    let negMod : Fin q → Fin q := fun u => ⟨(q - u.val) % q, Nat.mod_lt _ hq_pos⟩
    (∑ v : Fin q, (ζ ^ (a.val + c.val)) ^ v.val) = if c = negMod a then (q : K) else 0 := by
  dsimp only
  let negMod : Fin q → Fin q := fun u => ⟨(q - u.val) % q, Nat.mod_lt _ hq_pos⟩
  have hdvd_iff : q ∣ a.val + c.val ↔ c = negMod a := by
    have hsum_lt : a.val + c.val < 2 * q := by omega
    constructor
    · rintro ⟨d, hd⟩
      ext; dsimp only [negMod]
      rcases d with _ | _ | d
      · simp [show a.val = 0 by omega, show c.val = 0 by omega]
      · rw [show q - a.val = c.val by omega, Nat.mod_eq_of_lt c.isLt]
      · exfalso; rw [Nat.mul_add, Nat.mul_add] at hd; omega
    · rintro rfl; dsimp only [negMod]
      rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
      · simp [ha0]
      · rw [Nat.mod_eq_of_lt (Nat.sub_lt hq_pos hapos), Nat.add_sub_of_le a.isLt.le]
  rw [Fin.sum_univ_eq_sum_range (fun k => (ζ ^ (a.val + c.val)) ^ k) q]
  by_cases hcs : c = negMod a
  · rw [ite_eq_left hcs, (hζ.pow_eq_one_iff_dvd _).mpr (hdvd_iff.mpr hcs)]; simp
  · rw [ite_eq_right hcs]
    have hne1 : ζ ^ (a.val + c.val) ≠ 1 :=
      mt (hζ.pow_eq_one_iff_dvd _).mp (mt hdvd_iff.mp hcs)
    have hpow_q : (ζ ^ (a.val + c.val)) ^ q = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hgeom := geom_sum_mul (ζ ^ (a.val + c.val)) q
    rw [hpow_q, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne1)

/-- When `ζ` is a primitive `q`-th root of unity in a field `K` in which `(q : K) ≠ 0`, the
`q ^ n × q ^ n` Kronecker-power DFT matrix `Cslib.ForMathlib.Matrix.kroneckerDFTMatrix K q ζ n` has
full rank
`q ^ n`. -/
theorem rank_kroneckerDFTMatrix_eq (K : Type*) [Field K] {q : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ q) (hqK : (q : K) ≠ 0) (n : ℕ) :
    (kroneckerDFTMatrix K q ζ n).rank = q ^ n := by
  classical
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h => hqK (by simp [h])
  let negMod (a : Fin q) : Fin q := ⟨(q - a.val) % q, Nat.mod_lt _ hq_pos⟩
  have hneg_inv : Function.Involutive negMod := fun a => by
    ext; dsimp only [negMod]
    rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
    · simp [ha0]
    · rw [Nat.mod_eq_of_lt (Nat.sub_lt hq_pos hapos), Nat.sub_sub_self a.isLt.le,
        Nat.mod_eq_of_lt a.isLt]
  let σ : Fin q ≃ Fin q := hneg_inv.toPerm
  let e : (Fin n → Fin q) ≃ (Fin n → Fin q) := Equiv.piCongrRight fun _ => σ
  let H := kroneckerDFTMatrix K q ζ n
  have hsub_eq : (H * H).submatrix (Equiv.refl _) e =
      ((q : K) ^ n) • (1 : Matrix (Fin n → Fin q) (Fin n → Fin q) K) := by
    ext x x'
    simp only [Matrix.submatrix_apply, Equiv.refl_apply, Matrix.mul_apply, H,
      kroneckerDFTMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hterm : ∀ y : Fin n → Fin q,
        ζ ^ (∑ i : Fin n, (x i).val * (y i).val) *
          ζ ^ (∑ i : Fin n, (y i).val * (e x' i).val) =
        ∏ i : Fin n, (ζ ^ ((x i).val + (σ (x' i)).val)) ^ (y i).val := fun y => by
      rw [← pow_add, ← Finset.sum_add_distrib, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [e, Equiv.piCongrRight_apply, Pi.map_apply]
      rw [← pow_mul]; congr 1; ring
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (i : Fin n) (v : Fin q) =>
      (ζ ^ ((x i).val + (σ (x' i)).val)) ^ v.val)]
    simp_rw [primitiveRoot_sum_pow_eq_ite hζ hq_pos]
    by_cases hxx' : x = x'
    · subst hxx'; simp [σ, Function.Involutive.toPerm, negMod]
    · rw [ite_eq_right hxx', mul_zero]
      have hex : ∃ i : Fin n, x i ≠ x' i := by by_contra! hall; exact hxx' (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.prod_eq_zero (mem_univ i₀) (ite_eq_right fun h => hi₀ (σ.injective h.symm))
  have hinv_one : ((H * H).submatrix (Equiv.refl _) e) *
      (((q : K) ^ n)⁻¹ • (1 : Matrix (Fin n → Fin q) (Fin n → Fin q) K)) = 1 := by
    rw [hsub_eq, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero n hqK), one_smul]
  have hge : q ^ n ≤ H.rank := by
    have h1 : Fintype.card (Fin n → Fin q) ≤ (H * H).rank := by
      have h := Matrix.rank_mul_le_left ((H * H).submatrix (Equiv.refl _) e)
        (((q : K) ^ n)⁻¹ • (1 : Matrix (Fin n → Fin q) (Fin n → Fin q) K))
      rwa [hinv_one, Matrix.rank_one, Matrix.rank_submatrix] at h
    exact (by simp : Fintype.card (Fin n → Fin q) = q ^ n) ▸
      h1.trans (Matrix.rank_mul_le_left H H)
  exact le_antisymm (H.rank_le_card_width.trans_eq (by simp)) hge

private theorem exists_choose_interpolant_ring {K : Type*} [CommRing K] (k t : ℕ)
    (value : ℕ → K) :
    ∃ a : Fin t → K, ∀ w, k ≤ w → w < k + t →
      ∑ j : Fin t, a j * (w.choose j.val : K) = value w := by
  have hbasis : ∀ u : ℕ, ∃ c : Fin t → ℤ, ∀ w, k ≤ w → w < k + t →
      ∑ j : Fin t, c j * (w.choose j.val : ℤ) = if w = u then 1 else 0 :=
    fun u => Cslib.exists_choose_interpolant k t (fun w => if w = u then 1 else 0)
  choose c hc using hbasis
  let S : Finset ℕ := (range (k + t)).filter (k ≤ ·)
  refine ⟨fun j => ∑ u ∈ S, value u * (c u j : K), fun w hw hwt => ?_⟩
  have hswap : ∑ j : Fin t, (∑ u ∈ S, value u * (c u j : K)) * (w.choose j.val : K) =
      ∑ u ∈ S, value u * ∑ j : Fin t, (c u j : K) * (w.choose j.val : K) := by sum_ring
  have hterm : ∀ u ∈ S,
      value u * (∑ j : Fin t, (c u j : K) * (w.choose j.val : K)) =
        value u * if w = u then 1 else 0 := fun u _ => by
    have hcast : (∑ j : Fin t, (c u j : K) * (w.choose j.val : K)) =
        ((∑ j : Fin t, c u j * (w.choose j.val : ℤ) : ℤ) : K) := by push_cast; rfl
    rw [hcast, hc u w hw hwt]
    by_cases hwu : w = u <;> simp [hwu]
  rw [hswap, sum_congr rfl hterm, Finset.sum_eq_single w]
  · simp
  · intro u _ hne; simp [hne.symm]
  · intro hnot; exact absurd (mem_filter.mpr ⟨mem_range.mpr hwt, hw⟩) hnot

private theorem pow_eq_pow_mod_of_pow_eq_one {K : Type*} [CommRing K] {q : ℕ} {ζ : K}
    (hζ : ζ ^ q = 1) (m : ℕ) : ζ ^ m = ζ ^ (m % q) := by
  conv_lhs => rw [← Nat.div_add_mod m q]
  rw [pow_add, pow_mul, hζ, one_pow, one_mul]

private theorem kroneckerDFTMatrix_eq_prod {K : Type*} [CommRing K] {q n : ℕ} (hq : 2 ≤ q)
    (ζ : K) (hζ : ζ ^ q = 1) (x y : Fin n → Fin q) :
    kroneckerDFTMatrix K q ζ n x y =
      ∏ r : Fin (q - 1),
        (ζ ^ (r.val + 1)) ^ #(univ.filter fun i : Fin n => ((x i).val * (y i).val) % q = r.val + 1)
    := by
  have hq_pos : 0 < q := by omega
  have h1 : kroneckerDFTMatrix K q ζ n x y =
      ∏ i : Fin n, ζ ^ (((x i).val * (y i).val) % q) := by
    rw [kroneckerDFTMatrix_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => pow_eq_pow_mod_of_pow_eq_one hζ _
  rw [h1, ← Finset.prod_fiberwise_of_maps_to (g := fun i : Fin n => ((x i).val * (y i).val) % q)
    (t := range q) (fun i _ => mem_range.mpr (Nat.mod_lt _ hq_pos))]
  have hfib : ∀ b ∈ range q,
      (∏ i ∈ univ.filter (fun i : Fin n => ((x i).val * (y i).val) % q = b),
        ζ ^ (((x i).val * (y i).val) % q)) =
      (ζ ^ b) ^ #(univ.filter fun i : Fin n => ((x i).val * (y i).val) % q = b) := fun b _ => by
    rw [← prod_const]
    exact Finset.prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [Finset.prod_congr rfl hfib,
    show range q = range (q - 1 + 1) by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)],
    Finset.prod_range_succ']
  simp only [pow_zero, one_pow, mul_one, ← Fin.prod_univ_eq_prod_range]

private theorem card_fin_val_ne_zero {q : ℕ} (hq : 1 ≤ q) :
    #(univ.filter fun a : Fin q => a.val ≠ 0) = q - 1 := by
  have hfilt : (univ.filter fun a : Fin q => a.val ≠ 0) = univ.erase ⟨0, hq⟩ := by
    ext a
    simp [Fin.ext_iff]
  rw [hfilt, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

private theorem card_hammingWeight_eq {q : ℕ} (hq : 1 ≤ q) (n m : ℕ) :
    #(univ.filter fun w : Fin n → Fin q =>
      #(univ.filter fun i : Fin n => (w i).val ≠ 0) = m) = n.choose m * (q - 1) ^ m := by
  let z₀ : Fin n → Fin q := fun _ => ⟨0, hq⟩
  have hdist : ∀ w : Fin n → Fin q,
      #(univ.filter fun i : Fin n => (w i).val ≠ 0) = hammingDist z₀ w := fun w => by
    unfold hammingDist; congr 1; ext i; simp [z₀, Fin.ext_iff, eq_comm]
  simp_rw [hdist]
  simpa using Cslib.Code.card_filter_hammingDist_eq_choose_mul_pow
    (ι := Fin n) (β := fun _ => Fin q) (fun _ => Fintype.card_fin q) z₀ m

private def dftBasisFun (K : Type*) [CommRing K] {q n : ℕ} (w x : Fin n → Fin q) : K :=
  ∏ i : Fin n, if (w i).val = 0 then 1 else if x i = w i then 1 else 0

private theorem dftBasisFun_eq_zero_of_ne {K : Type*} [CommRing K] {q n : ℕ}
    {w x : Fin n → Fin q} {i₀ : Fin n} (hwnz : (w i₀).val ≠ 0) (hxne : x i₀ ≠ w i₀) :
    dftBasisFun K w x = 0 :=
  Finset.prod_eq_zero (mem_univ i₀) (by rw [ite_eq_right hwnz, ite_eq_right hxne])

private theorem choose_modResidue_eq_sum_powersetCard {K : Type*} [CommRing K] {q n : ℕ}
    (r : Fin (q - 1)) (j : ℕ) (x y : Fin n → Fin q) :
    ((#(univ.filter fun i : Fin n => ((x i).val * (y i).val) % q = r.val + 1)).choose j : K) =
      ∑ S ∈ (univ : Finset (Fin n)).powersetCard j,
        ∏ i ∈ S, if ((x i).val * (y i).val) % q = r.val + 1 then (1 : K) else 0 := by
  let Z := univ.filter fun i : Fin n => ((x i).val * (y i).val) % q = r.val + 1
  have hterm : ∀ S ∈ (univ : Finset (Fin n)).powersetCard j,
      (∏ i ∈ S, if ((x i).val * (y i).val) % q = r.val + 1 then (1 : K) else 0) =
        if S ⊆ Z then (1 : K) else 0 := fun S _ => by
    rw [Finset.prod_boole]
    congr 1; simp only [Z, subset_iff, mem_filter, mem_univ, true_and]
  rw [sum_congr rfl hterm, ← sum_filter]
  have hfilt : ((univ : Finset (Fin n)).powersetCard j).filter (· ⊆ Z) = Z.powersetCard j := by
    ext S; simp [and_comm]
  rw [hfilt, sum_const, nsmul_eq_mul, mul_one, card_powersetCard]

open Classical in
private theorem disjoint_residue_prod_mem_span {K : Type*} [Field K] {q n D : ℕ} (hq : 2 ≤ q)
    (y : Fin n → Fin q) (T : Fin (q - 1) → Finset (Fin n))
    (hU_le : (Finset.univ.biUnion T).card ≤ D) :
    (fun x : Fin n → Fin q => ∏ r : Fin (q - 1), ∏ i ∈ T r,
        if ((x i).val * (y i).val) % q = r.val + 1 then (1 : K) else 0) ∈
      Submodule.span K
        (((univ.filter fun w : Fin n → Fin q =>
            #(univ.filter fun i : Fin n => (w i).val ≠ 0) ≤ D).image
          (dftBasisFun K) : Finset _) : Set _) := by
  let U : Finset (Fin n) := Finset.univ.biUnion T
  let W_U : Finset (Fin n → Fin q) := univ.filter fun w => ∀ i : Fin n, ((w i).val ≠ 0 ↔ i ∈ U)
  let coeff (w : Fin n → Fin q) : K :=
    ∏ r : Fin (q - 1), ∏ i ∈ T r,
      if ((w i).val * (y i).val) % q = r.val + 1 then (1 : K) else 0
  have hfun_eq : (fun x : Fin n → Fin q => ∏ r : Fin (q - 1), ∏ i ∈ T r,
        if ((x i).val * (y i).val) % q = r.val + 1 then (1 : K) else 0) =
      ∑ w ∈ W_U, coeff w • dftBasisFun K w := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hxU : ∀ i ∈ U, (x i).val ≠ 0
    · let w₀ : Fin n → Fin q := fun i => if i ∈ U then x i else ⟨0, by omega⟩
      have hw₀_mem : w₀ ∈ W_U := mem_filter.mpr ⟨mem_univ _, fun i => by
        by_cases hi : i ∈ U <;> simp [w₀, hi, hxU i]⟩
      rw [Finset.sum_eq_single w₀]
      · have hbas : dftBasisFun K w₀ x = 1 :=
          Finset.prod_eq_one fun i _ => by by_cases hi : i ∈ U <;> simp [w₀, hi]
        rw [hbas, mul_one]
        refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun i hi => ?_
        have hiU : i ∈ U := mem_biUnion.mpr ⟨r, mem_univ r, hi⟩
        simp [w₀, hiU]
      · intro w hw hne
        have hiff := (mem_filter.mp hw).2
        have hex_diff : ∃ i ∈ U, x i ≠ w i := by
          by_contra! hall; apply hne; funext i
          by_cases hi : i ∈ U
          · simp [w₀, hi, hall i hi]
          · exact Fin.ext (by simp [w₀, hi, not_not.mp ((hiff i).not.mpr hi)])
        obtain ⟨i₀, hi₀U, hxne⟩ := hex_diff
        rw [dftBasisFun_eq_zero_of_ne ((hiff i₀).mpr hi₀U) hxne, mul_zero]
      · exact fun hnot => absurd hw₀_mem hnot
    · push Not at hxU
      obtain ⟨i₀, hi₀U, hx0⟩ := hxU
      obtain ⟨r₀, _, hi₀T⟩ := mem_biUnion.mp hi₀U
      rw [Finset.prod_eq_zero (mem_univ r₀) (Finset.prod_eq_zero hi₀T (by
        rw [hx0, ite_eq_right (by rw [zero_mul, Nat.zero_mod]; exact (Nat.succ_ne_zero _).symm)])),
        sum_eq_zero fun w hw => by
          have hwnz : (w i₀).val ≠ 0 := ((mem_filter.mp hw).2 i₀).mpr hi₀U
          rw [dftBasisFun_eq_zero_of_ne hwnz (fun h => hwnz (by rw [← h, hx0])), mul_zero]]
  rw [hfun_eq]
  refine Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hsupp : (univ.filter fun i : Fin n => (w i).val ≠ 0) = U :=
    Finset.ext fun i => by simp [(mem_filter.mp hw).2 i]
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨w, mem_filter.mpr ⟨mem_univ w, hsupp ▸ hU_le⟩, rfl⟩)

private theorem nonDisjoint_residue_prod_eq_zero {K : Type*} [CommRing K] {q n : ℕ}
    (y : Fin n → Fin q) (T : Fin (q - 1) → Finset (Fin n))
    (hnd : ¬ Pairwise fun r₁ r₂ : Fin (q - 1) => Disjoint (T r₁) (T r₂)) :
    (fun x : Fin n → Fin q => ∏ r : Fin (q - 1), ∏ i ∈ T r,
        if ((x i).val * (y i).val) % q = r.val + 1 then (1 : K) else 0) = 0 := by
  ext x
  simp only [Pi.zero_apply]
  unfold Pairwise at hnd; push Not at hnd
  obtain ⟨r₁, r₂, hne, hnd'⟩ := hnd
  obtain ⟨i, hi₁, hi₂⟩ := Finset.not_disjoint_iff.mp hnd'
  by_cases h1 : ((x i).val * (y i).val) % q = r₁.val + 1
  · have h2 : ((x i).val * (y i).val) % q ≠ r₂.val + 1 := fun h => hne (Fin.ext (by omega))
    exact Finset.prod_eq_zero (mem_univ r₂) (Finset.prod_eq_zero hi₂ (ite_eq_right h2))
  · exact Finset.prod_eq_zero (mem_univ r₁) (Finset.prod_eq_zero hi₁ (ite_eq_right h1))

private theorem card_hammingWeight_le {q : ℕ} (hq : 1 ≤ q) (n D : ℕ) :
    #(univ.filter fun w : Fin n → Fin q =>
        #(univ.filter fun i : Fin n => (w i).val ≠ 0) ≤ D) =
      ∑ m ∈ range (D + 1), n.choose m * (q - 1) ^ m := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun w : Fin n → Fin q => #(univ.filter fun i : Fin n => (w i).val ≠ 0))
    (t := range (D + 1))]
  · refine sum_congr rfl fun m hm => ?_
    have hmD : m ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hfib : (univ.filter fun w : Fin n → Fin q =>
          #(univ.filter fun i : Fin n => (w i).val ≠ 0) ≤ D).filter
        (fun w => #(univ.filter fun i : Fin n => (w i).val ≠ 0) = m) =
        univ.filter (fun w => #(univ.filter fun i : Fin n => (w i).val ≠ 0) = m) := by
      ext w
      simp only [mem_filter, mem_univ, true_and]
      omega
    rw [hfib]
    exact card_hammingWeight_eq hq n m
  · intro w hw
    exact mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp (mem_coe.mp hw)).2))

open Classical in
private theorem dftBand_col_mem_span {K : Type*} [Field K] {q n : ℕ} (hq : 2 ≤ q)
    (t : Fin (q - 1) → ℕ) (ht0 : ∀ r, t r ≠ 0)
    (a : (r : Fin (q - 1)) → Fin (t r) → K) (y : Fin n → Fin q) :
    (fun x : Fin n → Fin q =>
        ∏ r : Fin (q - 1), ∑ j : Fin (t r), a r j *
          ((#(univ.filter fun i : Fin n =>
            ((x i).val * (y i).val) % q = r.val + 1)).choose j.val : K)) ∈
      Submodule.span K
        (((univ.filter fun w : Fin n → Fin q =>
            #(univ.filter fun i : Fin n => (w i).val ≠ 0) ≤
              ∑ r : Fin (q - 1), (t r - 1)).image (dftBasisFun K) : Finset _) : Set _) := by
  let z (r : Fin (q - 1)) (x : Fin n → Fin q) : ℕ :=
    #(univ.filter fun i : Fin n => ((x i).val * (y i).val) % q = r.val + 1)
  set D := ∑ r : Fin (q - 1), (t r - 1)
  let V : Submodule K ((Fin n → Fin q) → K) :=
    Submodule.span K (((univ.filter fun w : Fin n → Fin q =>
      #(univ.filter fun i : Fin n => (w i).val ≠ 0) ≤ D).image (dftBasisFun K) : Finset _) : Set _)
  have hcol_eq : (fun x : Fin n → Fin q =>
        ∏ r : Fin (q - 1), ∑ j : Fin (t r), a r j * ((z r x).choose j.val : K)) =
      ∑ j : (r : Fin (q - 1)) → Fin (t r),
        (∏ r : Fin (q - 1), a r (j r)) •
          fun x => ∏ r : Fin (q - 1), ((z r x).choose (j r).val : K) := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun j _ => Finset.prod_mul_distrib
  rw [hcol_eq]
  refine Submodule.sum_mem V fun j _ => Submodule.smul_mem V _ ?_
  have hprod_eq : (fun x => ∏ r : Fin (q - 1), ((z r x).choose (j r).val : K)) =
      ∑ T : (r : Fin (q - 1)) → {S : Finset (Fin n) // S.card = (j r).val},
        fun x => ∏ r : Fin (q - 1), ∏ i ∈ (T r).val,
          if ((x i).val * (y i).val) % q = r.val + 1 then (1 : K) else 0 := by
    ext x
    simp only [Finset.sum_apply]
    rw [← Fintype.prod_sum (fun r (S : {S : Finset (Fin n) // S.card = (j r).val}) =>
      ∏ i ∈ S.val, if ((x i).val * (y i).val) % q = r.val + 1 then (1 : K) else 0)]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [choose_modResidue_eq_sum_powersetCard, ← Finset.sum_subtype
      (univ.powersetCard (j r).val) (fun _ => mem_powersetCard_univ)
      (fun S => ∏ i ∈ S, if ((x i).val * (y i).val) % q = r.val + 1 then (1 : K) else 0)]
  rw [hprod_eq]
  refine Submodule.sum_mem V fun T _ => ?_
  by_cases hdisj : Pairwise fun r₁ r₂ : Fin (q - 1) => Disjoint (T r₁).val (T r₂).val
  · have hU_le : (Finset.univ.biUnion fun r => (T r).val).card ≤ D := by
      rw [Finset.card_biUnion (fun r₁ _ r₂ _ hne => hdisj hne)]
      exact sum_le_sum fun r _ => by
        have hlt := (j r).isLt
        have hne := ht0 r
        rw [(T r).property]
        omega
    exact disjoint_residue_prod_mem_span hq y (fun r => (T r).val) hU_le
  · rw [nonDisjoint_residue_prod_eq_zero y (fun r => (T r).val) hdisj]
    exact V.zero_mem

/-- **Polynomial-method band approximation for Kronecker DFT matrices** ([AlmanWilliams2017],
[DvirEdelman2019]): over any field `K`, for any `q ≥ 2`, `ζ ^ q = 1`, and bands `[k r, k r + t r)`
on the nonzero residue counts `z_r(x, y) = #{i | (x_i * y_i) % q = r + 1}`, there is a matrix `A`
agreeing with `Cslib.ForMathlib.Matrix.kroneckerDFTMatrix K q ζ n` on all on-band pairs `(x, y)`
with rank at most
the number of length-`n` words of Hamming weight at most `∑ r, (t r - 1)` over an alphabet of size
`q`. -/
theorem exists_rank_le_kroneckerDFTMatrix_band (K : Type*) [Field K] {q n : ℕ} (hq : 2 ≤ q)
    (ζ : K) (hζ : ζ ^ q = 1) (k t : Fin (q - 1) → ℕ) :
    ∃ A : Matrix (Fin n → Fin q) (Fin n → Fin q) K,
      A.rank ≤ ∑ m ∈ range ((∑ r : Fin (q - 1), (t r - 1)) + 1), n.choose m * (q - 1) ^ m ∧
      ∀ x y : Fin n → Fin q,
        (∀ r : Fin (q - 1),
          let z := #(univ.filter fun i : Fin n => ((x i).val * (y i).val) % q = r.val + 1)
          k r ≤ z ∧ z < k r + t r) →
        A x y = kroneckerDFTMatrix K q ζ n x y := by
  classical
  by_cases ht0 : ∃ r : Fin (q - 1), t r = 0
  · refine ⟨0, by simp, fun x y hband => ?_⟩
    obtain ⟨r, hr⟩ := ht0
    have h := hband r
    dsimp only at h
    omega
  push Not at ht0
  choose a ha using fun r : Fin (q - 1) =>
    exists_choose_interpolant_ring (k r) (t r) (fun w => (ζ ^ (r.val + 1)) ^ w)
  let A : Matrix (Fin n → Fin q) (Fin n → Fin q) K := Matrix.of fun x y =>
    ∏ r : Fin (q - 1), ∑ j : Fin (t r), a r j *
      ((#(univ.filter fun i : Fin n => ((x i).val * (y i).val) % q = r.val + 1)).choose j.val : K)
  set D := ∑ r : Fin (q - 1), (t r - 1)
  let W : Finset (Fin n → Fin q) :=
    univ.filter fun w => #(univ.filter fun i : Fin n => (w i).val ≠ 0) ≤ D
  let V : Submodule K ((Fin n → Fin q) → K) :=
    Submodule.span K ((W.image (dftBasisFun K) : Finset _) : Set _)
  refine ⟨A, ?_, fun x y hband => ?_⟩
  · have hspan_le : Submodule.span K (Set.range A.col) ≤ V :=
      Submodule.span_le.mpr fun _ ⟨y, hy⟩ => hy ▸ dftBand_col_mem_span hq t ht0 a y
    calc A.rank = Module.finrank K (Submodule.span K (Set.range A.col)) :=
          A.finrank_span_range_col.symm
      _ ≤ Module.finrank K V := Submodule.finrank_mono hspan_le
      _ ≤ W.card :=
          (finrank_span_finset_le_card (W.image (dftBasisFun K))).trans Finset.card_image_le
      _ = ∑ m ∈ range (D + 1), n.choose m * (q - 1) ^ m := card_hammingWeight_le (by omega) n D
  · rw [kroneckerDFTMatrix_eq_prod hq ζ hζ x y]
    dsimp only [A, Matrix.of_apply]
    exact Finset.prod_congr rfl fun r _ => ha r _ (hband r).1 (hband r).2

/-! ### Concentration on `Fin n → Fin q` and shared modular residue-count helpers -/

private theorem uniform_indicator_mean_eq {q : ℕ} [Nonempty (Fin q)] (g : Fin q → Bool) :
    (∑ v : Fin q,
      ((Cslib.Probability.PMF.uniformOfFintype (Fin q)) v).toReal *
        if g v = true then (1 : ℝ) else 0) =
      (#(univ.filter fun v : Fin q => g v = true) : ℝ) / (q : ℝ) := by
  rw [Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul, Finset.expect_eq_sum_div_card]
  simp only [card_univ, Fintype.card_fin, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private theorem indicator_score_mem_Icc {q n : ℕ} (f : Fin n → Fin q → Bool) (i : Fin n)
    (v : Fin q) : (if f i v = true then (1 : ℝ) else 0) ∈ Set.Icc 0 1 := by
  by_cases h : f i v = true <;> simp [h]

open Classical in
private theorem card_filter_uniform_indicator_le {q n : ℕ} (hq : 1 ≤ q)
    (f : Fin n → Fin q → Bool) (P : ℝ → ℝ → Prop) {B : ℝ}
    (htail : ∀ [Nonempty (Fin q)],
      let score (i : Fin n) (v : Fin q) : ℝ := if f i v = true then 1 else 0
      let μ : ℝ := ∑ i : Fin n, ∑ v : Fin q,
        ((Cslib.Probability.PMF.uniformOfFintype (Fin q)) v).toReal * score i v
      ((Cslib.Probability.PMF.pi
          (fun _ : Fin n => Cslib.Probability.PMF.uniformOfFintype (Fin q))).toOuterMeasure
        {y : Fin n → Fin q | P (∑ i : Fin n, score i (y i)) μ}).toReal ≤ B) :
    ((#(univ.filter fun y : Fin n → Fin q =>
      P (∑ i : Fin n, if f i (y i) = true then (1 : ℝ) else 0)
        (∑ i : Fin n, (#(univ.filter fun v : Fin q => f i v = true) : ℝ) / (q : ℝ))) : ℕ) : ℝ) ≤
      ((q ^ n : ℕ) : ℝ) * B := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have h := htail
  dsimp only at h
  rw [Finset.sum_congr rfl fun i _ => uniform_indicator_mean_eq (f i)] at h
  have hcnt := Cslib.Probability.PMF.card_filter_pi_le_of_toOuterMeasure_le
    (P := fun y : Fin n → Fin q =>
      P (∑ i : Fin n, if f i (y i) = true then (1 : ℝ) else 0)
        (∑ i : Fin n, (#(univ.filter fun v : Fin q => f i v = true) : ℝ) / (q : ℝ))) h
  simpa only [Fintype.card_fin, Nat.cast_pow] using hcnt

private theorem card_filter_sum_indicator_sub_ge_le {q n : ℕ} (hq : 1 ≤ q) (hn : 0 < n)
    (f : Fin n → Fin q → Bool) {t : ℝ} (ht : 0 ≤ t) :
    let p (i : Fin n) : ℝ := (#(univ.filter fun v : Fin q => f i v = true) : ℝ) / (q : ℝ)
    let μ : ℝ := ∑ i : Fin n, p i
    ((#(univ.filter fun y : Fin n → Fin q =>
      t ≤ (∑ i : Fin n, if f i (y i) = true then (1 : ℝ) else 0) - μ) : ℕ) : ℝ) ≤
      ((q ^ n : ℕ) : ℝ) * Real.exp (-2 * t ^ 2 / (n : ℝ)) := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  intro p μ
  have hset : (univ.filter fun y : Fin n → Fin q =>
        t ≤ (∑ i : Fin n, if f i (y i) = true then (1 : ℝ) else 0) - μ) =
      univ.filter fun y : Fin n → Fin q =>
        μ + t ≤ ∑ i : Fin n, if f i (y i) = true then (1 : ℝ) else 0 := by
    ext y
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  rw [hset]
  have h := card_filter_uniform_indicator_le hq f (fun s m => m + t ≤ s) fun [_] =>
    Cslib.Probability.PMF.pi_sum_ge_mean_add
      (fun _ : Fin n => Cslib.Probability.PMF.uniformOfFintype (Fin q))
      (fun i v => if f i v = true then (1 : ℝ) else 0) zero_lt_one
      (fun i v _ => indicator_score_mem_Icc f i v) ht
  simpa only [Fintype.card_fin, one_pow, mul_one, p, μ] using h

private theorem card_filter_sum_indicator_abs_ge_le {q n : ℕ} (hq : 1 ≤ q) (hn : 0 < n)
    (f : Fin n → Fin q → Bool) {t : ℝ} (ht : 0 ≤ t) :
    let p (i : Fin n) : ℝ := (#(univ.filter fun v : Fin q => f i v = true) : ℝ) / (q : ℝ)
    let μ : ℝ := ∑ i : Fin n, p i
    ((#(univ.filter fun y : Fin n → Fin q =>
      t ≤ |(∑ i : Fin n, if f i (y i) = true then (1 : ℝ) else 0) - μ|) : ℕ) : ℝ) ≤
      2 * ((q ^ n : ℕ) : ℝ) * Real.exp (-2 * t ^ 2 / (n : ℝ)) := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have h := card_filter_uniform_indicator_le hq f (fun s m => t ≤ |s - m|) fun [_] =>
    Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge
      (fun _ : Fin n => Cslib.Probability.PMF.uniformOfFintype (Fin q))
      (fun i v => if f i v = true then (1 : ℝ) else 0) zero_lt_one
      (fun i v _ => indicator_score_mem_Icc f i v) ht
  simpa only [Fintype.card_fin, one_pow, mul_one, mul_left_comm (2 : ℝ), mul_assoc] using h

private def rowCount {q n : ℕ} (a : Fin q) (x : Fin n → Fin q) : ℕ :=
  #(univ.filter fun i : Fin n => x i = a)

private def modResidueCount {q n : ℕ} (r : Fin (q - 1)) (x y : Fin n → Fin q) : ℕ :=
  #(univ.filter fun i : Fin n => ((x i).val * (y i).val) % q = r.val + 1)

private def mulModCount (q : ℕ) (a : Fin q) (r : Fin (q - 1)) : ℕ :=
  #(univ.filter fun v : Fin q => (a.val * v.val) % q = r.val + 1)

private def mulModTotal (q : ℕ) (r : Fin (q - 1)) : ℕ :=
  ∑ a : Fin q, mulModCount q a r

private noncomputable def modResidueMean {q n : ℕ} (r : Fin (q - 1)) (x : Fin n → Fin q) : ℝ :=
  ∑ a : Fin q, (rowCount a x : ℝ) * ((mulModCount q a r : ℝ) / (q : ℝ))

private theorem sum_boole_decide_eq_card_filter {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    (∑ i : Fin n, if decide (P i) = true then (1 : ℝ) else 0) = (#(univ.filter P) : ℝ) := by
  rw [card_filter, Nat.cast_sum]
  exact sum_congr rfl fun i _ => by by_cases h : P i <;> simp [h]

private theorem sum_rowCount_prob_eq {q n : ℕ} (a : Fin q) :
    (∑ _ : Fin n, (#(univ.filter fun v : Fin q => decide (v = a) = true) : ℝ) / (q : ℝ)) =
      (n : ℝ) / (q : ℝ) := by
  have hfilt : (univ.filter fun v : Fin q => decide (v = a) = true) = {a} := by ext v; simp
  rw [hfilt, card_singleton, Nat.cast_one, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one_div]

private theorem sum_modResidue_prob_eq {q n : ℕ} (r : Fin (q - 1)) (x : Fin n → Fin q) :
    (∑ i : Fin n,
      (#(univ.filter fun v : Fin q =>
        decide (((x i).val * v.val) % q = r.val + 1) = true) : ℝ) / (q : ℝ)) =
    ∑ a : Fin q, (rowCount a x : ℝ) * ((mulModCount q a r : ℝ) / (q : ℝ)) := by
  have hfib : (∑ i : Fin n,
      (#(univ.filter fun v : Fin q =>
        decide (((x i).val * v.val) % q = r.val + 1) = true) : ℝ) / (q : ℝ)) =
      ∑ a : Fin q, ∑ i ∈ univ.filter (fun i : Fin n => x i = a),
        (#(univ.filter fun v : Fin q =>
          decide (((x i).val * v.val) % q = r.val + 1) = true) : ℝ) / (q : ℝ) :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).symm
  rw [hfib]
  refine sum_congr rfl fun a _ => ?_
  have hcongr : ∀ i ∈ univ.filter (fun i : Fin n => x i = a),
      (#(univ.filter fun v : Fin q =>
        decide (((x i).val * v.val) % q = r.val + 1) = true) : ℝ) / (q : ℝ) =
      (mulModCount q a r : ℝ) / (q : ℝ) := fun i hi => by
    have hxi : x i = a := (mem_filter.mp hi).2
    have hfilt_eq : (univ.filter fun v : Fin q =>
        decide (((x i).val * v.val) % q = r.val + 1) = true) =
        univ.filter fun v : Fin q => (a.val * v.val) % q = r.val + 1 := by ext v; simp [hxi]
    rw [hfilt_eq]; rfl
  rw [sum_congr rfl hcongr, sum_const, nsmul_eq_mul]; rfl

private theorem card_filter_exists_nonzero_fin_le {α : Type*} [Fintype α]
    {q : ℕ} (hq : 1 ≤ q)
    (P : Fin q → α → Prop) [DecidablePred fun x => ∃ a : Fin q, a.val ≠ 0 ∧ P a x]
    [∀ a, DecidablePred (P a)] {B : ℝ}
    (hper : ∀ a : Fin q, ((#(univ.filter (P a)) : ℕ) : ℝ) ≤ B) :
    ((#(univ.filter fun x : α => ∃ a : Fin q, a.val ≠ 0 ∧ P a x) : ℕ) : ℝ) ≤
      ((q - 1 : ℕ) : ℝ) * B := by
  classical
  have hsub : (univ.filter fun x : α => ∃ a : Fin q, a.val ≠ 0 ∧ P a x) ⊆
      (univ.filter fun a : Fin q => a.val ≠ 0).biUnion fun a => univ.filter (P a) := by
    intro x hx
    obtain ⟨a, ha0, hP⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha0⟩, mem_filter.mpr ⟨mem_univ _, hP⟩⟩
  calc ((#(univ.filter fun x : α => ∃ a : Fin q, a.val ≠ 0 ∧ P a x) : ℕ) : ℝ)
      ≤ ∑ a ∈ univ.filter (fun a : Fin q => a.val ≠ 0), ((#(univ.filter (P a)) : ℕ) : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _ ∈ univ.filter (fun a : Fin q => a.val ≠ 0), B := sum_le_sum fun a _ => hper a
    _ = ((q - 1 : ℕ) : ℝ) * B := by rw [sum_const, card_fin_val_ne_zero hq, nsmul_eq_mul]

private theorem card_filter_rowCount_gt_le {q n : ℕ} (hq : 1 ≤ q) (hn : 0 < n) {γ : ℝ}
    (hγ : 0 ≤ γ) :
    ((#(univ.filter fun x : Fin n → Fin q =>
      ∃ a : Fin q, a.val ≠ 0 ∧ (1 / (q : ℝ) + γ) * (n : ℝ) < (rowCount a x : ℝ)) : ℕ) : ℝ) ≤
      ((q - 1 : ℕ) : ℝ) * ((q ^ n : ℕ) : ℝ) *
        Real.exp (-2 * (γ * (n : ℝ)) ^ 2 / (n : ℝ)) := by
  classical
  rw [mul_assoc]
  refine card_filter_exists_nonzero_fin_le hq
    (fun a (x : Fin n → Fin q) => (1 / (q : ℝ) + γ) * (n : ℝ) < (rowCount a x : ℝ)) fun a => ?_
  let fa : Fin n → Fin q → Bool := fun _ v => decide (v = a)
  have hhoeff := card_filter_sum_indicator_sub_ge_le hq hn fa (t := γ * n) (by positivity)
  dsimp only at hhoeff
  have hsub_a : (univ.filter fun x : Fin n → Fin q =>
        (1 / (q : ℝ) + γ) * (n : ℝ) < (rowCount a x : ℝ)) ⊆
      univ.filter fun x : Fin n → Fin q =>
        γ * (n : ℝ) ≤ (∑ i : Fin n, if fa i (x i) = true then (1 : ℝ) else 0) -
          ∑ i : Fin n, (#(univ.filter fun v : Fin q => fa i v = true) : ℝ) / (q : ℝ) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    dsimp only [fa]
    rw [sum_rowCount_prob_eq a, sum_boole_decide_eq_card_filter]
    have hgt := (mem_filter.mp hx).2
    dsimp only [rowCount] at hgt
    linarith [show (1 / (q : ℝ) + γ) * (n : ℝ) = (n : ℝ) / (q : ℝ) + γ * (n : ℝ) by ring]
  exact (by exact_mod_cast card_le_card hsub_a : _ ≤ _).trans hhoeff

private theorem card_filter_abs_rowCount_sub_gt_le {q n : ℕ} (hq : 1 ≤ q) (hn : 0 < n) {γ : ℝ}
    (hγ : 0 ≤ γ) :
    ((#(univ.filter fun x : Fin n → Fin q =>
      ∃ a : Fin q, a.val ≠ 0 ∧ γ * (n : ℝ) < |(rowCount a x : ℝ) - (n : ℝ) / (q : ℝ)|) : ℕ) : ℝ) ≤
      2 * ((q - 1 : ℕ) : ℝ) * ((q ^ n : ℕ) : ℝ) *
        Real.exp (-2 * (γ * (n : ℝ)) ^ 2 / (n : ℝ)) := by
  classical
  have h := card_filter_exists_nonzero_fin_le hq
    (fun a (x : Fin n → Fin q) => γ * (n : ℝ) < |(rowCount a x : ℝ) - (n : ℝ) / (q : ℝ)|)
    fun a => by
    let fa : Fin n → Fin q → Bool := fun _ v => decide (v = a)
    have hhoeff := card_filter_sum_indicator_abs_ge_le hq hn fa (t := γ * n) (by positivity)
    dsimp only at hhoeff
    have hsub_a : (univ.filter fun x : Fin n → Fin q =>
          γ * (n : ℝ) < |(rowCount a x : ℝ) - (n : ℝ) / (q : ℝ)|) ⊆
        univ.filter fun x : Fin n → Fin q =>
          γ * (n : ℝ) ≤ |(∑ i : Fin n, if fa i (x i) = true then (1 : ℝ) else 0) -
            ∑ i : Fin n, (#(univ.filter fun v : Fin q => fa i v = true) : ℝ) / (q : ℝ)| := by
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      dsimp only [fa]
      rw [sum_rowCount_prob_eq a, sum_boole_decide_eq_card_filter]
      exact (mem_filter.mp hx).2.le
    exact (by exact_mod_cast card_le_card hsub_a : _ ≤ _).trans hhoeff
  linarith

private theorem mulModCount_zero {q : ℕ} (a : Fin q) (ha : a.val = 0)
    (r : Fin (q - 1)) : mulModCount q a r = 0 := by
  dsimp only [mulModCount]
  rw [card_eq_zero, filter_eq_empty_iff]
  intro v _
  rw [ha, zero_mul, Nat.zero_mod]
  exact (Nat.succ_ne_zero _).symm

private theorem mulModTotal_le_sq (q : ℕ) (r : Fin (q - 1)) : mulModTotal q r ≤ q ^ 2 := by
  dsimp only [mulModTotal, mulModCount]
  calc (∑ a : Fin q, #(univ.filter fun v : Fin q => (a.val * v.val) % q = r.val + 1))
      ≤ ∑ _ : Fin q, q := sum_le_sum fun _ _ => (card_filter_le _ _).trans_eq (by simp)
    _ = q ^ 2 := by simp [sq]

private theorem sum_mulModTotal_le {q : ℕ} (hq : 2 ≤ q) :
    ∑ r : Fin (q - 1), mulModTotal q r ≤ (q - 1) ^ 2 := by
  dsimp only [mulModTotal, mulModCount]
  rw [sum_comm]
  have ha_le : ∀ a : Fin q,
      (∑ r : Fin (q - 1), #(univ.filter fun v : Fin q => (a.val * v.val) % q = r.val + 1)) ≤
        if a.val = 0 then 0 else q - 1 := fun a => by
    by_cases ha0 : a.val = 0
    · rw [ite_eq_left ha0]
      exact Nat.le_of_eq (sum_eq_zero fun r _ => mulModCount_zero a ha0 r)
    · rw [ite_eq_right ha0]
      have hdisj : ∀ r₁ ∈ (univ : Finset (Fin (q - 1))), ∀ r₂ ∈ (univ : Finset (Fin (q - 1))),
          r₁ ≠ r₂ → Disjoint
            (univ.filter fun v : Fin q => (a.val * v.val) % q = r₁.val + 1)
            (univ.filter fun v : Fin q => (a.val * v.val) % q = r₂.val + 1) :=
        fun _ _ _ _ hne => Finset.disjoint_left.mpr fun v hv₁ hv₂ =>
          hne (Fin.ext (by have := (mem_filter.mp hv₁).2; have := (mem_filter.mp hv₂).2; omega))
      rw [← Finset.card_biUnion hdisj]
      have hsub : (univ.biUnion fun r : Fin (q - 1) =>
          univ.filter fun v : Fin q => (a.val * v.val) % q = r.val + 1) ⊆
          univ.filter fun v : Fin q => v.val ≠ 0 := fun v hv => by
        obtain ⟨r, _, hvr⟩ := mem_biUnion.mp hv
        refine mem_filter.mpr ⟨mem_univ _, fun hv0 => ?_⟩
        have h := (mem_filter.mp hvr).2
        rw [hv0, mul_zero, Nat.zero_mod] at h
        exact Nat.succ_ne_zero _ h.symm
      exact (card_le_card hsub).trans_eq (card_fin_val_ne_zero (by omega))
  calc (∑ a : Fin q, ∑ r : Fin (q - 1),
          #(univ.filter fun v : Fin q => (a.val * v.val) % q = r.val + 1))
      ≤ ∑ a : Fin q, if a.val = 0 then 0 else q - 1 := sum_le_sum fun a _ => ha_le a
    _ = (q - 1) ^ 2 := by
        have hite : (∑ a : Fin q, if a.val = 0 then 0 else q - 1) =
            ∑ _ ∈ univ.filter (fun a : Fin q => a.val ≠ 0), (q - 1) := by
          rw [sum_filter]; exact sum_congr rfl fun a _ => by by_cases ha0 : a.val = 0 <;> simp [ha0]
        rw [hite, sum_const, card_fin_val_ne_zero (by omega), smul_eq_mul, sq]

private theorem sum_choose_mul_pow_le_qpow_mul_exp {q n D : ℕ} {γ : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hγ : 0 ≤ γ) (hD : (D : ℝ) ≤ (((q - 1 : ℕ) : ℝ) / (q : ℝ) - γ) * (n : ℝ)) :
    ((∑ m ∈ range (D + 1), n.choose m * (q - 1) ^ m : ℕ) : ℝ) ≤
      ((q ^ n : ℕ) : ℝ) * Real.exp (-2 * γ ^ 2 * (n : ℝ)) := by
  classical
  have hq_pos : (0 : ℝ) < q := by cast_linarith
  have hn_pos : (0 : ℝ) < n := by cast_linarith
  set p : ℝ := ((q - 1 : ℕ) : ℝ) / (q : ℝ)
  have hqsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hq_pos).mpr (by linarith)
  have h1p : 1 - p = 1 / (q : ℝ) := by
    dsimp only [p]
    rw [hqsub]
    field_simp [hq_pos.ne']
    ring
  have hDn : D ≤ n := by exact_mod_cast (hD.trans (by nlinarith) : (D : ℝ) ≤ (n : ℝ))
  rw [Nat.cast_sum]
  have hterm : ∀ m ∈ range (D + 1),
      ((n.choose m * (q - 1) ^ m : ℕ) : ℝ) =
        ((q ^ n : ℕ) : ℝ) * ((n.choose m : ℝ) * p ^ m * (1 - p) ^ (n - m)) := fun m hm => by
    have hmn : m ≤ n := (Nat.lt_succ_iff.mp (mem_range.mp hm)).trans hDn
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, h1p,
      show (q : ℝ) ^ n = (q : ℝ) ^ m * (q : ℝ) ^ (n - m) by
        rw [← pow_add, Nat.add_sub_cancel' hmn]]
    dsimp only [p]
    rw [div_pow, div_pow, one_pow]
    field_simp [hq_pos.ne']
  rw [sum_congr rfl hterm, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub : range (D + 1) ⊆
      (range (n + 1)).filter (fun m => γ * (n : ℝ) ≤ (n : ℝ) * p - (m : ℝ)) := fun m hm => by
    have hmD : m ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hm)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hmD.trans hDn)), by cast_linarith⟩
  have hhoeff :=
    Cslib.sum_filter_le_mul_sub_choose_mul_pow_le n hn hp0 hp1 (t := γ * n) (by positivity)
  refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
      (pow_nonneg (sub_nonneg.mpr hp1) _)).trans (hhoeff.trans_eq ?_)
  congr 1
  field_simp [hn_pos.ne']

private theorem kroneckerDFT_expDrop_deg_and_rank_le {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    let t : Fin (q - 1) → ℕ :=
      fun r => ⌊((mulModTotal q r : ℝ) / (q : ℝ) ^ 2 + 1 / (4 * (q : ℝ) ^ 2)) * (n : ℝ)⌋₊ + 1
    ((∑ m ∈ range ((∑ r : Fin (q - 1), (t r - 1)) + 1), n.choose m * (q - 1) ^ m : ℕ) : ℝ) ≤
      ((q ^ n : ℕ) : ℝ) * Real.exp (-(n : ℝ) / (32 * (q : ℝ) ^ 6)) := by
  dsimp only
  have hqR : (2 : ℝ) ≤ q := by cast_linarith
  have hq_pos : (0 : ℝ) < q := by cast_linarith
  have hn_pos : (0 : ℝ) < n := by cast_linarith
  set δ : ℝ := 1 / (4 * (q : ℝ) ^ 2)
  let pStar (r : Fin (q - 1)) : ℝ := (mulModTotal q r : ℝ) / (q : ℝ) ^ 2
  let t : Fin (q - 1) → ℕ := fun r => ⌊(pStar r + δ) * (n : ℝ)⌋₊ + 1
  set D := ∑ r : Fin (q - 1), (t r - 1)
  have hsum_pStar : ∑ r : Fin (q - 1), pStar r ≤ (((q - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 2 := by
    dsimp only [pStar]
    rw [← Finset.sum_div, div_pow]
    exact div_le_div_of_nonneg_right (by exact_mod_cast sum_mulModTotal_le hq) (by positivity)
  have hD_le : (D : ℝ) ≤
      (((q - 1 : ℕ) : ℝ) / (q : ℝ) - 3 * ((q - 1 : ℕ) : ℝ) / (4 * (q : ℝ) ^ 2)) * (n : ℝ) := by
    have hfl : (D : ℝ) ≤ ((∑ r : Fin (q - 1), pStar r) + ((q - 1 : ℕ) : ℝ) * δ) * (n : ℝ) := by
      have h1 : (D : ℝ) ≤ ∑ r : Fin (q - 1), (pStar r + δ) * (n : ℝ) := by
        rw [Nat.cast_sum]
        exact sum_le_sum fun r _ => by
          simpa only [t, Nat.add_sub_cancel] using
            Nat.floor_le (by dsimp only [pStar, δ]; positivity)
      rwa [← sum_mul, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h3 : (((q - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 2 + ((q - 1 : ℕ) : ℝ) * δ =
        ((q - 1 : ℕ) : ℝ) / (q : ℝ) - 3 * ((q - 1 : ℕ) : ℝ) / (4 * (q : ℝ) ^ 2) := by
      dsimp only [δ]
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      field_simp [hq_pos.ne']
      ring
    exact hfl.trans <| h3 ▸ mul_le_mul_of_nonneg_right (add_le_add hsum_pStar le_rfl) hn_pos.le
  have hbin := sum_choose_mul_pow_le_qpow_mul_exp hq hn
    (γ := 3 * ((q - 1 : ℕ) : ℝ) / (4 * (q : ℝ) ^ 2)) (by positivity) hD_le
  have hexp_le : -2 * (3 * ((q - 1 : ℕ) : ℝ) / (4 * (q : ℝ) ^ 2)) ^ 2 * (n : ℝ) ≤
      -(n : ℝ) / (32 * (q : ℝ) ^ 6) := by
    have hqm1 : (1 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ q - 1)
    have hfrac : (1 : ℝ) / (32 * (q : ℝ) ^ 6) ≤
        2 * (3 * ((q - 1 : ℕ) : ℝ) / (4 * (q : ℝ) ^ 2)) ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity : 0 < 32 * (q : ℝ) ^ 6),
        show 2 * ((3 * ((q - 1 : ℕ) : ℝ)) ^ 2 / (4 * (q : ℝ) ^ 2) ^ 2) * (32 * (q : ℝ) ^ 6) =
          36 * ((q - 1 : ℕ) : ℝ) ^ 2 * (q : ℝ) ^ 2 by field_simp [hq_pos.ne']; ring]
      nlinarith [sq_nonneg (((q - 1 : ℕ) : ℝ) - 1)]
    have hneg := mul_le_mul_of_nonneg_right hfrac hn_pos.le
    linarith [show -(n : ℝ) / (32 * (q : ℝ) ^ 6) = -(1 / (32 * (q : ℝ) ^ 6) * (n : ℝ)) by ring]
  exact hbin.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity))

private theorem filter_modResidue_eq {q n : ℕ} (r : Fin (q - 1)) (x : Fin n → Fin q)
    (P : ℝ → ℝ → Prop)
    [DecidablePred fun y : Fin n → Fin q => P (modResidueCount r x y : ℝ) (modResidueMean r x)]
    [DecidablePred fun y : Fin n → Fin q =>
      P (∑ i : Fin n,
          if decide (((x i).val * (y i).val) % q = r.val + 1) = true then (1 : ℝ) else 0)
        (∑ i : Fin n, (#(univ.filter fun v : Fin q =>
          decide (((x i).val * v.val) % q = r.val + 1) = true) : ℝ) / (q : ℝ))] :
    (univ.filter fun y : Fin n → Fin q => P (modResidueCount r x y : ℝ) (modResidueMean r x)) =
      univ.filter fun y : Fin n → Fin q =>
        P (∑ i : Fin n,
            if decide (((x i).val * (y i).val) % q = r.val + 1) = true then (1 : ℝ) else 0)
          (∑ i : Fin n, (#(univ.filter fun v : Fin q =>
            decide (((x i).val * v.val) % q = r.val + 1) = true) : ℝ) / (q : ℝ)) := by
  ext y
  simp only [mem_filter, mem_univ, true_and, sum_modResidue_prob_eq,
    sum_boole_decide_eq_card_filter]
  rfl

private theorem kroneckerDFT_expDrop_mean_le {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    {x : Fin n → Fin q}
    (hx_good : ∀ a : Fin q, a.val ≠ 0 →
      (rowCount a x : ℝ) ≤ (1 / (q : ℝ) + 1 / (8 * (q : ℝ) ^ 3)) * (n : ℝ))
    (r : Fin (q - 1)) :
    modResidueMean r x ≤
      ((mulModTotal q r : ℝ) / (q : ℝ) ^ 2 + 1 / (4 * (q : ℝ) ^ 2) / 2) * (n : ℝ) := by
  have hq_pos : (0 : ℝ) < q := by cast_linarith
  have hn_pos : (0 : ℝ) < n := by cast_linarith
  set γ : ℝ := 1 / (8 * (q : ℝ) ^ 3)
  set pStar : ℝ := (mulModTotal q r : ℝ) / (q : ℝ) ^ 2
  have hM_le : (mulModTotal q r : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast mulModTotal_le_sq q r
  calc modResidueMean r x
      ≤ ∑ a : Fin q, ((1 / (q : ℝ) + γ) * (n : ℝ)) * ((mulModCount q a r : ℝ) / (q : ℝ)) :=
        sum_le_sum fun a _ => by
          by_cases ha0 : a.val = 0
          · simp [mulModCount_zero a ha0 r]
          · exact mul_le_mul_of_nonneg_right (hx_good a ha0) (by positivity)
    _ = pStar * (n : ℝ) + γ * ((mulModTotal q r : ℝ) / (q : ℝ)) * (n : ℝ) := by
        sum_ring [pStar, mulModTotal, Nat.cast_sum]
    _ ≤ pStar * (n : ℝ) + γ * ((q : ℝ) ^ 2 / (q : ℝ)) * (n : ℝ) := by gcongr
    _ = (pStar + 1 / (4 * (q : ℝ) ^ 2) / 2) * (n : ℝ) := by
        dsimp only [γ]
        field_simp [hq_pos.ne']
        ring

private theorem kroneckerDFT_expDrop_per_residue_le {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    {x : Fin n → Fin q}
    (hx_good : ∀ a : Fin q, a.val ≠ 0 →
      (rowCount a x : ℝ) ≤ (1 / (q : ℝ) + 1 / (8 * (q : ℝ) ^ 3)) * (n : ℝ))
    (r : Fin (q - 1)) :
    let t := ⌊((mulModTotal q r : ℝ) / (q : ℝ) ^ 2 + 1 / (4 * (q : ℝ) ^ 2)) * (n : ℝ)⌋₊ + 1
    ((#(univ.filter fun y : Fin n → Fin q => t ≤ modResidueCount r x y) : ℕ) : ℝ) ≤
      ((q ^ n : ℕ) : ℝ) * Real.exp (-(n : ℝ) / (32 * (q : ℝ) ^ 4)) := by
  classical
  dsimp only
  have hq_pos : (0 : ℝ) < q := by cast_linarith
  have hn_pos : (0 : ℝ) < n := by cast_linarith
  set δ : ℝ := 1 / (4 * (q : ℝ) ^ 2)
  set pStar : ℝ := (mulModTotal q r : ℝ) / (q : ℝ) ^ 2
  set tr : ℕ := ⌊(pStar + δ) * (n : ℝ)⌋₊ + 1
  have hμr_le : modResidueMean r x ≤ (pStar + δ / 2) * (n : ℝ) :=
    kroneckerDFT_expDrop_mean_le hq hn hx_good r
  have hsub_r : (univ.filter fun y : Fin n → Fin q => tr ≤ modResidueCount r x y) ⊆
      univ.filter fun y : Fin n → Fin q =>
        (δ / 2) * (n : ℝ) ≤ (modResidueCount r x y : ℝ) - modResidueMean r x := by
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have htr_gt : (pStar + δ) * (n : ℝ) < (tr : ℝ) := by
      dsimp only [tr]
      push_cast
      exact Nat.lt_floor_add_one _
    have hge := (mem_filter.mp hy).2
    cast_linarith
  have hhoeff := card_filter_sum_indicator_sub_ge_le (by omega : 1 ≤ q) hn
    (fun i v => decide (((x i).val * v.val) % q = r.val + 1)) (t := (δ / 2) * n) (by positivity)
  dsimp only at hhoeff
  rw [← filter_modResidue_eq r x (fun s μ => (δ / 2) * (n : ℝ) ≤ s - μ),
    show -2 * ((δ / 2) * (n : ℝ)) ^ 2 / (n : ℝ) = -(n : ℝ) / (32 * (q : ℝ) ^ 4) by
      dsimp only [δ]
      field_simp [hq_pos.ne', hn_pos.ne']
      ring] at hhoeff
  exact (by exact_mod_cast card_le_card hsub_r : _ ≤ _).trans hhoeff

open Classical in
private theorem kroneckerDFT_expDrop_good_row_le {K : Type*} [Field K] {q n : ℕ} (hq : 2 ≤ q)
    (hn : 1 ≤ n) (ζ : K)
    {A : Matrix (Fin n → Fin q) (Fin n → Fin q) K}
    (hAon : ∀ x y : Fin n → Fin q,
      (∀ r : Fin (q - 1),
        let t := ⌊((mulModTotal q r : ℝ) / (q : ℝ) ^ 2 + 1 / (4 * (q : ℝ) ^ 2)) * (n : ℝ)⌋₊ + 1
        0 ≤ modResidueCount r x y ∧ modResidueCount r x y < 0 + t) →
      A x y = kroneckerDFTMatrix K q ζ n x y)
    {x : Fin n → Fin q}
    (hx_good : ∀ a : Fin q, a.val ≠ 0 →
      (rowCount a x : ℝ) ≤ (1 / (q : ℝ) + 1 / (8 * (q : ℝ) ^ 3)) * (n : ℝ)) :
    ((#(univ.filter fun y => kroneckerDFTMatrix K q ζ n x y ≠ A x y) : ℕ) : ℝ) ≤
      ((q - 1 : ℕ) : ℝ) * ((q ^ n : ℕ) : ℝ) * Real.exp (-(n : ℝ) / (32 * (q : ℝ) ^ 4)) := by
  let t : Fin (q - 1) → ℕ :=
    fun r => ⌊((mulModTotal q r : ℝ) / (q : ℝ) ^ 2 + 1 / (4 * (q : ℝ) ^ 2)) * (n : ℝ)⌋₊ + 1
  have herr_sub : (univ.filter fun y => kroneckerDFTMatrix K q ζ n x y ≠ A x y) ⊆
      (univ : Finset (Fin (q - 1))).biUnion fun r =>
        univ.filter fun y : Fin n → Fin q => t r ≤ modResidueCount r x y := fun y hy => by
    have hne : kroneckerDFTMatrix K q ζ n x y ≠ A x y := (mem_filter.mp hy).2
    by_contra hnot
    apply hne
    symm
    refine hAon x y fun r => ⟨Nat.zero_le _, ?_⟩
    by_contra! hge
    rw [zero_add] at hge
    exact hnot (mem_biUnion.mpr ⟨r, mem_univ r, mem_filter.mpr ⟨mem_univ y, hge⟩⟩)
  calc ((#(univ.filter fun y => kroneckerDFTMatrix K q ζ n x y ≠ A x y) : ℕ) : ℝ)
      ≤ ∑ r : Fin (q - 1),
          ((#(univ.filter fun y : Fin n → Fin q => t r ≤ modResidueCount r x y) : ℕ) : ℝ) := by
        exact_mod_cast (card_le_card herr_sub).trans card_biUnion_le
    _ ≤ ∑ _ : Fin (q - 1), ((q ^ n : ℕ) : ℝ) * Real.exp (-(n : ℝ) / (32 * (q : ℝ) ^ 4)) :=
        sum_le_sum fun r _ => kroneckerDFT_expDrop_per_residue_le hq hn hx_good r
    _ = ((q - 1 : ℕ) : ℝ) * ((q ^ n : ℕ) : ℝ) * Real.exp (-(n : ℝ) / (32 * (q : ℝ) ^ 4)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

open Classical in
private theorem exists_patch_bad_rows {α K : Type*} [Finite α] [Field K]
    (H A : Matrix α α K) (bad : Finset α) :
    ∃ B : Matrix α α K,
      B.rank ≤ A.rank + bad.card ∧
      (∀ x ∈ bad, ∀ y, B x y = H x y) ∧
      (∀ x ∉ bad, ∀ y, B x y = A x y) := by
  let R : Matrix α α K := Matrix.of fun x y => if x ∈ bad then H x y - A x y else 0
  have hR_rank : R.rank ≤ bad.card :=
    Matrix.rank_le_card_of_support_subset R bad <|
      Function.support_subset_iff'.2 fun x hx => funext fun y => by
        simp [R, show x ∉ bad from hx]
  refine ⟨A + R,
    (Cslib.ForMathlib.Matrix.rank_add_le A R).trans (Nat.add_le_add_left hR_rank _),
    fun x hx y => by simp [R, hx],
    fun x hx y => by simp [R, hx]⟩

open Classical in
/-- **Exponential rank-drop approximation for Kronecker DFT matrices** ([AlmanWilliams2017],
[DvirEdelman2019]): over any field `K`, for every integer `q ≥ 2` (prime or composite), `n : ℕ`, and
`ζ ^ q = 1`, there exists a matrix `B` of rank at most
`(2 * q + 1) * q ^ n * exp (-n / (32 * q ^ 6))` differing from
`Cslib.ForMathlib.Matrix.kroneckerDFTMatrix K q ζ n`
in at most `(q - 1) * q ^ n * exp (-n / (32 * q ^ 4))` entries in every row (becoming strictly
`< q ^ n` in both rank and per-row edits once `32 * q ^ 6 * log (2 * q + 1) < n`). -/
theorem exists_rank_le_kroneckerDFTMatrix_expDrop (K : Type*) [Field K] {q n : ℕ} (hq : 2 ≤ q)
    (ζ : K) (hζ : ζ ^ q = 1) :
    ∃ B : Matrix (Fin n → Fin q) (Fin n → Fin q) K,
      (B.rank : ℝ) ≤ ((2 * q + 1 : ℕ) : ℝ) * ((q ^ n : ℕ) : ℝ) *
        Real.exp (-(n : ℝ) / (32 * (q : ℝ) ^ 6)) ∧
      ∀ x : Fin n → Fin q,
        ((#(univ.filter fun y => kroneckerDFTMatrix K q ζ n x y ≠ B x y) : ℕ) : ℝ) ≤
          ((q - 1 : ℕ) : ℝ) * ((q ^ n : ℕ) : ℝ) * Real.exp (-(n : ℝ) / (32 * (q : ℝ) ^ 4)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · refine ⟨kroneckerDFTMatrix K q ζ 0, ?_, fun x => ?_⟩
    · have hr : (kroneckerDFTMatrix K q ζ 0).rank ≤ 1 :=
        (kroneckerDFTMatrix K q ζ 0).rank_le_card_width.trans_eq (by simp)
      have hge1 : (1 : ℝ) ≤ ((2 * q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * q + 1)
      simpa using (by exact_mod_cast hr : (_ : ℝ) ≤ 1).trans hge1
    · simp only [ne_eq, not_true_eq_false, filter_false, card_empty, CharP.cast_eq_zero]
      positivity
  have hq_pos : (0 : ℝ) < q := by cast_linarith
  have hn_pos : (0 : ℝ) < n := by cast_linarith
  set γ : ℝ := 1 / (8 * (q : ℝ) ^ 3)
  let t : Fin (q - 1) → ℕ :=
    fun r => ⌊((mulModTotal q r : ℝ) / (q : ℝ) ^ 2 + 1 / (4 * (q : ℝ) ^ 2)) * (n : ℝ)⌋₊ + 1
  obtain ⟨A, hArank, hAon⟩ := exists_rank_le_kroneckerDFTMatrix_band K hq ζ hζ (fun _ => 0) t
  let H := kroneckerDFTMatrix K q ζ n
  let bad : Finset (Fin n → Fin q) := univ.filter fun x =>
    ∃ a : Fin q, a.val ≠ 0 ∧ (1 / (q : ℝ) + γ) * (n : ℝ) < (rowCount a x : ℝ)
  obtain ⟨B, hBrank_nat, hBbad, hBgood⟩ := exists_patch_bad_rows H A bad
  have hA_bound : (A.rank : ℝ) ≤
      ((q ^ n : ℕ) : ℝ) * Real.exp (-(n : ℝ) / (32 * (q : ℝ) ^ 6)) :=
    (Nat.cast_le.mpr hArank).trans (kroneckerDFT_expDrop_deg_and_rank_le hq hn1)
  have hbad_bound : (bad.card : ℝ) ≤
      ((q - 1 : ℕ) : ℝ) * ((q ^ n : ℕ) : ℝ) * Real.exp (-(n : ℝ) / (32 * (q : ℝ) ^ 6)) := by
    have h := card_filter_rowCount_gt_le (n := n) (by omega : 1 ≤ q) (by exact_mod_cast hn_pos)
      (γ := γ) (by positivity)
    rwa [show -2 * (γ * (n : ℝ)) ^ 2 / (n : ℝ) = -(n : ℝ) / (32 * (q : ℝ) ^ 6) by
      dsimp only [γ]
      field_simp [hq_pos.ne', hn_pos.ne']
      ring] at h
  refine ⟨B, ?_, fun x => ?_⟩
  · have hB_rank : (B.rank : ℝ) ≤ (A.rank : ℝ) + (bad.card : ℝ) := by exact_mod_cast hBrank_nat
    have hq_le : (1 : ℝ) + ((q - 1 : ℕ) : ℝ) ≤ ((2 * q + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 + (q - 1) ≤ 2 * q + 1)
    have hbase_nn : 0 ≤ ((q ^ n : ℕ) : ℝ) * Real.exp (-(n : ℝ) / (32 * (q : ℝ) ^ 6)) := by
      positivity
    nlinarith
  · by_cases hx : x ∈ bad
    · have hempty : (univ.filter fun y => H x y ≠ B x y) = ∅ :=
        filter_eq_empty_iff.mpr fun y _ => not_not.mpr (hBbad x hx y).symm
      rw [hempty, card_empty, Nat.cast_zero]
      positivity
    · rw [show (univ.filter fun y => H x y ≠ B x y) = univ.filter fun y => H x y ≠ A x y from
        Finset.filter_congr fun y _ => by rw [hBgood x hx y]]
      refine kroneckerDFT_expDrop_good_row_le hq hn1 ζ hAon fun a ha0 => ?_
      by_contra! hgt
      exact hx (mem_filter.mpr ⟨mem_univ _, a, ha0, hgt⟩)

private theorem kroneckerDFT_subpoly_rank_le {q n : ℕ} (hq : 2 ≤ q) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / (5 * (q : ℝ) * ((q - 1 : ℕ) : ℝ))) (hn : ⌈4 / τ⌉₊ ≤ n) :
    ((∑ m ∈ range ((q - 1) * (⌊2 * τ * (n : ℝ)⌋₊ + 1) + 1), n.choose m * (q - 1) ^ m : ℕ) : ℝ) ≤
      Real.exp ((n : ℝ) * Real.qaryEntropy q (9 / 4 * ((q - 1 : ℕ) : ℝ) * τ)) := by
  have hqR : (2 : ℝ) ≤ q := by cast_linarith
  have hq_pos : (0 : ℝ) < q := by cast_linarith
  have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h4_le : (4 : ℝ) ≤ τ * (n : ℝ) := (div_le_iff₀' hτ0).mp (Nat.ceil_le.mp hn)
  set α : ℝ := 9 / 4 * ((q - 1 : ℕ) : ℝ) * τ
  have hα_ub : α ≤ 1 - 1 / (q : ℝ) := by
    have hmul : (5 * (q : ℝ) * ((q - 1 : ℕ) : ℝ)) * τ ≤ 1 := (le_div_iff₀' (by positivity)).mp hτ1
    have h1_half : (1 / 2 : ℝ) ≤ 1 - 1 / (q : ℝ) := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hqR]
    have hα_half : α ≤ 1 / 2 := by
      dsimp only [α]
      nlinarith
    linarith
  have hR : (((q - 1) * (⌊2 * τ * (n : ℝ)⌋₊ + 1) : ℕ) : ℝ) ≤ α * (n : ℝ) := by
    have hfl : (⌊2 * τ * (n : ℝ)⌋₊ : ℝ) ≤ 2 * τ * (n : ℝ) := Nat.floor_le (by positivity)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    dsimp only [α]
    nlinarith
  exact Cslib.sum_choose_mul_pow_le_exp_mul_qaryEntropy hq (by positivity) hα_ub hR

private theorem kroneckerDFT_subpoly_mean_shift_le {q n : ℕ} (hq : 2 ≤ q) (hn_pos : (0 : ℝ) < n)
    {τ : ℝ} (hτ0 : 0 < τ) {x : Fin n → Fin q}
    (hx_good : ∀ a : Fin q, a.val ≠ 0 →
      |(rowCount a x : ℝ) - (n : ℝ) / (q : ℝ)| ≤ τ / (2 * (q : ℝ)) * (n : ℝ))
    (r : Fin (q - 1)) :
    |modResidueMean r x - ((mulModTotal q r : ℝ) / (q : ℝ) ^ 2) * (n : ℝ)| ≤ (τ / 2) * (n : ℝ) := by
  have hq_pos : (0 : ℝ) < q := by cast_linarith
  have hpStar_eq : ((mulModTotal q r : ℝ) / (q : ℝ) ^ 2) * (n : ℝ) =
      ∑ a : Fin q, ((n : ℝ) / (q : ℝ)) * ((mulModCount q a r : ℝ) / (q : ℝ)) := by
    sum_ring [mulModTotal, Nat.cast_sum]
  have hM_le : (mulModTotal q r : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast mulModTotal_le_sq q r
  rw [hpStar_eq, modResidueMean, ← Finset.sum_sub_distrib]
  calc |∑ a : Fin q, ((rowCount a x : ℝ) * ((mulModCount q a r : ℝ) / (q : ℝ)) -
          ((n : ℝ) / (q : ℝ)) * ((mulModCount q a r : ℝ) / (q : ℝ)))|
      ≤ ∑ a : Fin q, |((rowCount a x : ℝ) - (n : ℝ) / (q : ℝ)) *
          ((mulModCount q a r : ℝ) / (q : ℝ))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun a _ => by ring_nf)
    _ ≤ ∑ a : Fin q, (τ / (2 * (q : ℝ)) * (n : ℝ)) * ((mulModCount q a r : ℝ) / (q : ℝ)) :=
        sum_le_sum fun a _ => by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (mulModCount q a r : ℝ) / (q : ℝ))]
          by_cases ha0 : a.val = 0
          · simp [mulModCount_zero a ha0 r]
          · exact mul_le_mul_of_nonneg_right (hx_good a ha0) (by positivity)
    _ = τ / (2 * (q : ℝ)) * (n : ℝ) * ((mulModTotal q r : ℝ) / (q : ℝ)) := by
        sum_ring [mulModTotal, Nat.cast_sum]
    _ ≤ τ / (2 * (q : ℝ)) * (n : ℝ) * ((q : ℝ) ^ 2 / (q : ℝ)) := by gcongr
    _ = (τ / 2) * (n : ℝ) := by field_simp [hq_pos.ne']

private theorem kroneckerDFT_subpoly_per_residue_le {q n : ℕ} (hq : 2 ≤ q) (hn_pos : (0 : ℝ) < n)
    {τ : ℝ} (hτ0 : 0 < τ) {x : Fin n → Fin q}
    (hx_good : ∀ a : Fin q, a.val ≠ 0 →
      |(rowCount a x : ℝ) - (n : ℝ) / (q : ℝ)| ≤ τ / (2 * (q : ℝ)) * (n : ℝ))
    (r : Fin (q - 1)) :
    ((#(univ.filter fun y : Fin n → Fin q =>
      τ * (n : ℝ) < |(modResidueCount r x y : ℝ) -
        ((mulModTotal q r : ℝ) / (q : ℝ) ^ 2) * (n : ℝ)|) : ℕ) : ℝ) ≤
      2 * ((q ^ n : ℕ) : ℝ) * Real.exp (-(τ ^ 2) * (n : ℝ) / (2 * (q : ℝ) ^ 2)) := by
  classical
  have hqR : (2 : ℝ) ≤ q := by cast_linarith
  set pStar : ℝ := (mulModTotal q r : ℝ) / (q : ℝ) ^ 2
  have hshift : |modResidueMean r x - pStar * (n : ℝ)| ≤ (τ / 2) * (n : ℝ) :=
    kroneckerDFT_subpoly_mean_shift_le hq hn_pos hτ0 hx_good r
  have hsub_r : (univ.filter fun y : Fin n → Fin q =>
        τ * (n : ℝ) < |(modResidueCount r x y : ℝ) - pStar * (n : ℝ)|) ⊆
      univ.filter fun y : Fin n → Fin q =>
        (τ / 2) * (n : ℝ) ≤ |(modResidueCount r x y : ℝ) - modResidueMean r x| := by
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hgt := (mem_filter.mp hy).2
    have htri := abs_sub_le (modResidueCount r x y : ℝ) (modResidueMean r x) (pStar * (n : ℝ))
    linarith
  have hhoeff := card_filter_sum_indicator_abs_ge_le (by omega : 1 ≤ q) (by exact_mod_cast hn_pos)
    (fun i v => decide (((x i).val * v.val) % q = r.val + 1)) (t := (τ / 2) * n) (by positivity)
  dsimp only at hhoeff
  rw [← filter_modResidue_eq r x (fun s μ => (τ / 2) * (n : ℝ) ≤ |s - μ|)] at hhoeff
  have hexp_le : -2 * ((τ / 2) * (n : ℝ)) ^ 2 / (n : ℝ) ≤
      -(τ ^ 2) * (n : ℝ) / (2 * (q : ℝ) ^ 2) := by
    rw [show -2 * ((τ / 2) * (n : ℝ)) ^ 2 / (n : ℝ) = -(τ ^ 2 * (n : ℝ) / 2) by
      field_simp [hn_pos.ne'],
      show -(τ ^ 2) * (n : ℝ) / (2 * (q : ℝ) ^ 2) = -(τ ^ 2 * (n : ℝ) / (2 * (q : ℝ) ^ 2)) by ring]
    exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith))
  exact (by exact_mod_cast card_le_card hsub_r : _ ≤ _).trans
    (hhoeff.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)))

open Classical in
private theorem kroneckerDFT_subpoly_good_row_le {K : Type*} [Field K] {q n : ℕ} (hq : 2 ≤ q)
    (hn_pos : (0 : ℝ) < n) {τ : ℝ} (hτ0 : 0 < τ) (ζ : K)
    {A : Matrix (Fin n → Fin q) (Fin n → Fin q) K}
    (hAon : ∀ x y : Fin n → Fin q,
      (∀ r : Fin (q - 1),
        let k := ⌊((mulModTotal q r : ℝ) / (q : ℝ) ^ 2 - τ) * (n : ℝ)⌋₊
        let t := ⌊2 * τ * (n : ℝ)⌋₊ + 2
        k ≤ modResidueCount r x y ∧ modResidueCount r x y < k + t) →
      A x y = kroneckerDFTMatrix K q ζ n x y)
    {x : Fin n → Fin q}
    (hx_good : ∀ a : Fin q, a.val ≠ 0 →
      |(rowCount a x : ℝ) - (n : ℝ) / (q : ℝ)| ≤ τ / (2 * (q : ℝ)) * (n : ℝ)) :
    ((#(univ.filter fun y => kroneckerDFTMatrix K q ζ n x y ≠ A x y) : ℕ) : ℝ) ≤
      2 * ((q - 1 : ℕ) : ℝ) * ((q ^ n : ℕ) : ℝ) *
        Real.exp (-(τ ^ 2) * (n : ℝ) / (2 * (q : ℝ) ^ 2)) := by
  let pStar (r : Fin (q - 1)) : ℝ := (mulModTotal q r : ℝ) / (q : ℝ) ^ 2
  have herr_sub : (univ.filter fun y => kroneckerDFTMatrix K q ζ n x y ≠ A x y) ⊆
      (univ : Finset (Fin (q - 1))).biUnion fun r =>
        univ.filter fun y : Fin n → Fin q =>
          τ * (n : ℝ) < |(modResidueCount r x y : ℝ) - pStar r * (n : ℝ)| := by
    intro y hy
    have hne : kroneckerDFTMatrix K q ζ n x y ≠ A x y := (mem_filter.mp hy).2
    by_contra hnot; apply hne; symm
    refine hAon x y fun r => ?_
    have hz_le : |(modResidueCount r x y : ℝ) - pStar r * (n : ℝ)| ≤ τ * (n : ℝ) := by
      by_contra! hgt
      exact hnot (mem_biUnion.mpr ⟨r, mem_univ r, mem_filter.mpr ⟨mem_univ y, hgt⟩⟩)
    rw [abs_le] at hz_le
    constructor
    · by_cases hneg : (pStar r - τ) * (n : ℝ) ≤ 0
      · rw [Nat.floor_eq_zero.mpr (by linarith : (pStar r - τ) * (n : ℝ) < 1)]; exact Nat.zero_le _
      · push Not at hneg
        have hfl : (⌊(pStar r - τ) * (n : ℝ)⌋₊ : ℝ) ≤ (modResidueCount r x y : ℝ) :=
          (Nat.floor_le hneg.le).trans (by linarith)
        exact Nat.cast_le.mp hfl
    · have hk_gt : (pStar r - τ) * (n : ℝ) - 1 < (⌊(pStar r - τ) * (n : ℝ)⌋₊ : ℝ) := by
        by_cases hneg : (pStar r - τ) * (n : ℝ) < 0
        · linarith [Nat.cast_nonneg (α := ℝ) ⌊(pStar r - τ) * (n : ℝ)⌋₊]
        · exact Nat.sub_one_lt_floor _
      have ht_gt : 2 * τ * (n : ℝ) + 1 < ((⌊2 * τ * (n : ℝ)⌋₊ + 2 : ℕ) : ℝ) := by
        have := Nat.lt_floor_add_one (2 * τ * (n : ℝ)); cast_linarith
      have hltR : (modResidueCount r x y : ℝ) <
          ((⌊(pStar r - τ) * (n : ℝ)⌋₊ + (⌊2 * τ * (n : ℝ)⌋₊ + 2) : ℕ) : ℝ) := by
        rw [Nat.cast_add]; linarith
      exact Nat.cast_lt.mp hltR
  calc ((#(univ.filter fun y => kroneckerDFTMatrix K q ζ n x y ≠ A x y) : ℕ) : ℝ)
      ≤ ∑ r : Fin (q - 1),
          ((#(univ.filter fun y : Fin n → Fin q =>
            τ * (n : ℝ) < |(modResidueCount r x y : ℝ) - pStar r * (n : ℝ)|) : ℕ) : ℝ) := by
        exact_mod_cast (card_le_card herr_sub).trans card_biUnion_le
    _ ≤ ∑ _ : Fin (q - 1),
          2 * ((q ^ n : ℕ) : ℝ) * Real.exp (-(τ ^ 2) * (n : ℝ) / (2 * (q : ℝ) ^ 2)) :=
        sum_le_sum fun r _ => kroneckerDFT_subpoly_per_residue_le hq hn_pos hτ0 hx_good r
    _ = 2 * ((q - 1 : ℕ) : ℝ) * ((q ^ n : ℕ) : ℝ) *
          Real.exp (-(τ ^ 2) * (n : ℝ) / (2 * (q : ℝ) ^ 2)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

open Classical in
private theorem kroneckerDFT_subpoly_total_diff_le {K : Type*} {q n : ℕ}
    (H A : Matrix (Fin n → Fin q) (Fin n → Fin q) K) (bad : Finset (Fin n → Fin q)) {E : ℝ}
    (hE : 0 ≤ E) (hbad : (bad.card : ℝ) ≤ 2 * ((q - 1 : ℕ) : ℝ) * ((q ^ n : ℕ) : ℝ) * E)
    (hgood : ∀ x : Fin n → Fin q, x ∉ bad →
      ((#(univ.filter fun y => H x y ≠ A x y) : ℕ) : ℝ) ≤
        2 * ((q - 1 : ℕ) : ℝ) * ((q ^ n : ℕ) : ℝ) * E) :
    ((Matrix.diffCount H A : ℕ) : ℝ) ≤ ((4 * q : ℕ) : ℝ) * ((q ^ (2 * n) : ℕ) : ℝ) * E := by
  rw [Matrix.diffCount_eq_sum, Nat.cast_sum,
    ← Finset.sum_filter_add_sum_filter_not univ (fun x => x ∈ bad),
    show univ.filter (fun x => x ∈ bad) = bad by ext x; simp]
  have hbad_sum : (∑ x ∈ bad, (#(univ.filter fun y => H x y ≠ A x y) : ℝ)) ≤
      (bad.card : ℝ) * ((q ^ n : ℕ) : ℝ) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul bad _ ((q ^ n : ℕ) : ℝ) fun x _ => by
      exact_mod_cast (card_filter_le _ _).trans_eq (by simp)
  have hgood_sum : (∑ x ∈ univ.filter (· ∉ bad), (#(univ.filter fun y => H x y ≠ A x y) : ℝ)) ≤
      ((q ^ n : ℕ) : ℝ) * (2 * ((q - 1 : ℕ) : ℝ) * ((q ^ n : ℕ) : ℝ) * E) := by
    have h1 := Finset.sum_le_card_nsmul (univ.filter (· ∉ bad)) _
      (2 * ((q - 1 : ℕ) : ℝ) * ((q ^ n : ℕ) : ℝ) * E) fun x hx => hgood x (mem_filter.mp hx).2
    rw [nsmul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (card_filter_le _ _).trans_eq (by simp)) (by positivity))
  have hq2n : ((q ^ n : ℕ) : ℝ) * ((q ^ n : ℕ) : ℝ) = ((q ^ (2 * n) : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, ← pow_add, two_mul]
  have h4q : 4 * ((q - 1 : ℕ) : ℝ) ≤ ((4 * q : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 4 * (q - 1) ≤ 4 * q)
  rw [← hq2n]
  have h1 := mul_le_mul_of_nonneg_right hbad (Nat.cast_nonneg (α := ℝ) (q ^ n))
  have h2 := mul_le_mul_of_nonneg_right h4q
    (by positivity : 0 ≤ ((q ^ n : ℕ) : ℝ) * ((q ^ n : ℕ) : ℝ) * E)
  linarith

/-- **Small-bandwidth / subpolynomial-regime rigidity upper bound for Kronecker DFT matrices**
([AlmanWilliams2017], [DvirEdelman2019]): over any field `K`, for every integer `q ≥ 2` (prime or
composite), `0 < τ ≤ 1 / (5 * q * (q - 1))`, `⌈4 / τ⌉₊ ≤ n`, and `ζ ^ q = 1`, the Hamming-ball rank
cutoff `r = ∑ m ≤ (q - 1) * (⌊2 τ n⌋₊ + 1), C(n, m) * (q - 1) ^ m` satisfies the `q`-ary entropy
bound `r ≤ exp (n * qaryEntropy q (9 / 4 * (q - 1) * τ))` and
`(kroneckerDFTMatrix K q ζ n).rigidity r ≤ 4 * q * q ^ (2 * n) * exp (-τ² * n / (2 * q²))`.
For any fixed constant `τ > 0` this gives polynomial rank `N ^ {Θ(τ log (1 / τ))}` in `N = q ^ n`;
subpolynomial rank `N ^ {o(1)}` with nontrivial rigidity `< N ^ 2` arises by choosing
`τ = τ(n) → 0` with `ω(1 / √n) ≤ τ(n) ≤ o(1)`. -/
theorem rigidity_kroneckerDFTMatrix_subpoly_le (K : Type*) [Field K] {q n : ℕ} (hq : 2 ≤ q)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / (5 * (q : ℝ) * ((q - 1 : ℕ) : ℝ)))
    (hn : ⌈4 / τ⌉₊ ≤ n) (ζ : K) (hζ : ζ ^ q = 1) :
    let r := ∑ m ∈ range ((q - 1) * (⌊2 * τ * (n : ℝ)⌋₊ + 1) + 1), n.choose m * (q - 1) ^ m
    (r : ℝ) ≤ Real.exp ((n : ℝ) * Real.qaryEntropy q (9 / 4 * ((q - 1 : ℕ) : ℝ) * τ)) ∧
    (((kroneckerDFTMatrix K q ζ n).rigidity r : ℕ) : ℝ) ≤
      ((4 * q : ℕ) : ℝ) * ((q ^ (2 * n) : ℕ) : ℝ) *
        Real.exp (-(τ ^ 2) * (n : ℝ) / (2 * (q : ℝ) ^ 2)) := by
  classical
  dsimp only
  refine ⟨kroneckerDFT_subpoly_rank_le hq hτ0 hτ1 hn, ?_⟩
  have hq_pos : (0 : ℝ) < q := by cast_linarith
  have h4_le : (4 : ℝ) ≤ τ * (n : ℝ) := (div_le_iff₀' hτ0).mp (Nat.ceil_le.mp hn)
  have hn_pos : (0 : ℝ) < n := by nlinarith
  let k : Fin (q - 1) → ℕ := fun r => ⌊((mulModTotal q r : ℝ) / (q : ℝ) ^ 2 - τ) * (n : ℝ)⌋₊
  let t : Fin (q - 1) → ℕ := fun _ => ⌊2 * τ * (n : ℝ)⌋₊ + 2
  obtain ⟨A, hArank, hAon⟩ := exists_rank_le_kroneckerDFTMatrix_band K hq ζ hζ k t
  rw [show (∑ r : Fin (q - 1), (t r - 1)) = (q - 1) * (⌊2 * τ * (n : ℝ)⌋₊ + 1) by
    simp only [t, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; rfl] at hArank
  set γ : ℝ := τ / (2 * (q : ℝ))
  let bad : Finset (Fin n → Fin q) := univ.filter fun x =>
    ∃ a : Fin q, a.val ≠ 0 ∧ γ * (n : ℝ) < |(rowCount a x : ℝ) - (n : ℝ) / (q : ℝ)|
  have hbad_bound : (bad.card : ℝ) ≤
      2 * ((q - 1 : ℕ) : ℝ) * ((q ^ n : ℕ) : ℝ) *
        Real.exp (-(τ ^ 2) * (n : ℝ) / (2 * (q : ℝ) ^ 2)) := by
    have h := card_filter_abs_rowCount_sub_gt_le (n := n) (by omega : 1 ≤ q)
      (by exact_mod_cast hn_pos) (γ := γ) (by positivity)
    rwa [show -2 * (γ * (n : ℝ)) ^ 2 / (n : ℝ) = -(τ ^ 2) * (n : ℝ) / (2 * (q : ℝ) ^ 2) by
      dsimp only [γ]; field_simp [hq_pos.ne', hn_pos.ne']] at h
  have hgood_row : ∀ x : Fin n → Fin q, x ∉ bad →
      ((#(univ.filter fun y => kroneckerDFTMatrix K q ζ n x y ≠ A x y) : ℕ) : ℝ) ≤
        2 * ((q - 1 : ℕ) : ℝ) * ((q ^ n : ℕ) : ℝ) *
          Real.exp (-(τ ^ 2) * (n : ℝ) / (2 * (q : ℝ) ^ 2)) := fun x hx =>
    kroneckerDFT_subpoly_good_row_le hq hn_pos hτ0 ζ hAon fun a ha0 => by
      by_contra! hgt; exact hx (mem_filter.mpr ⟨mem_univ _, a, ha0, hgt⟩)
  exact (by exact_mod_cast Matrix.rigidity_le hArank : _ ≤ _).trans
    (kroneckerDFT_subpoly_total_diff_le (kroneckerDFTMatrix K q ζ n) A bad (by positivity)
      hbad_bound hgood_row)

end Cslib.ForMathlib.Matrix
end
