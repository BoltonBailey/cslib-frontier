/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Divergence.FisherHellinger
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpNegSqTable
import CslibFrontier.Probability.Divergence.FisherBrown
import CslibFrontier.Probability.Divergence.FisherMixture
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A kernel-checked Fisher information for a declared dither on a Gaussian floor

A dither with levels `D t = kₜ h` on a grid of step `h` and integer weights `aₜ` (probabilities
`aₜ / ∑ a`) is added to a Gaussian floor of variance `v`. Brown's identity
(`Cslib.Probability.fisherInformation_sum_gaussianPDFReal_le_sub`) bounds the Fisher information
of the noise density by `1 / v - M / v²` for any lower bound `M` on the integral of the MMSE density
`R` over a set. This file certifies such an `M` with exact natural-number arithmetic that the
kernel evaluates (`Cslib.Probability.DitherFisherCert.check`), and so a rational `J_cert` with
`J (f) ≤ J_cert` (`Cslib.Probability.DitherFisherCert.fisherInformation_le`).

**The cell bound.** On a cell `[i h, (i + 1) h]` every level `kₜ h` lies outside the open cell,
so `φₜ` lies between its values at distances `far = max |i - kₜ|, |i + 1 - kₜ|` and
`near = min …` grid steps, that is, between `c exp (-y far²)` and `c exp (-y near²)` with
`c = 1 / √(2π v)` and `y = h² / (2 v)`. Fixed-point tables of `exp (-y j²)`
(`Cslib.ForMathlib.Real.expNegSqLowerOk`, `Cslib.ForMathlib.Real.expNegSqUpperOk`) give natural
numbers `Lₜ` and `Uₜ` below and above
`2 ^ p` times these, and `Cslib.Probability.le_ditherResidual` turns them into
`R ≥ c h² (A Q - B²) / (W 2 ^ p F)` on the cell, with `A = ∑ aₜ Lₜ`, `B = ∑ aₜ Lₜ kₜ`,
`Q = ∑ aₜ Lₜ kₜ²`, `F = ∑ aₜ Uₜ` and `W = ∑ a`. Each cell costs one pass over the levels. The
check sums `⌊(A Q - B²) 2 ^ q / F⌋` over consecutive cells and compares
`1 / v - c_lo h³ S / (W 2 ^ (p + q) v²)` with `J_cert`, for a rational `c_lo ≤ 1 / √(2π v)`
(through `π < 3.1416`).

The trace bound `√(N a² J_cert) / 2` for `N` samples follows from the trace bound of
`Probability/Divergence/FisherMixture` for a dithered floor of known Fisher information
(`Cslib.Probability.DitherFisherCert.abs_measureReal_withDensity_prod_sub_le`).

The method is ours. The cell bounds and the use of Brown's identity are explained in issue #10769.

## Main definitions

* `Cslib.Probability.DitherFisherCert`: the certificate data.
* `Cslib.Probability.DitherFisherCert.check`: the kernel-evaluable check.
* `Cslib.Probability.DitherFisherCert.weight`, `Cslib.Probability.DitherFisherCert.offset`: the
  dither law it describes.
* `Cslib.Probability.DitherFisherCert.weight_def`, `Cslib.Probability.DitherFisherCert.offset_def`,
  `Cslib.Probability.DitherFisherCert.weight_nonneg`,
  `Cslib.Probability.DitherFisherCert.sum_weight`: the interface of the dither law, for clients
  that compose the bound with other results on dithered floors.

## Main results

* `Cslib.Probability.DitherFisherCert.fisherInformation_le`: `J (f) ≤ J_cert`.
* `Cslib.Probability.DitherFisherCert.abs_measureReal_withDensity_prod_sub_le`: every test on
  `N` dithered samples whose means differ by at most `|a|` has advantage at most
  `√(N a² J_cert) / 2`.
-/

public section

open MeasureTheory ProbabilityTheory Real Cslib.ForMathlib.Real Set
open scoped NNReal

namespace Cslib.Probability

/-- **Certificate data** for the Fisher information of a dither on a Gaussian floor. -/
structure DitherFisherCert where
  /-- The variance `v > 0` of the Gaussian floor. -/
  v : ℚ
  /-- The grid step `h > 0`. -/
  h : ℚ
  /-- The dither levels as pairs `(k, a)`: level `k h` with integer weight `a`. -/
  levels : List (ℕ × ℕ)
  /-- The fixed-point scale `p` of the tables (entries are about `2 ^ p exp (-y j²)`). -/
  scale : ℕ
  /-- The number of Taylor terms in the enclosure of `exp (-y)`. -/
  terms : ℕ
  /-- A lower bound on `2 ^ p exp (-y)`. -/
  rLow : ℕ
  /-- An upper bound on `2 ^ p exp (-y)`. -/
  rHigh : ℕ
  /-- Lower bounds on `2 ^ p exp (-y j²)`, `j = 0, 1, …`. -/
  lowTable : List ℕ
  /-- Upper bounds on `2 ^ p exp (-y j²)`, `j = 0, 1, …`. -/
  highTable : List ℕ
  /-- The precision `q` of the per-cell quotients. -/
  precision : ℕ
  /-- The first cell `[start h, (start + 1) h]`. -/
  start : ℕ
  /-- The number of cells. -/
  cells : ℕ
  /-- A lower bound `c_lo ≥ 0` on the Gaussian peak `1 / √(2π v)`. -/
  peak : ℚ
  /-- The certified bound on the Fisher information. -/
  bound : ℚ

namespace DitherFisherCert

variable (C : DitherFisherCert)

/-- The exponent step `y = h² / (2 v)`: the Gaussian at `j` grid steps from its mean is
`exp (-y j²)` times its peak. -/
@[expose] def y : ℚ := C.h ^ 2 / (2 * C.v)

/-- The number of grid steps from level `k` to the far end of cell `i`. -/
@[expose] def far (i k : ℕ) : ℕ := if k ≤ i then i + 1 - k else k - i

/-- The number of grid steps from level `k` to the near end of cell `i`. -/
@[expose] def near (i k : ℕ) : ℕ := if k ≤ i then i - k else k - i - 1

/-- The lower table at the far end. -/
@[expose] def low (i k : ℕ) : ℕ := C.lowTable.getD (far i k) 0

/-- The upper table at the near end. Past the table's end it reads the last entry: a smaller
index, so a larger entry, and still an upper bound since `exp (-y j²)` decreases in `j`. -/
@[expose] def high (i k : ℕ) : ℕ := C.highTable.getD (min (near i k) (C.highTable.length - 1)) 0

/-- The sums `(∑ a L, ∑ a L k, ∑ a L k², ∑ a U)` of cell `i` over a list of levels, in one
pass. -/
@[expose] def sums (i : ℕ) : List (ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ
  | [] => (0, 0, 0, 0)
  | (k, a) :: l =>
    match sums i l with
    | (A, B, Q, F) =>
      (A + a * C.low i k, B + a * C.low i k * k, Q + a * C.low i k * k * k, F + a * C.high i k)

/-- The certified value of cell `i`: `⌊(A Q - B²) 2 ^ q / F⌋`. -/
@[expose] def cellValue (i : ℕ) : ℕ :=
  match C.sums i C.levels with
  | (A, B, Q, F) => (A * Q - B * B) * 2 ^ C.precision / F

/-- The sum of the cell values of `n` cells from cell `i`. -/
@[expose] def total : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, n + 1 => C.cellValue i + total (i + 1) n

/-- The total weight `W = ∑ a`. -/
@[expose] def weightSum : ℕ := (C.levels.map Prod.snd).sum

/-- **The check.** The data are positive, both tables pass their checks, `c_lo ≤ 1 / √(2π v)`
through `π < 3.1416`, and `1 / v - c_lo h³ S / (W 2 ^ (p + q) v²) ≤ J_cert` for the cell total
`S`. -/
@[expose] def check : Bool :=
  decide (0 < C.v) && decide (0 < C.h) && decide (0 < C.weightSum) &&
    decide (C.highTable ≠ []) &&
    Cslib.ForMathlib.Real.expNegSqLowerOk C.scale C.terms C.rLow C.y C.lowTable &&
    Cslib.ForMathlib.Real.expNegSqUpperOk C.scale C.terms C.rHigh C.y C.highTable &&
    decide (0 ≤ C.peak) && decide (C.peak ^ 2 * 2 * (31416 / 10000) * C.v ≤ 1) &&
    decide (1 / C.v - C.peak * C.h ^ 3 * C.total C.start C.cells /
      (C.weightSum * 2 ^ (C.scale + C.precision) * C.v ^ 2) ≤ C.bound)

/-- The weight `aₜ / W` of level `t`. -/
noncomputable def weight (t : Fin C.levels.length) : ℝ := (C.levels[t].2 : ℝ) / C.weightSum

/-- The offset `kₜ h` of level `t`. -/
noncomputable def offset (t : Fin C.levels.length) : ℝ := (C.levels[t].1 : ℝ) * C.h

/-- The weight of level `t` unfolds to `aₜ / W`. -/
theorem weight_def (t : Fin C.levels.length) :
    C.weight t = (C.levels[t].2 : ℝ) / C.weightSum := by
  rw [weight]

/-- The offset of level `t` unfolds to `kₜ h`. -/
theorem offset_def (t : Fin C.levels.length) : C.offset t = (C.levels[t].1 : ℝ) * C.h := by
  rw [offset]

/-- The weights are nonnegative. -/
theorem weight_nonneg (t : Fin C.levels.length) : 0 ≤ C.weight t :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-! ### Bookkeeping -/

/-- `sums` computes the four list sums. -/
private theorem sums_eq (i : ℕ) : ∀ l : List (ℕ × ℕ), C.sums i l =
    ((l.map fun e => e.2 * C.low i e.1).sum, (l.map fun e => e.2 * C.low i e.1 * e.1).sum,
      (l.map fun e => e.2 * C.low i e.1 * e.1 * e.1).sum, (l.map fun e => e.2 * C.high i e.1).sum)
  | [] => rfl
  | (k, a) :: l => by
    simp only [sums, sums_eq i l, List.map_cons, List.sum_cons]
    ext <;> simp only <;> ring

/-- `total` is the sum of the cell values. -/
private theorem total_eq : ∀ i n, C.total i n = ∑ j ∈ Finset.range n, C.cellValue (i + j)
  | _, 0 => rfl
  | i, n + 1 => by
    rw [total, total_eq (i + 1) n, Finset.sum_range_succ', add_zero, add_comm]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j _ => by rw [add_assoc, add_comm 1 j])

/-! ### The Gaussian on a cell -/

/-- On cell `i`, the Gaussian of mean `k h` lies between its values at `far i k` and `near i k`
grid steps. -/
private theorem gaussianPDFReal_mem_cell {v : ℝ≥0} (hv : 0 < (v : ℝ)) {h : ℝ} (hh : 0 < h)
    {i k : ℕ} {x : ℝ} (hx : x ∈ Icc (i * h) ((i + 1) * h)) :
    (√(2 * π * v))⁻¹ * exp (-(h ^ 2 / (2 * v) * (far i k : ℝ) ^ 2)) ≤
        gaussianPDFReal (k * h) v x ∧
      gaussianPDFReal (k * h) v x ≤
        (√(2 * π * v))⁻¹ * exp (-(h ^ 2 / (2 * v) * (near i k : ℝ) ^ 2)) := by
  obtain ⟨hx1, hx2⟩ := hx
  have key : ((near i k : ℝ) * h) ^ 2 ≤ (x - k * h) ^ 2 ∧
      (x - k * h) ^ 2 ≤ ((far i k : ℝ) * h) ^ 2 := by
    unfold far near
    split_ifs with hk
    · push_cast [Nat.cast_sub hk, Nat.cast_sub (show k ≤ i + 1 by omega)]
      have h1 : 0 ≤ ((i : ℝ) - k) * h := mul_nonneg (by cast_linarith [hk]) hh.le
      have h2 : ((i : ℝ) - k) * h ≤ x - k * h := by nlinarith
      have h3 : x - k * h ≤ ((i : ℝ) + 1 - k) * h := by nlinarith
      exact ⟨pow_le_pow_left₀ h1 h2 2, pow_le_pow_left₀ (h1.trans h2) h3 2⟩
    · push_cast [Nat.cast_sub (show i ≤ k by omega), Nat.cast_sub (show 1 ≤ k - i by omega)]
      have h1 : 0 ≤ ((k : ℝ) - i - 1) * h :=
        mul_nonneg (by cast_linarith [(by omega : i + 1 ≤ k)]) hh.le
      have h2 : ((k : ℝ) - i - 1) * h ≤ k * h - x := by nlinarith
      have h3 : k * h - x ≤ ((k : ℝ) - i) * h := by nlinarith
      have e : (x - k * h) ^ 2 = (k * h - x) ^ 2 := by ring
      rw [e]
      exact ⟨pow_le_pow_left₀ h1 h2 2, pow_le_pow_left₀ (h1.trans h2) h3 2⟩
  have h2v : (0 : ℝ) < 2 * v := by positivity
  have e : gaussianPDFReal (k * h) v x = (√(2 * π * v))⁻¹ * exp (-(x - k * h) ^ 2 / (2 * v)) := by
    rw [gaussianPDFReal]
  have hc : (0 : ℝ) ≤ (√(2 * π * v))⁻¹ := by positivity
  rw [e, neg_div]
  constructor
  · refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) hc
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [key.2]) h2v.le
  · refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) hc
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [key.1]) h2v.le

/-! ### From the check to real bounds -/

variable {C}

/-- The facts the check establishes. -/
private theorem check_spec (hC : C.check = true) :
    0 < C.v ∧ 0 < C.h ∧ 0 < C.weightSum ∧ C.highTable ≠ [] ∧
      Cslib.ForMathlib.Real.expNegSqLowerOk C.scale C.terms C.rLow C.y C.lowTable = true ∧
      Cslib.ForMathlib.Real.expNegSqUpperOk C.scale C.terms C.rHigh C.y C.highTable = true ∧
      0 ≤ C.peak ∧ C.peak ^ 2 * 2 * (31416 / 10000) * C.v ≤ 1 ∧
      1 / C.v - C.peak * C.h ^ 3 * C.total C.start C.cells /
        (C.weightSum * 2 ^ (C.scale + C.precision) * C.v ^ 2) ≤ C.bound := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hC
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- A list sum of natural numbers, cast to `ℝ`, is the sum over the positions of the list. -/
private theorem cast_sum_map (g : ℕ × ℕ → ℕ) (l : List (ℕ × ℕ)) :
    (((l.map g).sum : ℕ) : ℝ) = ∑ t : Fin l.length, (g l[t] : ℝ) := by
  rw [Nat.cast_list_sum, List.map_map, ← Fin.sum_univ_fun_getElem]
  rfl

/-- If the check passes, the weights sum to `1`. -/
theorem sum_weight (hC : C.check = true) : ∑ t, C.weight t = 1 := by
  simp only [weight, ← Finset.sum_div]
  rw [← cast_sum_map Prod.snd, ← weightSum,
    div_self (by exact_mod_cast (check_spec hC).2.2.1.ne')]

/-- If the check passes, the variance and the grid step are positive. -/
private theorem pos_of_check (hC : C.check = true) {v : ℝ≥0} (hv : (v : ℝ) = C.v) :
    (0 : ℝ) < v ∧ v ≠ 0 ∧ (0 : ℝ) < C.h := by
  obtain ⟨hv0, hh0, -⟩ := check_spec hC
  have hvr : (0 : ℝ) < v := by
    rw [hv]
    exact_mod_cast hv0
  exact ⟨hvr, fun h => by simp [h] at hvr, by exact_mod_cast hh0⟩

/-- `y = h² / (2 v)` in `ℝ`. -/
private theorem y_cast : ((C.y : ℚ) : ℝ) = (C.h : ℝ) ^ 2 / (2 * (C.v : ℝ)) := by
  simp [y]

/-- The lower table at the far end bounds `2 ^ p exp (-y far²)` from below. -/
private theorem low_le (hC : C.check = true) (i k : ℕ) :
    (C.low i k : ℝ) ≤
      2 ^ C.scale * exp (-((C.h : ℝ) ^ 2 / (2 * (C.v : ℝ)) * (far i k : ℝ) ^ 2)) := by
  rw [← y_cast]
  exact getD_le_of_expNegSqLowerOk (check_spec hC).2.2.2.2.1 _

/-- The upper table at the near end bounds `2 ^ p exp (-y near²)` from above. -/
private theorem le_high (hC : C.check = true) (i k : ℕ) :
    2 ^ C.scale * exp (-((C.h : ℝ) ^ 2 / (2 * (C.v : ℝ)) * (near i k : ℝ) ^ 2)) ≤
      (C.high i k : ℝ) := by
  obtain ⟨hv, -, -, hne, -, hup, -⟩ := check_spec hC
  have hlen : 0 < C.highTable.length := List.length_pos_iff.2 hne
  have hj : min (near i k) (C.highTable.length - 1) < C.highTable.length := by omega
  have hy : (0 : ℝ) ≤ (C.h : ℝ) ^ 2 / (2 * (C.v : ℝ)) := by
    have : (0 : ℝ) < C.v := by exact_mod_cast hv
    positivity
  refine le_trans ?_ (y_cast (C := C) ▸ le_getD_of_expNegSqUpperOk hup hj)
  gcongr
  exact_mod_cast min_le_left _ _

/-! ### The bound on one cell -/

/-- A sum over the levels of a cast natural number times a constant is the cast list sum times
the constant. -/
private theorem cast_sum_map_mul (g : ℕ × ℕ → ℕ) (f : Fin C.levels.length → ℝ) (K : ℝ)
    (hf : ∀ t, f t = (g C.levels[t] : ℝ) * K) :
    ∑ t, f t = (((C.levels.map g).sum : ℕ) : ℝ) * K := by
  rw [cast_sum_map, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => hf t

/-- The cell value is at most `(A Q - B²) 2 ^ q / F`. The check subtracts in `ℕ`, which is exact
because `B² ≤ A Q` (Cauchy–Schwarz). -/
private theorem cellValue_le_div (i : ℕ) :
    (C.cellValue i : ℝ) ≤
      ((((C.levels.map fun e => e.2 * C.low i e.1).sum : ℕ) : ℝ) *
          ((C.levels.map fun e => e.2 * C.low i e.1 * e.1 * e.1).sum : ℕ) -
        (((C.levels.map fun e => e.2 * C.low i e.1 * e.1).sum : ℕ) : ℝ) ^ 2) *
        2 ^ C.precision / ((C.levels.map fun e => e.2 * C.high i e.1).sum : ℕ) := by
  set A := (C.levels.map fun e => e.2 * C.low i e.1).sum
  set B := (C.levels.map fun e => e.2 * C.low i e.1 * e.1).sum
  set Q := (C.levels.map fun e => e.2 * C.low i e.1 * e.1 * e.1).sum
  set F := (C.levels.map fun e => e.2 * C.high i e.1).sum
  have hCSn : B * B ≤ A * Q := by
    rw [← sq]
    simp only [A, B, Q, ← Fin.sum_univ_fun_getElem]
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => Nat.zero_le _)
      (fun _ _ => Nat.zero_le _) fun _ _ => le_of_eq (by ring)
  have e : C.cellValue i = (A * Q - B * B) * 2 ^ C.precision / F := by
    simp only [cellValue, sums_eq]
    rfl
  rw [e]
  refine Nat.cast_div_le.trans (le_of_eq ?_)
  push_cast [Nat.cast_sub hCSn]
  ring

/-- The weighted sums of `Cslib.Probability.le_ditherResidual` for the table values of cell `i`,
scaled by `2 ^ p`, are the list sums of the check divided by `W 2 ^ p`. -/
private theorem sum_weight_mul_table (i : ℕ) (hW : (0 : ℝ) < C.weightSum) :
    ∑ t, C.weight t * (C.low i C.levels[t].1 / 2 ^ C.scale : ℝ) =
        ((C.levels.map fun e => e.2 * C.low i e.1).sum : ℕ) *
          (1 / (C.weightSum * 2 ^ C.scale)) ∧
      ∑ t, C.weight t * (C.low i C.levels[t].1 / 2 ^ C.scale : ℝ) * C.offset t =
        ((C.levels.map fun e => e.2 * C.low i e.1 * e.1).sum : ℕ) *
          (C.h / (C.weightSum * 2 ^ C.scale)) ∧
      ∑ t, C.weight t * (C.low i C.levels[t].1 / 2 ^ C.scale : ℝ) * C.offset t ^ 2 =
        ((C.levels.map fun e => e.2 * C.low i e.1 * e.1 * e.1).sum : ℕ) *
          (C.h ^ 2 / (C.weightSum * 2 ^ C.scale)) ∧
      ∑ t, C.weight t * (C.high i C.levels[t].1 / 2 ^ C.scale : ℝ) =
        ((C.levels.map fun e => e.2 * C.high i e.1).sum : ℕ) *
          (1 / (C.weightSum * 2 ^ C.scale)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine cast_sum_map_mul _ _ _ fun t => ?_ <;>
    simp only [weight, offset] <;> push_cast <;> field_simp

/-- **One cell.** On `[i h, (i + 1) h]`, the MMSE density is at least
`h² ⌊(A Q - B²) 2 ^ q / F⌋ / (W 2 ^ p 2 ^ q)` times the Gaussian peak. -/
private theorem cellValue_le (hC : C.check = true) {v : ℝ≥0} (hv : (v : ℝ) = C.v) (i : ℕ) {x : ℝ}
    (hx : x ∈ Icc ((i : ℝ) * C.h) ((i + 1) * C.h)) :
    (√(2 * π * v))⁻¹ * (C.h : ℝ) ^ 2 * C.cellValue i /
        (C.weightSum * 2 ^ C.scale * 2 ^ C.precision) ≤
      ditherResidual C.weight C.offset v x := by
  obtain ⟨hvr, hv', hh⟩ := pos_of_check hC hv
  have hw0 : ∑ t, C.weight t ≠ 0 := by simp [sum_weight hC]
  have hWr : (0 : ℝ) < C.weightSum := by exact_mod_cast (check_spec hC).2.2.1
  obtain ⟨hA, hB, hQ, hF⟩ := C.sum_weight_mul_table i hWr
  set c := (√(2 * π * v))⁻¹ with hc_def
  have hc : 0 < c := by positivity
  set P : ℝ := 2 ^ C.scale
  have hP : 0 < P := by positivity
  have hcell (t : Fin C.levels.length) := gaussianPDFReal_mem_cell (k := C.levels[t].1) hvr hh hx
  have hlo (t : Fin C.levels.length) :
      c * (C.low i C.levels[t].1 / P) ≤ gaussianPDFReal (C.offset t) v x := by
    refine le_trans ?_ (hcell t).1
    gcongr
    rw [div_le_iff₀' hP, hv]
    exact low_le hC i _
  have hhi (t : Fin C.levels.length) :
      gaussianPDFReal (C.offset t) v x ≤ c * (C.high i C.levels[t].1 / P) := by
    refine (hcell t).2.trans ?_
    gcongr
    rw [le_div_iff₀' hP, hv]
    exact le_high hC i _
  have hR := le_ditherResidual C.weight_nonneg hw0 hv' hc
    (fun t => div_nonneg (Nat.cast_nonneg _) hP.le) hlo hhi
  set A := (C.levels.map fun e => e.2 * C.low i e.1).sum
  set B := (C.levels.map fun e => e.2 * C.low i e.1 * e.1).sum
  set Q := (C.levels.map fun e => e.2 * C.low i e.1 * e.1 * e.1).sum
  set F := (C.levels.map fun e => e.2 * C.high i e.1).sum
  have hU : 0 < ∑ t, C.weight t * (C.high i C.levels[t].1 / P) := by
    have h1 := sum_gaussianPDFReal_pos (D := C.offset) C.weight_nonneg hw0 hv' x
    refine pos_of_mul_pos_right (h1.trans_le ?_) hc.le
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => by nlinarith [C.weight_nonneg t, hhi t]
  have hFpos : (0 : ℝ) < F := by
    rw [hF] at hU
    exact pos_of_mul_pos_left hU (by positivity)
  have hV := cellValue_le_div (C := C) i
  rw [hA, hB, hQ, hF] at hR
  refine le_trans ?_ hR
  have hq : (0 : ℝ) < 2 ^ C.precision := by positivity
  calc c * (C.h : ℝ) ^ 2 * C.cellValue i / (C.weightSum * P * 2 ^ C.precision)
      ≤ c * (C.h : ℝ) ^ 2 * (((A : ℝ) * Q - B ^ 2) * 2 ^ C.precision / F) /
          (C.weightSum * P * 2 ^ C.precision) := by gcongr
    _ = _ := by field_simp

/-! ### The integral and the Fisher information -/

/-- **All cells.** The integral of the MMSE density over the cells is at least
`h³ S / (W 2 ^ p 2 ^ q)` times the Gaussian peak, with `S` the cell total. -/
private theorem le_setIntegral (hC : C.check = true) {v : ℝ≥0} (hv : (v : ℝ) = C.v) :
    (√(2 * π * v))⁻¹ * (C.h : ℝ) ^ 3 * C.total C.start C.cells /
        (C.weightSum * 2 ^ C.scale * 2 ^ C.precision) ≤
      ∫ x in Ioc ((C.start : ℝ) * C.h) (((C.start + C.cells : ℕ) : ℝ) * C.h),
        ditherResidual C.weight C.offset v x := by
  obtain ⟨-, hv', hh⟩ := pos_of_check hC hv
  have hint := (integrable_ditherResidual (D := C.offset) C.weight_nonneg hv')
  set a : ℕ → ℝ := fun j => ((C.start + j : ℕ) : ℝ) * C.h
  rw [← intervalIntegral.integral_of_le (by
    gcongr
    omega)]
  have e0 : (C.start : ℝ) * C.h = a 0 := by simp [a]
  rw [e0, ← intervalIntegral.sum_integral_adjacent_intervals fun j _ => hint.intervalIntegrable,
    total_eq, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  have hab : a j ≤ a (j + 1) := by
    simp only [a]
    gcongr
    omega
  have hstep : a (j + 1) - a j = C.h := by
    simp only [a]
    push_cast
    ring
  refine le_trans (le_of_eq ?_) (intervalIntegral.integral_mono_on hab intervalIntegrable_const
    hint.intervalIntegrable fun x hx => cellValue_le hC hv (C.start + j) ?_)
  · rw [intervalIntegral.integral_const, hstep, smul_eq_mul]
    ring
  · simpa [a, add_mul, add_assoc] using hx

/-- **The certified Fisher information.** If the check passes, the noise density
`f = ∑ t, (aₜ / W) φ(· - kₜ h)` of the dither on a Gaussian floor of variance `v = C.v` has
`J (f) ≤ C.bound`. -/
theorem fisherInformation_le (hC : C.check = true) {v : ℝ≥0} (hv : (v : ℝ) = C.v) :
    fisherInformation (fun x => ∑ t, C.weight t * gaussianPDFReal (C.offset t) v x) ≤
      C.bound := by
  obtain ⟨-, -, -, -, -, -, hp0, hp, hb⟩ := check_spec hC
  obtain ⟨hvr, hv', hh⟩ := pos_of_check hC hv
  refine (fisherInformation_sum_gaussianPDFReal_le_sub C.weight_nonneg (sum_weight hC) hv'
    (le_setIntegral hC hv)).trans ?_
  have hpeak : (C.peak : ℝ) ≤ (√(2 * π * v))⁻¹ := by
    have hp0' : (0 : ℝ) ≤ C.peak := by exact_mod_cast hp0
    have hp' : (C.peak : ℝ) ^ 2 * 2 * (31416 / 10000) * C.v ≤ 1 := by
      have h := (Rat.cast_le (K := ℝ)).mpr hp
      push_cast at h
      exact h
    have hpi : π < 31416 / 10000 := by
      have := pi_lt_d4
      norm_num at this ⊢
      linarith
    have hs : 0 < √(2 * π * v) := by positivity
    rw [inv_eq_one_div, le_div_iff₀ hs]
    have hsq : ((C.peak : ℝ) * √(2 * π * v)) ^ 2 ≤ 1 := by
      rw [mul_pow, sq_sqrt (by positivity), hv]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (C.peak : ℝ)) (hv ▸ hvr.le))
        (sub_nonneg.2 hpi.le)]
    exact (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 hsq
  have hb' : (1 : ℝ) / C.v - C.peak * C.h ^ 3 * C.total C.start C.cells /
      (C.weightSum * 2 ^ (C.scale + C.precision) * C.v ^ 2) ≤ C.bound := by exact_mod_cast hb
  rw [← hv] at hb'
  refine le_trans ?_ hb'
  rw [one_div, pow_add]
  rw [sub_le_sub_iff_left]
  calc (C.peak : ℝ) * C.h ^ 3 * C.total C.start C.cells /
        (C.weightSum * (2 ^ C.scale * 2 ^ C.precision) * v ^ 2)
      = C.peak * ((C.h : ℝ) ^ 3 * C.total C.start C.cells /
          (C.weightSum * 2 ^ C.scale * 2 ^ C.precision)) / v ^ 2 := by ring
    _ ≤ (√(2 * π * v))⁻¹ * ((C.h : ℝ) ^ 3 * C.total C.start C.cells /
          (C.weightSum * 2 ^ C.scale * 2 ^ C.precision)) / v ^ 2 := by gcongr
    _ = _ := by ring

/-- **The trace bound.** If the check passes, then for `N` samples `xᵢ = mᵢ + D + zᵢ`, with the
dither level drawn independently for each sample with probabilities `aₜ / W` and a Gaussian floor
of variance `v = C.v`, all independent, and means differing by at most `|a|` per sample, every
measurable test has advantage at most `√(N a² J_cert) / 2`. -/
theorem abs_measureReal_withDensity_prod_sub_le (hC : C.check = true) {v : ℝ≥0}
    (hv : (v : ℝ) = C.v) {N : ℕ} {m₀ m₁ : Fin N → ℝ} {a : ℝ}
    (hs : ∀ i, (m₀ i - m₁ i) ^ 2 ≤ a ^ 2) {A : Set (Fin N → ℝ)} (hA : MeasurableSet A) :
    |(volume.withDensity fun x => ENNReal.ofReal
          (∏ i, ∑ t, C.weight t * gaussianPDFReal (C.offset t) v (x i - m₀ i))).real A -
        (volume.withDensity fun x => ENNReal.ofReal
          (∏ i, ∑ t, C.weight t * gaussianPDFReal (C.offset t) v (x i - m₁ i))).real A| ≤
      √(N * a ^ 2 * C.bound) / 2 := by
  have hJ := fisherInformation_le hC hv
  refine (abs_measureReal_withDensity_prod_sum_gaussianPDFReal_sub_le_of_le
    C.weight_nonneg (sum_weight hC) (pos_of_check hC hv).2.1 hJ m₀ m₁ hA).trans ?_
  have hB : (0 : ℝ) ≤ C.bound := (fisherInformation_nonneg _).trans hJ
  refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) zero_le_two
  calc (C.bound : ℝ) * ∑ i, (m₀ i - m₁ i) ^ 2 ≤ C.bound * ∑ _i : Fin N, a ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hs i) hB
    _ = N * a ^ 2 * C.bound := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end DitherFisherCert

/-! ### A four-level dither

The dither takes the levels `0, σ, 2σ, 3σ` with probability `1/4` each, on a Gaussian floor of
variance `σ² = 1`. The certificate uses the grid `h = σ / 32`, tables of `2 ^ 64 exp (-j² / 2048)`
out to `6σ`, and 480 cells (the levels sit at grid indices `192, 224, 256, 288`, shifted so that
every index is a natural number; a shift does not change the Fisher information, but the bound
is stated for the shifted levels). It certifies `J ≤ 123/250 = 0.492` against a numerical value of
about `0.470`, where the Gaussian floor alone has `J = 1`. With `100` samples whose means differ
by at most `1/10`, every test has advantage at most `0.36`, against `0.5` for the floor alone. -/

private def fourLevels : DitherFisherCert where
  v := 1
  h := 1 / 32
  levels :=
    [(192, 1), (224, 1), (256, 1), (288, 1)]
  scale := 64
  terms := 8
  rLow := 18437739073120195921
  rHigh := 18437739073120195922
  lowTable :=
    [18446744073709551616, 18437739073120195921, 18410750438167364677, 18365857140667721872,
     18303190372430456777, 18222932906495498102, 18125318208971532142, 18010629307514100214,
     17879197424118840450, 17731400381472817780, 17567660793594453966, 17388444052887279731,
     17194256127023017947, 16985641180244903684, 16763179034733388857, 16527482488595491503,
     16279194507819420709, 16018985310172544814, 15747549359509537414, 15465602289296376640,
     15173877774344014890, 14873124369783675151, 14564102336206002228, 14247580469632231804,
     13924332954591997730, 13595136258055494205, 13260766081314726376, 12921994386137867526,
     12579586510641594427, 12234298389348829976, 11886873890834426608, 11538042285220393637,
     11188515852577165246, 10838987642030285344, 10490129390075079497, 10142589605277752719,
     9796991825202155268, 9453933050059230330, 9113982356242584854, 8777679691599935978,
     8445534853007046487, 8118026645568183637, 7795602221574387807, 7478676596216382129,
     7167632335980382923, 6862819414659057929, 6564555230992147126, 6273124781116556658,
     5988780978257821466, 5711745111436483486, 5442207434395954003, 5180327875483675581,
     4926236858834808692, 4680036226916303292, 4441800254287313427, 4211576742316942405,
     3989388184569030889, 3775232992612246884, 3569086772137666501, 3370903639460418531,
     3180617568741461821, 2998143760584493294, 2823380023035408338, 2656208156431533010,
     2496495334008788752, 2344095470670766331, 2198850572848137123, 2060592062923769608,
     1929142072262351016, 1804314697457446856, 1685917214988224970, 1573751250057280612,
     1467613895955209865, 1367298780862236018, 1272597079548127447, 1183298467965088874,
     1099192019240908752, 1020067040068474104, 945713846950314548, 875924482191024136,
     810493369934560684, 749217912916266142, 691899030940102510, 638341642399536831,
     588355090435562221, 541753515567657436, 498356176843508661, 457987723731756303,
     420478421129839564, 385664329977357661, 353387446055597436, 323495799617496462,
     295843518530949420, 270290857633754187, 246704196992437541, 224956011731552602,
     204924816056681178, 186495084035188847, 169557149625638328, 154007088361504222,
     139746582999237077, 126682775336521889, 114728106295415417, 103800146248492945,
     93821417445660017, 84719210276260001, 76425394976801571, 68876230270201067,
     62012170298933817, 55777671092856794, 50120997693535055, 44994032941402104,
     40352088820632409, 36153721149725797, 32360548303926682, 28937074559064608,
     25850518555461160, 23070647295378505, 20569616008191850, 18321814144091667,
     16303717689642725, 14493747936874395, 12872136781633078, 11420798576535673,
     10123208518831585, 8964287513590456, 7930293417641157, 7008718539334265, 6188193243211687,
     5458395486760597, 4809966098316643, 4234429590574043, 3724120292769745, 3272113576151498,
     2872161941538279, 2518635734367413, 2206468251337567, 1931105003353856, 1688456901726551,
     1474857138247857, 1287021534665477, 1122012142995203, 977203884890129, 850254025748269,
     739074287244827, 641805410385374, 556793989870728, 482571409435306, 417834716772474,
     361429285609130, 312333121364524, 269642675562741, 232560042711349, 200381421666441,
     172486731540621, 148330279946797, 127432388784868, 109371889854548, 93779409304754,
     80331366302190, 68744617316810, 58771683081319, 50196500590129, 42830647467315,
     36509990662216, 31091715736157, 26451696996600, 22482172429018, 19089690785932,
     16193301331320, 13722959621782, 11618125348293, 9826530678870, 8303099747674, 7009001944222,
     5910823481350, 4979843375839, 4191401473920, 3524347507612, 2960561388578, 2484536045005,
     2083015094258, 1744678529508, 1459870391238, 1220363103038, 1019153783200, 850288406658,
     708710192468, 590129036479, 490909202777, 407972836051, 338717165008, 280943538595]
  highTable :=
    [18446744073709551616, 18437739073120195922, 18410750438167364682, 18365857140667721883,
     18303190372430456796, 18222932906495498131, 18125318208971532183, 18010629307514100268,
     17879197424118840519, 17731400381472817866, 17567660793594454070, 17388444052887279855,
     17194256127023018092, 16985641180244903852, 16763179034733389049, 16527482488595491719,
     16279194507819420950, 16018985310172545081, 15747549359509537707, 15465602289296376960,
     15173877774344015238, 14873124369783675526, 14564102336206002630, 14247580469632232233,
     13924332954591998186, 13595136258055494688, 13260766081314726885, 12921994386137868060,
     12579586510641594985, 12234298389348830558, 11886873890834427213, 11538042285220394263,
     11188515852577165892, 10838987642030286009, 10490129390075080179, 10142589605277753418,
     9796991825202155982, 9453933050059231057, 9113982356242585593, 8777679691599936727,
     8445534853007047245, 8118026645568184402, 7795602221574388578, 7478676596216382904,
     7167632335980383701, 6862819414659058708, 6564555230992147904, 6273124781116557434,
     5988780978257822239, 5711745111436484254, 5442207434395954765, 5180327875483676336,
     4926236858834809438, 4680036226916304029, 4441800254287314153, 4211576742316943120,
     3989388184569031591, 3775232992612247573, 3569086772137667176, 3370903639460419191,
     3180617568741462465, 2998143760584493922, 2823380023035408949, 2656208156431533604,
     2496495334008789328, 2344095470670766889, 2198850572848137663, 2060592062923770130,
     1929142072262351520, 1804314697457447342, 1685917214988225438, 1573751250057281062,
     1467613895955210297, 1367298780862236432, 1272597079548127844, 1183298467965089254,
     1099192019240909115, 1020067040068474450, 945713846950314878, 875924482191024451,
     810493369934560983, 749217912916266426, 691899030940102779, 638341642399537086,
     588355090435562463, 541753515567657665, 498356176843508877, 457987723731756506,
     420478421129839755, 385664329977357841, 353387446055597605, 323495799617496621,
     295843518530949570, 270290857633754328, 246704196992437674, 224956011731552726,
     204924816056681294, 186495084035188955, 169557149625638429, 154007088361504317,
     139746582999237166, 126682775336521972, 114728106295415495, 103800146248493018,
     93821417445660085, 84719210276260064, 76425394976801629, 68876230270201122,
     62012170298933868, 55777671092856842, 50120997693535100, 44994032941402146,
     40352088820632448, 36153721149725834, 32360548303926716, 28937074559064640,
     25850518555461190, 23070647295378533, 20569616008191876, 18321814144091692,
     16303717689642749, 14493747936874417, 12872136781633099, 11420798576535693,
     10123208518831604, 8964287513590474, 7930293417641174, 7008718539334281, 6188193243211702,
     5458395486760612, 4809966098316658, 4234429590574057, 3724120292769758, 3272113576151511,
     2872161941538292, 2518635734367425, 2206468251337579, 1931105003353867, 1688456901726561,
     1474857138247867, 1287021534665486, 1122012142995212, 977203884890138, 850254025748278,
     739074287244836, 641805410385382, 556793989870736, 482571409435314, 417834716772482,
     361429285609138, 312333121364532, 269642675562749, 232560042711357, 200381421666448,
     172486731540628, 148330279946804, 127432388784875, 109371889854555, 93779409304761,
     80331366302197, 68744617316817, 58771683081326, 50196500590135, 42830647467321,
     36509990662222, 31091715736163, 26451696996606, 22482172429024, 19089690785938,
     16193301331326, 13722959621788, 11618125348299, 9826530678876, 8303099747680, 7009001944228,
     5910823481356, 4979843375845, 4191401473926, 3524347507618, 2960561388584, 2484536045011,
     2083015094264, 1744678529514, 1459870391244, 1220363103044, 1019153783206, 850288406664,
     708710192474, 590129036485, 490909202783, 407972836057, 338717165014, 280943538601]
  precision := 32
  start := 0
  cells := 480
  peak := 398941 / 1000000
  bound := 123 / 250

/-- The four-level certificate passes the kernel check. -/
private theorem fourLevels_check : fourLevels.check = true := by
  decide +kernel

/-- The four levels have weight `1/4` each. -/
private example (t : Fin fourLevels.levels.length) : fourLevels.weight t = 1 / 4 := by
  rw [DitherFisherCert.weight_def]
  fin_cases t <;> norm_num [fourLevels, DitherFisherCert.weightSum]

/-- The lowest level sits at `192 / 32 = 6` standard deviations. -/
private example : fourLevels.offset ⟨0, by decide⟩ = 6 := by
  rw [DitherFisherCert.offset_def]
  norm_num [fourLevels]

/-- A bound below the certified value is rejected. -/
private example : { fourLevels with bound := 49 / 100 }.check = false := by
  decide +kernel

/-- The four-level dither on the unit floor has Fisher information at most `0.492`. -/
private example : fisherInformation (fun x => ∑ t, fourLevels.weight t *
    gaussianPDFReal (fourLevels.offset t) 1 x) ≤ 123 / 250 := by
  have h := DitherFisherCert.fisherInformation_le fourLevels_check (v := 1)
    (by simp [show fourLevels.v = 1 from rfl])
  rwa [show fourLevels.bound = 123 / 250 from rfl, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_ofNat] at h

/-- The numbers: `100` samples, means differing by at most `1/10`, advantage at most `0.36`. -/
private example {m₀ m₁ : Fin 100 → ℝ} (hs : ∀ i, (m₀ i - m₁ i) ^ 2 ≤ (1 / 10) ^ 2)
    {A : Set (Fin 100 → ℝ)} (hA : MeasurableSet A) :
    |(volume.withDensity fun x => ENNReal.ofReal (∏ i, ∑ t, fourLevels.weight t *
          gaussianPDFReal (fourLevels.offset t) 1 (x i - m₀ i))).real A -
        (volume.withDensity fun x => ENNReal.ofReal (∏ i, ∑ t, fourLevels.weight t *
          gaussianPDFReal (fourLevels.offset t) 1 (x i - m₁ i))).real A| ≤ 36 / 100 := by
  refine (DitherFisherCert.abs_measureReal_withDensity_prod_sub_le fourLevels_check (v := 1)
    (by simp [show fourLevels.v = 1 from rfl]) hs hA).trans ?_
  have h : √(((100 : ℕ) : ℝ) * (1 / 10) ^ 2 * ((fourLevels.bound : ℚ) : ℝ)) ≤ 72 / 100 := by
    rw [show fourLevels.bound = 123 / 250 from rfl, Real.sqrt_le_left (by norm_num)]
    norm_num
  linarith

end Cslib.Probability
