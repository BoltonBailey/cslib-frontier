/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.RectangularMM
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.CoordinateTransform
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.DenseRect
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.MaskTable
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.QueryDigits
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.SplitDigits
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# Pure signed-integer model for rectangular butterfly matrix multiplication

Pure integer and combinatorial model underlying the Word-RAM rectangular matrix multiplication
butterfly. This module connects the tensor-rank block sizing (`Cslib.Tensor.rectMMBlockSize`,
`Cslib.Tensor.rectLevelFor`) with the shared Schönhage flat-digit tables (`Schonhage.DenseRect`,
`Schonhage.BandDigits`, `Schonhage.QueryDigits`, `Schonhage.MaskTable`) and the
least-significant-first Kronecker butterfly (`Schonhage.CoordinateTransform.lsbStages`).

No machine model or instruction-counting semantics appear here; the Word-RAM implementation and
execution certificates live in the stacked follow-up layer.

## Main definitions

* `rectButterflyTime`: explicit instruction envelope for `10 * k` Kronecker butterfly stages.
* `SplitAcc`, `SplitDelta`, `SplitSpec`, `split7`, `split10`: unified iterative digit-splitting
  accumulator shared by radix-7 packing and radix-10 unpacking.
* `matOfFin`: zero-padded total `ℕ → ℕ → ℤ` view of a finite `Fin n → Fin d → ℤ` matrix.

## Main results

* `rectButterflyTime_le_n_sq_log_sq`: explicit `O(N ^ 2 * (log₂ N + 1) ^ 2)` instruction envelope
  at `level = rectLevelFor n`.
* `phiStep_formula`, `psiStep_formula`, `chiStep_formula`: exact unrolled integer slice formulas
  matching `DenseRect.phiCoeff`, `DenseRect.psiCoeff`, and `DenseRect.chiCoeff`.
* `phiCoeff_rowL1`, `psiCoeff_rowL1`, `chiCoeff_rowL1`: row-`ℓ₁` bounds for `phiCoeff`, `psiCoeff`,
  and `chiCoeff`.
* `decode_split7_eq_parts`, `decode_split10_props`, `pack_decode_split10`, `decode_split10_pack`:
  unified digit-splitting invariants agreeing with `BandDigits.parts` and forming a two-sided
  inverse with `QueryDigits.pack`.
* `bandValue_matOfFin_natAbs_le`, `bandValue_eq_of_decode_split7`: packing magnitude and lookup
  bridges for `BandDigits.bandValue`.
* `pureButterfly_eq_matmul`: exact signed-integer rectangular matrix multiplication identity for
  `CoordinateTransform.lsbStages` derived from `DenseRect.decodeBandC_single_eq_mul`.

## References

* Original integer-model bridge between [A. Schönhage, *Partial and total matrix
  multiplication*][Schonhage1981] and the shared `Schonhage.DenseRect` / `CoordinateTransform`
  infrastructure ([AlmanWilliams2026, Section 2]).
-/

public section

namespace Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly

open Finset Cslib.Tensor
open Cslib.Algorithms.MatrixMultiplication
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.MatrixMultiplication.Schonhage.MaskTable
  (population population_zero population_succ population_le prefixCount)
open Cslib.Algorithms.MatrixMultiplication.Schonhage.CoordinateTransform
  (lsbStages lsbStages_spec lsbStages_full)
open Cslib.Algorithms.MatrixMultiplication.Schonhage.DenseRect
  (phiCoeff psiCoeff chiCoeff radixTransform encodeBandA encodeBandB decodeBandC)

/-! ### Instruction-count envelope -/

/-- Exact instruction allowance for `10 * k` radix-`7→10` and `10→10` Kronecker stages. -/
@[expose] def rectButterflyTime (n k : ℕ) : ℕ :=
  1840 * (10 * k + 1) * 10 ^ (10 * k) + 64 * n ^ 2 + 256

private theorem bandSize_ten_mul (k : ℕ) : bandSize (10 * k) k = rectMMBlockSize k := by
  simp only [bandSize, K0, DenseRect.N0_ten_mul, rectMMBlockSize]
  rfl

/-- Explicit `O(N ^ 2 * (log₂ N + 1) ^ 2)` instruction bound for `rectButterflyTime` at
`level = rectLevelFor n`. -/
theorem rectButterflyTime_le_n_sq_log_sq {n : ℕ} (hn : 1 ≤ n) :
    rectButterflyTime n (rectLevelFor n) ≤ 4 * 10 ^ 16 * n ^ 2 * (Nat.log 2 n + 1) ^ 2 := by
  unfold rectButterflyTime
  set k := rectLevelFor n
  set L := Nat.log 2 n + 1
  have hk : k ≤ L := (rectLevelFor_le_log n).trans (by omega)
  have hmain := Nat.mul_le_mul (by omega : 1840 * (10 * k + 1) ≤ 1840 * (11 * L))
    ((ten_pow_le_rectMMBlockSize_sq k).trans (Nat.mul_le_mul (by omega : 40 * k + 4 ≤ 44 * L)
      (Nat.pow_le_pow_left (rectMMBlockSize_rectLevelFor_le hn) 2)))
  have h1 : 1 ≤ n ^ 2 := Nat.pow_pos hn
  have h2 : 320 * n ^ 2 ≤ 320 * (n ^ 2 * L ^ 2) := by
    rw [← mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  have hring : 1840 * (11 * L) * (44 * L * (2 * 10 ^ 5 * n) ^ 2) =
      356224 * 10 ^ 11 * (n ^ 2 * L ^ 2) := by ring
  rw [mul_assoc (4 * 10 ^ 16)]
  omega

/-! ### Unrolled butterfly slice formulas and row-`ℓ₁` norms for `DenseRect` tables -/

/-- Exact unrolled left `7 → 10` slice formula for `DenseRect.phiCoeff`. -/
theorem phiStep_formula (v : ℕ → ℤ) (t : Fin 10) :
    ∑ d ∈ range 7, phiCoeff t.val d * v d =
      match t.val with
      | 0 => v 0 + v 3
      | 1 => v 0 + v 4
      | 2 => v 0
      | 3 => v 1 + v 5
      | 4 => v 1 + v 6
      | 5 => v 1
      | 6 => v 2 - v 3 - v 5
      | 7 => v 2 - v 4 - v 6
      | 8 => v 2
      | _ => -(v 0 + v 1 + v 2) := by
  fin_cases t <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] <;>
    simp [phiCoeff, DigitCodes.coefficients, DigitCodes.termAt, DigitCodes.leftAt,
      Schonhage.phi, Schonhage.xForm, Schonhage.pHat, Schonhage.pForm] <;>
    ring

/-- Exact unrolled right `7 → 10` slice formula for `DenseRect.psiCoeff`. -/
theorem psiStep_formula (v : ℕ → ℤ) (t : Fin 10) :
    ∑ d ∈ range 7, psiCoeff t.val d * v d =
      match t.val with
      | 0 => v 0 + v 3
      | 1 => v 1 + v 4
      | 2 => v 2 - v 3 - v 4
      | 3 => v 0 + v 5
      | 4 => v 1 + v 6
      | 5 => v 2 - v 5 - v 6
      | 6 => v 0
      | 7 => v 1
      | 8 => v 2
      | _ => v 0 + v 1 + v 2 := by
  fin_cases t <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] <;>
    simp [psiCoeff, DigitCodes.coefficients, DigitCodes.termAt, DigitCodes.rightAt,
      Schonhage.psi, Schonhage.yForm, Schonhage.qHat, Schonhage.qForm] <;>
    ring

/-- Exact unrolled output `10 → 10` slice formula for `DenseRect.chiCoeff`: rows `0..8` pass
through unchanged and row `9` sums all ten inputs with `+1` weights. -/
theorem chiStep_formula (v : ℕ → ℤ) (w : Fin 10) :
    ∑ t ∈ range 10, chiCoeff w.val t * v t =
      if w.val < 9 then v w.val
      else
        ((((((((v 0 + v 1) + v 2) + v 3) + v 4) + v 5) + v 6) + v 7) + v 8) + v 9 := by
  fin_cases w <;>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] <;>
    simp [chiCoeff, DigitCodes.termAt, DigitCodes.outputAt,
      Schonhage.chi, Schonhage.zForm, Schonhage.z0Form]

/-- Each row of `phiCoeff` has `ℓ₁` norm at most `3`. -/
theorem phiCoeff_rowL1 (t : ℕ) :
    ∑ d ∈ range 7, (phiCoeff t d).natAbs ≤ 3 := by
  have h : ∀ r : Fin 10, ∑ d ∈ range 7, (phiCoeff r.val d).natAbs ≤ 3 := by decide
  simpa only [phiCoeff, Nat.mod_mod] using h ⟨t % 10, Nat.mod_lt t (by decide)⟩

/-- Each row of `psiCoeff` has `ℓ₁` norm at most `3`. -/
theorem psiCoeff_rowL1 (t : ℕ) :
    ∑ d ∈ range 7, (psiCoeff t d).natAbs ≤ 3 := by
  have h : ∀ r : Fin 10, ∑ d ∈ range 7, (psiCoeff r.val d).natAbs ≤ 3 := by decide
  simpa only [psiCoeff, Nat.mod_mod] using h ⟨t % 10, Nat.mod_lt t (by decide)⟩

/-- Each row of `chiCoeff` has `ℓ₁` norm at most `10`. -/
theorem chiCoeff_rowL1 (w : ℕ) :
    ∑ t ∈ range 10, (chiCoeff w t).natAbs ≤ 10 := by
  have h : ∀ r : Fin 10, ∑ t ∈ range 10, (chiCoeff r.val t).natAbs ≤ 10 := by decide
  simpa only [chiCoeff, Nat.mod_mod] using h ⟨w % 10, Nat.mod_lt w (by decide)⟩

/-! ### Unified iterative radix-digit splitter (radix 7 and radix 10) -/

/-- State of an iterative least-significant-first digit-splitting loop.
For radix-7 packing, `(a, powA)` holds `(outer, 3 ^ outerCount)` and `(b, powB)` holds
`(inner, 4 ^ wt)`. For radix-10 unpacking, `(a, powA)` and `(b, powB)` hold `(row, 3 ^ outerCount)`
and `(col, 3 ^ outerCount)`. -/
structure SplitAcc where
  /-- Inner-digit Hamming weight accumulated so far. -/
  wt : ℕ
  /-- Binary inner-level mask accumulated so far. -/
  mask : ℕ
  /-- Current power of `2` for the next mask bit. -/
  bitPow : ℕ
  /-- First compressed coordinate (`outer` for radix 7, `row` for radix 10). -/
  a : ℕ
  /-- Current radix power for `a`. -/
  powA : ℕ
  /-- Second compressed coordinate (`inner` for radix 7, `col` for radix 10). -/
  b : ℕ
  /-- Current radix power for `b`. -/
  powB : ℕ
  deriving DecidableEq, Repr

/-- Per-digit update parameters for one step of `SplitAcc`. -/
structure SplitDelta where
  /-- Increment to `wt` (`0` or `1`). -/
  dwt : ℕ
  /-- Bit added to `mask` (`0` or `1`). -/
  dmask : ℕ
  /-- Digit emitted into `a`. -/
  da : ℕ
  /-- Scale factor applied to `powA`. -/
  mulA : ℕ
  /-- Digit emitted into `b`. -/
  db : ℕ
  /-- Scale factor applied to `powB`. -/
  mulB : ℕ
  deriving DecidableEq, Repr

/-- Configuration for a radix digit-splitting loop. -/
structure SplitSpec where
  /-- Input digit base (`7` or `10`). -/
  base : ℕ
  /-- Per-digit update rule. -/
  delta : ℕ → SplitDelta

/-- Initial accumulator state. -/
@[expose] def SplitAcc.init : SplitAcc := ⟨0, 0, 1, 0, 1, 0, 1⟩

/-- Advance `SplitAcc` by a single digit delta. -/
@[expose] def SplitAcc.apply (st : SplitAcc) (δ : SplitDelta) : SplitAcc :=
  { wt := st.wt + δ.dwt
    mask := st.mask + δ.dmask * st.bitPow
    bitPow := st.bitPow * 2
    a := st.a + δ.da * st.powA
    powA := st.powA * δ.mulA
    b := st.b + δ.db * st.powB
    powB := st.powB * δ.mulB }

private def SplitAcc.combine (st d : SplitAcc) : SplitAcc :=
  { wt := st.wt + d.wt
    mask := st.mask + st.bitPow * d.mask
    bitPow := st.bitPow * d.bitPow
    a := st.a + st.powA * d.a
    powA := st.powA * d.powA
    b := st.b + st.powB * d.b
    powB := st.powB * d.powB }

/-- Iterate `r` steps of least-significant-first digit splitting according to `spec`. -/
@[expose] def SplitAcc.loop (spec : SplitSpec) : ℕ → ℕ → SplitAcc → SplitAcc
  | 0, _, st => st
  | r + 1, tmp, st =>
      SplitAcc.loop spec r (tmp / spec.base) (st.apply (spec.delta (tmp % spec.base)))

/-- Decode `L` digits of `idx` according to `spec` from `SplitAcc.init`. -/
@[expose] def SplitAcc.decode (spec : SplitSpec) (L idx : ℕ) : SplitAcc :=
  SplitAcc.loop spec L idx SplitAcc.init

private theorem SplitAcc.loop_shift (spec : SplitSpec) (r tmp : ℕ) (st : SplitAcc) :
    SplitAcc.loop spec r tmp st = st.combine (SplitAcc.decode spec r tmp) := by
  induction r generalizing tmp st with
  | zero => simp [SplitAcc.loop, SplitAcc.decode, SplitAcc.combine, SplitAcc.init]
  | succ r ih =>
    simp only [SplitAcc.loop, SplitAcc.decode]
    rw [ih (tmp / spec.base), ih (tmp / spec.base)]
    simp only [SplitAcc.combine, SplitAcc.apply, SplitAcc.init, SplitAcc.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

private theorem SplitAcc.decode_succ (spec : SplitSpec) (L idx : ℕ) :
    SplitAcc.decode spec (L + 1) idx =
      (SplitAcc.init.apply (spec.delta (idx % spec.base))).combine
        (SplitAcc.decode spec L (idx / spec.base)) :=
  SplitAcc.loop_shift spec L (idx / spec.base) _

private theorem SplitAcc.decode_mod_pow (spec : SplitSpec) (L idx : ℕ) :
    SplitAcc.decode spec L (idx % spec.base ^ L) = SplitAcc.decode spec L idx := by
  induction L generalizing idx with
  | zero => simp [SplitAcc.decode, SplitAcc.loop]
  | succ L ih =>
    by_cases hb : spec.base = 0
    · simp [hb]
    · rw [SplitAcc.decode_succ, SplitAcc.decode_succ,
        Nat.mod_mod_of_dvd idx (dvd_pow_self spec.base (Nat.succ_ne_zero L)),
        pow_succ', Nat.mod_mul_right_div_self, ih]

/-- Radix-7 digit-splitting specification matching `BandDigits.parts`. -/
@[expose] def split7 : SplitSpec where
  base := 7
  delta dig :=
    if dig < 3 then ⟨0, 0, dig, 3, 0, 1⟩
    else ⟨1, 1, 0, 1, dig - 3, 4⟩

/-- Radix-10 digit-splitting specification inverting `QueryDigits.pack`. -/
@[expose] def split10 : SplitSpec where
  base := 10
  delta dig :=
    if dig < 9 then ⟨0, 0, dig / 3, 3, dig % 3, 3⟩
    else ⟨1, 1, 0, 1, 0, 1⟩

private theorem decode_split7_succ (L idx : ℕ) :
    SplitAcc.decode split7 (L + 1) idx =
      let d := SplitAcc.decode split7 L (idx / 7)
      if idx % 7 < 3 then
        ⟨d.wt, 2 * d.mask, 2 * d.bitPow, idx % 7 + 3 * d.a, 3 * d.powA, d.b, d.powB⟩
      else
        ⟨1 + d.wt, 1 + 2 * d.mask, 2 * d.bitPow, d.a, d.powA,
          (idx % 7 - 3) + 4 * d.b, 4 * d.powB⟩ := by
  rw [SplitAcc.decode_succ]
  dsimp only [split7]
  split_ifs <;> simp [SplitAcc.apply, SplitAcc.combine, SplitAcc.init]

private theorem decode_split10_succ (L idx : ℕ) :
    SplitAcc.decode split10 (L + 1) idx =
      let d := SplitAcc.decode split10 L (idx / 10)
      if idx % 10 < 9 then
        ⟨d.wt, 2 * d.mask, 2 * d.bitPow,
          idx % 10 / 3 + 3 * d.a, 3 * d.powA, idx % 10 % 3 + 3 * d.b, 3 * d.powB⟩
      else
        ⟨1 + d.wt, 1 + 2 * d.mask, 2 * d.bitPow, d.a, d.powA, d.b, d.powB⟩ := by
  rw [SplitAcc.decode_succ]
  dsimp only [split10]
  split_ifs <;> simp [SplitAcc.apply, SplitAcc.combine, SplitAcc.init]

/-- The iterative radix-7 splitter agrees identically with `BandDigits.parts` and tracks exact
Hamming weight and radix-power invariants. -/
theorem decode_split7_eq_parts (L idx : ℕ) :
    let d := SplitAcc.decode split7 L idx
    let p := BandDigits.parts L idx
    d.mask = p.mask ∧ d.a = p.outer ∧ d.b = p.inner ∧
    d.wt = population L d.mask ∧ d.mask < 2 ^ L ∧ d.bitPow = 2 ^ L ∧
    d.powA = 3 ^ (L - d.wt) ∧ d.a < d.powA ∧ d.powB = 4 ^ d.wt ∧ d.b < d.powB := by
  induction L generalizing idx with
  | zero =>
    simp [SplitAcc.decode, SplitAcc.loop, SplitAcc.init, BandDigits.parts, population_zero]
  | succ L ih =>
    obtain ⟨hmask, ha, hb, hwt, hmlt, hbit, hpowA, ha_lt, hpowB, hb_lt⟩ := ih (idx / 7)
    have hwt_le : (SplitAcc.decode split7 L (idx / 7)).wt ≤ L := hwt ▸ population_le L _
    dsimp only
    rw [decode_split7_succ, BandDigits.parts]
    dsimp only
    split_ifs <;> dsimp only <;>
      refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_, by omega, ?_, by omega⟩ <;>
      simp only [population_succ, pow_succ, Nat.succ_sub hwt_le, Nat.add_comm 1] at * <;>
      grind

/-- Exact invariants of the iterative radix-10 splitter `SplitAcc.decode split10`. -/
theorem decode_split10_props (L idx : ℕ) :
    let d := SplitAcc.decode split10 L idx
    d.wt = population L d.mask ∧ d.mask < 2 ^ L ∧ d.bitPow = 2 ^ L ∧
    d.powA = 3 ^ (L - d.wt) ∧ d.powB = d.powA ∧ d.a < d.powA ∧ d.b < d.powA := by
  induction L generalizing idx with
  | zero => simp [SplitAcc.decode, SplitAcc.loop, SplitAcc.init, population_zero]
  | succ L ih =>
    obtain ⟨hwt, hmlt, hbit, hpowA, hpowB, ha_lt, hb_lt⟩ := ih (idx / 10)
    have hwt_le : (SplitAcc.decode split10 L (idx / 10)).wt ≤ L := hwt ▸ population_le L _
    dsimp only
    rw [decode_split10_succ]
    dsimp only
    split_ifs <;> dsimp only <;>
      refine ⟨?_, ?_, ?_, ?_, by omega, by omega, by omega⟩ <;>
      simp only [population_succ, pow_succ, Nat.succ_sub hwt_le] at * <;>
      grind

/-- `QueryDigits.pack` is a left inverse to `SplitAcc.decode split10` modulo `10 ^ L`. -/
theorem pack_decode_split10 (L idx : ℕ) :
    let d := SplitAcc.decode split10 L idx
    QueryDigits.pack L d.mask d.a d.b = idx % 10 ^ L := by
  induction L generalizing idx with
  | zero => simp [QueryDigits.pack, Nat.mod_one]
  | succ L ih =>
    have hrec := ih (idx / 10)
    dsimp only at hrec ⊢
    rw [decode_split10_succ, pow_succ', Nat.mod_mul]
    split_ifs <;> simp only [QueryDigits.pack] <;> grind

/-- `SplitAcc.decode split10` recovers `(population L m, m, i0, j0)` from `QueryDigits.pack`. -/
theorem decode_split10_pack (L m i0 j0 : ℕ)
    (hm : m < 2 ^ L) (hi0 : i0 < 3 ^ (L - population L m)) (hj0 : j0 < 3 ^ (L - population L m)) :
    let d := SplitAcc.decode split10 L (QueryDigits.pack L m i0 j0)
    d.wt = population L m ∧ d.mask = m ∧ d.a = i0 ∧ d.b = j0 := by
  induction L generalizing m i0 j0 with
  | zero =>
    simp only [pow_zero, population_zero, Nat.sub_zero, SplitAcc.decode, SplitAcc.loop,
      SplitAcc.init] at *
    exact ⟨trivial, by omega, by omega, by omega⟩
  | succ L ih =>
    have hmdiv : m / 2 < 2 ^ L := by rw [pow_succ] at hm; omega
    have hpop_le := population_le L (m / 2)
    dsimp only
    rw [QueryDigits.pack, decode_split10_succ]
    simp only [population_succ] at hi0 hj0 ⊢
    by_cases hmod : m % 2 = 0
    · rw [hmod, Nat.zero_add, Nat.succ_sub hpop_le, pow_succ] at hi0 hj0
      have := ih (m / 2) (i0 / 3) (j0 / 3) hmdiv (by omega) (by omega)
      simp only [hmod, ↓reduceIte]
      grind
    · rw [show m % 2 = 1 by omega,
        show L + 1 - (1 + population L (m / 2)) = L - population L (m / 2) by omega] at hi0 hj0
      have := ih (m / 2) i0 j0 hmdiv hi0 hj0
      simp only [hmod, ↓reduceIte]
      grind

/-! ### Packing bridge and exact integer matrix-product identity -/

/-- Zero-padded total `ℕ → ℕ → ℤ` view of a finite `n × d` matrix. -/
@[expose] def matOfFin {n d : ℕ} (M : Fin n → Fin d → ℤ) (i q : ℕ) : ℤ :=
  if hi : i < n then if hq : q < d then M ⟨i, hi⟩ ⟨q, hq⟩ else 0 else 0

/-- Packed entry bound: `BandDigits.bandValue` of a bounded matrix has `natAbs ≤ M0`. -/
theorem bandValue_matOfFin_natAbs_le {n d : ℕ} (k M0 : ℕ) (useMod : Bool)
    (M : Fin n → Fin d → ℤ) (hM : ∀ i q, (M i q).natAbs ≤ M0) (idx : ℕ) :
    (BandDigits.bandValue (10 * k) k n 0 useMod (matOfFin M) idx).natAbs ≤ M0 := by
  unfold BandDigits.bandValue matOfFin
  dsimp only
  split_ifs <;> first | exact hM _ _ | simp

/-- Re-expressing `BandDigits.bandValue` directly in terms of `SplitAcc.decode split7` and
`prefixCount`, matching the Word-RAM packing lookup loop. -/
theorem bandValue_eq_of_decode_split7 {n d : ℕ} (k : ℕ) (useMod : Bool)
    (M : Fin n → Fin d → ℤ) (idx : ℕ) :
    let dec := SplitAcc.decode split7 (10 * k) idx
    let s := Nat.sqrt ((10 * k).choose k)
    let c := prefixCount (10 * k) k dec.mask
    BandDigits.bandValue (10 * k) k n 0 useMod (matOfFin M) idx =
      if dec.wt = k ∧ c < s * s then
        let pos := (if useMod then c % s else c / s) * 3 ^ (9 * k) + dec.a
        if hpos : pos < n then
          if hq : dec.b < d then M ⟨pos, hpos⟩ ⟨dec.b, hq⟩ else 0
        else 0
      else 0 := by
  intro dec s c
  obtain ⟨hmask, ha, hb, hwt, hmlt, _⟩ := decode_split7_eq_parts (10 * k) idx
  unfold BandDigits.bandValue
  dsimp only
  rw [← hmask, ← ha, ← hb, DenseRect.N0_ten_mul]
  by_cases hcond : dec.wt = k ∧ c < s * s
  · rw [show MaskTable.lookup (10 * k) k dec.mask = c + 1 by
        rw [MaskTable.lookup, ite_eq_left ⟨hmlt, hwt.symm.trans hcond.1, hcond.2⟩],
      ite_eq_right (Nat.succ_ne_zero c), ite_eq_left hcond, Nat.add_sub_cancel, Nat.zero_mul,
      Nat.zero_add, show K0 (10 * k) k = s from rfl]
    dsimp only [matOfFin]
    split_ifs <;> rfl
  · rw [show MaskTable.lookup (10 * k) k dec.mask = 0 by
        rw [MaskTable.lookup, ite_eq_right fun ⟨_, hp, hl⟩ => hcond ⟨hwt.trans hp, hl⟩],
      ite_eq_left rfl, ite_eq_right hcond]

private theorem lsbStages_eq_radixTransform {inR outR L : ℕ} (hin : 0 < inR)
    (c : ℕ → ℕ → ℤ) (a : ℕ → ℤ) {idx : ℕ} (hidx : idx < outR ^ L) :
    (radixTransform inR outR c L ((List.range (inR ^ L)).map a))[idx]? =
      some (lsbStages inR outR c L a idx) := by
  let τ : Fin L → Fin outR := finFunctionFinEquiv.symm ⟨idx, hidx⟩
  have hrad := DenseRect.getElem?_radixTransform_batched hin c ((List.range (inR ^ L)).map a)
    (by simp) 0 Nat.zero_lt_one τ
  simp only [Nat.one_mul, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Equiv.apply_symm_apply, τ]
    at hrad
  rw [hrad, lsbStages_full inR outR c L a idx hidx, ← Fin.sum_univ_eq_sum_range,
    ← (finFunctionFinEquiv (m := inR) (n := L)).sum_comp]
  refine congrArg some (sum_congr rfl fun u _ => ?_)
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (finFunctionFinEquiv u).isLt, Option.map_some, Option.getD_some, mul_comm]
  refine congrArg (· * a _) (prod_congr rfl fun r _ => congrArg (c _) ?_)
  simpa [finFunctionFinEquiv] using
    congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply u) r).symm

private theorem radixTransform_eq_map_lsbStages {inR outR L : ℕ} (hin : 0 < inR)
    (c : ℕ → ℕ → ℤ) (a : ℕ → ℤ) :
    radixTransform inR outR c L ((List.range (inR ^ L)).map a) =
      (List.range (outR ^ L)).map (lsbStages inR outR c L a) := by
  have hlen : (radixTransform inR outR c L ((List.range (inR ^ L)).map a)).length = outR ^ L := by
    simpa [radixTransform] using DenseRect.length_iterate_radixStep (bOut := outR)
      (L := L) (T := 1) hin c _ (by simp) le_rfl
  refine List.ext_getElem (by simp [hlen]) fun t ht1 ht2 => ?_
  simpa using Option.some.inj ((List.getElem?_eq_getElem ht1).symm.trans
    (lsbStages_eq_radixTransform hin c a (by simpa using ht2)))

private theorem lsbStages_mod_pow {inR outR L : ℕ} (hout : 0 < outR) (c : ℕ → ℕ → ℤ)
    {a : ℕ → ℤ} (ha : ∀ t, a (t % inR ^ L) = a t) (idx : ℕ) :
    lsbStages inR outR c L a (idx % outR ^ L) = lsbStages inR outR c L a idx := by
  have hlt : idx % outR ^ L < outR ^ L := Nat.mod_lt _ (Nat.pow_pos hout)
  rw [lsbStages_full inR outR c L a _ hlt]
  conv_rhs => rw [← Nat.div_add_mod idx (outR ^ L), Nat.mul_comm]
  rw [lsbStages_spec inR outR c L a (idx / outR ^ L) (idx % outR ^ L) hlt]
  exact sum_congr rfl fun u hu => by
    rw [← ha ((idx / outR ^ L) * inR ^ L + u), Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (mem_range.mp hu)]

private theorem bandValue_eq_min {n d : ℕ} (k : ℕ) (useMod : Bool)
    (M : Fin n → Fin d → ℤ) (idx : ℕ) :
    BandDigits.bandValue (10 * k) k n 0 useMod (matOfFin M) idx =
      BandDigits.bandValue (10 * k) k (min n (rectMMBlockSize k)) 0 useMod (matOfFin M) idx := by
  unfold BandDigits.bandValue
  dsimp only
  by_cases hq : MaskTable.lookup (10 * k) k (BandDigits.parts (10 * k) idx).mask = 0
  · simp only [hq, ↓reduceIte]
  · simp only [hq, ↓reduceIte]
    refine if_congr ⟨fun h => lt_min h ?_, fun h => (lt_min_iff.1 h).1⟩ rfl rfl
    obtain ⟨hmask, ha, _, hwt, _, _, hpowA, ha_lt, _, _⟩ := decode_split7_eq_parts (10 * k) idx
    have hpop := ((MaskTable.lookup_ne_zero_iff (10 * k) k _).mp hq).2.1
    have hout : (BandDigits.parts (10 * k) idx).outer < N0 (10 * k) k := by
      rw [← ha, DenseRect.N0_ten_mul]
      simpa only [hpowA, hwt, hmask, hpop, show 10 * k - k = 9 * k by omega] using ha_lt
    rw [← bandSize_ten_mul, bandSize, Nat.zero_mul, Nat.zero_add]
    have := Nat.mul_le_mul_right (N0 (10 * k) k)
      (Nat.succ_le_of_lt (MaskTable.lookup_block_lt hq useMod))
    rw [Nat.succ_mul] at this
    omega

private theorem bandValue_mod_pow {n d : ℕ} (k : ℕ) (useMod : Bool)
    (M : Fin n → Fin d → ℤ) (idx : ℕ) :
    BandDigits.bandValue (10 * k) k n 0 useMod (matOfFin M) (idx % 7 ^ (10 * k)) =
      BandDigits.bandValue (10 * k) k n 0 useMod (matOfFin M) idx := by
  rw [bandValue_eq_of_decode_split7, bandValue_eq_of_decode_split7]
  dsimp only
  rw [show SplitAcc.decode split7 (10 * k) (idx % 7 ^ (10 * k)) =
      SplitAcc.decode split7 (10 * k) idx from SplitAcc.decode_mod_pow split7 (10 * k) idx]

/-- **Exact pure signed-integer butterfly matrix multiplication**: running `10 * k` stages of
`lsbStages` with `phiCoeff`, `psiCoeff`, and `chiCoeff` on the `BandDigits.bandValue`-packed
`X` and `Y` arrays recovers `(X * Y) I J` at every valid Hamming-shell output index `idxC`. -/
theorem pureButterfly_eq_matmul {n d k : ℕ}
    (X : Fin n → Fin d → ℤ) (Y : Fin d → Fin n → ℤ) (hd : d ≤ 4 ^ k) (idxC : ℕ)
    (hwtC : (SplitAcc.decode split10 (10 * k) idxC).wt = k)
    (hc : prefixCount (10 * k) k (SplitAcc.decode split10 (10 * k) idxC).mask <
      Nat.sqrt ((10 * k).choose k) * Nat.sqrt ((10 * k).choose k))
    (hi : (prefixCount (10 * k) k (SplitAcc.decode split10 (10 * k) idxC).mask /
        Nat.sqrt ((10 * k).choose k)) * 3 ^ (9 * k) +
      (SplitAcc.decode split10 (10 * k) idxC).a < n)
    (hj : (prefixCount (10 * k) k (SplitAcc.decode split10 (10 * k) idxC).mask %
        Nat.sqrt ((10 * k).choose k)) * 3 ^ (9 * k) +
      (SplitAcc.decode split10 (10 * k) idxC).b < n) :
    let L := 10 * k
    let s := Nat.sqrt ((10 * k).choose k)
    let p := 3 ^ (9 * k)
    let decC := SplitAcc.decode split10 L idxC
    let c := prefixCount L k decC.mask
    let leftOut := lsbStages 7 10 phiCoeff L (BandDigits.bandValue L k n 0 false (matOfFin X))
    let rightOut :=
      lsbStages 7 10 psiCoeff L (BandDigits.bandValue L k n 0 true (matOfFin fun j q => Y q j))
    lsbStages 10 10 chiCoeff L (fun t => leftOut t * rightOut t) idxC =
      ∑ q : Fin d, X ⟨(c / s) * p + decC.a, hi⟩ q * Y q ⟨(c % s) * p + decC.b, hj⟩ := by
  intro L s p decC c leftOut rightOut
  have hmL : k ≤ L := by omega
  let N := min n (rectMMBlockSize k)
  have hN : N ≤ bandSize L k := (bandSize_ten_mul k).symm ▸ min_le_right _ _
  obtain ⟨hwt_eq, hmlt, _, hpowA, _, ha_lt, hb_lt⟩ := decode_split10_props L idxC
  rw [hpowA, hwtC, show L - k = 9 * k by omega] at ha_lt hb_lt
  have hs_pos : 0 < s := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hc)
  have hblk_lt {q r : ℕ} (hq : q < s) (hr : r < p) : q * p + r < s * p := by
    have := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hq)
    rw [Nat.succ_mul] at this
    omega
  let I : Fin N :=
    ⟨(c / s) * p + decC.a, lt_min hi (hblk_lt ((Nat.div_lt_iff_lt_mul hs_pos).mpr hc) ha_lt)⟩
  let J : Fin N := ⟨(c % s) * p + decC.b, lt_min hj (hblk_lt (Nat.mod_lt c hs_pos) hb_lt)⟩
  have hN0 : N0 L k = p := DenseRect.N0_ten_mul k
  have hlu_eq : MaskTable.lookup L k decC.mask = c + 1 := by
    rw [MaskTable.lookup, ite_eq_left ⟨hmlt, hwt_eq.symm.trans hwtC, hc⟩]
  obtain ⟨gh, hgh⟩ :=
    MaskTable.exists_selectedMask_of_lookup (by omega : MaskTable.lookup L k decC.mask ≠ 0)
  have hbp := MaskTable.lookup_blockPair gh
  rw [hgh, hlu_eq, Nat.add_sub_cancel] at hbp
  change c / s = gh.1.val ∧ c % s = gh.2.val at hbp
  have hblk {q r : ℕ} (hr : r < p) (b : Fin (K0 L k)) (hb : q = b.val) :
      blockOf (MaskTable.layout hmL) (q * p + r) = b ∧ (q * p + r) % N0 L k = r :=
    ⟨Fin.ext (by
        subst hb
        simp only [blockOf, hN0, Nat.mul_add_div_of_lt _ hr, Nat.mod_eq_of_lt b.isLt]),
      by rw [hN0, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]⟩
  have hmain := DenseRect.decodeBandC_single_eq_mul hmL hN
    (Matrix.of fun (i : Fin N) (q : Fin (D k)) => matOfFin X i.val q.val)
    (Matrix.of fun (q : Fin (D k)) (j : Fin N) => matOfFin (fun j q => Y q j) j.val q.val)
    (matOfFin X) (matOfFin fun j q => Y q j) (fun _ _ => rfl) (fun _ _ => rfl) I J
  dsimp only [I, J] at hmain
  rw [(hblk ha_lt gh.1 hbp.1).1, (hblk hb_lt gh.2 hbp.2).1, (hblk ha_lt gh.1 hbp.1).2,
    (hblk hb_lt gh.2 hbp.2).2, hgh, pack_decode_split10 L idxC,
    List.map_congr_left (fun a _ => (bandValue_eq_min k false X a).symm),
    List.map_congr_left (fun a _ => (bandValue_eq_min k true (fun j q => Y q j) a).symm),
    encodeBandA, encodeBandB,
    radixTransform_eq_map_lsbStages (by decide : 0 < 7),
    radixTransform_eq_map_lsbStages (by decide : 0 < 7),
    show List.zipWith (· * ·) ((List.range (10 ^ L)).map leftOut)
        ((List.range (10 ^ L)).map rightOut) =
        (List.range (10 ^ L)).map (fun t => leftOut t * rightOut t)
      from List.ext_getElem (by simp) (by simp),
    decodeBandC,
    lsbStages_eq_radixTransform (by decide : 0 < 10) chiCoeff _ (Nat.mod_lt _ (by positivity)),
    lsbStages_mod_pow (by decide : 0 < 10) chiCoeff (fun t => by
      dsimp only [leftOut, rightOut]
      rw [lsbStages_mod_pow (by decide : 0 < 10) phiCoeff (bandValue_mod_pow k false X),
        lsbStages_mod_pow (by decide : 0 < 10) psiCoeff
          (bandValue_mod_pow k true (fun j q => Y q j))]) idxC] at hmain
  refine (Option.some.inj hmain).trans ?_
  simp only [Matrix.mul_apply, Matrix.of_apply, matOfFin,
    show (c / s) * p + decC.a < n from hi, show (c % s) * p + decC.b < n from hj, ↓reduceDIte]
  refine (Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hd))) fun q _ hnot =>
    by simp [show ¬ q.val < d from fun hlt =>
      hnot (Finset.mem_image.mpr ⟨⟨q.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)]).symm.trans ?_
  rw [Finset.sum_image fun _ _ _ _ h => Fin.castLE_injective hd h]
  exact sum_congr rfl fun q _ => by simp [q.isLt]

/-! ### Checked non-vacuity witness (`k = 1`, `n = 2`, `d = 2`, `idxC = 49`) -/

private example (X : Fin 2 → Fin 2 → ℤ) (Y : Fin 2 → Fin 2 → ℤ) :
    let L := 10 * 1
    let leftOut := lsbStages 7 10 phiCoeff L (BandDigits.bandValue L 1 2 0 false (matOfFin X))
    let rightOut :=
      lsbStages 7 10 psiCoeff L (BandDigits.bandValue L 1 2 0 true (matOfFin fun j q => Y q j))
    lsbStages 10 10 chiCoeff L (fun t => leftOut t * rightOut t) 49 =
      ∑ q : Fin 2, X ⟨1, by decide⟩ q * Y q ⟨1, by decide⟩ ∧
    rectButterflyTime 2 (rectLevelFor 2) ≤ 4 * 10 ^ 16 * 2 ^ 2 * (Nat.log 2 2 + 1) ^ 2 := by
  have hdec : SplitAcc.decode split10 (10 * 1) 49 = ⟨1, 1, 1024, 1, 19683, 1, 19683⟩ := by decide
  have hpc : prefixCount (10 * 1) 1 1 = 0 := by decide
  have hsq : Nat.sqrt ((10 * 1).choose 1) = 3 := by
    have := Nat.le_sqrt.mpr (by decide : 3 * 3 ≤ (10 * 1).choose 1)
    have := Nat.sqrt_lt'.mpr (by decide : (10 * 1).choose 1 < 4 ^ 2)
    omega
  refine ⟨?_, rectButterflyTime_le_n_sq_log_sq (by decide)⟩
  have h := pureButterfly_eq_matmul (k := 1) X Y (by decide) 49
    (by rw [hdec]) (by rw [hdec, hpc, hsq]; decide)
    (by rw [hdec, hpc, hsq]; decide) (by rw [hdec, hpc, hsq]; decide)
  dsimp only at h ⊢
  refine h.trans (sum_congr rfl fun q _ =>
    congrArg₂ (· * ·) (congrArg (X · q) ?_) (congrArg (Y q ·) ?_)) <;>
    exact Fin.ext (by
      dsimp only
      rw [hdec, hpc, hsq]
      decide)

end Cslib.Algorithms.WordRAM.MatrixMultiplication.RectSignedButterfly
