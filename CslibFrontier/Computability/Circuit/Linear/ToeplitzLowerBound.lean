/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Linear.BatchedTimeExpansion
import CslibFrontier.Computability.Circuit.Linear.FourierUpper
public import CslibFrontier.Computability.Circuit.Linear.ToeplitzComplexity
public import CslibFrontier.Computability.Circuit.Linear.ToeplitzIndexing
public import CslibFrontier.Computability.Circuit.Linear.ToeplitzPadding
public import CslibFrontier.Foundations.Data.Matrix.Binary
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.PolyTime
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Conditional superlinear circuit lower bound for an explicit binary Toeplitz family

This module constructs an executable square binary Toeplitz matrix `binaryToeplitz m` at every
dimension `m`, proves that a deterministic multitape Turing machine prints all `m²` entries in
row-major order in polynomial time from unary `m` (`binaryToeplitz_polyTime`), and proves a
**conditional reduction step** from `Cslib.Circuits.FourierSizeBounds`
([OpenAI, Theorem 1.1][OpenAI2026FiniteFourier], not yet proved in `CslibFrontier`; tracked in
#8463) to an `Ω(m √(log₂ m))` lower bound on fan-in-two circuits over `affineSignature (ZMod 2)`
(`binaryToeplitz_multiarySize_of_fourierSizeBounds`) and on `{0, +}` XOR circuits over
`Additive.signature` (`binaryToeplitz_additive_innerSize_of_fourierSizeBounds`).

The trace-chirp packing reduction is original to this library. It uses Bluestein's chirp
factorization [Bluestein1970] and the finite-field trace to pack independent cyclic Fourier
transforms into a binary circulant, then interleaves copies on residue classes to fill all
dimensions while keeping ordinary Toeplitz diagonals. The circuits have unrestricted depth and
fan-out, with constants and unary scalings free.

## Main definitions

* `Cslib.Circuits.ToeplitzLowerBound.binaryToeplitz`: the explicit `m × m` binary Toeplitz matrix.

## Main results

* `Cslib.Circuits.ToeplitzLowerBound.binaryToeplitz_polyTime`: polynomial-time row-major printer
  for `binaryToeplitz m` from unary `m`.
* `Cslib.Circuits.ToeplitzLowerBound.exists_toeplitz_eq_binaryToeplitz`: `binaryToeplitz m` is a
  Toeplitz matrix at every dimension `m`.
* `Cslib.Circuits.ToeplitzLowerBound.binaryToeplitz_multiarySize_of_fourierSizeBounds`: conditional
  reduction step from `FourierSizeBounds` (#8463) to `Ω(m √(log₂ m))` multiary gates for every
  fan-in-two circuit over `affineSignature (ZMod 2)`.
* `Cslib.Circuits.ToeplitzLowerBound.binaryToeplitz_additive_innerSize_of_fourierSizeBounds`:
  conditional reduction step for `{0, +}` XOR circuits over `Additive.signature`.
* `Cslib.Circuits.ToeplitzLowerBound.binaryToeplitz_multiarySize_of_flatCase`,
  `Cslib.Circuits.ToeplitzLowerBound.binaryToeplitz_additive_innerSize_of_flatCase`: explicit
  `Ω(m √(log₂ m))` circuit lower bounds discharging `FourierSizeBounds` directly under
  `TwoCases.FlatCase (AlgebraicClosure (ZMod 2))` via `batchFourier_lower_of_flatCase` and the
  unconditional radix-3 FFT upper bound on the short axis.

## References

* [L. I. Bluestein, *A Linear Filtering Approach to the Computation of Discrete Fourier
  Transform*][Bluestein1970]
* [OpenAI, *The Logarithmic Exponent of Finite Fourier Transforms*][OpenAI2026FiniteFourier],
  Theorem 1.1
-/

public section

namespace Cslib.Circuits.ToeplitzLowerBound

open ToeplitzPacking
open Turing.MultiTapeTM Filter
open scoped Topology _root_.Matrix

/-- The dimension-`m` binary Toeplitz matrix, computed from its integer coordinates. -/
@[expose] def binaryToeplitz (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  Matrix.of fun i j => BitString.bitEquiv.symm (entryBit m i.val j.val)

/-- Print every bit of a rectangular matrix in row-major order by enumerating the unary row
and column indices. The output is the canonical width-one matrix encoding. -/
private theorem matrixToBinary_one {α : Type} {input : α ↪ List Bool} {rows cols : α → ℕ}
    (M : (a : α) → Matrix (Fin (rows a)) (Fin (cols a)) (ZMod 2))
    {entry : α → ℕ → ℕ → Bool}
    (hr : ComputableInPolyTime rows input encUnary)
    (hc : ComputableInPolyTime cols input encUnary)
    (he : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => entry p.1.1 p.1.2 p.2)
      (encProd (encProd input encUnary) encUnary) encBool)
    (hentry : ∀ a (i : Fin (rows a)) (j : Fin (cols a)),
      entry a i.val j.val = (M a i j).val.testBit 0) :
    ComputableInPolyTime (fun a => Cslib.Matrix.toBinary (w := 1) (M a)) input encBits := by
  have ht : ComputableInPolyTime (fun a =>
      (List.range (rows a)).flatMap (fun i => (List.range (cols a)).map (entry a i)))
      input encBits :=
    ComputableInPolyTime.flatMapToBitsWithInput (ComputableInPolyTime.unary_range' hr)
      (ComputableInPolyTime.mapToBitsWithInput
        (ComputableInPolyTime.unary_range' (hc.comp (ComputableInPolyTime.fst input encUnary)))
        he)
  convert ht using 1; funext a; rw [Cslib.Matrix.toBinary_eq]
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero]; simp_rw [← hentry]
  simp only [List.ofFn_eq_map, ← List.flatMap_def, ← List.map_eq_flatMap,
    ← List.map_coe_finRange_eq_range, List.flatMap_map, List.map_map, Function.comp_def]

/-- A polynomial-time multitape machine prints all `m²` bits in row-major order on unary input. -/
theorem binaryToeplitz_polyTime :
    ComputableInPolyTime (fun m => Cslib.Matrix.toBinary (w := 1) (binaryToeplitz m))
      encUnary encBits := by
  apply matrixToBinary_one binaryToeplitz
    (by polytime) (by polytime) (entryBit_polyTime (by polytime) (by polytime) (by polytime))
  intro m i j
  change entryBit m i.val j.val = (BitString.bitEquiv.symm (entryBit m i.val j.val)).val.testBit 0
  cases entryBit m i.val j.val <;> decide

local instance (r : ℕ) : NeZero (long r) := ⟨(long_pos r).ne'⟩
local instance (r : ℕ) : NeZero (short r) := ⟨by have := three_le_short r; lia⟩

private theorem long_dvd (r : ℕ) : long r ∣ 2 ^ degree r - 1 :=
  ⟨short r, (long_mul_short r).symm⟩

private theorem short_dvd (r : ℕ) : short r ∣ 2 ^ degree r - 1 :=
  ⟨long r, (long_mul_short r).symm.trans (Nat.mul_comm ..)⟩

private noncomputable def axisChar {k d : ℕ} [NeZero d] (hk : k ≠ 0) (hd : d ∣ 2 ^ k - 1) :
    AddChar (ZMod d) (BinaryField k) :=
  AddChar.zmodChar d (isPrimitiveRoot_root hk (NeZero.pos d) hd).pow_eq_one

private theorem axisChar_one {k d : ℕ} [NeZero d] (hk : k ≠ 0) (hd : d ∣ 2 ^ k - 1) :
    IsPrimitiveRoot (axisChar hk hd 1) d := by
  rw [axisChar, ← Nat.cast_one (R := ZMod d), AddChar.zmodChar_apply', pow_one]
  exact isPrimitiveRoot_root hk (NeZero.pos d) hd

private noncomputable def stageKernel (r : ℕ) : ZMod (long r) × ZMod (short r) → ZMod 2 :=
  kernel (axisChar (degree_pos r).ne' (long_dvd r)) (axisChar (degree_pos r).ne' (short_dvd r))
    (((long r + 1) / 2 : ℕ) : ZMod (long r))

private theorem trace_index (r x y : ℕ) :
    tracePowers (degree r) (long r) (short r)
      (chirpIndex (long r) (cyclicDiff (long r) x y)) (cyclicDiff (short r) x y) =
    BitString.bitEquiv (stageKernel r ((x : ZMod (long r)) - y, (x : ZMod (short r)) - y)) := by
  rw [chirpIndex_eq_val, cyclicDiff_eq_val, cyclicDiff_eq_val, ZMod.natCast_zmod_val]
  exact tracePowers_eq_kernel (degree_pos r).ne' (long_dvd r) (short_dvd r)
    (((long r + 1) / 2 : ℕ) : ZMod (long r))
    (((x : ZMod (long r)) - y), ((x : ZMod (short r)) - y))

private theorem binaryToeplitz_eq_interleave (m : ℕ) :
    binaryToeplitz m = interleave (stageKernel (stage m)) (m / size (stage m)) m := by
  ext i j
  simp only [binaryToeplitz, Matrix.of_apply, entryBit, interleave]
  split
  · rw [trace_index, RingEquiv.symm_apply_apply]
  · rfl

/-- At each dimension the computed matrix has a single coefficient on each ordinary diagonal. -/
theorem exists_toeplitz_eq_binaryToeplitz (m : ℕ) :
    ∃ a : Fin (m + m - 1) → ZMod 2, Matrix.toeplitz a = binaryToeplitz m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, by ext i; exact i.elim0⟩
  rw [binaryToeplitz_eq_interleave]
  exact exists_toeplitz_interleave _ hm.ne'

private theorem binaryToeplitz_linearComplexity_of_stage_bounds {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (hlong : ∀ (r : ℕ), 2 ≤ long r →
      ∀ {J' : ℕ} (B : Fin J' → FourierBlock.{0, 0} (BinaryField (degree r)) (long r)), 1 ≤ J' →
        c * ((J' : ℝ) * (long r : ℝ)) * Real.sqrt (Real.logb 2 (long r)) ≤
          (linearComplexity (batchMatrix B) : ℝ))
    (hshort : ∀ (r : ℕ) (χ : AddChar (ZMod (short r)) (BinaryField (degree r))),
      IsPrimitiveRoot (χ 1) (short r) →
      (linearComplexity (shortFourier (n := long r) χ) : ℝ) ≤
        C * ((long r : ℝ) * short r) * (1 + Real.logb 2 (short r))) :
    ∀ᶠ m : ℕ in atTop, c / 36 * m * Real.sqrt (Real.logb 2 m) ≤
      (linearComplexity (binaryToeplitz m) : ℝ) := by
  filter_upwards [eventually_batch_bound hc hC] with m hm
  let r := stage m
  let J := m / size r
  obtain ⟨_, hfit, hn, hbound⟩ := hm
  let hk := (degree_pos r).ne'
  let ρ := axisChar hk (long_dvd r)
  let ψ := axisChar hk (short_dvd r)
  have hψ := AddChar.zmodChar_primitive_of_primitive_root (short r)
    (isPrimitiveRoot_root hk (NeZero.pos (short r)) (short_dvd r))
  have hℓK : (short r : BinaryField (degree r)) = 1 :=
    natCast_eq_one_of_odd_of_two_eq_zero (odd_short r) (CharP.cast_eq_zero _ 2)
  have hdegree : Module.finrank (ZMod 2) (BinaryField (degree r)) = degree r := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis (BinaryField.basis hk)
  have hψroot : IsPrimitiveRoot (ψ 1) (short r) := axisChar_one hk (short_dvd r)
  have hcost := fourier_le_batchCost_add_of_bounds (J := J)
    (odd_long r).coprime_two_left ρ ψ (axisChar_one hk (long_dvd r))
    hψ hℓK hdegree (frobeniusFreq_injective r) _
    (add_half_succ_eq_one (odd_long r)) (hlong r hn)
    (hshort r ψ hψroot)
    (hshort r (-ψ) (by simpa only [AddChar.neg_apply'] using hψroot.inv))
  have hslots : long r * short r * J ≤ m := by rwa [long_mul_short, Nat.mul_comm]
  have hpad := linearComplexity_batch_circulant_le_interleave (coprime_long_short r) hslots
    (stageKernel r)
  apply hbound
  rw [binaryToeplitz_eq_interleave]
  apply le_trans ?_ (add_le_add (Nat.cast_le.mpr hpad) (le_refl _))
  simpa only [stageKernel, ρ, ψ, hk, r, Nat.cast_mul, mul_assoc] using hcost

private theorem binaryToeplitz_linearComplexity_of_fourierSizeBounds {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hF : ∀ (K : Type) [Field K], FourierSizeBounds K c C) :
    ∀ᶠ m : ℕ in atTop, c / 36 * m * Real.sqrt (Real.logb 2 m) ≤
      (linearComplexity (binaryToeplitz m) : ℝ) :=
  binaryToeplitz_linearComplexity_of_stage_bounds hc hC
    (fun r hn {_} B hJ' => (hF (BinaryField (degree r)) B hJ' hn).left)
    (fun r χ hχ => linearComplexity_shortFourier_le_of_fourierSizeBounds
      (hF (BinaryField (degree r))) (le_trans (by decide : 2 ≤ 3) (three_le_short r)) χ hχ)

private theorem shortFourier_three_pow_le {K : Type} [Field K] (r : ℕ)
    (χ : AddChar (ZMod (short r)) K) (hχ : IsPrimitiveRoot (χ 1) (short r)) :
    (linearComplexity (shortFourier (n := long r) χ) : ℝ) ≤
      2 * ((long r : ℝ) * short r) * (1 + Real.logb 2 (short r)) := by
  let M : Matrix (ZMod (short r)) (ZMod (short r)) K := Matrix.of fun x y => χ (x * y)
  have he : Matrix.reindex (Equiv.prodComm (ZMod (short r)) (ZMod (long r)))
      (Equiv.prodComm (ZMod (short r)) (ZMod (long r)))
      (Matrix.blockDiagonal fun _ : ZMod (long r) => M) = shortFourier χ := by
    ext ⟨x, i⟩ ⟨y, j⟩
    rfl
  let f := (ZMod.finEquiv (short r)).toEquiv
  have hMdft : Matrix.reindex f.symm f.symm M = dftMatrix (short r) (χ 1) := by
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, M, dftMatrix,
      Matrix.of_apply, f, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv]
    rw [← χ.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, Nat.cast_mul, ZMod.finEquiv_eq_natCast,
      ZMod.finEquiv_eq_natCast]
  have hle : linearComplexity (shortFourier (n := long r) χ) ≤
      long r * linearComplexity (dftMatrix (short r) (χ 1)) := by
    rw [← he, linearComplexity_reindex]
    have hbd := linearComplexity_blockDiagonal_le (ZMod (long r)) M
    rw [ZMod.card, ← linearComplexity_reindex M f.symm f.symm, hMdft] at hbd
    exact hbd
  have hpow : (χ 1) ^ (3 ^ (r + 1)) = 1 := hχ.pow_eq_one
  have hdft : (linearComplexity (dftMatrix (short r) (χ 1)) : ℝ) ≤
      2 * (short r : ℝ) * Real.logb 2 (short r) :=
    linearComplexity_dftMatrix_three_pow_real_le (r + 1) hpow
  have hcast : (linearComplexity (shortFourier (n := long r) χ) : ℝ) ≤
      (long r : ℝ) * (linearComplexity (dftMatrix (short r) (χ 1)) : ℝ) := by
    exact_mod_cast hle
  have hnonneg : (0 : ℝ) ≤ (long r : ℝ) * (short r : ℝ) := by positivity
  calc (linearComplexity (shortFourier (n := long r) χ) : ℝ)
      ≤ (long r : ℝ) * (2 * (short r : ℝ) * Real.logb 2 (short r)) :=
        hcast.trans (mul_le_mul_of_nonneg_left hdft (Nat.cast_nonneg _))
    _ ≤ 2 * ((long r : ℝ) * short r) * (1 + Real.logb 2 (short r)) := by linarith

private theorem binaryToeplitz_linearComplexity_of_flatCase
    (hflat : Arithmetic.Separation.TwoCases.FlatCase (AlgebraicClosure (ZMod 2))) :
    ∀ᶠ m : ℕ in atTop, batchFourierLowerConst / 36 * m * Real.sqrt (Real.logb 2 m) ≤
      (linearComplexity (binaryToeplitz m) : ℝ) := by
  refine binaryToeplitz_linearComplexity_of_stage_bounds batchFourierLowerConst_pos
    (by norm_num : (0 : ℝ) < 2) (fun r hn {_} B _ => ?_)
    (fun r χ hχ => shortFourier_three_pow_le r χ hχ)
  have : Algebra.IsAlgebraic (ZMod 2) (BinaryField (degree r)) :=
    Algebra.IsAlgebraic.of_finite (ZMod 2) (BinaryField (degree r))
  let f : BinaryField (degree r) →+* AlgebraicClosure (ZMod 2) :=
    (IsAlgClosed.lift (R := ZMod 2) (S := BinaryField (degree r))
      (M := AlgebraicClosure (ZMod 2))).toRingHom
  exact batchFourier_lower_of_flatCase hflat f B hn

/-- **Conditional reduction step** (not an unconditional lower bound in `CslibFrontier`;
proving `FourierSizeBounds` in this library is tracked in #8463). Assuming the batched Fourier
estimates `FourierSizeBounds` ([OpenAI, Theorem 1.1][OpenAI2026FiniteFourier]) uniformly across
fields, every fan-in-two circuit `cir : Circuit (affineSignature (ZMod 2)) m m` computing
`x ↦ binaryToeplitz m *ᵥ x` has multiary size (and hence `cir.innerSize` and `cir.size`) at least
`(c / 36) * m * √(log₂ m)` for all sufficiently large `m`. -/
theorem binaryToeplitz_multiarySize_of_fourierSizeBounds {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hF : ∀ (K : Type) [Field K], FourierSizeBounds K c C) :
    ∀ᶠ m : ℕ in atTop, ∀ (cir : Circuit (affineSignature (ZMod 2)) m m),
      cir.FanInAtMost 2 →
      cir.Computes (affineInterpretation (ZMod 2)) (fun x => binaryToeplitz m *ᵥ x) →
      c / 36 * m * Real.sqrt (Real.logb 2 m) ≤ (cir.multiarySize : ℝ) := by
  filter_upwards [binaryToeplitz_linearComplexity_of_fourierSizeBounds hc hC hF] with m hm
  intro cir hfan hcomp
  exact hm.trans (Nat.cast_le.mpr (linearComplexity_le_multiarySize cir hfan hcomp))

/-- **Conditional reduction step for `{0, +}` XOR circuits** (not an unconditional lower bound in
`CslibFrontier`; proving `FourierSizeBounds` in this library is tracked in #8463). Assuming
`FourierSizeBounds` uniformly across fields, every additive circuit
`cir : Circuit Additive.signature m m` computing `x ↦ binaryToeplitz m *ᵥ x` over `ZMod 2` has
inner size (number of XOR `.add` gates, hence also `cir.size`) at least `(c / 36) * m * √(log₂ m)`
for all sufficiently large `m`. -/
theorem binaryToeplitz_additive_innerSize_of_fourierSizeBounds {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hF : ∀ (K : Type) [Field K], FourierSizeBounds K c C) :
    ∀ᶠ m : ℕ in atTop, ∀ (cir : Circuit Additive.signature m m),
      cir.Computes (Additive.interpretation (ZMod 2)) (fun x => binaryToeplitz m *ᵥ x) →
      c / 36 * m * Real.sqrt (Real.logb 2 m) ≤ (cir.innerSize : ℝ) := by
  filter_upwards [binaryToeplitz_linearComplexity_of_fourierSizeBounds hc hC hF] with m hm
  intro cir hcomp
  exact hm.trans (Nat.cast_le.mpr (linearComplexity_le_additive_innerSize cir hcomp))

/-- **Explicit `Ω(m √(log₂ m))` fan-in-two linear circuit lower bound under `TwoCases.FlatCase`:**
assuming `TwoCases.FlatCase (AlgebraicClosure (ZMod 2))`, every fan-in-two circuit
`cir : Circuit (affineSignature (ZMod 2)) m m` computing `x ↦ binaryToeplitz m *ᵥ x` has multiary
size at least `(batchFourierLowerConst / 36) * m * √(log₂ m)` for all sufficiently large `m`. -/
theorem binaryToeplitz_multiarySize_of_flatCase
    (hflat : Arithmetic.Separation.TwoCases.FlatCase (AlgebraicClosure (ZMod 2))) :
    ∀ᶠ m : ℕ in atTop, ∀ (cir : Circuit (affineSignature (ZMod 2)) m m),
      cir.FanInAtMost 2 →
      cir.Computes (affineInterpretation (ZMod 2)) (fun x => binaryToeplitz m *ᵥ x) →
      batchFourierLowerConst / 36 * m * Real.sqrt (Real.logb 2 m) ≤ (cir.multiarySize : ℝ) := by
  filter_upwards [binaryToeplitz_linearComplexity_of_flatCase hflat] with m hm
  intro cir hfan hcomp
  exact hm.trans (Nat.cast_le.mpr (linearComplexity_le_multiarySize cir hfan hcomp))

/-- **Explicit `Ω(m √(log₂ m))` `{0, +}` XOR circuit lower bound under `TwoCases.FlatCase`:**
assuming `TwoCases.FlatCase (AlgebraicClosure (ZMod 2))`, every additive circuit
`cir : Circuit Additive.signature m m` computing `x ↦ binaryToeplitz m *ᵥ x` over `ZMod 2` has
inner size at least `(batchFourierLowerConst / 36) * m * √(log₂ m)` for all sufficiently large
`m`. -/
theorem binaryToeplitz_additive_innerSize_of_flatCase
    (hflat : Arithmetic.Separation.TwoCases.FlatCase (AlgebraicClosure (ZMod 2))) :
    ∀ᶠ m : ℕ in atTop, ∀ (cir : Circuit Additive.signature m m),
      cir.Computes (Additive.interpretation (ZMod 2)) (fun x => binaryToeplitz m *ᵥ x) →
      batchFourierLowerConst / 36 * m * Real.sqrt (Real.logb 2 m) ≤ (cir.innerSize : ℝ) := by
  filter_upwards [binaryToeplitz_linearComplexity_of_flatCase hflat] with m hm
  intro cir hcomp
  exact hm.trans (Nat.cast_le.mpr (linearComplexity_le_additive_innerSize cir hcomp))

end Cslib.Circuits.ToeplitzLowerBound
