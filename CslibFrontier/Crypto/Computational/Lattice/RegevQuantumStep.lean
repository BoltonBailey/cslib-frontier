/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.CoherentAffineQFT
public import CslibFrontier.Crypto.Computational.Lattice.QuantumGaussianSampling.Truncation
public import CslibFrontier.Crypto.Computational.Lattice.ScaledDualLattice

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Crypto.Computational.SIS.Native
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance.QuantumMeasurement
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Finite-parameter quantum BDD-to-DGS step over dyadic gates

This module is a finite-parameter intermediate step toward the open `ROADMAP.md` line 45 landmark
(Regev's quantum worst-case to average-case lattice reduction, after [Regev2009]; archived umbrella
issue `#1213`), not a registered cited result in `CslibFrontierResults/`. It composes the coherent
affine-shift QFT pipeline (`Cslib.Quantum.coherentAffineQFTCodes`,
`Cslib.Quantum.exists_coherentAffineQFTCodes`), finite-grid quantum Gaussian Fourier sampling and
ball truncation (`Cslib.Crypto.closeTo_measure_shifted_qftNDCodes_of_unit`,
`Cslib.Crypto.qftDualSamplingError_le_expBound`,
`Cslib.Crypto.norm_normalize_truncatedLatticeGaussianVec_sub_le_exp`), and exact scaled integer
dual bases (`Cslib.Crypto.scaledDualBasis`, `Cslib.Crypto.scaledDualIntTable`,
`Cslib.Crypto.detIntTable`, `Cslib.Crypto.dualScaledDualEquiv`) into a uniform polynomial-time
quantum BDD-to-DGS step over unbounded-precision `Cslib.Quantum.DyadicGateCode`.

## Mathematical route

1. **BDD-driven uncomputation (`bddUncomputeBits`).** Given `(t, M, B₀)` with `B₀.det ≠ 0` and an
   LSB-first word encoding `y = affineLatticeShift B₀ M (2 ^ t) u z`, the decoder centers `y` to
   `y.valMinAbs`, queries `solve : List ℚ → List ℤ` on `qftGridTargetList M (2 ^ t) y`, and from
   the returned `v ∈ ℤⁿ` computes `u = (B₀.adjugate *ᵥ v) / B₀.det` (via `scaledDualIntTable`,
   `detIntTable`, and exact integer division) and `z = y.valMinAbs - M • v`, re-encoding
   `(u, z) mod 2 ^ t` LSB-first. Below half `ZLattice.minimum (intLattice B₀)` without wrap-around
   modulo `2 ^ t`, this inverts `affineShiftModPow2Bits` pointwise on `‖u‖ ≤ Ru, ‖z‖ ≤ M * d`
   wherever `solve` returns a `BDD.IsSolution`, in polynomial time for any polynomial-time `solve`.
2. **Executable QFT readout (`qftDualDecodeCoordsBits`).** Reads the first `n * t` bits as `n`
   big-endian `t`-bit blocks (matching `Cslib.Quantum.bitsEquivZModVec`), centers modulo `2 ^ t`,
   and computes the exact rational rounding of `qftDualDecodeCoords` in polynomial time.
3. **Product Gaussian input and dual `CloseTo` bound.** `productGaussianInputState n t W T rZ` is
   the normalized superposition over `(u, z) ∈ (ZMod (2 ^ t))ⁿ × (ZMod (2 ^ t))ⁿ` (LSB-first on the
   first `(n + n) * t` wires, zero ancillas) with amplitude proportional to
   `ρ_T(u.valMinAbs) * ρ_{rZ}(z.valMinAbs)`. For `t ≥ 1`, since `(-2 ^ (t - 1))² = (2 ^ (t - 1))²`,
   this factors into `2 * n` independent 1-D centered discrete Gaussians on
   `[-2 ^ (t - 1), 2 ^ (t - 1))` (squared-amplitude parameters `T² / 2`, `rZ² / 2`) in LSB-first
   two's complement (for `t = 0`, `ZMod 1 = {0}`). Without wrap-around, the ball
   `‖u‖ ≤ Ru, ‖z‖ ≤ M * d` embeds injectively and its complement mass is at most
   `2 ^ n * exp (-3 π Ru² / (2 T²)) + 2 ^ n * exp (-3 π d² / (2 s²))`, so `2 * √(tail)` is bounded
   by `qftTruncationError` (and `qftTruncationExpBound`). Composing any `prep` circuit (lifted from
   `wPrep` to `W ≥ max wPrep wCore`) with the core and applying
   `closeTo_measure_shifted_qftNDCodes_of_unit` gives `CloseTo` distance
   `ε_prep + 2 * qftTruncationExpBound + qftDualSamplingExpBound` to
   `ZLattice.discreteGaussian (intLattice B₀)* (1 / (√2 * s)) _ 0` (no smallness premise).
4. **Dual-to-primal transport (`qftPrimalDecode`, `exists_regevQuantumStepPrimalCodes_of_prep`).**
   Setting `B₀ = scaledDualBasis B = B.adjugateᵀ` (via `scaledDualIntTable`) and
   `s₀ = |det B| / (√2 * s')` (note `(M * s₀)² / 2 = M² * (det B)² / (4 * s'²)` is rational when
   `s'²` is) and pulling back along `(dualScaledDualEquiv hB).symm` via
   `closeTo_map_dualScaledDualEquiv_symm_iff` maps `qftDualDecode (scaledDualBasis B)` to
   `toVecℤ (B *ᵥ qftDualDecodeCoords (scaledDualBasis B) M Q y) ∈ intLattice B` and yields a
   `CloseTo` bound to `ZLattice.discreteGaussian (intLattice B) s' hs' 0`.

## Scope and limitations

* **Parameterized by state preparation and a deterministic BDD solver.** The input Gaussian
  state-preparation circuit `prep` and the classical BDD solver `solve` are caller-supplied
  parameters (not constructed here). The solver `solve : α × List ℚ → List ℤ` is deterministic
  and required to return a `BDD.IsSolution` on every truncation-ball grid target for the given
  instance `a : α` (which may carry fixed advice or an amplified random tape); constructing `prep`,
  averaging over a randomized BDD solver's failure set, compiling `DyadicGateCode` to a finite
  universal gate set, iterating the DGS loop, and deriving asymptotic `GapSVP`/`SIVP` reductions
  remain outside this module (`ROADMAP.md`, `#1213`).
* **Independent Gaussian-windowed formulation.** Inherits the spherical Gaussian window `ρ_T(u)`
  and `Matrix.Norms.L2Operator` / half-`L¹` `CloseTo` conventions of
  `CslibFrontier/Crypto/Computational/Lattice/QuantumGaussianSampling.lean`. Exact theorem-level
  correspondence with [Regev2009] is not claimed, and internal locators are omitted.
* **Dimension-zero boundary.** Because `ZLattice.minimum ⊥ = 0`, the joint hypotheses `0 ≤ d` and
  `2 * d < ZLattice.minimum (intLattice B₀)` hold only for `1 ≤ n`; `qftDualDecodeCoordsBits`,
  `productGaussianInputState`, `norm_productGaussianInputState`, and
  `dualScaledDualEquiv_symm_qftDualDecode` hold in all dimensions including `n = 0`.

## Main definitions

* `Cslib.Crypto.encBDDTargetQuery`: encoding `encProd enc (encList encRat)` for BDD target queries.
* `Cslib.Crypto.qftGridTargetList`: exact rational coordinate list representing `qftGridTarget`.
* `Cslib.Crypto.bddUncomputeBits`: executable BDD-driven classical uncomputation decoder.
* `Cslib.Crypto.qftDualDecodeCoordsBits`: executable bit-level QFT dual-basis coordinate readout.
* `Cslib.Crypto.productGaussianInputState`: normalized product discrete Gaussian input state.
* `Cslib.Crypto.qftPrimalDecode`: primal-lattice QFT readout via `scaledDualBasis B`.

## Main results

* `Cslib.Crypto.toLp_qftGridTargetList`: `qftGridTargetList` embeds to `qftGridTarget`.
* `Cslib.Crypto.bddUncomputeBits_affineShiftModPow2Bits`,
  `Cslib.Crypto.computableInPolyTime_bddUncomputeBits`: pointwise inversion and poly-time bound.
* `Cslib.Crypto.qftDualDecodeCoordsBits_ofMatrix`,
  `Cslib.Crypto.computableInPolyTime_qftDualDecodeCoordsBits`: exact readout and poly-time bound.
* `Cslib.Crypto.norm_productGaussianInputState`,
  `Cslib.Crypto.norm_run_sub_productGaussian_widen`,
  `Cslib.Crypto.norm_productGaussianInputState_sub_normalize_ball_le`: unconditional unit norm,
  register-widening invariance, and non-wrapping ball-restriction `ℓ²` bound.
* `Cslib.Crypto.closeTo_measureOut_qftDualDecode_of_norm_sub_le`,
  `Cslib.Crypto.closeTo_measureOut_coherentAffineQFTCodes_of_bdd`: `ℓ²`-to-dual-`CloseTo` bridge
  and explicit-circuit dual-lattice `CloseTo` bound using `qftTruncationError` and
  `qftDualSamplingError`.
* `Cslib.Crypto.exists_regevQuantumStepCoreCodes`,
  `Cslib.Crypto.exists_regevQuantumStepCodes_of_prep`: uniform poly-time `DyadicGateCode` families
  (core and `prep`-composed) with exponential dual-lattice `CloseTo` bounds.
* `Cslib.Crypto.dualScaledDualEquiv_symm_qftDualDecode`,
  `Cslib.Crypto.closeTo_map_qftPrimalDecode_iff`,
  `Cslib.Crypto.exists_regevQuantumStepPrimalCodes_of_prep`: dual-to-primal transport and family.

## References

Cited as background (internal section and lemma locators were not inspected and are omitted):

* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009]
-/

public section

namespace Cslib.Crypto

open Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.Quantum
open LinearMap.BilinForm (dualSubmodule)
open NormedSpace (normalize norm_normalize)
open ProbabilityTheory Turing.MultiTapeTM ZLattice
open scoped BigOperators ENNReal IntTable Matrix.Norms.L2Operator Real RealInnerProductSpace
  _root_.Matrix

/-! ### 1. BDD-driven classical uncomputation decoder and QFT coordinate readout -/

/-- Framed binary encoding of a parameterized rational BDD target query `(a, target)`, pairing an
instance/advice encoding `enc` with the framed list of exact binary rationals `encList encRat`. -/
abbrev encBDDTargetQuery {α : Type} (enc : α ↪ List Bool) : α × List ℚ ↪ List Bool :=
  encProd enc (encList encRat)

/-- Exact rational coordinate list `[(y i).valMinAbs / M]_{i < n}` representing
`qftGridTarget M Q y` as a `List ℚ` query for a classical BDD solver. -/
@[expose] def qftGridTargetList {n : ℕ} (M Q : ℕ) (y : Fin n → ZMod Q) : List ℚ :=
  List.ofFn fun i => ((y i).valMinAbs : ℚ) / (M : ℚ)

/-- Embedding `qftGridTargetList M Q y` into `EuclideanSpace ℝ (Fin n)` yields
`qftGridTarget M Q y` (including at `M = 0`, where both sides are `0`). -/
theorem toLp_qftGridTargetList {n : ℕ} (M Q : ℕ) (y : Fin n → ZMod Q) :
    (WithLp.toLp 2 fun i : Fin n => ((qftGridTargetList M Q y).getD i.val 0 : ℝ)) =
      qftGridTarget M Q y := by
  ext i
  simp only [qftGridTargetList, qftGridTarget, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    i.isLt, ↓reduceDIte, Option.getD_some, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
    PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]

private theorem buildBinary_emod_eq_encodeVecModPow2 {n t : ℕ} (f : ℕ → ℤ) :
    Cslib.Matrix.buildBinary n 1 t (fun i _ => (f i % ((2 ^ t : ℕ) : ℤ)).toNat) =
      encodeVecModPow2 (fun i : Fin n => (f i.val : ZMod (2 ^ t))) := by
  have : NeZero (2 ^ t) := ⟨Nat.ne_of_gt (Nat.two_pow_pos t)⟩
  rw [← Cslib.Matrix.toBinary_ofBinary (Cslib.Matrix.length_buildBinary n 1 t _),
    Cslib.Matrix.ofBinary_buildBinary, encodeVecModPow2]
  congr 1
  ext i j
  simp only [Matrix.of_apply, ZMod.toNat_emod_eq_val, ZMod.natCast_zmod_val]

/-- On encoded integer-vector pairs `(u, z)`, `affineShiftVec` for `⟨t, M, RowTable.ofMatrix B₀⟩`
equals `affineLatticeShift B₀ M (2 ^ t) u z`. -/
theorem affineShiftVec_ofMatrix_intCast {n : ℕ} (B₀ : Matrix (Fin n) (Fin n) ℤ)
    (M t : ℕ) (u z : Fin n → ℤ) :
    affineShiftVec ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩
        (encodeVecModPow2 (fun i => (u i : ZMod (2 ^ t))) ++
          encodeVecModPow2 (fun i => (z i : ZMod (2 ^ t)))) =
      affineLatticeShift B₀ M (2 ^ t) u z := by
  refine (affineShiftVec_encodeVec ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩
    (fun i => (u i : ZMod (2 ^ t))) (fun i => (z i : ZMod (2 ^ t)))).trans (funext fun i => ?_)
  simp only [RowTable.toMatrix_ofMatrix, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, affineLatticeShift, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Int.cast_sum]
  rfl

/-- Executable classical BDD-driven uncomputation decoder for `affineShiftModPow2Bits`. Given
instance parameters `inst = (t, M, B₀)`, a classical BDD solver `solve : List ℚ → List ℤ` returning
a candidate lattice vector in `ℤⁿ`, and an LSB-first `n * t`-bit word `yWord`, it centers each
`t`-bit coordinate modulo `2 ^ t`, queries `solve` on `y / M`, recovers
`u = (B₀.adjugate *ᵥ v) / B₀.det` via `scaledDualIntTable` and `detIntTable` and `z = y - M • v`,
and encodes `(u, z) mod 2 ^ t` as `(n + n) * t` LSB-first bits. Total on all inputs (division by
zero defaults to `0`). -/
def bddUncomputeBits (inst : AffineShiftInstance) (solve : List ℚ → List ℤ)
    (yWord : List Bool) : List Bool :=
  let n := inst.basis.numRows
  let t := inst.bitWidth
  let Q : ℕ := 2 ^ t
  let yInt : List ℤ := (List.range n).map fun i =>
    valMinAbsResidue Q (Cslib.Matrix.binaryEntry 1 t yWord i 0)
  let target : List ℚ := yInt.map fun c : ℤ => (c : ℚ) / (inst.scale : ℚ)
  let v : List ℤ := solve target
  let adjT := scaledDualIntTable inst.basis
  let det := detIntTable inst.basis
  let uWord := Cslib.Matrix.buildBinary n 1 t fun j _ =>
    ((((List.range n).map fun i => adjT.entry i j * v.getD i 0).sum / det) % (Q : ℤ)).toNat
  let zWord := Cslib.Matrix.buildBinary n 1 t fun i _ =>
    ((yInt.getD i 0 - inst.scale * v.getD i 0) % (Q : ℤ)).toNat
  uWord ++ zWord

/-- `bddUncomputeBits` always emits `(n + n) * t` bits, where `n = inst.basis.numRows` and
`t = inst.bitWidth`. -/
@[simp] theorem length_bddUncomputeBits (inst : AffineShiftInstance) (solve : List ℚ → List ℤ)
    (yWord : List Bool) :
    (bddUncomputeBits inst solve yWord).length =
      (inst.basis.numRows + inst.basis.numRows) * inst.bitWidth := by
  simp only [bddUncomputeBits, List.length_append, Cslib.Matrix.length_buildBinary, mul_one,
    Nat.add_mul]

private theorem adjugate_dot_mulVec_ediv {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℤ}
    (hB₀ : B₀.det ≠ 0) (u : Fin n → ℤ) (v : List ℤ)
    (hv : ∀ i : Fin n, v.getD i.val 0 = (B₀ *ᵥ u) i) (j : Fin n) :
    ((List.range n).map fun i =>
      (RowTable.ofMatrix (scaledDualBasis B₀)).entry i j.val * v.getD i 0).sum / B₀.det = u j := by
  have hsum : ((List.range n).map fun i =>
      (RowTable.ofMatrix (scaledDualBasis B₀)).entry i j.val * v.getD i 0).sum =
      (B₀.adjugate *ᵥ (B₀ *ᵥ u)) j := by
    rw [List.map_range_eq_ofFn, List.sum_ofFn, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RowTable.entry_ofMatrix_of_lt _ i.isLt j.isLt, scaledDualBasis, Matrix.transpose_apply,
      hv i]
  rw [hsum, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, Int.mul_ediv_cancel_left (u j) hB₀]

/-- **Pointwise exact inversion of `affineShiftModPow2Bits` by `bddUncomputeBits`**: for a
full-rank integer basis `B₀`, `M > 0`, decoding radius `d` with `2 * d < minimum (intLattice B₀)`,
and no wrap-around modulo `2 ^ t`, whenever `solve` returns a `BDD.IsSolution` on the exact
rational target `qftGridTargetList M (2 ^ t) (affineLatticeShift B₀ M (2 ^ t) u z)` for a pair
`(u, z)` in `‖u‖ ≤ Ru, ‖z‖ ≤ M * d`, `bddUncomputeBits` recovers the exact encoded `(u, z)` word. -/
theorem bddUncomputeBits_affineShiftModPow2Bits {n M t : ℕ}
    {B₀ : Matrix (Fin n) (Fin n) ℤ} (hB₀ : B₀.det ≠ 0) (hM : 0 < M) {Ru d : ℝ}
    (hd : 2 * d < minimum (intLattice B₀))
    (hnoWrap : 2 * (M : ℝ) * (‖matR B₀‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ))
    {solve : List ℚ → List ℤ} {u z : Fin n → ℤ}
    (hu : ‖toVecℤ u‖ ≤ Ru) (hz : ‖toVecℤ z‖ ≤ (M : ℝ) * d)
    (hsol : BDD.IsSolution (intLattice B₀) d
      (qftGridTarget M (2 ^ t) (affineLatticeShift B₀ M (2 ^ t) u z))
      (toVecℤ fun i : Fin n =>
        (solve (qftGridTargetList M (2 ^ t) (affineLatticeShift B₀ M (2 ^ t) u z))).getD
          i.val 0)) :
    bddUncomputeBits ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ solve
        (affineShiftModPow2Bits ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩
          (encodeVecModPow2 (fun i => (u i : ZMod (2 ^ t))) ++
            encodeVecModPow2 (fun i => (z i : ZMod (2 ^ t))))) =
      encodeVecModPow2 (fun i => (u i : ZMod (2 ^ t))) ++
        encodeVecModPow2 (fun i => (z i : ZMod (2 ^ t))) := by
  have : NeZero (2 ^ t) := ⟨Nat.ne_of_gt (Nat.two_pow_pos t)⟩
  set y := affineLatticeShift B₀ M (2 ^ t) u z
  have hyInt : ((List.range n).map fun i =>
      valMinAbsResidue (2 ^ t) (Cslib.Matrix.binaryEntry 1 t (encodeVecModPow2 y) i 0)) =
      List.ofFn fun i : Fin n => (y i).valMinAbs := by
    rw [List.map_range_eq_ofFn]
    exact congrArg List.ofFn (funext fun i => by
      have hbe : Cslib.Matrix.binaryEntry 1 t (encodeVecModPow2 y) i.val 0 = (y i).val := by
        rw [← ZMod.val_natCast_of_lt (Cslib.Matrix.binaryEntry_lt 1 t _ i.val 0)]
        exact congrArg ZMod.val
          (Cslib.Matrix.binaryEntry_toBinary (Matrix.of fun (r : Fin n) (_ : Fin 1) => y r) i 0)
      rw [hbe, valMinAbsResidue_val])
  have htgt : (List.ofFn fun i : Fin n => (y i).valMinAbs).map
      (fun c : ℤ => (c : ℚ) / ((M : ℤ) : ℚ)) = qftGridTargetList M (2 ^ t) y := by
    simp only [List.map_ofFn, Function.comp_def, Int.cast_natCast, qftGridTargetList]
  have hval := (bdd_isSolution_affineLatticeShift B₀ hM hnoWrap hu hz).1
  have hvEq : (fun i : Fin n => (solve (qftGridTargetList M (2 ^ t) y)).getD i.val 0) = B₀ *ᵥ u :=
    toVecℤ_injective (eq_of_bdd_isSolution_affineLatticeShift hB₀ hM hd hnoWrap hu hz hsol).1
  have hsh : affineShiftModPow2Bits ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩
      (encodeVecModPow2 (fun i => (u i : ZMod (2 ^ t))) ++
        encodeVecModPow2 (fun i => (z i : ZMod (2 ^ t)))) = encodeVecModPow2 y :=
    (encodeVecModPow2_affineShiftVec _ _).symm.trans
      (congrArg encodeVecModPow2 (affineShiftVec_ofMatrix_intCast B₀ M t u z))
  rw [hsh, bddUncomputeBits]
  dsimp only [RowTable.numRows_ofMatrix]
  rw [hyInt, htgt, scaledDualIntTable_ofMatrix, detIntTable_ofMatrix,
    buildBinary_emod_eq_encodeVecModPow2, buildBinary_emod_eq_encodeVecModPow2]
  congr 1
  · congr 1
    funext j
    rw [adjugate_dot_mulVec_ediv hB₀ u _ (fun i => congrFun hvEq i) j]
  · congr 1
    funext i
    have hget : (List.ofFn fun k : Fin n => (y k).valMinAbs).getD i.val 0 = (y i).valMinAbs := by
      simp [List.getD_eq_getElem?_getD, i.isLt]
    rw [hget, hval i, congrFun hvEq i, add_sub_cancel_left]

/-- Executable bit-level dual-basis coordinate rounding for a big-endian QFT measurement word
`yWord`. Reads the first `n * t` bits (zero-padded if short, ignoring trailing bits) as `n`
big-endian `t`-bit blocks matching `Cslib.Quantum.bitsEquivZModVec`, centers each coordinate modulo
`2 ^ t`, and computes `round (M * (∑_i B₀[i, j] * y_i.valMinAbs) / 2 ^ t)` for each `j < n`. -/
def qftDualDecodeCoordsBits (inst : AffineShiftInstance) (yWord : List Bool) : List ℤ :=
  let n := inst.basis.numRows
  let t := inst.bitWidth
  let Q : ℕ := 2 ^ t
  let yInt : List ℤ := (List.range n).map fun i =>
    valMinAbsResidue Q (Cslib.BitString.binaryValue (Cslib.BitString.listRow t i yWord))
  (List.range n).map fun j =>
    let dot : ℤ := ((List.range n).map fun i => inst.basis.entry i j * yInt.getD i 0).sum
    round (((inst.scale * dot : ℤ) : ℚ) / (Q : ℚ))

private theorem binaryValue_ofFn_eq_bitsToNatBE :
    ∀ {t : ℕ} (f : Fin t → Bool),
      Cslib.BitString.binaryValue (List.ofFn f) = bitsToNatBE t f
  | 0, f => by simp [Cslib.BitString.binaryValue, bitsToNatBE]
  | t + 1, f => by
    rw [List.ofFn_succ', List.concat_eq_append, Cslib.BitString.binaryValue, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    change 2 * Cslib.BitString.binaryValue (List.ofFn (f ∘ Fin.castSucc)) + (f (Fin.last t)).toNat =
      bitsToNatBE (t + 1) f
    rw [binaryValue_ofFn_eq_bitsToNatBE (f ∘ Fin.castSucc), bitsToNatBE, bitsToNatBE,
      Fin.sum_univ_castSucc, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hpow : t + 1 - 1 - i.val = (t - 1 - i.val) + 1 := by omega
      simp only [Function.comp_apply, Fin.val_castSucc, hpow, pow_succ']
      split_ifs <;> simp
    · simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero]
      cases f (Fin.last t) <;> rfl

/-- Exact agreement of `qftDualDecodeCoordsBits` with `qftDualDecodeCoords` on every raw bit word
`yWord` (zero-padded or truncated to `n * t` bits via `Cslib.BitString.ofList`), with no
invertibility or positivity hypotheses. -/
theorem qftDualDecodeCoordsBits_ofMatrix {n : ℕ} (B₀ : Matrix (Fin n) (Fin n) ℤ) (M t : ℕ)
    (yWord : List Bool) :
    qftDualDecodeCoordsBits ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ yWord =
      List.ofFn (qftDualDecodeCoords B₀ M (2 ^ t)
        (bitsEquivZModVec t n (BitString.ofList (n * t) yWord))) := by
  have : NeZero (2 ^ t) := ⟨Nat.ne_of_gt (Nat.two_pow_pos t)⟩
  set y := bitsEquivZModVec t n (BitString.ofList (n * t) yWord)
  have hyInt : ((List.range n).map fun i =>
      valMinAbsResidue (2 ^ t) (Cslib.BitString.binaryValue (Cslib.BitString.listRow t i yWord))) =
      List.ofFn fun i : Fin n => (y i).valMinAbs := by
    rw [List.map_range_eq_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    have hrow : Cslib.BitString.listRow t i.val yWord =
        List.ofFn (fun j : Fin t => yWord.getD (i.val * t + j.val) false) :=
      List.ext_getElem (by simp) fun j hj _ => by
        simp only [List.getElem_ofFn, Cslib.BitString.getElem_listRow (by simpa using hj)]
    have hval : (y i).val = bitsToNatBE t (fun j : Fin t => yWord.getD (i.val * t + j.val) false) :=
      by
        dsimp only [y]
        rw [bitsEquivZModVec_apply, bitsEquivZMod_val]
        refine congrArg (bitsToNatBE t) (funext fun j => ?_)
        change yWord.getD (blockEmb _ _ j).val false = yWord.getD (i.val * t + j.val) false
        rw [blockEmb_apply_val]
        exact congrArg (yWord.getD · false) (by omega)
    rw [hrow, binaryValue_ofFn_eq_bitsToNatBE, ← hval, valMinAbsResidue_val]
  rw [qftDualDecodeCoordsBits]
  dsimp only [RowTable.numRows_ofMatrix]
  rw [hyInt, List.map_range_eq_ofFn]
  refine congrArg List.ofFn (funext fun j => ?_)
  simp only [qftDualDecodeCoords, List.map_range_eq_ofFn, List.sum_ofFn]
  congr 1
  have hdot : (∑ i : Fin n, (RowTable.ofMatrix B₀).entry i.val j.val *
      (List.ofFn fun k : Fin n => (y k).valMinAbs).getD i.val 0) =
      ∑ i : Fin n, B₀ i j * (y i).valMinAbs :=
    Finset.sum_congr rfl fun i _ => by
      rw [RowTable.entry_ofMatrix_of_lt _ i.isLt j.isLt]
      simp [List.getD_eq_getElem?_getD, i.isLt]
  rw [hdot]
  push_cast
  rfl

section PolyTime

open ComputableInPolyTime

attribute [local irreducible] encRat encIntBin encNat encUnary IntTable.enc encAffineShiftInstance

/-- `bddUncomputeBits` is computable in polynomial time on multi-tape Turing machines whenever the
instance map `inst` and the parameterized classical BDD solver `solve` are computable in polynomial
time. -/
@[fun_prop]
theorem computableInPolyTime_bddUncomputeBits {α : Type} {enc : α ↪ List Bool}
    {inst : α → AffineShiftInstance} {solve : α × List ℚ → List ℤ}
    (hinst : ComputableInPolyTime inst enc encAffineShiftInstance)
    (hsolve : ComputableInPolyTime solve (encBDDTargetQuery enc) (encList encIntBin)) :
    ComputableInPolyTime
      (fun p : α × List Bool => bddUncomputeBits (inst p.1) (fun tgt => solve (p.1, tgt)) p.2)
      (encProd enc encBits) encBits := by
  let yIntFn : α × List Bool → List ℤ := fun p =>
    (List.range (inst p.1).basis.numRows).map fun i =>
      valMinAbsResidue (2 ^ (inst p.1).bitWidth)
        (Cslib.Matrix.binaryEntry 1 (inst p.1).bitWidth p.2 i 0)
  let tgtFn : α × List Bool → List ℚ := fun p =>
    (yIntFn p).map fun c : ℤ => (c : ℚ) / ((inst p.1).scale : ℚ)
  let vFn : α × List Bool → List ℤ := fun p => solve (p.1, tgtFn p)
  have hi : ComputableInPolyTime (fun p : α × List Bool => inst p.1)
      (encProd enc encBits) encAffineShiftInstance := hinst.comp (fst enc encBits)
  have hyInt : ComputableInPolyTime yIntFn (encProd enc encBits) (encList encIntBin) := by
    polytime [yIntFn]
  have htgt : ComputableInPolyTime tgtFn (encProd enc encBits) (encList encRat) := by
    have _ := rat_intCast
    exact mapWithInput hyInt (by polytime)
  have hv : ComputableInPolyTime vFn (encProd enc encBits) (encList encIntBin) :=
    hsolve.comp ((fst enc encBits).prod htgt)
  have hadj : ComputableInPolyTime (fun p : α × List Bool => scaledDualIntTable (inst p.1).basis)
      (encProd enc encBits) IntTable.enc := by polytime
  have hdet : ComputableInPolyTime (fun p : α × List Bool => detIntTable (inst p.1).basis)
      (encProd enc encBits) encIntBin := by polytime
  have hbody : ∀ (yF vF : α × List Bool → List ℤ) (adjF : α × List Bool → IntTable)
      (detF : α × List Bool → ℤ),
      ComputableInPolyTime yF (encProd enc encBits) (encList encIntBin) →
      ComputableInPolyTime vF (encProd enc encBits) (encList encIntBin) →
      ComputableInPolyTime adjF (encProd enc encBits) IntTable.enc →
      ComputableInPolyTime detF (encProd enc encBits) encIntBin →
      ComputableInPolyTime (fun p : α × List Bool =>
        Cslib.Matrix.buildBinary (inst p.1).basis.numRows 1 (inst p.1).bitWidth (fun j _ =>
          ((((List.range (inst p.1).basis.numRows).map fun i =>
            (adjF p).entry i j * (vF p).getD i 0).sum / detF p) %
            ((2 ^ (inst p.1).bitWidth : ℕ) : ℤ)).toNat) ++
        Cslib.Matrix.buildBinary (inst p.1).basis.numRows 1 (inst p.1).bitWidth (fun i _ =>
          (((yF p).getD i 0 - (inst p.1).scale * (vF p).getD i 0) %
            ((2 ^ (inst p.1).bitWidth : ℕ) : ℤ)).toNat))
        (encProd enc encBits) encBits := by
    intro yF vF adjF detF hyF hvF hadjF hdetF
    refine bitsAppend (matrixBuildBinary (by polytime) (by polytime) (by polytime) ?_)
      (matrixBuildBinary (by polytime) (by polytime) (by polytime) ?_)
    · polytime [Cslib.RowTable.entry]
    · polytime
  exact hbody yIntFn vFn _ _ hyInt hv hadj hdet

/-- `qftDualDecodeCoordsBits` is computable in polynomial time on multi-tape Turing machines. -/
@[fun_prop]
theorem computableInPolyTime_qftDualDecodeCoordsBits :
    ComputableInPolyTime
      (fun p : AffineShiftInstance × List Bool => qftDualDecodeCoordsBits p.1 p.2)
      (encProd encAffineShiftInstance encBits) (encList encIntBin) := by
  have hyInt : ComputableInPolyTime
      (fun p : AffineShiftInstance × List Bool => (List.range p.1.basis.numRows).map fun i =>
        valMinAbsResidue (2 ^ p.1.bitWidth)
          (Cslib.BitString.binaryValue (Cslib.BitString.listRow p.1.bitWidth i p.2)))
      (encProd encAffineShiftInstance encBits) (encList encIntBin) := by
    polytime
  have _ := rat_intCast
  have _ := rat_natCast
  unfold qftDualDecodeCoordsBits
  dsimp only
  refine mapWithInput (unary_range' (by polytime)) ?_
  polytime [Cslib.RowTable.entry]

end PolyTime

/-! ### 2. Product discrete Gaussian input state and `L²` uncomputation bridge -/

/-- Normalized `2 * n`-coordinate product discrete Gaussian superposition on the first
`(n + n) * t` qubits of a `W`-qubit register (when `(n + n) * t ≤ W`, with remaining qubits in
`|0⟩`; `inputState W` truncates longer words if `W < (n + n) * t`), storing
`(u, z) ∈ (ZMod (2 ^ t))ⁿ × (ZMod (2 ^ t))ⁿ` in the LSB-first layout
`encodeVecModPow2 u ++ encodeVecModPow2 z` of `affineShiftModPow2Bits` with amplitude proportional
to `ρ_T(u.valMinAbs) * ρ_{rZ}(z.valMinAbs)`. For `t ≥ 1`, since `(-2 ^ (t - 1))² = (2 ^ (t - 1))²`,
this agrees with the product of `n` width-`T` and `n` width-`rZ` centered 1-D discrete Gaussian
states on `[-2 ^ (t - 1), 2 ^ (t - 1))` converted to LSB-first two's complement modulo `2 ^ t` (for
`t = 0`, `ZMod 1 = {0}` and the state is `|0⟩`). -/
@[expose] noncomputable def productGaussianInputState (n t W : ℕ) (T rZ : ℝ) : Qubits W :=
  normalize
    (∑ p : (Fin n → ZMod (2 ^ t)) × (Fin n → ZMod (2 ^ t)),
      ((gaussianWeight T (toVecℤ fun i => (p.1 i).valMinAbs) *
        gaussianWeight rZ (toVecℤ fun i => (p.2 i).valMinAbs) : ℝ) : ℂ) •
        ket (inputState W (encodeVecModPow2 p.1 ++ encodeVecModPow2 p.2)))

private noncomputable def zmodPairWeight {n t : ℕ} (T rZ : ℝ)
    (p : (Fin n → ZMod (2 ^ t)) × (Fin n → ZMod (2 ^ t))) : ℝ :=
  gaussianWeight T (toVecℤ fun i => (p.1 i).valMinAbs) *
    gaussianWeight rZ (toVecℤ fun i => (p.2 i).valMinAbs)

private theorem zmodPairWeight_pos {n t : ℕ} (T rZ : ℝ)
    (p : (Fin n → ZMod (2 ^ t)) × (Fin n → ZMod (2 ^ t))) : 0 < zmodPairWeight T rZ p :=
  mul_pos (gaussianWeight_pos _ _) (gaussianWeight_pos _ _)

/-- `productGaussianInputState` is unconditionally a unit vector (every summand has strictly
positive real weight, so the unnormalized superposition is nonzero). -/
@[simp] theorem norm_productGaussianInputState (n t W : ℕ) (T rZ : ℝ) :
    ‖productGaussianInputState n t W T rZ‖ = 1 := by
  refine norm_normalize fun h0 => ?_
  let b (p : (Fin n → ZMod (2 ^ t)) × (Fin n → ZMod (2 ^ t))) : Fin W → Bool :=
    inputState W (encodeVecModPow2 p.1 ++ encodeVecModPow2 p.2)
  have hre := congrArg (fun v : Qubits W => (v.ofLp (b (0, 0))).re) h0
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, ket_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Complex.re_sum, apply_ite Complex.re,
    Complex.ofReal_re, Complex.zero_re, WithLp.ofLp_zero, Pi.zero_apply] at hre
  have hle := Finset.single_le_sum
    (f := fun p => if b (0, 0) = b p then zmodPairWeight T rZ p else 0)
    (fun p _ => by split_ifs <;> linarith [zmodPairWeight_pos T rZ p])
    (Finset.mem_univ ((0, 0) : (Fin n → ZMod (2 ^ t)) × (Fin n → ZMod (2 ^ t))))
  rw [ite_eq_left rfl] at hle
  change (∑ p, if b (0, 0) = b p then zmodPairWeight T rZ p else 0) = 0 at hre
  linarith [zmodPairWeight_pos (n := n) (t := t) T rZ (0, 0)]

private def vecPairEquiv (n t : ℕ) :
    ((Fin n → ZMod (2 ^ t)) × (Fin n → ZMod (2 ^ t))) ≃ BitString ((n + n) * t) where
  toFun p := BitString.ofList ((n + n) * t) (encodeVecModPow2 p.1 ++ encodeVecModPow2 p.2)
  invFun x :=
    (fun i => Cslib.Matrix.ofBinary n 1 t ((List.ofFn x).take (n * t)) i 0,
      fun i => Cslib.Matrix.ofBinary n 1 t ((List.ofFn x).drop (n * t)) i 0)
  left_inv p := by
    have hlen : (encodeVecModPow2 p.1 ++ encodeVecModPow2 p.2).length = (n + n) * t := by
      simp [Nat.add_mul]
    have h1 : (encodeVecModPow2 p.1).length = n * t := by simp
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      simp only [BitString.ofFn_ofList hlen, List.take_left' h1, List.drop_left' h1,
        encodeVecModPow2, Cslib.Matrix.ofBinary_toBinary, Matrix.of_apply]
  right_inv x := by
    have hmk (w : List Bool) (hw : w.length = n * t) :
        encodeVecModPow2 (fun i => Cslib.Matrix.ofBinary n 1 t w i 0) = w := by
      have hA : (Matrix.of fun (i : Fin n) (_ : Fin 1) => Cslib.Matrix.ofBinary n 1 t w i 0) =
          Cslib.Matrix.ofBinary n 1 t w := by
        ext i j
        rw [Matrix.of_apply, Fin.fin_one_eq_zero j]
      change Cslib.Matrix.toBinary (Matrix.of _) = w
      rw [hA, Cslib.Matrix.toBinary_ofBinary (by simpa using hw)]
    have htake : ((List.ofFn x).take (n * t)).length = n * t := by
      simp [Nat.add_mul]
    have hdrop : ((List.ofFn x).drop (n * t)).length = n * t := by
      simp [Nat.add_mul]
    dsimp only
    rw [hmk _ htake, hmk _ hdrop, List.take_append_drop, BitString.ofList_ofFn]

private theorem ofFn_vecPairEquiv {n t : ℕ}
    (p : (Fin n → ZMod (2 ^ t)) × (Fin n → ZMod (2 ^ t))) :
    List.ofFn (vecPairEquiv n t p) = encodeVecModPow2 p.1 ++ encodeVecModPow2 p.2 :=
  BitString.ofFn_ofList (by simp [Nat.add_mul])

private noncomputable def zmodPairNorm (n t : ℕ) (T rZ : ℝ) : ℝ :=
  √(∑ p : (Fin n → ZMod (2 ^ t)) × (Fin n → ZMod (2 ^ t)), zmodPairWeight T rZ p ^ 2)

private theorem zmodPairNorm_pos (n t : ℕ) (T rZ : ℝ) : 0 < zmodPairNorm n t T rZ :=
  Real.sqrt_pos.mpr <| Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨(0, 0), Finset.mem_univ _, sq_pos_of_pos (zmodPairWeight_pos T rZ (0, 0))⟩

private noncomputable def productGaussianAmp (n t : ℕ) (T rZ : ℝ)
    (x : BitString ((n + n) * t)) : ℂ :=
  ((zmodPairWeight T rZ ((vecPairEquiv n t).symm x) / zmodPairNorm n t T rZ : ℝ) : ℂ)

private theorem productGaussianInputState_eq_sum_amp {n t W : ℕ} (hW : (n + n) * t ≤ W)
    (T rZ : ℝ) :
    productGaussianInputState n t W T rZ =
      ∑ x : BitString ((n + n) * t), productGaussianAmp n t T rZ x •
        ket (inputState W (List.ofFn x ++ List.ofFn (0 : BitString (n * t)))) := by
  let b (p : (Fin n → ZMod (2 ^ t)) × (Fin n → ZMod (2 ^ t))) : BitString W :=
    inputState W (encodeVecModPow2 p.1 ++ encodeVecModPow2 p.2)
  have hbinj : Function.Injective b := fun p₁ p₂ h => by
    have hl := inputState_inj (by simp) (by simpa [Nat.add_mul] using hW) h
    exact (vecPairEquiv n t).injective (by
      simpa only [vecPairEquiv, Equiv.coe_fn_mk] using
        congrArg (BitString.ofList ((n + n) * t)) hl)
  have hnorm : ‖∑ p, ((zmodPairWeight T rZ p : ℝ) : ℂ) • ket (b p)‖ = zmodPairNorm n t T rZ := by
    rw [norm_sum_smul_ket_of_injOn hbinj.injOn, zmodPairNorm]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change normalize (∑ p, ((zmodPairWeight T rZ p : ℝ) : ℂ) • ket (b p)) = _
  rw [NormedSpace.normalize, hnorm, ← Complex.coe_smul, Finset.smul_sum,
    ← (vecPairEquiv n t).sum_comp (fun x => productGaussianAmp n t T rZ x •
      ket (inputState W (List.ofFn x ++ List.ofFn (0 : BitString (n * t)))))]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hzero : List.ofFn (0 : BitString (n * t)) = List.replicate (n * t) false :=
    List.ofFn_const _ false
  rw [smul_smul, ← Complex.ofReal_mul, inv_mul_eq_div, productGaussianAmp,
    Equiv.symm_apply_apply, ofFn_vecPairEquiv, hzero, inputState_append_replicate_false]

private theorem sum_norm_sq_productGaussianAmp (n t : ℕ) (T rZ : ℝ) :
    ∑ x : BitString ((n + n) * t), ‖productGaussianAmp n t T rZ x‖ ^ 2 = 1 := by
  have hZ : 0 < zmodPairNorm n t T rZ := zmodPairNorm_pos n t T rZ
  rw [← (vecPairEquiv n t).sum_comp]
  simp only [productGaussianAmp, Equiv.symm_apply_apply, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, div_pow, ← Finset.sum_div]
  have hsq : zmodPairNorm n t T rZ ^ 2 =
      ∑ p : (Fin n → ZMod (2 ^ t)) × (Fin n → ZMod (2 ^ t)), zmodPairWeight T rZ p ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [← hsq, div_self (sq_pos_of_pos hZ).ne']

private theorem embedState_blockEmb_zero_inputState {w W : ℕ} (h : 0 + w ≤ W)
    {l : List Bool} (hl : l.length ≤ w) :
    embedState (blockEmb 0 h) (inputState W []) (ket (inputState w l)) = ket (inputState W l) := by
  rw [embedState_ket, glue_blockEmb_inputState h [] rfl, List.nil_append, ofFn_inputState hl,
    inputState_append_replicate_false]

private theorem wellFormed_mono {w W : ℕ} (h : w ≤ W) {g : DyadicGateCode} (hg : g.WellFormed w) :
    g.WellFormed W := by
  have hg' := hg.shift (by omega : 0 + w ≤ W)
  rwa [DyadicGateCode.shift_zero] at hg'

/-- Widening a well-formed `w`-qubit dyadic state-preparation circuit to `W ≥ w` qubits (with
`(n + n) * t ≤ w`) preserves its `ℓ²` distance from `productGaussianInputState`. -/
theorem norm_run_sub_productGaussian_widen {n t w W : ℕ} {prep : List DyadicGateCode}
    (hWF : ∀ g ∈ prep, g.WellFormed w) (hnt : (n + n) * t ≤ w) (hw : w ≤ W) (T rZ : ℝ) :
    ‖(Circuit.ofDyadicCodes W prep).run (inputState W []) -
        productGaussianInputState n t W T rZ‖ =
      ‖(Circuit.ofDyadicCodes w prep).run (inputState w []) -
        productGaussianInputState n t w T rZ‖ := by
  have h0 : 0 + w ≤ W := by omega
  let e := blockEmb 0 h0
  have hC : Circuit.ofDyadicCodes W prep = (Circuit.ofDyadicCodes w prep).mapWires e := by
    have hmap := Circuit.ofDyadicCodes_map_shift h0 hWF
    rwa [show DyadicGateCode.shift 0 = id from funext DyadicGateCode.shift_zero,
      List.map_id] at hmap
  have hrun : (Circuit.ofDyadicCodes W prep).run (inputState W []) =
      embedState e (inputState W []) ((Circuit.ofDyadicCodes w prep).run (inputState w [])) := by
    rw [Circuit.run, Circuit.run, hC,
      ← embedState_blockEmb_zero_inputState h0 (l := []) (Nat.zero_le w),
      Circuit.eval_mapWires_embedState]
  have hstate : productGaussianInputState n t W T rZ =
      embedState e (inputState W []) (productGaussianInputState n t w T rZ) := by
    have hnorm (v : Qubits w) : embedState e (inputState W []) (NormedSpace.normalize v) =
        NormedSpace.normalize (embedState e (inputState W []) v) := by
      simp only [NormedSpace.normalize, LinearIsometry.norm_map, ← Complex.coe_smul, map_smul]
    rw [productGaussianInputState, productGaussianInputState, hnorm, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, embedState_blockEmb_zero_inputState h0 (by simpa [Nat.add_mul] using hnt)]
  rw [hrun, hstate, ← map_sub, LinearIsometry.norm_map]

/-- Every nonsingular integer matrix of positive dimension has `L²` operator norm at least `1`. -/
theorem one_le_norm_matR_of_det_ne_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) (i : Fin n) : (1 : ℝ) ≤ ‖matR B‖ := by
  let e : Fin n → ℤ := Pi.single i 1
  have he0 : e ≠ 0 := fun h => (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa [e] using congrFun h i)
  have hBe0 : B *ᵥ e ≠ 0 := fun h =>
    he0 (Matrix.mulVec_injective_of_det_ne_zero hB (h.trans (Matrix.mulVec_zero B).symm))
  obtain ⟨j, hj⟩ : ∃ j, (B *ᵥ e) j ≠ 0 := by
    by_contra h
    push Not at h
    exact hBe0 (funext h)
  have h1 : (1 : ℝ) ≤ ‖toVecℤ (B *ᵥ e)‖ :=
    (by exact_mod_cast Int.one_le_abs hj : (1 : ℝ) ≤ |((B *ᵥ e) j : ℝ)|).trans
      (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (toVecℤ (B *ᵥ e)) j)
  have hmul : ‖toVecℤ (B *ᵥ e)‖ ≤ ‖matR B‖ * ‖toVecℤ e‖ := by
    rw [show toVecℤ (B *ᵥ e) = WithLp.toLp 2 (matR B *ᵥ fun k => (e k : ℝ)) from
      PiLp.ext fun k => congrFun (ofLp_toVecℤ_mulVec B e) k]
    exact Matrix.l2_opNorm_mulVec (matR B) (fun k => (e k : ℝ))
  have hne : ‖toVecℤ e‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e, Pi.single_apply]
  rw [hne, mul_one] at hmul
  exact h1.trans hmul

private theorem valMinAbs_intCast_of_norm_le {n t : ℕ} {v : Fin n → ℤ} {r : ℝ}
    (hv : ‖toVecℤ v‖ ≤ r) (hr : 2 * r < ((2 ^ t : ℕ) : ℝ)) (i : Fin n) :
    (v i : ZMod (2 ^ t)).valMinAbs = v i := by
  refine Cslib.ForMathlib.ZMod.valMinAbs_intCast_of_two_mul_abs_lt ?_
  have hi : |(v i : ℝ)| ≤ ‖toVecℤ v‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (toVecℤ v) i
  exact_mod_cast (by linarith : 2 * |(v i : ℝ)| < ((2 ^ t : ℕ) : ℝ))

private def encIntPair (n t : ℕ) (p : (Fin n → ℤ) × (Fin n → ℤ)) : BitString ((n + n) * t) :=
  vecPairEquiv n t (fun i => (p.1 i : ZMod (2 ^ t)), fun i => (p.2 i : ZMod (2 ^ t)))

private theorem injOn_encIntPair_of_lt {n M t : ℕ} {Ru d : ℝ}
    (hRuW : 2 * Ru < ((2 ^ t : ℕ) : ℝ)) (hdW : 2 * (M : ℝ) * d < ((2 ^ t : ℕ) : ℝ)) :
    Set.InjOn (encIntPair n t) (finite_truncatedGaussianBall (n := n) M Ru d).toFinset := by
  intro p₁ h₁ p₂ h₂ heq
  obtain ⟨hu₁, hz₁⟩ := (finite_truncatedGaussianBall M Ru d).mem_toFinset.mp h₁
  obtain ⟨hu₂, hz₂⟩ := (finite_truncatedGaussianBall M Ru d).mem_toFinset.mp h₂
  have hp := (vecPairEquiv n t).injective heq
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · rw [← valMinAbs_intCast_of_norm_le hu₁ hRuW i, ← valMinAbs_intCast_of_norm_le hu₂ hRuW i]
    exact congrArg ZMod.valMinAbs (congrFun (congrArg Prod.fst hp) i)
  · rw [← valMinAbs_intCast_of_norm_le hz₁ (by linarith) i,
      ← valMinAbs_intCast_of_norm_le hz₂ (by linarith) i]
    exact congrArg ZMod.valMinAbs (congrFun (congrArg Prod.snd hp) i)

private theorem valMinAbs_intCast_of_mem_ball {n M t : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℤ}
    (hB₀ : B₀.det ≠ 0) (hM : 0 < M) {Ru d : ℝ}
    (hnoWrap : 2 * (M : ℝ) * (‖matR B₀‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ))
    {u z : Fin n → ℤ} (hu : ‖toVecℤ u‖ ≤ Ru) (hz : ‖toVecℤ z‖ ≤ (M : ℝ) * d) :
    (∀ i, (u i : ZMod (2 ^ t)).valMinAbs = u i) ∧
      (∀ i, (z i : ZMod (2 ^ t)).valMinAbs = z i) := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hRu0 : 0 ≤ Ru := (norm_nonneg _).trans hu
  have hMd0 : 0 ≤ (M : ℝ) * d := (norm_nonneg _).trans hz
  refine ⟨fun i => valMinAbs_intCast_of_norm_le hu ?_ i,
    fun i => valMinAbs_intCast_of_norm_le hz ?_ i⟩
  · have hBRu : Ru ≤ ‖matR B₀‖ * Ru :=
      le_mul_of_one_le_left hRu0 (one_le_norm_matR_of_det_ne_zero hB₀ i)
    nlinarith [mul_le_mul_of_nonneg_right hM1 (hRu0.trans hBRu)]
  · nlinarith [mul_nonneg (norm_nonneg (matR B₀)) hRu0]

private theorem sum_zmod_gaussianWeight_sq_le (n t : ℕ) {r : ℝ} (hr : 0 < r) :
    (∑ v : Fin n → ZMod (2 ^ t),
      gaussianWeight r (toVecℤ fun i => (v i).valMinAbs) ^ 2) ≤
      gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (r / √2) 0 := by
  classical
  let Z := intLattice (1 : Matrix (Fin n) (Fin n) ℤ)
  let emb (v : Fin n → ZMod (2 ^ t)) : Z :=
    ⟨toVecℤ fun i => (v i).valMinAbs,
      (mem_intLattice_iff 1 _).mpr ⟨fun i => (v i).valMinAbs, by simp⟩⟩
  have hemb : Function.Injective emb := fun v₁ v₂ h => funext fun i => by
    have hi := congrFun (toVecℤ_injective (congrArg Subtype.val h)) i
    rw [← ZMod.coe_valMinAbs (v₁ i), ← ZMod.coe_valMinAbs (v₂ i), hi]
  have hsum : ∑ v : Fin n → ZMod (2 ^ t),
      gaussianWeight r (toVecℤ fun i => (v i).valMinAbs) ^ 2 =
      ∑ q ∈ Finset.univ.image emb, gaussianWeight (r / √2) ((q : EuclideanSpace ℝ (Fin n)) - 0) :=
    by
      rw [Finset.sum_image (fun _ _ _ _ h => hemb h)]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [emb, sub_zero, Cslib.ForMathlib.ProbabilityTheory.gaussianWeight_sq]
  rw [hsum, gaussianMass]
  exact (summable_gaussianWeight Z (r / √2) (div_pos hr (Real.sqrt_pos.mpr two_pos)) 0).sum_le_tsum
    _ fun _ _ => (gaussianWeight_pos _ _).le

private theorem zmodPairNorm_sq_le_gaussianMass (n t : ℕ) {T rZ : ℝ} (hT : 0 < T) (hrZ : 0 < rZ) :
    zmodPairNorm n t T rZ ^ 2 ≤
      gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (T / √2) 0 *
        gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (rZ / √2) 0 := by
  rw [zmodPairNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fintype.sum_prod_type]
  simp_rw [zmodPairWeight, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_le_mul (sum_zmod_gaussianWeight_sq_le n t hT) (sum_zmod_gaussianWeight_sq_le n t hrZ)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (gaussianMass_pos _ _ (div_pos hT (Real.sqrt_pos.mpr two_pos)) 0).le

private noncomputable def encodedGaussianBall (n t M : ℕ) (Ru d : ℝ) :
    Finset (BitString ((n + n) * t)) :=
  (finite_truncatedGaussianBall (n := n) M Ru d).toFinset.image (encIntPair n t)

private theorem injOn_encIntPair_ball {n M t : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℤ}
    (hB₀ : B₀.det ≠ 0) (hM : 0 < M) {Ru d : ℝ}
    (hnoWrap : 2 * (M : ℝ) * (‖matR B₀‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ)) :
    Set.InjOn (encIntPair n t) (finite_truncatedGaussianBall (n := n) M Ru d).toFinset := by
  intro p₁ hp₁ p₂ hp₂ heq
  obtain ⟨hu₁, hz₁⟩ := (finite_truncatedGaussianBall M Ru d).mem_toFinset.mp hp₁
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0)
  · have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hRu0 : 0 ≤ Ru := (norm_nonneg _).trans hu₁
    have hMd0 : 0 ≤ (M : ℝ) * d := (norm_nonneg _).trans hz₁
    have hBRu : Ru ≤ ‖matR B₀‖ * Ru :=
      le_mul_of_one_le_left hRu0 (one_le_norm_matR_of_det_ne_zero hB₀ ⟨0, hn⟩)
    exact injOn_encIntPair_of_lt
      (by nlinarith [mul_le_mul_of_nonneg_right hM1 (hRu0.trans hBRu)])
      (by nlinarith [mul_nonneg (norm_nonneg (matR B₀)) hRu0]) hp₁ hp₂ heq

private theorem sum_encodedGaussianBall_eq_embed_truncated {n M t W : ℕ}
    {B₀ : Matrix (Fin n) (Fin n) ℤ} (hB₀ : B₀.det ≠ 0) (hM : 0 < M) (hnt : 0 + n * t ≤ W)
    {T s Ru d : ℝ} (hnoWrap : 2 * (M : ℝ) * (‖matR B₀‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ)) :
    (∑ x ∈ encodedGaussianBall n t M Ru d,
      productGaussianAmp n t T ((M : ℝ) * s) x •
        ket (inputState W (List.ofFn ((bitsEquivZModVec t n).symm
          (affineShiftVec ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ (List.ofFn x)))))) =
      (((zmodPairNorm n t T ((M : ℝ) * s))⁻¹ : ℝ) : ℂ) •
        embedState (blockEmb 0 hnt) (inputState W [])
          (truncatedLatticeGaussianVec B₀ M t T s Ru d) := by
  let hfin := finite_truncatedGaussianBall (n := n) M Ru d
  rw [encodedGaussianBall, Finset.sum_image (injOn_encIntPair_ball hB₀ hM hnoWrap),
    truncatedLatticeGaussianVec_eq_sum_ket B₀ M t T s Ru d hfin.toFinset
      (fun _ => hfin.mem_toFinset), map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hu, hz⟩ := hfin.mem_toFinset.mp hp
  obtain ⟨hvu, hvz⟩ := valMinAbs_intCast_of_mem_ball hB₀ hM hnoWrap hu hz
  have hamp : productGaussianAmp n t T ((M : ℝ) * s) (encIntPair n t p) =
      (((zmodPairNorm n t T ((M : ℝ) * s))⁻¹ : ℝ) : ℂ) *
        ((gaussianWeight T (toVecℤ p.1) * gaussianWeight ((M : ℝ) * s) (toVecℤ p.2) : ℝ) : ℂ) := by
    simp only [productGaussianAmp, encIntPair, Equiv.symm_apply_apply, zmodPairWeight, hvu, hvz,
      ← Complex.ofReal_mul, inv_mul_eq_div]
  rw [hamp, ← smul_smul, map_smul, embedState_ket, glue_blockEmb_inputState hnt [] rfl,
    List.nil_append, encIntPair, ofFn_vecPairEquiv, affineShiftVec_ofMatrix_intCast]

private theorem sum_norm_sq_encodedGaussianBall {n M t : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℤ}
    (hB₀ : B₀.det ≠ 0) (hM : 0 < M) {T s Ru d : ℝ}
    (hd : 2 * d < minimum (intLattice B₀))
    (hnoWrap : 2 * (M : ℝ) * (‖matR B₀‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ)) :
    ∑ x ∈ encodedGaussianBall n t M Ru d, ‖productGaussianAmp n t T ((M : ℝ) * s) x‖ ^ 2 =
      (‖truncatedLatticeGaussianVec B₀ M t T s Ru d‖ / zmodPairNorm n t T ((M : ℝ) * s)) ^ 2 := by
  let hfin := finite_truncatedGaussianBall (n := n) M Ru d
  have hinj : Set.InjOn
      (fun p : (Fin n → ℤ) × (Fin n → ℤ) =>
        (bitsEquivZModVec t n).symm (affineLatticeShift B₀ M (2 ^ t) p.1 p.2)) hfin.toFinset :=
    fun p₁ h₁ p₂ h₂ heq =>
      injOn_affineLatticeShift hB₀ hM hd hnoWrap (hfin.mem_toFinset.mp h₁)
        (hfin.mem_toFinset.mp h₂) ((bitsEquivZModVec t n).symm.injective heq)
  have hΨ : ‖truncatedLatticeGaussianVec B₀ M t T s Ru d‖ ^ 2 =
      ∑ p ∈ hfin.toFinset,
        (gaussianWeight T (toVecℤ p.1) * gaussianWeight ((M : ℝ) * s) (toVecℤ p.2)) ^ 2 := by
    rw [truncatedLatticeGaussianVec_eq_sum_ket B₀ M t T s Ru d hfin.toFinset
        (fun _ => hfin.mem_toFinset),
      norm_sum_smul_ket_of_injOn hinj, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [div_pow, hΨ, Finset.sum_div, encodedGaussianBall,
    Finset.sum_image (injOn_encIntPair_ball hB₀ hM hnoWrap)]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hu, hz⟩ := hfin.mem_toFinset.mp hp
  obtain ⟨hvu, hvz⟩ := valMinAbs_intCast_of_mem_ball hB₀ hM hnoWrap hu hz
  simp only [productGaussianAmp, encIntPair, Equiv.symm_apply_apply, zmodPairWeight, hvu, hvz,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]

private theorem sum_norm_sq_encodedGaussianBall_compl_le_of_le {n M t : ℕ} (hM : 0 < M)
    {T s Ru d : ℝ} (hT : 0 < T) (hs : 0 < s)
    (hbound : gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (T / √2) 0 *
        gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) ((M : ℝ) * s / √2) 0 *
        (1 - (2 : ℝ) ^ n * Real.exp (-3 * π * Ru ^ 2 / (2 * T ^ 2)) -
          (2 : ℝ) ^ n * Real.exp (-3 * π * d ^ 2 / (2 * s ^ 2))) ≤
      (∑ x ∈ encodedGaussianBall n t M Ru d,
        ‖productGaussianAmp n t T ((M : ℝ) * s) x‖ ^ 2) * zmodPairNorm n t T ((M : ℝ) * s) ^ 2) :
    ∑ x ∈ (encodedGaussianBall n t M Ru d)ᶜ,
        ‖productGaussianAmp n t T ((M : ℝ) * s) x‖ ^ 2 ≤
      (2 : ℝ) ^ n * Real.exp (-3 * π * Ru ^ 2 / (2 * T ^ 2)) +
        (2 : ℝ) ^ n * Real.exp (-3 * π * d ^ 2 / (2 * s ^ 2)) := by
  have h2 : 0 < √2 := Real.sqrt_pos.mpr two_pos
  have hMs : 0 < (M : ℝ) * s := mul_pos (Nat.cast_pos.mpr hM) hs
  have hZ₀ : 0 < gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) (T / √2) 0 *
      gaussianMass (intLattice (1 : Matrix (Fin n) (Fin n) ℤ)) ((M : ℝ) * s / √2) 0 :=
    mul_pos (gaussianMass_pos _ _ (div_pos hT h2) 0) (gaussianMass_pos _ _ (div_pos hMs h2) 0)
  have hZb : 0 < zmodPairNorm n t T ((M : ℝ) * s) ^ 2 :=
    sq_pos_of_pos (zmodPairNorm_pos n t T ((M : ℝ) * s))
  have hdiv := ((le_div_iff₀' hZ₀).mpr hbound).trans
    (div_le_div_of_nonneg_left (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hZb.le)
      hZb (zmodPairNorm_sq_le_gaussianMass n t hT hMs))
  rw [mul_div_cancel_right₀ _ hZb.ne'] at hdiv
  have htot := Finset.sum_add_sum_compl (encodedGaussianBall n t M Ru d)
    (fun x => ‖productGaussianAmp n t T ((M : ℝ) * s) x‖ ^ 2)
  rw [sum_norm_sq_productGaussianAmp] at htot
  linarith

private theorem sum_norm_sq_encodedGaussianBall_compl_le {n M t : ℕ}
    {B₀ : Matrix (Fin n) (Fin n) ℤ} (hB₀ : B₀.det ≠ 0) (hM : 0 < M)
    {T s Ru d : ℝ} (hT : 0 < T) (hs : 0 < s) (hRu : 0 ≤ Ru) (hd0 : 0 ≤ d)
    (hd : 2 * d < minimum (intLattice B₀))
    (hnoWrap : 2 * (M : ℝ) * (‖matR B₀‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ)) :
    ∑ x ∈ (encodedGaussianBall n t M Ru d)ᶜ,
        ‖productGaussianAmp n t T ((M : ℝ) * s) x‖ ^ 2 ≤
      (2 : ℝ) ^ n * Real.exp (-3 * π * Ru ^ 2 / (2 * T ^ 2)) +
        (2 : ℝ) ^ n * Real.exp (-3 * π * d ^ 2 / (2 * s ^ 2)) := by
  refine sum_norm_sq_encodedGaussianBall_compl_le_of_le hM hT hs ?_
  have hZb : 0 < zmodPairNorm n t T ((M : ℝ) * s) ^ 2 :=
    sq_pos_of_pos (zmodPairNorm_pos n t T ((M : ℝ) * s))
  rw [sum_norm_sq_encodedGaussianBall hB₀ hM hd hnoWrap, div_pow, div_mul_cancel₀ _ hZb.ne']
  exact le_norm_sq_truncatedLatticeGaussianVec B₀ t hM hT hs hRu hd0

private theorem bddUncomputeBits_inv_on_ball {n M t : ℕ}
    {B₀ : Matrix (Fin n) (Fin n) ℤ} (hB₀ : B₀.det ≠ 0) (hM : 0 < M) {Ru d : ℝ}
    (hd : 2 * d < minimum (intLattice B₀))
    (hnoWrap : 2 * (M : ℝ) * (‖matR B₀‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ))
    {solve : List ℚ → List ℤ}
    (hsolve : ∀ u z : Fin n → ℤ, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (M : ℝ) * d →
      BDD.IsSolution (intLattice B₀) d
        (qftGridTarget M (2 ^ t) (affineLatticeShift B₀ M (2 ^ t) u z))
        (toVecℤ fun i : Fin n =>
          (solve (qftGridTargetList M (2 ^ t) (affineLatticeShift B₀ M (2 ^ t) u z))).getD
            i.val 0)) :
    ∀ x ∈ encodedGaussianBall n t M Ru d,
      BitString.ofList ((n + n) * t)
        (bddUncomputeBits ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ solve
          (affineShiftModPow2Bits ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ (List.ofFn x))) = x := by
  intro x hx
  obtain ⟨⟨u, z⟩, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hu, hz⟩ := (finite_truncatedGaussianBall M Ru d).mem_toFinset.mp hp
  change BitString.ofList _ (bddUncomputeBits _ _ (affineShiftModPow2Bits _
    (List.ofFn (vecPairEquiv n t _)))) = _
  rw [ofFn_vecPairEquiv,
    bddUncomputeBits_affineShiftModPow2Bits hB₀ hM hd hnoWrap hu hz (hsolve u z hu hz)]
  rfl

private theorem inv_sqrt_smul_qft_good_eq {n M t W : ℕ}
    {B₀ : Matrix (Fin n) (Fin n) ℤ} (hB₀ : B₀.det ≠ 0) (hM : 0 < M) (hnt : 0 + n * t ≤ W)
    {T s Ru d : ℝ} (hRu : 0 ≤ Ru) (hd0 : 0 ≤ d) (hd : 2 * d < minimum (intLattice B₀))
    (hnoWrap : 2 * (M : ℝ) * (‖matR B₀‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ)) :
    (((√(∑ x ∈ encodedGaussianBall n t M Ru d,
          ‖productGaussianAmp n t T ((M : ℝ) * s) x‖ ^ 2))⁻¹ : ℝ) : ℂ) •
        (Circuit.ofDyadicCodes W (qftNDCodes t n)).eval
          (∑ x ∈ encodedGaussianBall n t M Ru d,
            productGaussianAmp n t T ((M : ℝ) * s) x •
              ket (inputState W (List.ofFn ((bitsEquivZModVec t n).symm
                (affineShiftVec ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ (List.ofFn x)))))) =
      (Circuit.ofDyadicCodes W (qftNDCodes t n)).eval
        (embedState (blockEmb 0 hnt) (inputState W [])
          (normalize (truncatedLatticeGaussianVec B₀ M t T s Ru d))) := by
  set Ψ := truncatedLatticeGaussianVec B₀ M t T s Ru d
  set Zb := zmodPairNorm n t T ((M : ℝ) * s)
  have hZb : 0 < Zb := zmodPairNorm_pos n t T ((M : ℝ) * s)
  have hΨ : 0 < ‖Ψ‖ := norm_pos_iff.mpr (truncatedLatticeGaussianVec_ne_zero B₀ M t T s hRu hd0)
  rw [sum_norm_sq_encodedGaussianBall hB₀ hM hd hnoWrap,
    Real.sqrt_sq (div_nonneg hΨ.le hZb.le),
    sum_encodedGaussianBall_eq_embed_truncated hB₀ hM hnt hnoWrap,
    map_smul, smul_smul, ← Complex.ofReal_mul,
    show (‖Ψ‖ / Zb)⁻¹ * Zb⁻¹ = ‖Ψ‖⁻¹ by field_simp [hΨ.ne', hZb.ne'],
    ← map_smul, ← map_smul, Complex.coe_smul, NormedSpace.normalize]

private theorem norm_sub_inv_sqrt_smul_le {W : ℕ} {u v : Qubits W} {q p : ℝ}
    (hq : 0 < q) (hp : 0 ≤ p) (hqp : q + p = 1) (hv : ‖v‖ = √q) (huv : ‖u - v‖ ≤ √p) :
    ‖u - (((√q)⁻¹ : ℝ) : ℂ) • v‖ ≤ 2 * √p := by
  have hZ : 0 < √q := Real.sqrt_pos.mpr hq
  have hren : ‖v - (((√q)⁻¹ : ℝ) : ℂ) • v‖ = 1 - √q := by
    rw [show v - (((√q)⁻¹ : ℝ) : ℂ) • v = ((1 - (√q)⁻¹ : ℝ) : ℂ) • v by simp [sub_smul],
      norm_smul, Complex.norm_real, Real.norm_eq_abs, hv,
      abs_of_nonpos (by linarith [(one_le_inv₀ hZ).mpr (Real.sqrt_le_one.mpr (by linarith))]),
      neg_sub, sub_mul, inv_mul_cancel₀ hZ.ne', one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub u v _).trans ?_
  nlinarith [Real.sq_sqrt hq.le, Real.sq_sqrt hp, Real.sqrt_nonneg p]

/-- `ℓ²` distance between `productGaussianInputState n t W T (M * s)` and its normalized restriction
to the truncation ball `‖u‖ ≤ Ru, ‖z‖ ≤ M * d` whenever neither `u` nor `z` wraps modulo `2 ^ t`
(`2 * Ru < 2 ^ t` and `2 * M * d < 2 ^ t`). -/
theorem norm_productGaussianInputState_sub_normalize_ball_le {n M t W : ℕ}
    (hM : 0 < M) (hW : (n + n) * t ≤ W) {T s Ru d : ℝ}
    (hT : 0 < T) (hs : 0 < s) (hRu : 0 ≤ Ru) (hd0 : 0 ≤ d)
    (hRuW : 2 * Ru < ((2 ^ t : ℕ) : ℝ)) (hdW : 2 * (M : ℝ) * d < ((2 ^ t : ℕ) : ℝ)) :
    ‖productGaussianInputState n t W T ((M : ℝ) * s) -
        normalize (∑ p ∈ (finite_truncatedGaussianBall (n := n) M Ru d).toFinset,
          ((gaussianWeight T (toVecℤ p.1) *
            gaussianWeight ((M : ℝ) * s) (toVecℤ p.2) : ℝ) : ℂ) •
            ket (inputState W
              (encodeVecModPow2 (fun i => (p.1 i : ZMod (2 ^ t))) ++
                encodeVecModPow2 (fun i => (p.2 i : ZMod (2 ^ t))))))‖ ≤
      2 * √((2 : ℝ) ^ n * Real.exp (-3 * π * Ru ^ 2 / (2 * T ^ 2)) +
        (2 : ℝ) ^ n * Real.exp (-3 * π * d ^ 2 / (2 * s ^ 2))) := by
  let hfin := finite_truncatedGaussianBall (n := n) M Ru d
  let wt (p : (Fin n → ℤ) × (Fin n → ℤ)) : ℝ :=
    gaussianWeight T (toVecℤ p.1) * gaussianWeight ((M : ℝ) * s) (toVecℤ p.2)
  have hval := @valMinAbs_intCast_of_norm_le n t
  have henc_inj := injOn_encIntPair_of_lt (n := n) hRuW hdW
  set S := encodedGaussianBall n t M Ru d
  set amp := productGaussianAmp n t T ((M : ℝ) * s)
  set Zb := zmodPairNorm n t T ((M : ℝ) * s)
  have hZb : 0 < Zb := zmodPairNorm_pos n t T ((M : ℝ) * s)
  let bIn (x : BitString ((n + n) * t)) : BitString W :=
    inputState W (List.ofFn x ++ List.ofFn (0 : BitString (n * t)))
  have hbIn_eq (x : BitString ((n + n) * t)) : bIn x = inputState W (List.ofFn x) := by
    simp only [bIn, show List.ofFn (0 : BitString (n * t)) = List.replicate (n * t) false from
      List.ofFn_const _ false, inputState_append_replicate_false]
  have hbIn_inj : Function.Injective bIn := fun x₁ x₂ h => List.ofFn_injective
    (inputState_inj (by simp) (by simpa using hW) (by rwa [← hbIn_eq, ← hbIn_eq]))
  have hamp_eq (p) (hp : p ∈ hfin.toFinset) : amp (encIntPair n t p) = ((wt p / Zb : ℝ) : ℂ) := by
    obtain ⟨hu, hz⟩ := hfin.mem_toFinset.mp hp
    simp only [amp, productGaussianAmp, encIntPair, Equiv.symm_apply_apply, zmodPairWeight,
      hval hu hRuW, hval hz (by linarith), wt, Zb]
  set vRaw : Qubits W := ∑ p ∈ hfin.toFinset, ((wt p : ℝ) : ℂ) •
    ket (inputState W (encodeVecModPow2 (fun i => (p.1 i : ZMod (2 ^ t))) ++
      encodeVecModPow2 (fun i => (p.2 i : ZMod (2 ^ t)))))
  set v : Qubits W := ∑ x ∈ S, amp x • ket (bIn x)
  have hv_eq : v = Zb⁻¹ • vRaw := by
    rw [← Complex.coe_smul, Finset.smul_sum, show v = _ from Finset.sum_image henc_inj]
    exact Finset.sum_congr rfl fun p hp => by
      rw [hamp_eq p hp, hbIn_eq, encIntPair, ofFn_vecPairEquiv, smul_smul, ← Complex.ofReal_mul,
        inv_mul_eq_div]
  have hq_eq : ∑ x ∈ S, ‖amp x‖ ^ 2 = (∑ p ∈ hfin.toFinset, wt p ^ 2) / Zb ^ 2 := by
    rw [show S = hfin.toFinset.image (encIntPair n t) from rfl, Finset.sum_image henc_inj,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun p hp => by simp [hamp_eq p hp, div_pow]
  have hq_pos : 0 < ∑ x ∈ S, ‖amp x‖ ^ 2 := hq_eq ▸ div_pos
    (Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨(0, 0), hfin.mem_toFinset.mpr
      (by simp [show toVecℤ (0 : Fin n → ℤ) = 0 from PiLp.ext fun _ => Int.cast_zero, hRu,
        mul_nonneg (Nat.cast_nonneg M) hd0]),
      sq_pos_of_pos (mul_pos (gaussianWeight_pos _ _) (gaussianWeight_pos _ _))⟩)
    (sq_pos_of_pos hZb)
  have hv_norm : ‖v‖ = √(∑ x ∈ S, ‖amp x‖ ^ 2) := norm_sum_smul_ket_of_injOn hbIn_inj.injOn amp
  have hnorm_eq : (((√(∑ x ∈ S, ‖amp x‖ ^ 2))⁻¹ : ℝ) : ℂ) • v = normalize vRaw := by
    rw [Complex.coe_smul, ← hv_norm, ← NormedSpace.normalize_smul_of_pos (inv_pos.mpr hZb) vRaw,
      ← hv_eq, NormedSpace.normalize]
  have huv : ‖productGaussianInputState n t W T ((M : ℝ) * s) - v‖ ≤ √(∑ x ∈ Sᶜ, ‖amp x‖ ^ 2) := by
    rw [productGaussianInputState_eq_sum_amp hW,
      ← Finset.sum_add_sum_compl S (fun x => amp x • ket (bIn x)), add_sub_cancel_left,
      norm_sum_smul_ket_of_injOn hbIn_inj.injOn amp]
  have hqp : ∑ x ∈ S, ‖amp x‖ ^ 2 + ∑ x ∈ Sᶜ, ‖amp x‖ ^ 2 = 1 :=
    (Finset.sum_add_sum_compl S _).trans (sum_norm_sq_productGaussianAmp n t T ((M : ℝ) * s))
  rw [← hnorm_eq]
  refine (norm_sub_inv_sqrt_smul_le hq_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _) hqp hv_norm
    huv).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two)
  refine sum_norm_sq_encodedGaussianBall_compl_le_of_le hM hT hs ?_
  rw [hq_eq, div_mul_cancel₀ _ (sq_pos_of_pos hZb).ne']
  exact le_sum_sq_truncatedGaussianBall hM hT hs hRu hd0

private theorem measure_congr_state {W : ℕ} {φ₁ φ₂ : Qubits W}
    (h₁ : ‖φ₁‖ = 1) (h₂ : ‖φ₂‖ = 1) (h : φ₁ = φ₂) :
    Quantum.measure φ₁ h₁ = Quantum.measure φ₂ h₂ := by
  subst h
  rfl

/-- `ℓ²`-to-dual-lattice `CloseTo` transfer: if a `W`-qubit circuit `C` sends
`productGaussianInputState n t W T (M * s)` within `η` of `qftNDCodes t n` applied to the embedded
normalized `truncatedLatticeGaussianVec`, then running `C` on any unit state `ψ` and decoding the
first `n * t` qubits via `qftDualDecode` is close to
`ZLattice.discreteGaussian (intLattice B₀)* (1 / (√2 * s)) _ 0`. -/
theorem closeTo_measureOut_qftDualDecode_of_norm_sub_le {n M t W : ℕ}
    {B₀ : Matrix (Fin n) (Fin n) ℤ} (hB₀ : B₀.det ≠ 0) (hnt : 0 + n * t ≤ W)
    {C : Circuit W} {T s Ru d R δ η : ℝ} (hT : 0 < T) (hs : 0 < s) (hRu : 0 ≤ Ru) (hd0 : 0 ≤ d)
    (hR : 0 ≤ R) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (hM : R + ‖(matR B₀)⁻¹‖ * δ < (M : ℝ) / 2)
    (hunc : ‖C.eval (productGaussianInputState n t W T ((M : ℝ) * s)) -
      (Circuit.ofDyadicCodes W (qftNDCodes t n)).eval
        (embedState (blockEmb 0 hnt) (inputState W [])
          (normalize (truncatedLatticeGaussianVec B₀ M t T s Ru d)))‖ ≤ η)
    {ψ : Qubits W} (hψ : ‖ψ‖ = 1) :
    letI : IsZLattice ℝ (intLattice B₀) := isZLattice_intLattice hB₀
    letI : DiscreteTopology (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B₀)) :=
      discreteTopology_dualSubmodule (intLattice B₀)
    CloseTo
      (measureOut (C.eval ψ) (by rw [Circuit.norm_eval, hψ])
        (fun y => qftDualDecode B₀ hB₀ M (2 ^ t)
          (bitsEquivZModVec t n (BitString.ofList (n * t) (List.ofFn y)))))
      (discreteGaussian (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B₀))
        (1 / (√2 * s)) (by positivity) 0)
      (ENNReal.ofReal (‖ψ - productGaussianInputState n t W T ((M : ℝ) * s)‖ + η +
        ‖normalize (truncatedLatticeGaussianVec B₀ M t T s Ru d) -
          normalize (windowedLatticeGaussianVec B₀ M t T s)‖ +
        qftDualSamplingError B₀ M (2 ^ t) T s R δ)) := by
  have hMpos : 0 < M :=
    (Nat.cast_pos (α := ℝ)).mp (by linarith [mul_nonneg (norm_nonneg (matR B₀)⁻¹) hδ0])
  let e := blockEmb 0 hnt
  let ψT : Qubits W := embedState e (inputState W [])
    (normalize (truncatedLatticeGaussianVec B₀ M t T s Ru d))
  have hψT : ‖ψT‖ = 1 := by
    rw [LinearIsometry.norm_map,
      norm_normalize (truncatedLatticeGaussianVec_ne_zero B₀ M t T s hRu hd0)]
  let Q := Circuit.ofDyadicCodes W (qftNDCodes t n)
  let out : (Fin W → Bool) → _ := fun y =>
    qftDualDecode B₀ hB₀ M (2 ^ t) (bitsEquivZModVec t n (y ∘ e))
  have hdist : ‖C.eval ψ - Q.eval ψT‖ ≤
      ‖ψ - productGaussianInputState n t W T ((M : ℝ) * s)‖ + η := by
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (C.eval (productGaussianInputState n t W T ((M : ℝ) * s))) _).trans ?_
    rw [← map_sub, Circuit.norm_eval]
    exact add_le_add le_rfl hunc
  have h1 := closeTo_measureOut_of_norm_sub_le (by rw [Circuit.norm_eval, hψ])
    (by rw [Circuit.norm_eval, hψT] : ‖Q.eval ψT‖ = 1) out hdist
  have h2 := closeTo_measure_shifted_qftNDCodes_of_unit hB₀ t hnt (inputState W [])
    hT hs hR hδ0 hδ1 hM hψT
  have hshift : (qftNDCodes t n).map (DyadicGateCode.shift 0) = qftNDCodes t n := by
    rw [show DyadicGateCode.shift 0 = id from funext DyadicGateCode.shift_zero, List.map_id]
  dsimp only at h2
  rw [measure_congr_state _ (by rw [Circuit.norm_eval, hψT])
    (congrArg (fun c => (Circuit.ofDyadicCodes W c).eval ψT) hshift)] at h2
  have hnorm_eq : ‖ψT - embedState e (inputState W [])
      (normalize (windowedLatticeGaussianVec B₀ M t T s))‖ =
      ‖normalize (truncatedLatticeGaussianVec B₀ M t T s Ru d) -
        normalize (windowedLatticeGaussianVec B₀ M t T s)‖ := by
    rw [← map_sub, LinearIsometry.norm_map]
  rw [hnorm_eq] at h2
  have herr0 : 0 ≤ ‖normalize (truncatedLatticeGaussianVec B₀ M t T s Ru d) -
      normalize (windowedLatticeGaussianVec B₀ M t T s)‖ +
      qftDualSamplingError B₀ M (2 ^ t) T s R δ :=
    add_nonneg (norm_nonneg _)
      (qftDualSamplingError_nonneg hB₀ hMpos (Nat.two_pow_pos t) hT hs hR hδ0)
  have hout : (fun y : Fin W → Bool => qftDualDecode B₀ hB₀ M (2 ^ t)
      (bitsEquivZModVec t n (BitString.ofList (n * t) (List.ofFn y)))) = out :=
    funext fun y => congrArg (fun z => qftDualDecode B₀ hB₀ M (2 ^ t) (bitsEquivZModVec t n z)) <|
      funext fun i => by
        simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
          show i.val < W by omega, ↓reduceDIte, Option.getD_some, Function.comp_apply]
        refine congrArg y (Fin.ext ?_)
        dsimp only [e]
        rw [blockEmb_apply_val]
        omega
  rw [hout, add_assoc (‖ψ - _‖ + η), ENNReal.ofReal_add ((norm_nonneg _).trans hdist) herr0]
  exact h1.trans h2

/-! ### 3. End-to-end dual-lattice quantum BDD-to-DGS step -/

/-- **Explicit-circuit dual-lattice quantum BDD-to-DGS bound**: given classical gate-code lists `F`
and `G` realizing `affineShiftModPow2Bits` and `bddUncomputeBits` on `W ≥ (n + n) * t + n * t`
qubits, and any unit input state `ψ : Qubits W`, running
`coherentAffineQFTCodes t n ((n + n) * t) F G` on `ψ`, measuring in the computational basis, and
decoding the first `n * t` bits via `qftDualDecode` produces a distribution within
`‖ψ - productGaussianInputState n t W T (M * s)‖ + 2 * qftTruncationError + qftDualSamplingError`
(`CloseTo`) of `ZLattice.discreteGaussian (intLattice B₀)* (1 / (√2 * s)) _ 0`. The factor `2` on
`qftTruncationError` absorbs the `2 * √(tail)` coherent uncomputation error of the branches of
`productGaussianInputState` outside `‖u‖ ≤ Ru, ‖z‖ ≤ M * d`. -/
theorem closeTo_measureOut_coherentAffineQFTCodes_of_bdd {n M t W : ℕ}
    {B₀ : Matrix (Fin n) (Fin n) ℤ} (hB₀ : B₀.det ≠ 0)
    (hW : (n + n) * t + n * t ≤ W) {F G : List GateCode} {solve : List ℚ → List ℤ}
    (hF : ∀ (x : BitString ((n + n) * t)) (y : BitString (n * t)),
      (Circuit.ofCodes W F).eval (ket (inputState W (List.ofFn x ++ List.ofFn y))) =
        ket (inputState W (List.ofFn x ++
          List.ofFn (y + BitString.ofList (n * t)
            (affineShiftModPow2Bits ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ (List.ofFn x))))))
    (hG : ∀ (u : BitString ((n + n) * t)) (v : BitString (n * t)),
      (Circuit.ofCodes W G).eval (ket (inputState W (List.ofFn u ++ List.ofFn v))) =
        ket (inputState W (List.ofFn (u + BitString.ofList ((n + n) * t)
            (bddUncomputeBits ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ solve (List.ofFn v))) ++
          List.ofFn v)))
    {T s Ru d R δ : ℝ} (hT : 0 < T) (hs : 0 < s) (hRu : 0 ≤ Ru) (hd0 : 0 ≤ d)
    (hd : 2 * d < minimum (intLattice B₀))
    (hnoWrap : 2 * (M : ℝ) * (‖matR B₀‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ))
    (hR : 0 ≤ R) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (hM : R + ‖(matR B₀)⁻¹‖ * δ < (M : ℝ) / 2)
    (hsolve : ∀ u z : Fin n → ℤ, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (M : ℝ) * d →
      BDD.IsSolution (intLattice B₀) d
        (qftGridTarget M (2 ^ t) (affineLatticeShift B₀ M (2 ^ t) u z))
        (toVecℤ fun i : Fin n =>
          (solve (qftGridTargetList M (2 ^ t) (affineLatticeShift B₀ M (2 ^ t) u z))).getD
            i.val 0))
    {ψ : Qubits W} (hψ : ‖ψ‖ = 1) :
    letI : IsZLattice ℝ (intLattice B₀) := isZLattice_intLattice hB₀
    letI : DiscreteTopology (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B₀)) :=
      discreteTopology_dualSubmodule (intLattice B₀)
    let C := Circuit.ofDyadicCodes W (coherentAffineQFTCodes t n ((n + n) * t) F G)
    CloseTo
      (measureOut (C.eval ψ) (by rw [Circuit.norm_eval, hψ])
        (fun y => qftDualDecode B₀ hB₀ M (2 ^ t)
          (bitsEquivZModVec t n (BitString.ofList (n * t) (List.ofFn y)))))
      (discreteGaussian (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B₀))
        (1 / (√2 * s)) (by positivity) 0)
      (ENNReal.ofReal (‖ψ - productGaussianInputState n t W T ((M : ℝ) * s)‖ +
        2 * qftTruncationError B₀ M (2 ^ t) T s Ru d +
        qftDualSamplingError B₀ M (2 ^ t) T s R δ)) := by
  have hMpos : 0 < M :=
    (Nat.cast_pos (α := ℝ)).mp (by linarith [mul_nonneg (norm_nonneg (matR B₀)⁻¹) hδ0])
  have hnt : 0 + n * t ≤ W := by omega
  let inst : AffineShiftInstance := ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩
  have hpos : 0 < ∑ x ∈ encodedGaussianBall n t M Ru d,
      ‖productGaussianAmp n t T ((M : ℝ) * s) x‖ ^ 2 := by
    rw [sum_norm_sq_encodedGaussianBall hB₀ hMpos hd hnoWrap]
    exact sq_pos_of_pos (div_pos
      (norm_pos_iff.mpr (truncatedLatticeGaussianVec_ne_zero B₀ M t T s hRu hd0))
      (zmodPairNorm_pos n t T ((M : ℝ) * s)))
  let f : BitString ((n + n) * t) → Fin n → ZMod (2 ^ t) :=
    fun x => affineShiftVec inst (List.ofFn x)
  have henc (x : BitString ((n + n) * t)) :
      encodeVecModPow2 (f x) = affineShiftModPow2Bits inst (List.ofFn x) :=
    encodeVecModPow2_affineShiftVec inst (List.ofFn x)
  have hlen (x : BitString ((n + n) * t)) :
      (affineShiftModPow2Bits inst (List.ofFn x)).length = n * t :=
    length_affineShiftModPow2Bits inst (List.ofFn x)
  have hunc := norm_eval_coherentAffineQFTCodes_sub_normalized_le (F := F) (G := G)
    (Nat.mul_le_mul_right t (Nat.le_add_left n n)) hW (f := f)
    (g := fun v => BitString.ofList ((n + n) * t) (bddUncomputeBits inst solve (List.ofFn v)))
    (fun x y => by
      rw [henc x]
      exact hF x y) hG
    (encodedGaussianBall n t M Ru d)
    (fun x hx => by
      rw [henc x, BitString.ofFn_ofList (hlen x)]
      exact bddUncomputeBits_inv_on_ball hB₀ hMpos hd hnoWrap hsolve x hx)
    (productGaussianAmp n t T ((M : ℝ) * s))
    (sum_norm_sq_productGaussianAmp n t T ((M : ℝ) * s)) hpos
  rw [← productGaussianInputState_eq_sum_amp (by omega),
    inv_sqrt_smul_qft_good_eq hB₀ hMpos hnt hRu hd0 hd hnoWrap] at hunc
  have htail : 2 * √(∑ x ∈ (encodedGaussianBall n t M Ru d)ᶜ,
      ‖productGaussianAmp n t T ((M : ℝ) * s) x‖ ^ 2) ≤
      qftTruncationError B₀ M (2 ^ t) T s Ru d := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
    have heL := gaussianMass_zero_sub_one_nonneg (intLattice B₀) (√2 * s) (by positivity)
    have hew := qftWrapError_nonneg B₀ hMpos (Nat.two_pow_pos t) T hs
    linarith [sum_norm_sq_encodedGaussianBall_compl_le hB₀ hMpos hT hs hRu hd0 hd hnoWrap]
  refine (closeTo_measureOut_qftDualDecode_of_norm_sub_le hB₀ hnt hT hs hRu hd0 hR hδ0 hδ1 hM
    (hunc.trans htail) hψ).mono (ENNReal.ofReal_le_ofReal ?_)
  linarith [norm_normalize_truncatedLatticeGaussianVec_sub_le hB₀ t hMpos hT hs hRu hd0]

/-- **Uniform polynomial-time quantum BDD-to-DGS core family (arbitrary unit input state)**: given
polynomial-time instance parameters `inst : α → AffineShiftInstance` and a polynomial-time
parameterized classical BDD solver `solve : α × List ℚ → List ℤ`, produces a polynomial-time
uniform family of well-formed `DyadicGateCode` circuits `C a` on `w a` qubits that maps any unit
state `ψ : Qubits W` (`W ≥ w a`) to within closed-form exponential `CloseTo` distance
`‖ψ - productGaussianInputState n t W T (M * s)‖ + 2 * qftTruncationExpBound +
qftDualSamplingExpBound` of `ZLattice.discreteGaussian (intLattice B₀)* (1 / (√2 * s)) _ 0` under
`qftDualDecode` on the first `n * t` qubits (with no smallness premise on the exponential bounds).
Intermediate step toward `#1213`; state preparation and finite-gate-set compilation are separate. -/
theorem exists_regevQuantumStepCoreCodes {α : Type} {enc : α ↪ List Bool}
    {inst : α → AffineShiftInstance} {solve : α × List ℚ → List ℤ}
    (hinst : ComputableInPolyTime inst enc encAffineShiftInstance)
    (hsolve : ComputableInPolyTime solve (encBDDTargetQuery enc) (encList encIntBin)) :
    ∃ (w : α → ℕ) (C : α → List DyadicGateCode),
      ComputableInPolyTime w enc encUnary ∧
      ComputableInPolyTime C enc (encList encDyadicGateCode) ∧
      (∀ a, ((inst a).basis.numCols + (inst a).basis.numRows) * (inst a).bitWidth +
        (inst a).basis.numRows * (inst a).bitWidth ≤ w a) ∧
      (∀ a, ∀ g ∈ C a, g.WellFormed (w a)) ∧
      ∀ (a : α) {n t M : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℤ},
        inst a = ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ →
        ∀ (hB₀ : B₀.det ≠ 0) {T s Ru d R δ : ℝ},
          0 < T → ∀ (hs : 0 < s), 0 ≤ Ru → 0 ≤ d →
          2 * d < minimum (intLattice B₀) →
          2 * (M : ℝ) * (‖matR B₀‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ) →
          0 ≤ R → 0 ≤ δ → δ < 1 / 2 →
          R + ‖(matR B₀)⁻¹‖ * δ < (M : ℝ) / 2 →
          (∀ u z : Fin n → ℤ, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (M : ℝ) * d →
            BDD.IsSolution (intLattice B₀) d
              (qftGridTarget M (2 ^ t) (affineLatticeShift B₀ M (2 ^ t) u z))
              (toVecℤ fun i : Fin n =>
                (solve (a, qftGridTargetList M (2 ^ t)
                  (affineLatticeShift B₀ M (2 ^ t) u z))).getD i.val 0)) →
          ∀ W, w a ≤ W → ∀ {ψ : Qubits W} (hψ : ‖ψ‖ = 1),
            letI : IsZLattice ℝ (intLattice B₀) := isZLattice_intLattice hB₀
            letI : DiscreteTopology
                (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B₀)) :=
              discreteTopology_dualSubmodule (intLattice B₀)
            CloseTo
              (measureOut ((Circuit.ofDyadicCodes W (C a)).eval ψ)
                (by rw [Circuit.norm_eval, hψ])
                (fun y => qftDualDecode B₀ hB₀ M (2 ^ t)
                  (bitsEquivZModVec t n (BitString.ofList (n * t) (List.ofFn y)))))
              (discreteGaussian
                (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B₀))
                (1 / (√2 * s)) (by positivity) 0)
              (ENNReal.ofReal (‖ψ - productGaussianInputState n t W T ((M : ℝ) * s)‖ +
                2 * qftTruncationExpBound B₀ M (2 ^ t) T s Ru d +
                qftDualSamplingExpBound B₀ M (2 ^ t) T s R δ)) := by
  obtain ⟨w, C, hw, hC, hle, hWF, hsem⟩ := exists_coherentAffineQFTCodes hinst
    (computableInPolyTime_bddUncomputeBits hinst hsolve)
  refine ⟨w, C, hw, hC, hle, hWF, ?_⟩
  intro a n t M B₀ hinst_eq hB₀ T s Ru d R δ hT hs hRu hd0 hd hnoWrap hR hδ0 hδ1 hM hsol W hW ψ hψ
  by_cases hbd : qftDualSamplingExpBound B₀ M (2 ^ t) T s R δ ≤ 1
  · have hMpos : 0 < M :=
      (Nat.cast_pos (α := ℝ)).mp (by linarith [mul_nonneg (norm_nonneg (matR B₀)⁻¹) hδ0])
    have hW' : (n + n) * t + n * t ≤ W := by
      simpa only [hinst_eq, RowTable.numCols_ofMatrix, RowTable.numRows_ofMatrix] using
        (hle a).trans hW
    have hnt : 0 + n * t ≤ W := by omega
    have hsem' := hsem a W hW
    dsimp only at hsem'
    generalize hI : inst a = I at hsem' hinst_eq
    subst hinst_eq
    dsimp +instances only [RowTable.numCols_ofMatrix, RowTable.numRows_ofMatrix] at hsem'
    set S := encodedGaussianBall n t M Ru d
    set amp := productGaussianAmp n t T ((M : ℝ) * s)
    set Ψ := truncatedLatticeGaussianVec B₀ M t T s Ru d
    set Zb := zmodPairNorm n t T ((M : ℝ) * s)
    have hZb : 0 < Zb := zmodPairNorm_pos n t T ((M : ℝ) * s)
    have hΨ : 0 < ‖Ψ‖ := norm_pos_iff.mpr (truncatedLatticeGaussianVec_ne_zero B₀ M t T s hRu hd0)
    have hq_eq : ∑ x ∈ S, ‖amp x‖ ^ 2 = (‖Ψ‖ / Zb) ^ 2 :=
      sum_norm_sq_encodedGaussianBall hB₀ hMpos hd hnoWrap
    have hl2 := hsem' S amp (bddUncomputeBits_inv_on_ball hB₀ hMpos hd hnoWrap
      (solve := fun tgt => solve (a, tgt)) hsol)
    have hφS : ‖(Circuit.ofDyadicCodes W (qftNDCodes t n)).eval
        (∑ x ∈ S, amp x • ket (inputState W (List.ofFn ((bitsEquivZModVec t n).symm
          (affineShiftVec ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ (List.ofFn x))))))‖ =
        √(∑ x ∈ S, ‖amp x‖ ^ 2) := by
      rw [Circuit.norm_eval, sum_encodedGaussianBall_eq_embed_truncated hB₀ hMpos hnt hnoWrap,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hZb.le),
        LinearIsometry.norm_map, inv_mul_eq_div, hq_eq, Real.sqrt_sq (div_nonneg hΨ.le hZb.le)]
    have hren := norm_sub_inv_sqrt_smul_le
      (u := (Circuit.ofDyadicCodes W (C a)).eval (productGaussianInputState n t W T ((M : ℝ) * s)))
      (hq_eq ▸ sq_pos_of_pos (div_pos hΨ hZb)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ((Finset.sum_add_sum_compl S _).trans (sum_norm_sq_productGaussianAmp n t T ((M : ℝ) * s)))
      hφS (by
        rw [productGaussianInputState_eq_sum_amp (by omega)]
        exact hl2.le)
    dsimp only [S, amp] at hren
    rw [inv_sqrt_smul_qft_good_eq hB₀ hMpos hnt hRu hd0 hd hnoWrap] at hren
    have htail : 2 * √(∑ x ∈ Sᶜ, ‖amp x‖ ^ 2) ≤ qftTruncationExpBound B₀ M (2 ^ t) T s Ru d := by
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
      have h1 : 0 ≤ (2 : ℝ) ^ n * Real.exp (-3 * π * d ^ 2 / (2 * s ^ 2)) := by positivity
      have h2 : 0 ≤ 4 * (2 * √2) ^ n * Real.exp (-3 * π * ((2 ^ t : ℕ) : ℝ) ^ 2 /
          (64 * max s (T * ‖matR B₀‖) ^ 2 * (M : ℝ) ^ 2)) := by positivity
      linarith [sum_norm_sq_encodedGaussianBall_compl_le hB₀ hMpos hT hs hRu hd0 hd hnoWrap]
    refine (closeTo_measureOut_qftDualDecode_of_norm_sub_le hB₀ hnt hT hs hRu hd0 hR hδ0 hδ1 hM
      (hren.trans htail) hψ).mono (ENNReal.ofReal_le_ofReal ?_)
    linarith [norm_normalize_truncatedLatticeGaussianVec_sub_le_exp hB₀ t hMpos hT hs hRu hd0 hd.le,
      qftDualSamplingError_le_expBound hB₀ hMpos (Nat.two_pow_pos t) hT hs hR hδ0 hbd]
  · intro E
    have htr : 0 ≤ qftTruncationExpBound B₀ M (2 ^ t) T s Ru d :=
      mul_nonneg zero_le_two (Real.sqrt_nonneg _)
    refine (PMF.toOuterMeasure_le_one _ E).trans (le_trans ?_ le_add_self)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (by linarith [norm_nonneg (ψ - productGaussianInputState n t W T ((M : ℝ) * s))])

/-- **Uniform polynomial-time dual-lattice quantum BDD-to-DGS step from a state-preparation
family**: intermediate step toward `#1213`, parameterized by a caller-supplied polynomial-time
well-formed `DyadicGateCode` state-preparation family `(wPrep, prep)` and a deterministic
polynomial-time BDD solver `solve` (over unbounded-precision `DyadicGateCode`). Composes `prep a`
(widened from `wPrep a` to `W ≥ w a`) with the coherent affine-shift QFT core of
`exists_regevQuantumStepCoreCodes`, starting from `|0⟩ = inputState W []`, and outputs a
distribution within `ε_prep + 2 * qftTruncationExpBound + qftDualSamplingExpBound` (`CloseTo`) of
`ZLattice.discreteGaussian (intLattice B₀)* (1 / (√2 * s)) _ 0`. -/
theorem exists_regevQuantumStepCodes_of_prep {α : Type} {enc : α ↪ List Bool}
    {inst : α → AffineShiftInstance} {solve : α × List ℚ → List ℤ}
    {wPrep : α → ℕ} {prep : α → List DyadicGateCode}
    (hinst : ComputableInPolyTime inst enc encAffineShiftInstance)
    (hsolve : ComputableInPolyTime solve (encBDDTargetQuery enc) (encList encIntBin))
    (hwPrep : ComputableInPolyTime wPrep enc encUnary)
    (hprep : ComputableInPolyTime prep enc (encList encDyadicGateCode))
    (hprepWF : ∀ a, ∀ g ∈ prep a, g.WellFormed (wPrep a)) :
    ∃ (w : α → ℕ) (C : α → List DyadicGateCode),
      ComputableInPolyTime w enc encUnary ∧
      ComputableInPolyTime C enc (encList encDyadicGateCode) ∧
      (∀ a, wPrep a ≤ w a ∧
        ((inst a).basis.numCols + (inst a).basis.numRows) * (inst a).bitWidth +
          (inst a).basis.numRows * (inst a).bitWidth ≤ w a) ∧
      (∀ a, ∀ g ∈ C a, g.WellFormed (w a)) ∧
      ∀ (a : α) {n t M : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℤ},
        inst a = ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ →
        ∀ (hB₀ : B₀.det ≠ 0),
          (n + n) * t ≤ wPrep a →
          ∀ {T s Ru d R δ ε_prep : ℝ},
            0 < T → ∀ (hs : 0 < s), 0 ≤ Ru → 0 ≤ d →
            2 * d < minimum (intLattice B₀) →
            2 * (M : ℝ) * (‖matR B₀‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ) →
            0 ≤ R → 0 ≤ δ → δ < 1 / 2 →
            R + ‖(matR B₀)⁻¹‖ * δ < (M : ℝ) / 2 →
            (∀ u z : Fin n → ℤ, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (M : ℝ) * d →
              BDD.IsSolution (intLattice B₀) d
                (qftGridTarget M (2 ^ t) (affineLatticeShift B₀ M (2 ^ t) u z))
                (toVecℤ fun i : Fin n =>
                  (solve (a, qftGridTargetList M (2 ^ t)
                    (affineLatticeShift B₀ M (2 ^ t) u z))).getD i.val 0)) →
            ‖(Circuit.ofDyadicCodes (wPrep a) (prep a)).run (inputState (wPrep a) []) -
              productGaussianInputState n t (wPrep a) T ((M : ℝ) * s)‖ ≤ ε_prep →
            ∀ W, w a ≤ W →
              letI : IsZLattice ℝ (intLattice B₀) := isZLattice_intLattice hB₀
              letI : DiscreteTopology
                  (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B₀)) :=
                discreteTopology_dualSubmodule (intLattice B₀)
              CloseTo
                (measureOut ((Circuit.ofDyadicCodes W (C a)).run (inputState W []))
                  (Circuit.norm_run _ _)
                  (fun y => qftDualDecode B₀ hB₀ M (2 ^ t)
                    (bitsEquivZModVec t n (BitString.ofList (n * t) (List.ofFn y)))))
                (discreteGaussian
                  (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B₀))
                  (1 / (√2 * s)) (by positivity) 0)
                (ENNReal.ofReal (ε_prep +
                  2 * qftTruncationExpBound B₀ M (2 ^ t) T s Ru d +
                  qftDualSamplingExpBound B₀ M (2 ^ t) T s R δ)) := by
  obtain ⟨wCore, core, hwCore, hcore, hleCore, hWFCore, hsemCore⟩ :=
    exists_regevQuantumStepCoreCodes hinst hsolve
  refine ⟨fun a => max (wPrep a) (wCore a), fun a => prep a ++ core a,
    ComputableInPolyTime.unary_max' hwPrep hwCore, by polytime,
    fun a => ⟨le_max_left _ _, (hleCore a).trans (le_max_right _ _)⟩,
    fun a g hg => ?_, ?_⟩
  · rcases List.mem_append.mp hg with hg | hg
    · exact wellFormed_mono (le_max_left _ _) (hprepWF a g hg)
    · exact wellFormed_mono (le_max_right _ _) (hWFCore a g hg)
  · intro a n t M B₀ hinst_eq hB₀ hntP T s Ru d R δ ε_prep hT hs hRu hd0 hd hnoWrap hR hδ0 hδ1 hM
      hsol hε W hW
    have hwP : wPrep a ≤ W := (le_max_left _ _).trans hW
    have hwC : wCore a ≤ W := (le_max_right _ _).trans hW
    have hrun : (Circuit.ofDyadicCodes W (prep a ++ core a)).run (inputState W []) =
        (Circuit.ofDyadicCodes W (core a)).eval
          ((Circuit.ofDyadicCodes W (prep a)).run (inputState W [])) := by
      rw [Circuit.run, Circuit.run, Circuit.ofDyadicCodes_append, Circuit.eval_append]
    have hclose := hsemCore a hinst_eq hB₀ hT hs hRu hd0 hd hnoWrap hR hδ0 hδ1 hM hsol W hwC
      (Circuit.norm_run (Circuit.ofDyadicCodes W (prep a)) (inputState W []))
    rw [norm_run_sub_productGaussian_widen (hprepWF a) hntP hwP] at hclose
    change CloseTo ((Quantum.measure _ _).map _) _ _
    rw [measure_congr_state _ (by rw [Circuit.norm_eval, Circuit.norm_run]) hrun]
    exact hclose.mono (ENNReal.ofReal_le_ofReal (by linarith))

/-! ### 4. Dual-to-primal transport via `ScaledDualLattice` -/

/-- Classical primal-lattice decoding of a measured QFT outcome `y : Fin n → ZMod Q` produced from
the scaled dual basis `scaledDualBasis B = B.adjugateᵀ`, returning
`toVecℤ (B *ᵥ qftDualDecodeCoords (scaledDualBasis B) M Q y) ∈ intLattice B`. (The integer
coordinates `qftDualDecodeCoords (scaledDualBasis B) M Q y` are computed in polynomial time from a
raw measurement word by `qftDualDecodeCoordsBits` applied to `scaledDualIntTable`.) -/
@[expose] noncomputable def qftPrimalDecode {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (M Q : ℕ)
    (y : Fin n → ZMod Q) : intLattice B :=
  ⟨toVecℤ (B *ᵥ qftDualDecodeCoords (scaledDualBasis B) M Q y),
    (mem_intLattice_iff B _).mpr ⟨_, rfl⟩⟩

/-- Pulling `qftDualDecode (scaledDualBasis B)` back along `(dualScaledDualEquiv hB).symm` equals
`qftPrimalDecode B`: the dual-basis coordinates of `scaledDualBasis B = B.adjugateᵀ` are the exact
primal `B`-basis coordinates (for every `B.det ≠ 0`, positive or negative, and every `n`). -/
theorem dualScaledDualEquiv_symm_qftDualDecode {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) (M Q : ℕ) (y : Fin n → ZMod Q) :
    (dualScaledDualEquiv hB).symm
        (qftDualDecode (scaledDualBasis B) (det_scaledDualBasis_ne_zero hB) M Q y) =
      qftPrimalDecode B M Q y := by
  have hd : (B.det : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hB
  refine Subtype.ext (PiLp.ext fun i => ?_)
  rw [coe_dualScaledDualEquiv_symm_apply, coe_qftDualDecode, inv_matR_scaledDualBasis hB,
    Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mulVec]
  change (B.det : ℝ) * ((B.det : ℝ)⁻¹ * (matR B *ᵥ fun j =>
      (qftDualDecodeCoords (scaledDualBasis B) M Q y j : ℝ)) i) =
    (toVecℤ (B *ᵥ qftDualDecodeCoords (scaledDualBasis B) M Q y)).ofLp i
  rw [mul_inv_cancel_left₀ hd, ofLp_toVecℤ_mulVec]

/-- Dual-to-primal `CloseTo` transport for QFT outcome distributions: decoding `μ` into
`intLattice B` via `qftPrimalDecode B` is `ε`-close to `discreteGaussian (intLattice B) s' hs' 0`
iff decoding `μ` into `(intLattice (scaledDualBasis B))*` via `qftDualDecode (scaledDualBasis B)`
is `ε`-close to `discreteGaussian (intLattice (scaledDualBasis B))* (s' / |det B|) _ 0`. -/
theorem closeTo_map_qftPrimalDecode_iff {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) (M Q : ℕ) (μ : PMF (Fin n → ZMod Q))
    {s' : ℝ} (hs' : 0 < s') (ε : ℝ≥0∞) :
    letI : IsZLattice ℝ (intLattice (scaledDualBasis B)) :=
      isZLattice_intLattice (det_scaledDualBasis_ne_zero hB)
    letI : DiscreteTopology
        (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice (scaledDualBasis B))) :=
      discreteTopology_dualSubmodule _
    CloseTo (μ.map (qftPrimalDecode B M Q)) (discreteGaussian (intLattice B) s' hs' 0) ε ↔
      CloseTo
        (μ.map (qftDualDecode (scaledDualBasis B) (det_scaledDualBasis_ne_zero hB) M Q))
        (discreteGaussian
          (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice (scaledDualBasis B)))
          (s' / |(B.det : ℝ)|) (div_pos hs' (abs_pos.mpr (Int.cast_ne_zero.mpr hB))) 0) ε := by
  have : IsZLattice ℝ (intLattice (scaledDualBasis B)) :=
    isZLattice_intLattice (det_scaledDualBasis_ne_zero hB)
  have : DiscreteTopology
      (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice (scaledDualBasis B))) :=
    discreteTopology_dualSubmodule _
  have hcomp : qftPrimalDecode B M Q =
      (dualScaledDualEquiv hB).symm ∘
        qftDualDecode (scaledDualBasis B) (det_scaledDualBasis_ne_zero hB) M Q :=
    funext fun y => (dualScaledDualEquiv_symm_qftDualDecode hB M Q y).symm
  rw [hcomp, ← PMF.map_comp]
  have h := closeTo_map_dualScaledDualEquiv_symm_iff hB
    (μ.map (qftDualDecode (scaledDualBasis B) (det_scaledDualBasis_ne_zero hB) M Q)) hs' 0 ε
  rwa [smul_zero] at h

private theorem discreteGaussian_congr_width {n : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} {inst : DiscreteTopology L}
    {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (hr : r₁ = r₂) :
    letI := inst
    discreteGaussian L r₁ h₁ 0 = discreteGaussian L r₂ (hr ▸ h₁) 0 := by
  subst hr
  rfl

/-- **Uniform polynomial-time primal-lattice quantum BDD-to-DGS step from a state-preparation
family**: intermediate step toward `#1213`, parameterized by a polynomial-time primal instance map
`inst a = (t, M, B)`, a deterministic polynomial-time BDD solver `solve` on the scaled dual
lattice `intLattice (scaledDualBasis B)` (i.e., `det B • (intLattice B)*`), and a polynomial-time
well-formed `DyadicGateCode` preparation family `(wPrep, prep)` targeting dual-grid width
`s₀ = |det B| / (√2 * s')` (over unbounded-precision `DyadicGateCode`). Computes
`scaledDualIntTable` internally, runs `prep` followed by the coherent affine-shift QFT core from
`|0⟩`, and decodes via `qftPrimalDecode B` to within
`ε_prep + 2 * qftTruncationExpBound + qftDualSamplingExpBound` (`CloseTo`) of the primal
`ZLattice.discreteGaussian (intLattice B) s' hs' 0`. -/
theorem exists_regevQuantumStepPrimalCodes_of_prep {α : Type} {enc : α ↪ List Bool}
    {inst : α → AffineShiftInstance} {solve : α × List ℚ → List ℤ}
    {wPrep : α → ℕ} {prep : α → List DyadicGateCode}
    (hinst : ComputableInPolyTime inst enc encAffineShiftInstance)
    (hsolve : ComputableInPolyTime solve (encBDDTargetQuery enc) (encList encIntBin))
    (hwPrep : ComputableInPolyTime wPrep enc encUnary)
    (hprep : ComputableInPolyTime prep enc (encList encDyadicGateCode))
    (hprepWF : ∀ a, ∀ g ∈ prep a, g.WellFormed (wPrep a)) :
    ∃ (w : α → ℕ) (C : α → List DyadicGateCode),
      ComputableInPolyTime w enc encUnary ∧
      ComputableInPolyTime C enc (encList encDyadicGateCode) ∧
      (∀ a, wPrep a ≤ w a ∧
        ((inst a).basis.numRows + (inst a).basis.numRows) * (inst a).bitWidth +
          (inst a).basis.numRows * (inst a).bitWidth ≤ w a) ∧
      (∀ a, ∀ g ∈ C a, g.WellFormed (w a)) ∧
      ∀ (a : α) {n t M : ℕ} {B : Matrix (Fin n) (Fin n) ℤ},
        inst a = ⟨t, (M : ℤ), RowTable.ofMatrix B⟩ →
        B.det ≠ 0 →
        (n + n) * t ≤ wPrep a →
        ∀ {T s' Ru d R δ ε_prep : ℝ},
          0 < T → ∀ (hs' : 0 < s'), 0 ≤ Ru → 0 ≤ d →
          let B₀ := scaledDualBasis B
          let s₀ := |(B.det : ℝ)| / (√2 * s')
          2 * d < minimum (intLattice B₀) →
          2 * (M : ℝ) * (‖matR B₀‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ) →
          0 ≤ R → 0 ≤ δ → δ < 1 / 2 →
          R + ‖(matR B₀)⁻¹‖ * δ < (M : ℝ) / 2 →
          (∀ u z : Fin n → ℤ, ‖toVecℤ u‖ ≤ Ru → ‖toVecℤ z‖ ≤ (M : ℝ) * d →
            BDD.IsSolution (intLattice B₀) d
              (qftGridTarget M (2 ^ t) (affineLatticeShift B₀ M (2 ^ t) u z))
              (toVecℤ fun i : Fin n =>
                (solve (a, qftGridTargetList M (2 ^ t)
                  (affineLatticeShift B₀ M (2 ^ t) u z))).getD i.val 0)) →
          ‖(Circuit.ofDyadicCodes (wPrep a) (prep a)).run (inputState (wPrep a) []) -
            productGaussianInputState n t (wPrep a) T ((M : ℝ) * s₀)‖ ≤ ε_prep →
          ∀ W, w a ≤ W →
            CloseTo
              (measureOut ((Circuit.ofDyadicCodes W (C a)).run (inputState W []))
                (Circuit.norm_run _ _)
                (fun y => qftPrimalDecode B M (2 ^ t)
                  (bitsEquivZModVec t n (BitString.ofList (n * t) (List.ofFn y)))))
              (discreteGaussian (intLattice B) s' hs' 0)
              (ENNReal.ofReal (ε_prep +
                2 * qftTruncationExpBound B₀ M (2 ^ t) T s₀ Ru d +
                qftDualSamplingExpBound B₀ M (2 ^ t) T s₀ R δ)) := by
  let dualInst : α → AffineShiftInstance := fun a =>
    ⟨(inst a).bitWidth, (inst a).scale, scaledDualIntTable (inst a).basis⟩
  have hdualInst : ComputableInPolyTime dualInst enc encAffineShiftInstance := by
    polytime [dualInst]
  obtain ⟨w, C, hw, hC, hle, hWF, hsem⟩ :=
    exists_regevQuantumStepCodes_of_prep hdualInst hsolve hwPrep hprep hprepWF
  refine ⟨w, C, hw, hC, fun a => ?_, hWF, ?_⟩
  · have htab := scaledDualIntTable_of_entry (T := (inst a).basis) rfl
      (B := Matrix.of fun i j => (inst a).basis.entry i.val j.val) (fun _ _ => rfl)
    obtain ⟨h1, h2⟩ := hle a
    refine ⟨h1, ?_⟩
    simpa only [dualInst, htab, RowTable.numRows_ofMatrix, RowTable.numCols_ofMatrix] using h2
  · intro a n t M B hinst_eq hB hntP T s' Ru d R δ ε_prep hT hs' hRu hd0 B₀ s₀ hd hnoWrap hR hδ0
      hδ1 hM hsol hε W hW
    have hdet_pos : 0 < |(B.det : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hB)
    have hs₀ : 0 < s₀ := div_pos hdet_pos (by positivity)
    have hdual_eq : dualInst a = ⟨t, (M : ℤ), RowTable.ofMatrix B₀⟩ := by
      simp only [dualInst, hinst_eq, scaledDualIntTable_ofMatrix, B₀]
    have hdual := hsem a hdual_eq (det_scaledDualBasis_ne_zero hB) hntP hT hs₀ hRu hd0 hd hnoWrap
      hR hδ0 hδ1 hM hsol hε W hW
    have hwidth : 1 / (√2 * s₀) = s' / |(B.det : ℝ)| := by
      dsimp only [s₀]
      field_simp [hdet_pos.ne', hs'.ne', (Real.sqrt_pos.mpr two_pos).ne']
    let μ := measureOut ((Circuit.ofDyadicCodes W (C a)).run (inputState W []))
      (Circuit.norm_run _ _)
      (fun y => bitsEquivZModVec t n (BitString.ofList (n * t) (List.ofFn y)))
    have hmap : measureOut ((Circuit.ofDyadicCodes W (C a)).run (inputState W []))
        (Circuit.norm_run _ _)
        (fun y => qftPrimalDecode B M (2 ^ t)
          (bitsEquivZModVec t n (BitString.ofList (n * t) (List.ofFn y)))) =
        μ.map (qftPrimalDecode B M (2 ^ t)) :=
      (measureOut_map _ _ (fun y => bitsEquivZModVec t n (BitString.ofList (n * t) (List.ofFn y)))
        (qftPrimalDecode B M (2 ^ t))).symm
    rw [hmap, closeTo_map_qftPrimalDecode_iff hB M (2 ^ t) μ hs', measureOut_map,
      discreteGaussian_congr_width _ hwidth.symm]
    exact hdual

end Cslib.Crypto

end

/-! ### 5. Unconditional non-vacuity and boundary witnesses -/

namespace Cslib.Crypto

open Cslib.Crypto.SIS.MR07 Cslib.Probability Cslib.Quantum
open LinearMap.BilinForm (dualSubmodule)
open Turing.MultiTapeTM ZLattice
open scoped Matrix.Norms.L2Operator Real RealInnerProductSpace _root_.Matrix

private theorem mat1_props {k : ℤ} (hk : 0 < k) :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![k]
    ‖matR B‖ ≤ (k : ℝ) ∧ ‖(matR B)⁻¹‖ ≤ (k : ℝ)⁻¹ ∧ (k : ℝ) ≤ minimum (intLattice B) := by
  intro B
  have hkR : (0 : ℝ) < (k : ℝ) := Int.cast_pos.mpr hk
  have hfrob (A : Matrix (Fin 1) (Fin 1) ℝ) {c : ℝ} (hc : 0 ≤ c) (h : A 0 0 ^ 2 ≤ c ^ 2) :
      ‖A‖ ≤ c := by
    refine (Matrix.l2_opNorm_le_frobenius_norm A).trans ?_
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sqrt_le_left hc]
    simpa only [Fin.sum_univ_one, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h
  have hinv : (matR B)⁻¹ = !![(k : ℝ)⁻¹] := Matrix.inv_eq_right_inv <| by
    ext i j
    fin_cases i
    fin_cases j
    simp [B, matR, Matrix.mul_apply, mul_inv_cancel₀ hkR.ne']
  have hne : intLattice B ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
    ⟨toVecℤ ![k], (mem_intLattice_iff B _).mpr ⟨![1], PiLp.ext fun i => by
        fin_cases i
        simp [B]⟩,
      fun h0 => by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h0
        simp only [PiLp.zero_apply, Matrix.cons_val_zero] at this
        linarith⟩
  refine ⟨hfrob _ hkR.le (by simp [B, matR]),
    hinv ▸ hfrob _ (inv_nonneg.mpr hkR.le) (by simp),
    (le_minimum_iff hne).mpr fun v hv hv0 => ?_⟩
  obtain ⟨c, rfl⟩ := (mem_intLattice_iff B v).mp hv
  have hBc : (B *ᵥ c) 0 = k * c 0 := by simp [B, Matrix.mulVec, dotProduct]
  have hc0 : c 0 ≠ 0 := fun h => hv0 <| PiLp.ext fun i => by
    fin_cases i
    simp [hBc, h]
  have h1 : (1 : ℝ) ≤ |(c 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc0
  have hle : |((B *ᵥ c) 0 : ℝ)| ≤ ‖toVecℤ (B *ᵥ c)‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (toVecℤ (B *ᵥ c)) 0
  rw [hBc, Int.cast_mul, abs_mul, abs_of_pos hkR] at hle
  nlinarith

private theorem round1D_bdd_isSolution {k : ℤ} (hk : 0 < k) {M t : ℕ} (hM : 0 < M)
    {Ru d : ℝ} (hd : 2 * d < (k : ℝ))
    (hnoWrap : 2 * (M : ℝ) * (‖matR !![k]‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ))
    (u z : Fin 1 → ℤ) (hu : ‖toVecℤ u‖ ≤ Ru) (hz : ‖toVecℤ z‖ ≤ (M : ℝ) * d) :
    BDD.IsSolution (intLattice !![k]) d
      (qftGridTarget M (2 ^ t) (affineLatticeShift !![k] M (2 ^ t) u z))
      (toVecℤ fun i : Fin 1 =>
        ([k * round ((qftGridTargetList M (2 ^ t)
          (affineLatticeShift !![k] M (2 ^ t) u z)).getD 0 0 / (k : ℚ))]).getD i.val 0) := by
  have hkR : (0 : ℝ) < (k : ℝ) := Int.cast_pos.mpr hk
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  obtain ⟨hval, hsol⟩ := bdd_isSolution_affineLatticeShift !![k] hM hnoWrap hu hz
  set y := affineLatticeShift !![k] M (2 ^ t) u z
  have hz_le : |(z 0 : ℝ)| ≤ ‖toVecℤ z‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (toVecℤ z) 0
  have hz0 : |(z 0 : ℝ)| ≤ (M : ℝ) * d := hz_le.trans hz
  have hq : (((qftGridTargetList M (2 ^ t) y).getD 0 0 / (k : ℚ) : ℚ) : ℝ) - (u 0 : ℝ) =
      (z 0 : ℝ) / ((M : ℝ) * (k : ℝ)) := by
    have hy0 : (y 0).valMinAbs = (M : ℤ) * (k * u 0) + z 0 := by
      simpa [Matrix.mulVec, dotProduct] using hval 0
    simp only [qftGridTargetList, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      Nat.zero_lt_one, ↓reduceDIte, Option.getD_some, Fin.zero_eta, hy0]
    push_cast
    field_simp [hMR.ne', hkR.ne']
    ring
  have hrnd : round ((qftGridTargetList M (2 ^ t) y).getD 0 0 / (k : ℚ)) = u 0 := by
    rw [← Int.map_round (Rat.castHom ℝ) Rat.cast_strictMono, Rat.coe_castHom, round_eq_iff,
      Set.mem_Ico]
    have habs : |(z 0 : ℝ) / ((M : ℝ) * (k : ℝ))| < 1 / 2 := by
      rw [abs_div, abs_of_pos (mul_pos hMR hkR), div_lt_iff₀ (mul_pos hMR hkR)]
      nlinarith
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (hq ▸ habs)
    exact ⟨by linarith, by linarith⟩
  have hvec : (toVecℤ fun i : Fin 1 => ([k * u 0]).getD i.val 0) = toVecℤ (!![k] *ᵥ u) :=
    PiLp.ext fun i => by
      fin_cases i
      simp [Matrix.mulVec, dotProduct]
  rwa [hrnd, hvec]

private theorem stepBound1D_lt_tenth (B : Matrix (Fin 1) (Fin 1) ℤ) {M : ℕ} {s d R bMax : ℝ}
    (hB1 : 1 ≤ bMax) (hB : ‖matR B‖ ≤ bMax) (hinv : ‖(matR B)⁻¹‖ ≤ 1)
    (hs : 0 < s) (hs1 : s ≤ 1 / 2) (hds : 2 * s ≤ d) (hsR : s * R = 2)
    (hMs : 4 ≤ (M : ℝ) * s) (hQ : 12 * (2000 * bMax) * (M : ℝ) ≤ (2 : ℝ) ^ 21) :
    2 * qftTruncationExpBound B M (2 ^ 21) 2000 s 4000 d +
      qftDualSamplingExpBound B M (2 ^ 21) 2000 s R (1 / 1000) < 1 / 10 := by
  have hmx : max s (2000 * bMax) = 2000 * bMax := max_eq_right (by linarith only [hs1, hB1])
  obtain ⟨htr, hds'⟩ := qftExpBounds_le_of_margin B (M := M) (Q := 2 ^ 21) (T := 2000) (s := s)
    (Ru := 4000) (d := d) (R := R) (δ := 1 / 1000) (bMax := bMax) (invMax := 1)
    hB1 hB hinv hds (by norm_num) (by linarith only [hsR]) (by norm_num) (by norm_num) hMs
    (by
      rw [hmx, show ((2 ^ 21 : ℕ) : ℝ) = (2 : ℝ) ^ 21 by norm_num]
      exact hQ)
  have hsq : √((4 * (2 : ℝ) ^ 1 + 4 * (4 : ℝ) ^ 1) * (1 / 2 : ℝ) ^ 18) < 1 / 80 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlip : s ^ 2 * (2 * R * (1 * (1 / 1000 : ℝ)) + (1 * (1 / 1000 : ℝ)) ^ 2) ≤ 1 / 200 := by
    rw [show s ^ 2 * (2 * R * (1 * (1 / 1000 : ℝ)) + (1 * (1 / 1000 : ℝ)) ^ 2) =
      2 * s * (s * R) / 1000 + s ^ 2 / 1000000 by ring, hsR]
    nlinarith only [hs, hs1]
  linarith only [htr, hds', hsq, hlip]

/-- Dimension-zero and width-zero boundary witnesses for `bddUncomputeBits`,
`qftDualDecodeCoordsBits`, and `productGaussianInputState`. -/
private example :
    bddUncomputeBits ⟨0, 1, RowTable.ofMatrix (1 : Matrix (Fin 0) (Fin 0) ℤ)⟩ (fun _ => []) [] =
        [] ∧
      qftDualDecodeCoordsBits ⟨0, 1, RowTable.ofMatrix (1 : Matrix (Fin 0) (Fin 0) ℤ)⟩ [] = [] ∧
      qftDualDecodeCoordsBits ⟨0, 5, RowTable.ofMatrix !![(3 : ℤ)]⟩ [] = [0] ∧
      ‖productGaussianInputState 0 0 0 1 1‖ = 1 :=
  ⟨by decide, by decide,
    by norm_num [qftDualDecodeCoordsBits, valMinAbsResidue, Cslib.BitString.binaryValue,
      Cslib.BitString.listRow],
    norm_productGaussianInputState 0 0 0 1 1⟩

/-- Concrete 2-D skewed, non-symmetric, negative-determinant witness (`B = !![1, 2; 3, 0]`,
`det B = -6`, `scaledDualBasis B = !![0, -3; -2, 1]`): with the single-target solver returning
`B *ᵥ u = [3, -3]`, `bddUncomputeBits` recovers negative coordinates `u = ![-1, 2]`, `z = ![1, -1]`
at `M = 2, t = 6` (checking both the `adjugate` index order and signed exact division by `-6`), and
`qftDualDecodeCoordsBits` matches `qftPrimalDecode` on a concrete big-endian QFT outcome. -/
private example :
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 3, 0]
    let u : Fin 2 → ℤ := ![-1, 2]
    let z : Fin 2 → ℤ := ![1, -1]
    let inst : AffineShiftInstance := ⟨6, ((2 : ℕ) : ℤ), RowTable.ofMatrix B⟩
    let y : Fin 2 → ZMod (2 ^ 4) := ![2, -2]
    bddUncomputeBits inst (fun _ => [3, -3])
        (affineShiftModPow2Bits inst
          (encodeVecModPow2 (fun i => (u i : ZMod (2 ^ 6))) ++
            encodeVecModPow2 (fun i => (z i : ZMod (2 ^ 6))))) =
        encodeVecModPow2 (fun i => (u i : ZMod (2 ^ 6))) ++
          encodeVecModPow2 (fun i => (z i : ZMod (2 ^ 6))) ∧
      qftDualDecodeCoordsBits ⟨4, ((4 : ℕ) : ℤ), scaledDualIntTable (RowTable.ofMatrix B)⟩
        (List.ofFn ((bitsEquivZModVec 4 2).symm y)) = [1, -2] ∧
      (qftPrimalDecode B 4 (2 ^ 4) y : EuclideanSpace ℝ (Fin 2)) = toVecℤ ![-3, 3] := by
  intro B u z inst y
  have hnormB : ‖matR B‖ ≤ 4 := by
    refine (Matrix.l2_opNorm_le_frobenius_norm _).trans ?_
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]
    norm_num [B, matR, Fin.sum_univ_two]
  have hne : intLattice B ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
    ⟨toVecℤ ![2, 0], (mem_intLattice_iff B _).mpr ⟨![0, 1], PiLp.ext fun i => by
        fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩,
      fun h0 => by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
        norm_num at this⟩
  have hmin : (2 : ℝ) ≤ minimum (intLattice B) := (le_minimum_iff hne).mpr fun v hv hv0 => by
    obtain ⟨c, rfl⟩ := (mem_intLattice_iff B v).mp hv
    have hsq : (4 : ℝ) ≤ ‖toVecℤ (B *ᵥ c)‖ ^ 2 := by
      rw [← norm_sq_toVecℤ, Fin.sum_univ_two]
      have h0 : (B *ᵥ c) 0 = c 0 + 2 * c 1 := by
        simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h1 : (B *ᵥ c) 1 = 3 * c 0 := by
        simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hZ : (4 : ℤ) ≤ (c 0 + 2 * c 1) ^ 2 + (3 * c 0) ^ 2 := by
        by_cases hc0 : c 0 = 0
        · have hc1 : c 1 ≠ 0 := fun h => hv0 <| PiLp.ext fun i => by
            fin_cases i <;> simp [h0, h1, hc0, h]
          rw [hc0]
          nlinarith only [Int.one_le_abs hc1, sq_abs (c 1)]
        · nlinarith only [Int.one_le_abs hc0, sq_abs (c 0), sq_nonneg (c 0 + 2 * c 1)]
      rw [h0, h1]
      exact_mod_cast hZ
    nlinarith only [hsq, norm_nonneg (toVecℤ (B *ᵥ c))]
  have hu : ‖toVecℤ u‖ ≤ 3 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
    norm_num [u, Fin.sum_univ_two]
  have hz : ‖toVecℤ z‖ ≤ ((2 : ℕ) : ℝ) * (3 / 4) := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
    norm_num [z, Fin.sum_univ_two]
  have hnw : 2 * ((2 : ℕ) : ℝ) * (‖matR B‖ * 3 + 3 / 4) < ((2 ^ 6 : ℕ) : ℝ) := by cast_linarith
  have hBu : (toVecℤ fun i : Fin 2 => ([3, -3] : List ℤ).getD i.val 0) = toVecℤ (B *ᵥ u) :=
    congrArg toVecℤ (by decide)
  have hsol := hBu ▸ (bdd_isSolution_affineLatticeShift B (by norm_num : 0 < 2) hnw hu hz).2
  have hv2 : (2 : ZMod 16).valMinAbs = 2 := by decide
  have hvm2 : (-2 : ZMod 16).valMinAbs = -2 := by decide
  have hadj : scaledDualBasis B = !![(0 : ℤ), -3; -2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scaledDualBasis, B, Matrix.adjugate_fin_two]
  have hcoords : qftDualDecodeCoords (scaledDualBasis B) 4 (2 ^ 4) y = ![1, -2] := by
    funext j
    fin_cases j <;>
      norm_num [qftDualDecodeCoords, hadj, y, Fin.sum_univ_two, hv2, hvm2, round_eq_iff]
  refine ⟨bddUncomputeBits_affineShiftModPow2Bits (by decide : B.det ≠ 0) (by norm_num)
    (by linarith only [hmin]) hnw hu hz hsol, ?_, ?_⟩
  · rw [scaledDualIntTable_ofMatrix, qftDualDecodeCoordsBits_ofMatrix, BitString.ofList_ofFn,
      Equiv.apply_symm_apply, hcoords]
    simp
  · change toVecℤ (B *ᵥ qftDualDecodeCoords (scaledDualBasis B) 4 (2 ^ 4) y) = toVecℤ ![-3, 3]
    rw [hcoords]
    exact congrArg toVecℤ (by decide)

/-- Non-vacuous 1-D odd-determinant dual-lattice witness (`B₀ = !![3]`, `det B₀ = 3 ∤ 2 ^ 21`):
using the concrete polynomial-time rounding BDD solver `tgt ↦ [3 * round (tgt[0] / 3)]`,
`exists_regevQuantumStepCoreCodes` yields a polynomial-time uniform, well-formed `DyadicGateCode`
family whose output on the exact `productGaussianInputState` is within `1 / 10` (`CloseTo`, from
`stepBound1D_lt_tenth`) of `discreteGaussian (intLattice !![3])* (1 / (√2 * (1 / 2))) _ 0`. -/
private example :
    let B₀ : Matrix (Fin 1) (Fin 1) ℤ := !![3]
    have hB₀ : B₀.det ≠ 0 := by decide
    letI : IsZLattice ℝ (intLattice B₀) := isZLattice_intLattice hB₀
    letI : DiscreteTopology (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 1))) (intLattice B₀)) :=
      discreteTopology_dualSubmodule (intLattice B₀)
    let inst₀ : AffineShiftInstance := ⟨21, ((16 : ℕ) : ℤ), RowTable.ofMatrix B₀⟩
    ∃ (w : AffineShiftInstance → ℕ) (C : AffineShiftInstance → List DyadicGateCode),
      ComputableInPolyTime w encAffineShiftInstance encUnary ∧
      ComputableInPolyTime C encAffineShiftInstance (encList encDyadicGateCode) ∧
      (∀ inst, ∀ g ∈ C inst, g.WellFormed (w inst)) ∧
      CloseTo
        (measureOut
          ((Circuit.ofDyadicCodes (w inst₀) (C inst₀)).eval
            (productGaussianInputState 1 21 (w inst₀) 2000 (((16 : ℕ) : ℝ) * (1 / 2))))
          (by rw [Circuit.norm_eval, norm_productGaussianInputState])
          (fun y => qftDualDecode B₀ hB₀ 16 (2 ^ 21)
            (bitsEquivZModVec 21 1 (BitString.ofList (1 * 21) (List.ofFn y)))))
        (discreteGaussian (dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 1))) (intLattice B₀))
          (1 / (√2 * (1 / 2))) (by positivity) 0)
        (ENNReal.ofReal (1 / 10)) := by
  intro B₀ hB₀ inst₀
  let solve : AffineShiftInstance × List ℚ → List ℤ := fun p => [3 * round (p.2.getD 0 0 / 3)]
  have hsolve : ComputableInPolyTime solve (encBDDTargetQuery encAffineShiftInstance)
      (encList encIntBin) := by
    polytime [solve, encBDDTargetQuery]
  obtain ⟨w, C, hw, hC, -, hWF, hsem⟩ :=
    exists_regevQuantumStepCoreCodes (enc := encAffineShiftInstance) (inst := id)
      (by polytime) hsolve
  obtain ⟨hnormB, hnormInv, hmin⟩ := mat1_props (k := 3) (by norm_num)
  have hnw : 2 * ((16 : ℕ) : ℝ) * (‖matR B₀‖ * 4000 + 1) < ((2 ^ 21 : ℕ) : ℝ) := by cast_linarith
  have hM : (4 : ℝ) + ‖(matR B₀)⁻¹‖ * (1 / 1000) < ((16 : ℕ) : ℝ) / 2 := by cast_linarith
  have hlt := stepBound1D_lt_tenth B₀ (M := 16) (s := 1 / 2) (d := 1) (R := 4) (bMax := 3)
    (by norm_num) (by simpa using hnormB) (by cast_linarith) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨w, C, hw, hC, hWF, ?_⟩
  have hc := hsem inst₀ rfl hB₀ (T := 2000) (s := 1 / 2) (Ru := 4000) (d := 1) (R := 4)
    (δ := 1 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by cast_linarith)
    hnw (by norm_num) (by norm_num) (by norm_num) hM
    (fun u z hu hz => round1D_bdd_isSolution (k := 3) (by norm_num) (by norm_num) (by norm_num)
      hnw u z hu hz)
    (w inst₀) le_rfl (norm_productGaussianInputState 1 21 (w inst₀) 2000 (((16 : ℕ) : ℝ) * (1 / 2)))
  rw [sub_self, norm_zero, zero_add] at hc
  exact hc.mono (ENNReal.ofReal_le_ofReal hlt.le)

/-- Non-vacuous 1-D negative-determinant primal-lattice witness (`B = !![-3]`, `det B = -3`,
`scaledDualBasis B = !![1]`): using the polynomial-time rounding BDD solver on
`intLattice (scaledDualBasis B) = ℤ`, the core circuit transported through
`closeTo_map_qftPrimalDecode_iff` achieves `CloseTo` distance at most `1 / 10` to the primal
`discreteGaussian (intLattice !![-3]) (12 * √2) _ 0` on the exact `productGaussianInputState`, and
`exists_regevQuantumStepPrimalCodes_of_prep` is jointly satisfiable (here instantiated with the
empty `prep = []` at `ε_prep = 2`, since Gaussian state preparation is external to this module). -/
private example :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![-3]
    let inst₀ : AffineShiftInstance := ⟨21, ((64 : ℕ) : ℤ), RowTable.ofMatrix B⟩
    let dual₀ : AffineShiftInstance := ⟨21, ((64 : ℕ) : ℤ), RowTable.ofMatrix (scaledDualBasis B)⟩
    (∃ (w : AffineShiftInstance → ℕ) (C : AffineShiftInstance → List DyadicGateCode),
      ComputableInPolyTime C encAffineShiftInstance (encList encDyadicGateCode) ∧
      (∀ inst, ∀ g ∈ C inst, g.WellFormed (w inst)) ∧
      CloseTo
        (measureOut
          ((Circuit.ofDyadicCodes (w dual₀) (C dual₀)).eval
            (productGaussianInputState 1 21 (w dual₀) 2000 (((64 : ℕ) : ℝ) * (1 / 8))))
          (by rw [Circuit.norm_eval, norm_productGaussianInputState])
          (fun y => qftPrimalDecode B 64 (2 ^ 21)
            (bitsEquivZModVec 21 1 (BitString.ofList (1 * 21) (List.ofFn y)))))
        (discreteGaussian (intLattice B) (12 * √2) (by positivity) 0)
        (ENNReal.ofReal (1 / 10))) ∧
    (∃ (w : AffineShiftInstance → ℕ) (C : AffineShiftInstance → List DyadicGateCode),
      ComputableInPolyTime C encAffineShiftInstance (encList encDyadicGateCode) ∧
      (∀ inst, ∀ g ∈ C inst, g.WellFormed (w inst)) ∧
      CloseTo
        (measureOut ((Circuit.ofDyadicCodes (w inst₀) (C inst₀)).run (inputState (w inst₀) []))
          (Circuit.norm_run _ _)
          (fun y => qftPrimalDecode B 64 (2 ^ 21)
            (bitsEquivZModVec 21 1 (BitString.ofList (1 * 21) (List.ofFn y)))))
        (discreteGaussian (intLattice B) (12 * √2) (by positivity) 0)
        (ENNReal.ofReal (2 + 1 / 10))) := by
  intro B inst₀ dual₀
  have hB : B.det ≠ 0 := by decide
  set B₀ := scaledDualBasis B
  have hadj : B₀ = !![(1 : ℤ)] :=
    (congrArg Matrix.transpose (Matrix.adjugate_fin_one B)).trans (by decide)
  let solve : AffineShiftInstance × List ℚ → List ℤ := fun p => [1 * round (p.2.getD 0 0 / 1)]
  have hsolve : ComputableInPolyTime solve (encBDDTargetQuery encAffineShiftInstance)
      (encList encIntBin) := by polytime [solve, encBDDTargetQuery]
  obtain ⟨hnormB, hnormInv, hmin⟩ := mat1_props (k := 1) (by norm_num)
  rw [← hadj] at hnormB hnormInv hmin
  have hnw : 2 * ((64 : ℕ) : ℝ) * (‖matR B₀‖ * 4000 + 1 / 4) < ((2 ^ 21 : ℕ) : ℝ) := by
    cast_linarith
  have hM : (16 : ℝ) + ‖(matR B₀)⁻¹‖ * (1 / 1000) < ((64 : ℕ) : ℝ) / 2 := by cast_linarith
  have hd : 2 * (1 / 4 : ℝ) < minimum (intLattice B₀) := by cast_linarith
  have hlt := stepBound1D_lt_tenth B₀ (M := 64) (s := 1 / 8) (d := 1 / 4) (R := 16) (bMax := 1)
    le_rfl (by simpa using hnormB) (by simpa using hnormInv) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsol (u z : Fin 1 → ℤ) (hu : ‖toVecℤ u‖ ≤ 4000)
      (hz : ‖toVecℤ z‖ ≤ ((64 : ℕ) : ℝ) * (1 / 4)) :
      BDD.IsSolution (intLattice B₀) (1 / 4)
        (qftGridTarget 64 (2 ^ 21) (affineLatticeShift B₀ 64 (2 ^ 21) u z))
        (toVecℤ fun i : Fin 1 => (solve (inst₀, qftGridTargetList 64 (2 ^ 21)
          (affineLatticeShift B₀ 64 (2 ^ 21) u z))).getD i.val 0) := by
    rw [hadj] at hnw ⊢
    exact round1D_bdd_isSolution (k := 1) (by norm_num) (by norm_num) (by norm_num) hnw u z hu hz
  have hs₀ : |(B.det : ℝ)| / (√2 * (12 * √2)) = 1 / 8 := by
    rw [show |(B.det : ℝ)| = 3 by norm_num [B],
      show √2 * (12 * √2) = 24 by nlinarith only [Real.sq_sqrt zero_le_two]]
    norm_num
  constructor
  · obtain ⟨w, C, -, hC, -, hWF, hsem⟩ := exists_regevQuantumStepCoreCodes
      (enc := encAffineShiftInstance) (inst := id) (by polytime) hsolve
    refine ⟨w, C, hC, hWF, ?_⟩
    have hc := hsem dual₀ rfl (det_scaledDualBasis_ne_zero hB) (T := 2000) (s := 1 / 8)
      (Ru := 4000) (d := 1 / 4) (R := 16) (δ := 1 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hd hnw (by norm_num) (by norm_num) (by norm_num) hM hsol (w dual₀) le_rfl
      (norm_productGaussianInputState 1 21 (w dual₀) 2000 (((64 : ℕ) : ℝ) * (1 / 8)))
    rw [sub_self, norm_zero, zero_add] at hc
    change CloseTo (measureOut _ _ (qftPrimalDecode B 64 (2 ^ 21) ∘ _)) _ _
    have hw_eq : 12 * √2 / |(B.det : ℝ)| = 1 / (√2 * (1 / 8)) := by
      rw [← hs₀]
      field_simp [(Real.sqrt_pos.mpr two_pos).ne']
    rw [← measureOut_map, closeTo_map_qftPrimalDecode_iff hB 64 (2 ^ 21) _ (by positivity),
      measureOut_map, discreteGaussian_congr_width _ hw_eq]
    exact hc.mono (ENNReal.ofReal_le_ofReal hlt.le)
  · obtain ⟨w, C, -, hC, -, hWF, hsem⟩ := exists_regevQuantumStepPrimalCodes_of_prep
      (enc := encAffineShiftInstance) (inst := id) (wPrep := fun _ => 42) (prep := fun _ => [])
      (by polytime) hsolve (by polytime) (by polytime) (fun _ _ h => by simp at h)
    refine ⟨w, C, hC, hWF, ?_⟩
    have hc := hsem inst₀ (n := 1) (t := 21) (M := 64) (B := B) rfl hB (by norm_num) (T := 2000)
      (s' := 12 * √2) (Ru := 4000) (d := 1 / 4) (R := 16) (δ := 1 / 1000) (ε_prep := 2)
      (by norm_num) (by positivity) (by norm_num) (by norm_num) hd hnw (by norm_num) (by norm_num)
      (by norm_num) hM hsol ((norm_sub_le _ _).trans <| by
        rw [Circuit.norm_run, norm_productGaussianInputState]
        norm_num) (w inst₀) le_rfl
    rw [hs₀] at hc
    exact hc.mono (ENNReal.ofReal_le_ofReal (by linarith))

end Cslib.Crypto
