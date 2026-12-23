/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.GroverRudolph
public import CslibFrontier.Computability.Circuit.Quantum.QFT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.GaussianTreeAngles
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Probability.Gaussian.Discrete

import CslibFrontier.Computability.Circuit.Quantum.ReversibleArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Probability.Gaussian.CenteredTail
import CslibFrontier.Foundations.Probability.Gaussian.Int
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Coherent 1-D discrete Gaussian quantum state preparation over dyadic gates

This module is a finite-parameter intermediate step toward `#1213` (`ROADMAP.md` line 45,
Regev's quantum worst-case to average-case lattice reduction after `[Regev2009]`), not a
registered cited result in `CslibFrontierResults/`. It instantiates the generic coherent
Grover–Rudolph binary-tree circuits `Cslib.Quantum.groverRudolphCodes`
(`CslibFrontier/Computability/Circuit/Quantum/GroverRudolph.lean`) with the fixed-point branching
angles `Cslib.GaussianTreeAngles.gaussianTreeAngle`, in three layers:

1. **Truncated 1-D discrete Gaussian state:** `Cslib.Quantum.truncatedGaussianState` is the
   normalized superposition `∑_z √(exp(-π z² / sSq) / Z) |z⟩` over the `d`-bit offset-binary window
   `[-2^(d-1), 2^(d-1))`, a unit vector (`norm_truncatedGaussianState`) whose computational-basis
   measurement law is the discrete Gaussian weight normalized by `gaussianRootMass`
   (`measureProb_truncatedGaussianState_eq`).
2. **`L²` error analysis:** the `d`-level branching-tree state built from `gaussianTreeAngle` is
   within `gaussianStatePrepError inst` of `truncatedGaussianState`
   (`norm_gaussianTreeState_sub_le`), and `gaussianStatePrepError inst` admits an upper bound
   independent of the width `s = √sSq` for every parameter record `inst`
   (`gaussianStatePrepError_le`), so the accuracy stays polynomial in `log s` even for
   exponentially large `s`.
3. **Uniform polynomial-time family:** compiling the per-level angle oracles by parameterized
   Bennett reversible XOR compilation (`exists_reversibleXorFamily_param`, after `[Bennett1973]`)
   yields a polynomial-time uniform `DyadicGateCode` circuit family
   (`exists_gaussianStatePrepFamily`) preparing `truncatedGaussianState` within
   `gaussianStatePrepError inst`, with every angle and ancilla qubit restored to `|0⟩`.

**Scope.** Circuits are constructed over the unbounded-precision dyadic gate set `DyadicGateCode`,
not compiled or approximated into a finite universal gate set (such as `{H, NOT, CNOT, Toffoli}`
or `Clifford + T`). This module prepares a finite-parameter 1-D truncated discrete Gaussian state
only; `n`-dimensional lattice/coset state preparation, QFT/BDD-to-DGS quantum steps, and
asymptotic `GapSVP`/`SIVP` reductions remain open in `#1213`.

## Main definitions

* `Cslib.Quantum.dyadicInt`, `Cslib.Quantum.gaussianRootMass`,
  `Cslib.Quantum.truncatedGaussianState`: big-endian offset-binary integer decoding on
  `[-2^(d-1), 2^(d-1))`, root interval Gaussian mass, and the normalized truncated 1-D centered
  discrete Gaussian state.
* `Cslib.Quantum.GaussianStatePrepInstance`, `Cslib.Quantum.encGaussianStatePrepInstance`,
  `Cslib.Quantum.gaussianStatePrepError`: classical parameter record (binary `sSq`; unary `tail`,
  `prec`, `quadPoints`, `depth`), its framing encoding, and the explicit `L²` error bound.

## Main results

* `Cslib.Quantum.norm_truncatedGaussianState`,
  `Cslib.Quantum.measureProb_truncatedGaussianState_eq`: unit norm and discrete Gaussian
  measurement law of `truncatedGaussianState`.
* `Cslib.Quantum.norm_gaussianTreeState_sub_le`, `Cslib.Quantum.gaussianStatePrepError_le`:
  certified `L²` accuracy of Grover–Rudolph branching with `gaussianTreeAngle`, and the
  unconditional width-independent bound on `gaussianStatePrepError`.
* `Cslib.Quantum.exists_gaussianStatePrepFamily`: uniform polynomial-time 1-D discrete Gaussian
  state preparation over `DyadicGateCode`.

## References

* [C. H. Bennett, *Logical Reversibility of Computation*][Bennett1973]
* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
-/

public section

namespace Cslib.Quantum

open _root_.Matrix Finset Turing.MultiTapeTM
open Cslib.GaussianTreeAngles Cslib.GaussianWeight Cslib.FixedPointTrig
open scoped GaussianTreeInput

/-! ### 1. Truncated 1-D discrete Gaussian state and parameter encoding -/

/-- Big-endian offset-binary integer `-2^(d - 1) + bitsToNatBE d x` represented by a `d`-bit
register string `x : BitString d` (bijecting onto `[-2^(d - 1), 2^(d - 1))` when `1 ≤ d`). -/
@[expose] def dyadicInt (d : ℕ) (x : BitString d) : ℤ :=
  -((2 ^ (d - 1) : ℕ) : ℤ) + (bitsToNatBE d x : ℤ)

/-- Exact discrete Gaussian mass on the `d`-bit tree root interval `[-2^(d - 1), 2^(d - 1))`. -/
@[expose] noncomputable def gaussianRootMass (sSq : ℝ) (d : ℕ) : ℝ :=
  exactGaussianIntervalMass sSq (-((2 ^ (d - 1) : ℕ) : ℤ)) ((2 ^ (d - 1) : ℕ) : ℤ)

/-- Normalized truncated 1-D centered discrete Gaussian quantum state on `[-2^(d - 1), 2^(d - 1))`,
stored in big-endian offset-binary form on wires `0 .. d - 1` with zero ancillas on
`d .. W - 1`. -/
@[expose] noncomputable def truncatedGaussianState (W : ℕ) (sSq : ℝ) (d : ℕ) : Qubits W :=
  ∑ x : BitString d,
    (Real.sqrt (Real.exp (-Real.pi * (dyadicInt d x : ℝ) ^ 2 / sSq) /
      gaussianRootMass sSq d) : ℂ) • ket (inputState W (List.ofFn x))

/-- The root window always contains `z = 0`, whose Gaussian weight is `1` for every `sSq`. -/
private theorem one_le_gaussianRootMass (sSq : ℝ) (d : ℕ) : 1 ≤ gaussianRootMass sSq d := by
  have hpos : (0 : ℤ) < ((2 ^ (d - 1) : ℕ) : ℤ) := by positivity
  have h0 : Real.exp (-Real.pi * ((0 : ℤ) : ℝ) ^ 2 / sSq) = 1 := by simp
  exact h0 ▸ Finset.single_le_sum
    (f := fun z : ℤ => Real.exp (-Real.pi * (z : ℝ) ^ 2 / sSq))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_Ico.mpr ⟨by omega, hpos⟩)

private theorem gaussianRootMass_pos (sSq : ℝ) (d : ℕ) : 0 < gaussianRootMass sSq d :=
  zero_lt_one.trans_le (one_le_gaussianRootMass sSq d)

private theorem inputState_ofFn_injective {W d : ℕ} (hW : d ≤ W) :
    Function.Injective fun x : BitString d => inputState W (List.ofFn x) := fun _ _ h =>
  List.ofFn_injective (inputState_inj (by simp) (by simp [hW]) h)

private theorem bitsToNatBE_inj {k : ℕ} : Function.Injective (bitsToNatBE k) := by
  intro x y h
  have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt (Nat.two_pow_pos k)⟩
  exact (bitsEquivZMod k).injective (ZMod.val_injective (2 ^ k) (by simpa using h))

private theorem sum_dyadicInt_eq_gaussianRootMass (sSq : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    ∑ x : BitString d, Real.exp (-Real.pi * (dyadicInt d x : ℝ) ^ 2 / sSq) =
      gaussianRootMass sSq d := by
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := (Nat.two_pow_pred_mul_two hd).symm.trans (Nat.mul_comm _ _)
  have : NeZero (2 ^ d) := ⟨Nat.ne_of_gt (Nat.two_pow_pos d)⟩
  unfold gaussianRootMass exactGaussianIntervalMass
  refine Finset.sum_nbij (fun x => dyadicInt d x) (fun x _ => ?_) (fun x₁ _ x₂ _ h => ?_)
    (fun z hz => ?_) (fun _ _ => rfl)
  · rw [Finset.mem_Ico, dyadicInt]
    have hlt := bitsToNatBE_lt d x
    omega
  · exact bitsToNatBE_inj (Int.ofNat.inj (add_left_cancel h))
  · rw [Finset.mem_coe, Finset.mem_Ico] at hz
    let k : ℕ := (z + ((2 ^ (d - 1) : ℕ) : ℤ)).toNat
    have hk : k < 2 ^ d := by omega
    refine ⟨(bitsEquivZMod d).symm (k : ZMod (2 ^ d)),
      Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    dsimp only [dyadicInt]
    rw [← bitsEquivZMod_val, (bitsEquivZMod d).apply_symm_apply, ZMod.val_natCast_of_lt hk]
    omega

/-- `truncatedGaussianState W sSq d` is a unit vector whenever `1 ≤ d` and `d ≤ W`. -/
theorem norm_truncatedGaussianState {W d : ℕ} (hd : 1 ≤ d) (hW : d ≤ W) (sSq : ℝ) :
    ‖truncatedGaussianState W sSq d‖ = 1 := by
  have hZ := gaussianRootMass_pos sSq d
  rw [truncatedGaussianState, norm_sum_smul_ket_of_injOn (S := Finset.univ)
    (inputState_ofFn_injective hW).injOn]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsq : ∑ x : BitString d,
      Real.sqrt (Real.exp (-Real.pi * (dyadicInt d x : ℝ) ^ 2 / sSq) /
        gaussianRootMass sSq d) ^ 2 = 1 := by
    calc
      _ = ∑ x : BitString d,
            Real.exp (-Real.pi * (dyadicInt d x : ℝ) ^ 2 / sSq) / gaussianRootMass sSq d :=
        Finset.sum_congr rfl fun _ _ => Real.sq_sqrt (div_nonneg (Real.exp_pos _).le hZ.le)
      _ = gaussianRootMass sSq d / gaussianRootMass sSq d := by
        rw [← Finset.sum_div, sum_dyadicInt_eq_gaussianRootMass sSq hd]
      _ = 1 := div_self hZ.ne'
  rw [hsq, Real.sqrt_one]

/-- Measuring the computational-basis state `inputState W (List.ofFn x)` in
`truncatedGaussianState W sSq d` (for `0 ≤ sSq`) yields the normalized discrete Gaussian weight
`ProbabilityTheory.gaussianWeight (Real.sqrt sSq) (dyadicInt d x : ℝ) / gaussianRootMass sSq d`. -/
theorem measureProb_truncatedGaussianState_eq {W d : ℕ} (hW : d ≤ W)
    {sSq : ℝ} (hsSq : 0 ≤ sSq) (x : BitString d) :
    measureProb (truncatedGaussianState W sSq d) {inputState W (List.ofFn x)} =
      ProbabilityTheory.gaussianWeight (Real.sqrt sSq) (dyadicInt d x : ℝ) /
        gaussianRootMass sSq d := by
  have hZ := gaussianRootMass_pos sSq d
  rw [measureProb, Finset.sum_singleton, truncatedGaussianState]
  have happly :
      (∑ y : BitString d,
        (Real.sqrt (Real.exp (-Real.pi * (dyadicInt d y : ℝ) ^ 2 / sSq) /
          gaussianRootMass sSq d) : ℂ) • ket (inputState W (List.ofFn y))).ofLp
          (inputState W (List.ofFn x)) =
      (Real.sqrt (Real.exp (-Real.pi * (dyadicInt d x : ℝ) ^ 2 / sSq) /
        gaussianRootMass sSq d) : ℂ) := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, ket_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, (inputState_ofFn_injective hW).eq_iff,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [happly, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (div_nonneg (Real.exp_pos _).le hZ.le), ProbabilityTheory.gaussianWeight,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt hsSq]

/-- Classical parameter record for 1-D Grover–Rudolph discrete Gaussian quantum state preparation:
binary squared width `sSq`, unary tail multiplier `tail`, unary precision `prec`, unary quadrature
budget `quadPoints`, and unary binary-tree depth `depth`. -/
structure GaussianStatePrepInstance where
  /-- Rational squared Gaussian width `s² > 0` (binary). -/
  sSq : ℚ
  /-- Unary tail-cutoff multiplier `t ≥ 1`. -/
  tail : ℕ
  /-- Unary precision `prec` (angle register has width `prec + 1`). -/
  prec : ℕ
  /-- Unary composite-midpoint quadrature budget `quadPoints ≥ 1`. -/
  quadPoints : ℕ
  /-- Unary binary-tree depth `d` (prepares a `d`-qubit state on `[-2^(d-1), 2^(d-1))`). -/
  depth : ℕ
  deriving DecidableEq, Repr

/-- Framing encoding of `GaussianStatePrepInstance`: binary `sSq`; unary `tail`, `prec`,
`quadPoints`, and `depth`. -/
enc_structure encGaussianStatePrepInstance : GaussianStatePrepInstance where
  sSq : encRat, tail : encUnary, prec : encUnary, quadPoints : encUnary, depth : encUnary

/-- Classical bit-level level-`level` branching-angle oracle for `inst`: reads the first `level`
bits of `word` as a big-endian prefix index `u`, evaluates `gaussianTreeAngle`, and returns its
`(inst.prec + 1)`-bit LSB-first encoding. -/
private def gaussianLevelAngleBits (inst : GaussianStatePrepInstance) (level : ℕ)
    (word : List Bool) : List Bool :=
  let u := Cslib.BitString.binaryValue (word.take level)
  let inp : GaussianTreeInput :=
    ⟨inst.sSq, inst.tail, inst.prec, inst.quadPoints, inst.depth, level, u⟩
  Cslib.BitString.lowBits (inst.prec + 1) (gaussianTreeAngle inp)

/-- `gaussianLevelAngleBits` is computable in polynomial time (binary `sSq`, unary `tail`, `prec`,
`quadPoints`, `depth`, `level`, and raw input word). -/
private theorem computableInPolyTime_gaussianLevelAngleBits :
    ComputableInPolyTime
      (fun p : (GaussianStatePrepInstance × ℕ) × List Bool =>
        gaussianLevelAngleBits p.1.1 p.1.2 p.2)
      (encProd (encProd encGaussianStatePrepInstance encUnary) encBits) encBits := by
  have htake : ComputableInPolyTime
      (fun p : (GaussianStatePrepInstance × ℕ) × List Bool => p.2.take p.1.2)
      (encProd (encProd encGaussianStatePrepInstance encUnary) encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput (by polytime) (by polytime)
  have hu : ComputableInPolyTime
      (fun p : (GaussianStatePrepInstance × ℕ) × List Bool =>
        Cslib.BitString.binaryValue (p.2.take p.1.2))
      (encProd (encProd encGaussianStatePrepInstance encUnary) encBits) encNat :=
    ComputableInPolyTime.bitsBinaryValue.comp htake
  have hinp : ComputableInPolyTime
      (fun p : (GaussianStatePrepInstance × ℕ) × List Bool =>
        (⟨p.1.1.sSq, p.1.1.tail, p.1.1.prec, p.1.1.quadPoints, p.1.1.depth, p.1.2,
          Cslib.BitString.binaryValue (p.2.take p.1.2)⟩ : GaussianTreeInput))
      (encProd (encProd encGaussianStatePrepInstance encUnary) encBits) GaussianTreeInput.enc := by
    polytime
  unfold gaussianLevelAngleBits
  dsimp only
  exact ComputableInPolyTime.bitsLow (by polytime)
    (computableInPolyTime_gaussianTreeAngle.comp hinp)

/-- Explicit `L²` amplitude error bound for 1-D Grover–Rudolph discrete Gaussian state preparation
with parameters `inst`. Tail error vanishes when `2 ^ (inst.depth - 1) ≤ R`, and per-level
quadrature error vanishes when `min (2 ^ (inst.depth - j - 1)) (2 * R) ≤ inst.quadPoints`. -/
@[expose] noncomputable def gaussianStatePrepError (inst : GaussianStatePrepInstance) : ℝ :=
  let R := gaussianClipRadius inst.sSq inst.tail
  let d := inst.depth
  let Z := gaussianRootMass (inst.sSq : ℝ) d
  let M : ℕ := min (2 ^ (d - 1)) (5 * R)
  let tailTerm : ℝ :=
    if 2 ^ (d - 1) ≤ R then 0
    else 136 * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4)
  ∑ j ∈ Finset.range d,
    Real.sqrt (
      4 / (2 : ℝ) ^ (2 * inst.prec) +
      tailTerm +
      (8 * (M : ℝ) / (2 : ℝ) ^ inst.prec +
        if min (2 ^ (d - j - 1)) (2 * R) ≤ inst.quadPoints then 0
        else 32 * (M : ℝ) / (inst.quadPoints : ℝ)) / Z)

/-! ### 2. Dyadic tree geometry, Gaussian tail mass, and `L²` error analysis -/

private theorem bitsToNatBE_eq_binaryValue {k : ℕ} (x : BitString k) :
    bitsToNatBE k x = Cslib.BitString.binaryValue (List.ofFn x) := by
  have hrev : List.ofFn (x ∘ Fin.rev) = (List.ofFn x).reverse := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_ofFn, Function.comp_apply, List.getElem_reverse, List.length_ofFn]
    exact congrArg x (Fin.ext (by simp only [Fin.val_rev]; omega))
  have h := Cslib.BitString.binaryValue_reverse_ofFn (x ∘ Fin.rev)
  rw [hrev, List.reverse_reverse] at h
  rw [h, bitsToNatBE, BitString.val_equivFin_eq_sum]
  refine (Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_).symm
  have hri : k - 1 - (k - (i.val + 1)) = i.val := by
    have := i.isLt
    omega
  cases hx : x i.rev <;> simp [hri, hx]

private theorem bitsToNatBE_snoc {k : ℕ} (u : BitString k) (b : Bool) :
    bitsToNatBE (k + 1) (Fin.snoc u b) = 2 * bitsToNatBE k u + b.toNat := by
  rw [bitsToNatBE_eq_binaryValue, bitsToNatBE_eq_binaryValue,
    show List.ofFn (Fin.snoc u b) = List.ofFn u ++ [b] from by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.getElem_ofFn, Fin.snoc, List.getElem_append, List.length_ofFn,
        List.getElem_singleton, cast_eq]
      split_ifs <;> rfl,
    Cslib.BitString.binaryValue_snoc]

/-- Node input at tree level `j` and prefix `u : BitString j`. -/
private def gaussianNodeInput (inst : GaussianStatePrepInstance) (j : ℕ) (u : BitString j) :
    GaussianTreeInput :=
  ⟨inst.sSq, inst.tail, inst.prec, inst.quadPoints, inst.depth, j, bitsToNatBE j u⟩

/-- Exact Gaussian mass on the dyadic interval of `(j, u)`. -/
private noncomputable def gaussianNodeMass (inst : GaussianStatePrepInstance) (j : ℕ)
    (u : BitString j) : ℝ :=
  exactGaussianIntervalMass (inst.sSq : ℝ)
    (dyadicLeft (gaussianNodeInput inst j u)) (dyadicRight (gaussianNodeInput inst j u))

/-- Ideal Grover–Rudolph left-branch amplitude `√(wL / (wL + wR))` at node `(j, u)`. -/
private noncomputable def gaussianIdealCos (inst : GaussianStatePrepInstance) (j : ℕ)
    (u : BitString j) : ℝ :=
  Real.sqrt (exactGaussianIntervalMass (inst.sSq : ℝ)
      (dyadicLeft (gaussianNodeInput inst j u)) (dyadicMid (gaussianNodeInput inst j u)) /
    gaussianNodeMass inst j u)

/-- Ideal Grover–Rudolph right-branch amplitude `√(wR / (wL + wR))` at node `(j, u)`. -/
private noncomputable def gaussianIdealSin (inst : GaussianStatePrepInstance) (j : ℕ)
    (u : BitString j) : ℝ :=
  Real.sqrt (exactGaussianIntervalMass (inst.sSq : ℝ)
      (dyadicMid (gaussianNodeInput inst j u)) (dyadicRight (gaussianNodeInput inst j u)) /
    gaussianNodeMass inst j u)

/-- Level-`j` dyadic prefixes whose interval overlaps the clipping window `(-R, R)`. -/
private def gaussianOverlapNodes (inst : GaussianStatePrepInstance) (j : ℕ) :
    Finset (BitString j) :=
  let R := gaussianClipRadius inst.sSq inst.tail
  Finset.univ.filter fun u : BitString j =>
    -(R : ℤ) < dyadicRight (gaussianNodeInput inst j u) ∧
      dyadicLeft (gaussianNodeInput inst j u) < (R : ℤ)

private theorem nodeMass_eq_add_children (inst : GaussianStatePrepInstance) {j : ℕ}
    (hj : j < inst.depth) (u : BitString j) :
    exactGaussianIntervalMass (inst.sSq : ℝ)
        (dyadicLeft (gaussianNodeInput inst j u)) (dyadicMid (gaussianNodeInput inst j u)) =
      gaussianNodeMass inst (j + 1) (Fin.snoc u false) ∧
    exactGaussianIntervalMass (inst.sSq : ℝ)
        (dyadicMid (gaussianNodeInput inst j u)) (dyadicRight (gaussianNodeInput inst j u)) =
      gaussianNodeMass inst (j + 1) (Fin.snoc u true) := by
  have hL : gaussianNodeInput inst (j + 1) (Fin.snoc u false) =
      { gaussianNodeInput inst j u with
        level := (gaussianNodeInput inst j u).level + 1,
        prefixIdx := 2 * (gaussianNodeInput inst j u).prefixIdx } := by
    simp [gaussianNodeInput, bitsToNatBE_snoc]
  have hR : gaussianNodeInput inst (j + 1) (Fin.snoc u true) =
      { gaussianNodeInput inst j u with
        level := (gaussianNodeInput inst j u).level + 1,
        prefixIdx := 2 * (gaussianNodeInput inst j u).prefixIdx + 1 } := by
    simp [gaussianNodeInput, bitsToNatBE_snoc]
  exact ⟨by rw [gaussianNodeMass, hL, dyadicLeft_leftChild (gaussianNodeInput inst j u) hj,
      dyadicRight_leftChild (gaussianNodeInput inst j u) hj],
    by rw [gaussianNodeMass, hR, dyadicLeft_rightChild (gaussianNodeInput inst j u) hj,
      dyadicRight_rightChild (gaussianNodeInput inst j u) hj]⟩

private theorem branchingTreeAmp_ideal (inst : GaussianStatePrepInstance)
    (hd : 1 ≤ inst.depth) {n : ℕ} (hn : n ≤ inst.depth) (u : BitString n) :
    branchingTreeAmp (gaussianIdealCos inst) (gaussianIdealSin inst) n u =
      Real.sqrt (gaussianNodeMass inst n u / gaussianRootMass (inst.sSq : ℝ) inst.depth) := by
  set Z := gaussianRootMass (inst.sSq : ℝ) inst.depth
  have hZ : 0 < Z := gaussianRootMass_pos _ _
  induction n with
  | zero =>
    have hpow : 2 ^ inst.depth = 2 * 2 ^ (inst.depth - 1) :=
      (Nat.two_pow_pred_mul_two hd).symm.trans (Nat.mul_comm _ _)
    have hroot : gaussianNodeMass inst 0 u = Z := by
      unfold gaussianNodeMass dyadicRight dyadicLeft gaussianNodeInput Z gaussianRootMass
      have h0 : bitsToNatBE 0 u = 0 := by simp [bitsToNatBE]
      dsimp only
      rw [h0, Nat.sub_zero, hpow]
      congr 1
      · simp
      · push_cast
        ring
    change (1 : ℝ) = _
    rw [hroot, div_self hZ.ne', Real.sqrt_one]
  | succ n ih =>
    have hn_lt : n < inst.depth := hn
    obtain ⟨hL, hR⟩ := nodeMass_eq_add_children inst hn_lt (Fin.init u)
    have hpos : 0 < gaussianNodeMass inst n (Fin.init u) := exactGaussianIntervalMass_pos _
      ((dyadicLeft_lt_dyadicMid hn_lt).trans (dyadicMid_lt_dyadicRight hn_lt))
    have hstep (w : ℝ) :
        Real.sqrt (gaussianNodeMass inst n (Fin.init u) / Z) *
            Real.sqrt (w / gaussianNodeMass inst n (Fin.init u)) =
          Real.sqrt (w / Z) := by
      rw [← Real.sqrt_mul (div_nonneg hpos.le hZ.le),
        show gaussianNodeMass inst n (Fin.init u) / Z *
          (w / gaussianNodeMass inst n (Fin.init u)) = w / Z by field_simp [hpos.ne', hZ.ne']]
    change branchingTreeAmp _ _ n (Fin.init u) * (if u (Fin.last n) then
      gaussianIdealSin inst n (Fin.init u) else gaussianIdealCos inst n (Fin.init u)) = _
    rw [ih (Nat.le_of_succ_le hn)]
    cases hlast : u (Fin.last n)
    · have hu : Fin.snoc (Fin.init u) false = u := by simpa [hlast] using Fin.snoc_init_self u
      rw [ite_eq_right (by simp), gaussianIdealCos, hL, hu, hstep]
    · have hu : Fin.snoc (Fin.init u) true = u := by simpa [hlast] using Fin.snoc_init_self u
      rw [ite_eq_left rfl, gaussianIdealSin, hR, hu, hstep]

/-- Exact Grover–Rudolph factorization: `truncatedGaussianState` equals the `d`-level branching
tree state for the ideal conditional-mass ratios `(gaussianIdealCos, gaussianIdealSin)`. -/
private theorem truncatedGaussianState_eq_branchingTree (W : ℕ)
    (inst : GaussianStatePrepInstance) (hd : 1 ≤ inst.depth) :
    truncatedGaussianState W (inst.sSq : ℝ) inst.depth =
      ∑ x : BitString inst.depth,
        (branchingTreeAmp (gaussianIdealCos inst) (gaussianIdealSin inst) inst.depth x : ℂ) •
          ket (inputState W (List.ofFn x)) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [branchingTreeAmp_ideal inst hd le_rfl x]
  have hleaf : gaussianNodeMass inst inst.depth x =
      Real.exp (-Real.pi * (dyadicInt inst.depth x : ℝ) ^ 2 / (inst.sSq : ℝ)) := by
    unfold gaussianNodeMass dyadicRight dyadicLeft gaussianNodeInput dyadicInt
    simp only [Nat.sub_self, pow_zero, Nat.cast_one, mul_one]
    exact exactGaussianIntervalMass_singleton _ _
  rw [hleaf]

/-- The integer discrete Gaussian `ZLattice.discreteGaussianInt (√sSq)` centered at `0` assigns a
finite set `S : Finset ℤ` its Gaussian weight sum divided by the full lattice mass. -/
private theorem toOuterMeasure_discreteGaussianInt_finset {sSq : ℝ} (hsSq : 0 < sSq)
    (S : Finset ℤ) :
    (ZLattice.discreteGaussianInt (Real.sqrt sSq) (Real.sqrt_pos.mpr hsSq) 0).toOuterMeasure S =
      ENNReal.ofReal ((∑ z ∈ S, Real.exp (-Real.pi * (z : ℝ) ^ 2 / sSq)) /
        ZLattice.gaussianMass ZLattice.intLatticeReal (Real.sqrt sSq) 0) := by
  rw [PMF.toOuterMeasure_apply_finset, ENNReal.ofReal_div_of_pos
      (ZLattice.gaussianMass_pos _ _ (Real.sqrt_pos.mpr hsSq) 0),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le, ENNReal.div_eq_inv_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [ZLattice.discreteGaussianInt_apply, sub_zero, ProbabilityTheory.gaussianWeight,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt hsSq.le, ENNReal.div_eq_inv_mul]

/-- Centered tail of the integer discrete Gaussian `ZLattice.discreteGaussianInt (√sSq)`: the mass
outside `(-B, B)` is at most `2 * exp(-3π B² / (4 sSq))`
(`ZLattice.discreteGaussian_zero_norm_ge_le` transported along `ZLattice.intLatticeRealEquiv`). -/
private theorem toOuterMeasure_discreteGaussianInt_abs_ge_le {sSq : ℝ} (hsSq : 0 < sSq)
    {B : ℝ} (hB : 0 ≤ B) :
    (ZLattice.discreteGaussianInt (Real.sqrt sSq) (Real.sqrt_pos.mpr hsSq) 0).toOuterMeasure
        {n : ℤ | B ≤ |(n : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-3 * Real.pi * B ^ 2 / (4 * sSq))) := by
  have h := ZLattice.discreteGaussian_zero_norm_ge_le ZLattice.intLatticeReal _
    (Real.sqrt_pos.mpr hsSq) B hB
  rw [Module.finrank_self, pow_one, Real.sq_sqrt hsSq.le] at h
  rw [ZLattice.discreteGaussianInt_eq_map, PMF.toOuterMeasure_map_apply]
  refine (le_of_eq (congrArg _ (Set.ext fun z => ?_))).trans h
  simp [Real.norm_eq_abs]

/-- Tail bound for any finite set `S : Finset ℤ` lying outside `(-B, B)` in terms of the full
lattice Gaussian mass `ZLattice.gaussianMass ZLattice.intLatticeReal (Real.sqrt sSq) 0`. -/
private theorem sum_gaussianExp_outside_le_mass {sSq : ℝ} (hsSq : 0 < sSq) {B : ℝ} (hB : 0 ≤ B)
    (S : Finset ℤ) (hS : ∀ z ∈ S, B ≤ |(z : ℝ)|) :
    ∑ z ∈ S, Real.exp (-Real.pi * (z : ℝ) ^ 2 / sSq) ≤
      2 * Real.exp (-3 * Real.pi * B ^ 2 / (4 * sSq)) *
        ZLattice.gaussianMass ZLattice.intLatticeReal (Real.sqrt sSq) 0 := by
  have hM := ZLattice.gaussianMass_pos ZLattice.intLatticeReal _ (Real.sqrt_pos.mpr hsSq) 0
  have h := (MeasureTheory.measure_mono fun z hz => hS z (Finset.mem_coe.mp hz)).trans
    (toOuterMeasure_discreteGaussianInt_abs_ge_le hsSq hB)
  rw [toOuterMeasure_discreteGaussianInt_finset hsSq S] at h
  exact (div_le_iff₀ hM).mp ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h)

/-- Whenever `0 < sSq` and `√sSq < 2 ^ (d - 1)`, the truncated interval `[-2^(d - 1), 2^(d - 1))`
captures at least half the full 1-D lattice Gaussian mass. -/
private theorem half_gaussianMass_le_gaussianRootMass {sSq : ℚ} (hsSq : 0 < sSq) {d : ℕ}
    (hK_gt : Real.sqrt (sSq : ℝ) < ((2 ^ (d - 1) : ℕ) : ℝ)) :
    (1 / 2 : ℝ) * ZLattice.gaussianMass ZLattice.intLatticeReal (Real.sqrt (sSq : ℝ)) 0 ≤
      gaussianRootMass (sSq : ℝ) d := by
  have hsSq_r : (0 : ℝ) < (sSq : ℝ) := by exact_mod_cast hsSq
  have hs : 0 < Real.sqrt (sSq : ℝ) := Real.sqrt_pos.mpr hsSq_r
  have hs_sq : Real.sqrt (sSq : ℝ) ^ 2 = (sSq : ℝ) := Real.sq_sqrt hsSq_r.le
  set M := ZLattice.gaussianMass ZLattice.intLatticeReal (Real.sqrt (sSq : ℝ)) 0
  set K : ℕ := 2 ^ (d - 1)
  have hMpos : 0 < M := ZLattice.gaussianMass_pos _ _ hs 0
  have htail_half : 2 * Real.exp (-3 * Real.pi * (K : ℝ) ^ 2 / (4 * (sSq : ℝ))) ≤ 1 / 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 4) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    have hexp : Real.exp (-3 * Real.pi * (K : ℝ) ^ 2 / (4 * (sSq : ℝ))) ≤ Real.exp (-(9 / 4)) :=
      Real.exp_le_exp.mpr ((div_le_iff₀ (by positivity)).mpr
        (by nlinarith [Real.pi_gt_three, hs_sq, hs]))
    rw [Real.exp_neg] at hexp
    nlinarith [Real.exp_pos (9 / 4), mul_inv_cancel₀ (Real.exp_pos (9 / 4)).ne']
  have hcover : (Set.univ : Set ℤ) ⊆
      ↑(Finset.Ico (-(K : ℤ)) (K : ℤ)) ∪ {n : ℤ | (K : ℝ) ≤ |(n : ℝ)|} := fun n _ => by
    by_cases hn : -(K : ℤ) ≤ n ∧ n < (K : ℤ)
    · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_Ico.mpr hn))
    · exact Or.inr (by exact_mod_cast (show (K : ℤ) ≤ |n| from le_abs.mpr (by omega)))
  have h1 : (1 : ENNReal) ≤ ENNReal.ofReal (gaussianRootMass (sSq : ℝ) d / M + 1 / 2) := by
    rw [ENNReal.ofReal_add (div_nonneg (gaussianRootMass_pos _ _).le hMpos.le) (by norm_num)]
    exact ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)).ge.trans
      (((MeasureTheory.measure_mono hcover).trans (MeasureTheory.measure_union_le _ _)).trans
        (add_le_add (toOuterMeasure_discreteGaussianInt_finset hsSq_r _).le
          ((toOuterMeasure_discreteGaussianInt_abs_ge_le hsSq_r (Nat.cast_nonneg K)).trans
            (ENNReal.ofReal_le_ofReal htail_half))))
  have h1r := (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (div_nonneg (gaussianRootMass_pos _ _).le hMpos.le) (by norm_num))).mp
    (ENNReal.ofReal_one.symm ▸ h1)
  exact (le_div_iff₀ hMpos).mp (by linarith)

/-- Whenever `0 < sSq` and `√sSq < 2 ^ (d - 1)`, the truncated Gaussian mass satisfies
`(1 / 2) * √sSq ≤ gaussianRootMass sSq d`. -/
private theorem half_sqrt_le_gaussianRootMass {sSq : ℚ} (hsSq : 0 < sSq) {d : ℕ}
    (hK_gt : Real.sqrt (sSq : ℝ) < ((2 ^ (d - 1) : ℕ) : ℝ)) :
    (1 / 2 : ℝ) * Real.sqrt (sSq : ℝ) ≤ gaussianRootMass (sSq : ℝ) d := by
  have hs : 0 < Real.sqrt (sSq : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hsSq)
  have hmass := Cslib.ForMathlib.ZLattice.div_covolume_le_gaussianMass_zero
    ZLattice.intLatticeReal (Real.sqrt (sSq : ℝ)) hs
  rw [Module.finrank_self, pow_one, ZLattice.covolume_intLatticeReal, div_one] at hmass
  exact (mul_le_mul_of_nonneg_left hmass (by norm_num)).trans
    (half_gaussianMass_le_gaussianRootMass hsSq hK_gt)

/-- A clipping radius that fits in the root window forces `√sSq < 2 ^ (d - 1)` (for `1 ≤ tail`). -/
private theorem sqrt_lt_two_pow_of_clipRadius_le {sSq : ℚ} (hsSq : 0 < sSq) {tail d : ℕ}
    (htail : 1 ≤ tail) (hR : gaussianClipRadius sSq tail ≤ 2 ^ (d - 1)) :
    Real.sqrt (sSq : ℝ) < ((2 ^ (d - 1) : ℕ) : ℝ) := by
  nlinarith [lt_gaussianClipRadius_sub_one sSq hsSq tail, Real.sqrt_nonneg (sSq : ℝ),
    show (gaussianClipRadius sSq tail : ℝ) ≤ ((2 ^ (d - 1) : ℕ) : ℝ) by exact_mod_cast hR,
    show (1 : ℝ) ≤ (tail : ℝ) by exact_mod_cast htail]

private theorem dyadicIco_disjoint (inst : GaussianStatePrepInstance) {j : ℕ}
    {u v : BitString j} (huv : u ≠ v) :
    Disjoint (Finset.Ico (dyadicLeft (gaussianNodeInput inst j u))
        (dyadicRight (gaussianNodeInput inst j u)))
      (Finset.Ico (dyadicLeft (gaussianNodeInput inst j v))
        (dyadicRight (gaussianNodeInput inst j v))) := by
  have hne : bitsToNatBE j u ≠ bitsToNatBE j v := fun h => huv (bitsToNatBE_inj h)
  rw [Finset.disjoint_left]
  intro z hzu hzv
  rw [Finset.mem_Ico] at hzu hzv
  unfold dyadicRight dyadicLeft gaussianNodeInput at hzu hzv
  dsimp only at hzu hzv
  set step : ℤ := ((2 ^ (inst.depth - j) : ℕ) : ℤ)
  have hpos : 0 < step := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((bitsToNatBE j u : ℤ) + 1) * step ≤ (bitsToNatBE j v : ℤ) * step :=
      mul_le_mul_of_nonneg_right (by omega) hpos.le
    linarith [show ((bitsToNatBE j u : ℤ) + 1) * step =
      (bitsToNatBE j u : ℤ) * step + step by ring]
  · have hle : ((bitsToNatBE j v : ℤ) + 1) * step ≤ (bitsToNatBE j u : ℤ) * step :=
      mul_le_mul_of_nonneg_right (by omega) hpos.le
    linarith [show ((bitsToNatBE j v : ℤ) + 1) * step =
      (bitsToNatBE j v : ℤ) * step + step by ring]

private theorem dyadicIco_subset_root (inst : GaussianStatePrepInstance) {j : ℕ}
    (hj : j < inst.depth) (u : BitString j) :
    Finset.Ico (dyadicLeft (gaussianNodeInput inst j u))
        (dyadicRight (gaussianNodeInput inst j u)) ⊆
      Finset.Ico (-((2 ^ (inst.depth - 1) : ℕ) : ℤ)) ((2 ^ (inst.depth - 1) : ℕ) : ℤ) := by
  intro z hz
  rw [Finset.mem_Ico] at hz ⊢
  unfold dyadicRight dyadicLeft gaussianNodeInput at hz
  dsimp only at hz
  have hmul : (bitsToNatBE j u + 1) * 2 ^ (inst.depth - j) ≤ 2 * 2 ^ (inst.depth - 1) := by
    calc (bitsToNatBE j u + 1) * 2 ^ (inst.depth - j)
        ≤ 2 ^ j * 2 ^ (inst.depth - j) := Nat.mul_le_mul_right _ (bitsToNatBE_lt j u)
      _ = 2 ^ inst.depth := by rw [← pow_add, Nat.add_sub_cancel' hj.le]
      _ = 2 * 2 ^ (inst.depth - 1) :=
        (Nat.two_pow_pred_mul_two (by omega)).symm.trans (Nat.mul_comm _ _)
  have hmul_z : ((bitsToNatBE j u : ℤ) + 1) * ((2 ^ (inst.depth - j) : ℕ) : ℤ) ≤
      2 * ((2 ^ (inst.depth - 1) : ℕ) : ℤ) := by exact_mod_cast hmul
  have hexp : ((bitsToNatBE j u : ℤ) + 1) * ((2 ^ (inst.depth - j) : ℕ) : ℤ) =
      (bitsToNatBE j u : ℤ) * ((2 ^ (inst.depth - j) : ℕ) : ℤ) +
        ((2 ^ (inst.depth - j) : ℕ) : ℤ) := by ring
  have hnn : (0 : ℤ) ≤ (bitsToNatBE j u : ℤ) * ((2 ^ (inst.depth - j) : ℕ) : ℤ) := by positivity
  exact ⟨by linarith, by linarith⟩

private theorem dyadic_bounds_of_clip_ge (inst : GaussianStatePrepInstance) {j : ℕ}
    (hj : j < inst.depth) (hinside : 2 ^ (inst.depth - 1) ≤ gaussianClipRadius inst.sSq inst.tail)
    (u : BitString j) :
    -(gaussianClipRadius inst.sSq inst.tail : ℤ) ≤ dyadicLeft (gaussianNodeInput inst j u) ∧
      dyadicRight (gaussianNodeInput inst j u) ≤ (gaussianClipRadius inst.sSq inst.tail : ℤ) := by
  have hsub := dyadicIco_subset_root inst hj u
  have hlt := (dyadicLeft_lt_dyadicMid (inp := gaussianNodeInput inst j u) hj).trans
    (dyadicMid_lt_dyadicRight hj)
  have h1 := Finset.mem_Ico.mp (hsub (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩))
  have hmem : dyadicRight (gaussianNodeInput inst j u) - 1 ∈
      Finset.Ico (dyadicLeft (gaussianNodeInput inst j u))
        (dyadicRight (gaussianNodeInput inst j u)) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have h2 := Finset.mem_Ico.mp (hsub hmem)
  omega

private theorem card_straddling_le_two (inst : GaussianStatePrepInstance) {j : ℕ} :
    let R := gaussianClipRadius inst.sSq inst.tail
    ((gaussianOverlapNodes inst j).filter fun u : BitString j =>
      ¬(-(R : ℤ) ≤ dyadicLeft (gaussianNodeInput inst j u) ∧
        dyadicRight (gaussianNodeInput inst j u) ≤ (R : ℤ))).card ≤ 2 := by
  intro R
  let S₁ := Finset.univ.filter fun u : BitString j =>
    (-(R : ℤ)) ∈ Finset.Ico (dyadicLeft (gaussianNodeInput inst j u))
      (dyadicRight (gaussianNodeInput inst j u))
  let S₂ := Finset.univ.filter fun u : BitString j =>
    (R : ℤ) ∈ Finset.Ico (dyadicLeft (gaussianNodeInput inst j u))
      (dyadicRight (gaussianNodeInput inst j u))
  have hcard1 : S₁.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv => by
    by_contra huv
    exact Finset.disjoint_left.mp (dyadicIco_disjoint inst huv)
      (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hcard2 : S₂.card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv => by
    by_contra huv
    exact Finset.disjoint_left.mp (dyadicIco_disjoint inst huv)
      (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hsub : ((gaussianOverlapNodes inst j).filter fun u : BitString j =>
      ¬(-(R : ℤ) ≤ dyadicLeft (gaussianNodeInput inst j u) ∧
        dyadicRight (gaussianNodeInput inst j u) ≤ (R : ℤ))) ⊆ S₁ ∪ S₂ := by
    intro u hu
    obtain ⟨hmem, h3⟩ := Finset.mem_filter.mp hu
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hmem).2
    rw [Finset.mem_union]
    by_cases hL : dyadicLeft (gaussianNodeInput inst j u) < -(R : ℤ)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mpr ⟨by omega, h1⟩⟩)
    · exact Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le S₁ S₂).trans (Nat.add_le_add hcard1 hcard2))

/-- Dyadic-clipping geometry bound: at any level `j < inst.depth`, the number of dyadic nodes
overlapping `(-R, R)` times the clipped half-interval length `min (2 ^ (d - j - 1)) (2 * R)` is at
most `min (2 ^ (d - 1)) (5 * R)`. -/
private theorem card_gaussianOverlapNodes_mul_min_le (inst : GaussianStatePrepInstance) {j : ℕ}
    (hj : j < inst.depth) :
    let R := gaussianClipRadius inst.sSq inst.tail
    (gaussianOverlapNodes inst j).card * min (2 ^ (inst.depth - j - 1)) (2 * R) ≤
      min (2 ^ (inst.depth - 1)) (5 * R) := by
  intro R
  set C := gaussianOverlapNodes inst j
  set H := 2 ^ (inst.depth - j - 1)
  set L := min H (2 * R)
  refine le_min ?_ ?_
  · calc C.card * L
        ≤ Fintype.card (BitString j) * H :=
          Nat.mul_le_mul (Finset.card_le_univ C) (Nat.min_le_left _ _)
      _ = 2 ^ j * 2 ^ (inst.depth - j - 1) := by simp [BitString, H]
      _ = 2 ^ (inst.depth - 1) := by rw [← pow_add, show j + (inst.depth - j - 1) = inst.depth - 1
          by omega]
  · set In := C.filter fun u =>
      -(R : ℤ) ≤ dyadicLeft (gaussianNodeInput inst j u) ∧
        dyadicRight (gaussianNodeInput inst j u) ≤ (R : ℤ)
    set Str := C.filter fun u =>
      ¬(-(R : ℤ) ≤ dyadicLeft (gaussianNodeInput inst j u) ∧
        dyadicRight (gaussianNodeInput inst j u) ≤ (R : ℤ))
    have hsplit : C.card = In.card + Str.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hStr : Str.card ≤ 2 := card_straddling_le_two inst
    have hIn : In.card * (2 * H) ≤ 2 * R := by
      let I (u : BitString j) :=
        Finset.Ico (dyadicLeft (gaussianNodeInput inst j u))
          (dyadicRight (gaussianNodeInput inst j u))
      have hdisj : Set.PairwiseDisjoint (In : Set (BitString j)) I :=
        fun u _ v _ huv => dyadicIco_disjoint inst huv
      have hcardI (u : BitString j) : (I u).card = 2 * H := by
        rw [Int.card_Ico]
        unfold dyadicRight
        have hpow : 2 ^ (inst.depth - j) = 2 * 2 ^ (inst.depth - j - 1) :=
          (Nat.two_pow_pred_mul_two (by omega)).symm.trans (Nat.mul_comm _ _)
        dsimp only [gaussianNodeInput, H]
        omega
      have hsub : In.biUnion I ⊆ Finset.Ico (-(R : ℤ)) (R : ℤ) :=
        Finset.biUnion_subset.mpr fun u hu z hz => by
          have hin := (Finset.mem_filter.mp hu).2
          rw [Finset.mem_Ico] at hz ⊢
          omega
      have hbi := Finset.card_le_card hsub
      rw [Finset.card_biUnion hdisj, Int.card_Ico,
        Finset.sum_congr rfl fun u _ => hcardI u, Finset.sum_const, smul_eq_mul] at hbi
      omega
    have hInL : In.card * L ≤ R :=
      (Nat.mul_le_mul_left _ (Nat.min_le_left _ _)).trans
        (Nat.le_of_mul_le_mul_left (show 2 * (In.card * H) ≤ 2 * R by linarith) (by omega))
    have hStrL : Str.card * L ≤ 4 * R :=
      (Nat.mul_le_mul hStr (Nat.min_le_right _ _)).trans (by omega)
    rw [hsplit, Nat.add_mul]
    omega

/-- Per-node squared Euclidean branch error from
`Cslib.GaussianTreeAngles.gaussianTreeAngle_spec`. -/
private theorem gaussianTreeAngle_err_sq_le (inst : GaussianStatePrepInstance)
    (hsSq : 1 ≤ inst.sSq) (htail : 1 ≤ inst.tail) (hquad : 1 ≤ inst.quadPoints)
    {j : ℕ} (hj : j < inst.depth) (u : BitString j) :
    let R := gaussianClipRadius inst.sSq inst.tail
    let s := Real.sqrt (inst.sSq : ℝ)
    let L := min (2 ^ (inst.depth - j - 1)) (2 * R)
    let φ := dyadicHalfPiAngle inst.prec (gaussianTreeAngle (gaussianNodeInput inst j u))
    let Eu :=
      (if -(R : ℤ) ≤ dyadicLeft (gaussianNodeInput inst j u) ∧
          dyadicRight (gaussianNodeInput inst j u) ≤ (R : ℤ) then 0
        else 2 * (1 + s) * Real.exp (-Real.pi * (inst.tail : ℝ) ^ 2)) +
      (L : ℝ) / (2 : ℝ) ^ inst.prec +
      (if L ≤ inst.quadPoints then 0 else 4 * (L : ℝ) / (inst.quadPoints : ℝ))
    (Real.cos φ - gaussianIdealCos inst j u) ^ 2 +
        (Real.sin φ - gaussianIdealSin inst j u) ^ 2 ≤
      4 / (2 : ℝ) ^ (2 * inst.prec) + 8 * Eu / gaussianNodeMass inst j u := by
  intro R s L φ Eu
  have hspec := gaussianTreeAngle_spec (gaussianNodeInput inst j u) hsSq htail hquad hj
  have ham := dyadicLeft_lt_dyadicMid (inp := gaussianNodeInput inst j u) hj
  have hmb := dyadicMid_lt_dyadicRight (inp := gaussianNodeInput inst j u) hj
  have hw_eq : exactGaussianIntervalMass (inst.sSq : ℝ)
        (dyadicLeft (gaussianNodeInput inst j u)) (dyadicMid (gaussianNodeInput inst j u)) +
      exactGaussianIntervalMass (inst.sSq : ℝ)
        (dyadicMid (gaussianNodeInput inst j u)) (dyadicRight (gaussianNodeInput inst j u)) =
      gaussianNodeMass inst j u :=
    exactGaussianIntervalMass_add (inst.sSq : ℝ) ham.le hmb.le
  have hw_pos : 0 < gaussianNodeMass inst j u := exactGaussianIntervalMass_pos _ (ham.trans hmb)
  have hE_le :
      (if -(R : ℤ) ≤ dyadicLeft (gaussianNodeInput inst j u) ∧
          dyadicRight (gaussianNodeInput inst j u) ≤ (R : ℤ) then 0
        else 2 * (1 + s) * Real.exp (-Real.pi * (inst.tail : ℝ) ^ 2)) +
      (L : ℝ) / (2 : ℝ) ^ inst.prec +
      (if L ≤ inst.quadPoints then (0 : ℝ)
        else 2 * ((L : ℝ) / (inst.quadPoints : ℝ) + 1)) ≤ Eu := by
    refine add_le_add le_rfl ?_
    split_ifs with hq
    · exact le_rfl
    · have hqp : (0 : ℝ) < (inst.quadPoints : ℝ) := Nat.cast_pos.mpr hquad
      have h1le : (1 : ℝ) ≤ (L : ℝ) / (inst.quadPoints : ℝ) :=
        (one_le_div hqp).mpr (by exact_mod_cast (show inst.quadPoints ≤ L by omega))
      rw [mul_div_assoc]
      linarith
  have hsq_add {x y p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : |x| ≤ p + q) (hy : |y| ≤ p + q) :
      x ^ 2 + y ^ 2 ≤ 4 * p ^ 2 + 4 * q ^ 2 := by
    have h1 : x ^ 2 ≤ (p + q) ^ 2 := by
      rw [← sq_abs x]
      nlinarith [abs_nonneg x]
    have h2 : y ^ 2 ≤ (p + q) ^ 2 := by
      rw [← sq_abs y]
      nlinarith [abs_nonneg y]
    nlinarith [sq_nonneg (p - q)]
  have hEu_nn : 0 ≤ Eu := by
    dsimp only [Eu]
    split_ifs <;> positivity
  have hpow2 : 4 * ((2 : ℝ) ^ (-(inst.prec : ℤ))) ^ 2 = 4 / (2 : ℝ) ^ (2 * inst.prec) := by
    rw [_root_.zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm inst.prec 2, div_eq_mul_inv]
  dsimp only at hspec
  rw [show exactGaussianIntervalMass (↑(gaussianNodeInput inst j u).sSq)
        (dyadicLeft (gaussianNodeInput inst j u)) (dyadicMid (gaussianNodeInput inst j u)) +
      exactGaussianIntervalMass (↑(gaussianNodeInput inst j u).sSq)
        (dyadicMid (gaussianNodeInput inst j u)) (dyadicRight (gaussianNodeInput inst j u)) =
      gaussianNodeMass inst j u from hw_eq] at hspec
  have h1 : |Real.cos φ - gaussianIdealCos inst j u| ≤
      (2 : ℝ) ^ (-(inst.prec : ℤ)) + Real.sqrt (2 * Eu / gaussianNodeMass inst j u) :=
    hspec.1.trans (add_le_add le_rfl (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE_le (by norm_num)) hw_pos.le)))
  have h2 : |Real.sin φ - gaussianIdealSin inst j u| ≤
      (2 : ℝ) ^ (-(inst.prec : ℤ)) + Real.sqrt (2 * Eu / gaussianNodeMass inst j u) :=
    hspec.2.trans (add_le_add le_rfl (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE_le (by norm_num)) hw_pos.le)))
  have hsq := hsq_add (by positivity) (Real.sqrt_nonneg _) h1 h2
  rw [hpow2, Real.sq_sqrt (by positivity)] at hsq
  exact hsq.trans_eq (by ring)

/-- Unconditional squared Euclidean branch-error bound
`(cos φ - gaussianIdealCos)² + (sin φ - gaussianIdealSin)² ≤ 2` at any tree node. -/
private theorem gaussianTreeAngle_err_sq_le_two (inst : GaussianStatePrepInstance)
    {j : ℕ} (u : BitString j) :
    let φ := dyadicHalfPiAngle inst.prec (gaussianTreeAngle (gaussianNodeInput inst j u))
    (Real.cos φ - gaussianIdealCos inst j u) ^ 2 +
      (Real.sin φ - gaussianIdealSin inst j u) ^ 2 ≤ 2 := by
  intro φ
  set a := Real.cos φ
  set b := gaussianIdealCos inst j u
  set c := Real.sin φ
  set d := gaussianIdealSin inst j u
  have hφ : 0 ≤ φ ∧ φ ≤ Real.pi / 2 :=
    dyadicHalfPiAngle_mem_Icc (gaussianTreeAngle_le (gaussianNodeInput inst j u))
  have ha0 : 0 ≤ a := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hφ.1], hφ.2⟩
  have hc0 : 0 ≤ c := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [Real.pi_pos, hφ.2])
  have ham : dyadicLeft (gaussianNodeInput inst j u) < dyadicMid (gaussianNodeInput inst j u) :=
    Int.lt_add_of_pos_right _ (by positivity)
  have hmb : dyadicMid (gaussianNodeInput inst j u) ≤ dyadicRight (gaussianNodeInput inst j u) :=
    Int.add_le_add_left (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) _
  have hw : 0 < gaussianNodeMass inst j u := exactGaussianIntervalMass_pos _ (ham.trans_le hmb)
  have hbd : b ^ 2 + d ^ 2 = 1 := by
    rw [show b ^ 2 = exactGaussianIntervalMass (inst.sSq : ℝ)
          (dyadicLeft (gaussianNodeInput inst j u)) (dyadicMid (gaussianNodeInput inst j u)) /
          gaussianNodeMass inst j u from
        Real.sq_sqrt (div_nonneg (exactGaussianIntervalMass_nonneg _ _ _) hw.le),
      show d ^ 2 = exactGaussianIntervalMass (inst.sSq : ℝ)
          (dyadicMid (gaussianNodeInput inst j u)) (dyadicRight (gaussianNodeInput inst j u)) /
          gaussianNodeMass inst j u from
        Real.sq_sqrt (div_nonneg (exactGaussianIntervalMass_nonneg _ _ _) hw.le),
      ← add_div, exactGaussianIntervalMass_add (inst.sSq : ℝ) ham.le hmb]
    exact div_self hw.ne'
  have hac : a ^ 2 + c ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hab : 0 ≤ a * b := mul_nonneg ha0 (Real.sqrt_nonneg _)
  have hcd : 0 ≤ c * d := mul_nonneg hc0 (Real.sqrt_nonneg _)
  rw [show (a - b) ^ 2 + (c - d) ^ 2 =
    (a ^ 2 + c ^ 2) + (b ^ 2 + d ^ 2) - 2 * (a * b) - 2 * (c * d) by ring]
  linarith

/-- Clipped-node weighted squared branch-error bound at level `j`. -/
private theorem sum_gaussianTree_clip_err_sq_le (inst : GaussianStatePrepInstance)
    (hsSq : 1 ≤ inst.sSq) (htail : 1 ≤ inst.tail) (hquad : 1 ≤ inst.quadPoints)
    {j : ℕ} (hj : j < inst.depth) :
    let R := gaussianClipRadius inst.sSq inst.tail
    let s := Real.sqrt (inst.sSq : ℝ)
    let Z := gaussianRootMass (inst.sSq : ℝ) inst.depth
    let M : ℕ := min (2 ^ (inst.depth - 1)) (5 * R)
    let φ (u : BitString j) :=
      dyadicHalfPiAngle inst.prec (gaussianTreeAngle (gaussianNodeInput inst j u))
    let Tnode (u : BitString j) : ℝ :=
      if -(R : ℤ) ≤ dyadicLeft (gaussianNodeInput inst j u) ∧
          dyadicRight (gaussianNodeInput inst j u) ≤ (R : ℤ)
      then 0 else 2 * (1 + s) * Real.exp (-Real.pi * (inst.tail : ℝ) ^ 2)
    ∑ u ∈ gaussianOverlapNodes inst j,
      branchingTreeAmp (gaussianIdealCos inst) (gaussianIdealSin inst) j u ^ 2 *
        ((Real.cos (φ u) - gaussianIdealCos inst j u) ^ 2 +
          (Real.sin (φ u) - gaussianIdealSin inst j u) ^ 2) ≤
      4 / (2 : ℝ) ^ (2 * inst.prec) +
      (∑ u ∈ gaussianOverlapNodes inst j, 8 * Tnode u) / Z +
      (8 * (M : ℝ) / (2 : ℝ) ^ inst.prec +
        if min (2 ^ (inst.depth - j - 1)) (2 * R) ≤ inst.quadPoints then 0
        else 32 * (M : ℝ) / (inst.quadPoints : ℝ)) / Z := by
  intro R s Z M φ Tnode
  set C := gaussianOverlapNodes inst j
  set L := min (2 ^ (inst.depth - j - 1)) (2 * R)
  have hZ : 0 < Z := gaussianRootMass_pos _ _
  have hCL : (C.card : ℝ) * (L : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast card_gaussianOverlapNodes_mul_min_le inst hj
  have hterm (u : BitString j) :
      branchingTreeAmp (gaussianIdealCos inst) (gaussianIdealSin inst) j u ^ 2 *
          ((Real.cos (φ u) - gaussianIdealCos inst j u) ^ 2 +
            (Real.sin (φ u) - gaussianIdealSin inst j u) ^ 2) ≤
        (gaussianNodeMass inst j u / Z) * (4 / (2 : ℝ) ^ (2 * inst.prec)) +
        (8 * Tnode u + 8 * ((L : ℝ) / (2 : ℝ) ^ inst.prec) +
          8 * (if L ≤ inst.quadPoints then 0 else 4 * (L : ℝ) / (inst.quadPoints : ℝ))) / Z := by
    have hw : 0 < gaussianNodeMass inst j u := exactGaussianIntervalMass_pos _
      ((dyadicLeft_lt_dyadicMid hj).trans (dyadicMid_lt_dyadicRight hj))
    rw [branchingTreeAmp_ideal inst (by omega) hj.le u, Real.sq_sqrt (div_nonneg hw.le hZ.le)]
    refine (mul_le_mul_of_nonneg_left (gaussianTreeAngle_err_sq_le inst hsSq htail hquad hj u)
      (div_nonneg hw.le hZ.le)).trans_eq ?_
    change gaussianNodeMass inst j u / Z * (4 / (2 : ℝ) ^ (2 * inst.prec) +
        8 * (Tnode u + (L : ℝ) / (2 : ℝ) ^ inst.prec +
          if L ≤ inst.quadPoints then 0 else 4 * (L : ℝ) / (inst.quadPoints : ℝ)) /
        gaussianNodeMass inst j u) = _
    field_simp [hw.ne', hZ.ne']
  have hsum_w : ∑ u ∈ C, gaussianNodeMass inst j u ≤ Z := by
    have hdisj : Set.PairwiseDisjoint (C : Set (BitString j))
        (fun u => Finset.Ico (dyadicLeft (gaussianNodeInput inst j u))
          (dyadicRight (gaussianNodeInput inst j u))) :=
      fun u _ v _ huv => dyadicIco_disjoint inst huv
    have hsub := Finset.biUnion_subset.mpr fun u (_ : u ∈ C) => dyadicIco_subset_root inst hj u
    rw [show ∑ u ∈ C, gaussianNodeMass inst j u = ∑ z ∈ C.biUnion
        (fun u => Finset.Ico (dyadicLeft (gaussianNodeInput inst j u))
          (dyadicRight (gaussianNodeInput inst j u))),
        Real.exp (-Real.pi * (z : ℝ) ^ 2 / (inst.sSq : ℝ)) from (Finset.sum_biUnion hdisj).symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
  refine (Finset.sum_le_sum fun u _ => hterm u).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, add_div, add_div, add_div]
  have h1 : (∑ u ∈ C, gaussianNodeMass inst j u) / Z * (4 / (2 : ℝ) ^ (2 * inst.prec)) ≤
      4 / (2 : ℝ) ^ (2 * inst.prec) :=
    (mul_le_mul_of_nonneg_right ((div_le_one hZ).mpr hsum_w) (by positivity)).trans_eq (one_mul _)
  have h2 : (C.card : ℝ) * (8 * ((L : ℝ) / (2 : ℝ) ^ inst.prec)) ≤
      8 * (M : ℝ) / (2 : ℝ) ^ inst.prec := by
    rw [show (C.card : ℝ) * (8 * ((L : ℝ) / (2 : ℝ) ^ inst.prec)) =
        8 * ((C.card : ℝ) * (L : ℝ)) / (2 : ℝ) ^ inst.prec by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h3 : (C.card : ℝ) * (8 * (if L ≤ inst.quadPoints then (0 : ℝ)
        else 4 * (L : ℝ) / (inst.quadPoints : ℝ))) ≤
      if L ≤ inst.quadPoints then 0 else 32 * (M : ℝ) / (inst.quadPoints : ℝ) := by
    split_ifs
    · simp
    · rw [show (C.card : ℝ) * (8 * (4 * (L : ℝ) / (inst.quadPoints : ℝ))) =
          32 * ((C.card : ℝ) * (L : ℝ)) / (inst.quadPoints : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  linarith [div_le_div_of_nonneg_right h2 hZ.le, div_le_div_of_nonneg_right h3 hZ.le]

/-- Straddling-node tail contribution at level `j`: vanishes when `2 ^ (inst.depth - 1) ≤ R`, and
is bounded by `128 * exp(-3π t² / 4)` otherwise (since at most two dyadic nodes straddle `±R`). -/
private theorem sum_gaussianTree_straddling_err_le (inst : GaussianStatePrepInstance)
    (hsSq : 1 ≤ inst.sSq) (htail : 1 ≤ inst.tail) {j : ℕ} (hj : j < inst.depth) :
    let R := gaussianClipRadius inst.sSq inst.tail
    let s := Real.sqrt (inst.sSq : ℝ)
    let Z := gaussianRootMass (inst.sSq : ℝ) inst.depth
    let Tnode (u : BitString j) : ℝ :=
      if -(R : ℤ) ≤ dyadicLeft (gaussianNodeInput inst j u) ∧
          dyadicRight (gaussianNodeInput inst j u) ≤ (R : ℤ)
      then 0 else 2 * (1 + s) * Real.exp (-Real.pi * (inst.tail : ℝ) ^ 2)
    (∑ u ∈ gaussianOverlapNodes inst j, 8 * Tnode u) / Z ≤
      if 2 ^ (inst.depth - 1) ≤ R then 0
      else 128 * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4) := by
  intro R s Z Tnode
  by_cases hinside : 2 ^ (inst.depth - 1) ≤ R
  · rw [ite_eq_left hinside, Finset.sum_eq_zero fun u _ => by
      simp [Tnode, R, dyadic_bounds_of_clip_ge inst hj hinside u], zero_div]
  · rw [ite_eq_right hinside]
    have hs1 : 1 ≤ s := Real.le_sqrt_of_sq_le (by cast_linarith only [hsSq])
    have hZ : 0 < Z := gaussianRootMass_pos _ _
    have hsSq0 : 0 < inst.sSq := lt_of_lt_of_le zero_lt_one hsSq
    have hZ_s := half_sqrt_le_gaussianRootMass hsSq0
      (sqrt_lt_two_pow_of_clipRadius_le hsSq0 htail (by omega : R ≤ 2 ^ (inst.depth - 1)))
    let Sstr := (gaussianOverlapNodes inst j).filter fun u : BitString j =>
      ¬(-(R : ℤ) ≤ dyadicLeft (gaussianNodeInput inst j u) ∧
        dyadicRight (gaussianNodeInput inst j u) ≤ (R : ℤ))
    have hfilt : ∑ u ∈ gaussianOverlapNodes inst j, 8 * Tnode u =
        ∑ _u ∈ Sstr, (16 * (1 + s) * Real.exp (-Real.pi * (inst.tail : ℝ) ^ 2)) := by
      rw [← Finset.sum_filter_of_ne (p := fun u =>
          ¬(-(R : ℤ) ≤ dyadicLeft (gaussianNodeInput inst j u) ∧
            dyadicRight (gaussianNodeInput inst j u) ≤ (R : ℤ)))]
      · refine Finset.sum_congr rfl fun u hu => ?_
        simp only [Tnode, ite_eq_right (Finset.mem_filter.mp hu).2]
        ring
      · intro u _ hne hall
        exact hne (by simp [Tnode, hall])
    have hcard : (Sstr.card : ℝ) ≤ 2 := by exact_mod_cast card_straddling_le_two inst
    have hexp : Real.exp (-Real.pi * (inst.tail : ℝ) ^ 2) ≤
        Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, sq_nonneg (inst.tail : ℝ)])
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, div_le_iff₀ hZ]
    calc (Sstr.card : ℝ) * (16 * (1 + s) * Real.exp (-Real.pi * (inst.tail : ℝ) ^ 2))
        ≤ 2 * (16 * (2 * s) * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4)) := by
          gcongr
          linarith
      _ = 128 * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4) * ((1 / 2 : ℝ) * s) := by ring
      _ ≤ 128 * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4) * Z := by gcongr

/-- Outside-node tail contribution at level `j`: vanishes when `2 ^ (inst.depth - 1) ≤ R`, and is
bounded by `8 * exp(-3π t² / 4)` otherwise. -/
private theorem sum_gaussianTree_outside_err_sq_le (inst : GaussianStatePrepInstance)
    (hsSq : 0 < inst.sSq) (htail : 1 ≤ inst.tail) {j : ℕ} (hj : j < inst.depth) :
    let R := gaussianClipRadius inst.sSq inst.tail
    let φ (u : BitString j) :=
      dyadicHalfPiAngle inst.prec (gaussianTreeAngle (gaussianNodeInput inst j u))
    ∑ u ∈ (gaussianOverlapNodes inst j)ᶜ,
      branchingTreeAmp (gaussianIdealCos inst) (gaussianIdealSin inst) j u ^ 2 *
        ((Real.cos (φ u) - gaussianIdealCos inst j u) ^ 2 +
          (Real.sin (φ u) - gaussianIdealSin inst j u) ^ 2) ≤
      if 2 ^ (inst.depth - 1) ≤ R then 0
      else 8 * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4) := by
  intro R φ
  set O := (gaussianOverlapNodes inst j)ᶜ
  by_cases hinside : 2 ^ (inst.depth - 1) ≤ R
  · rw [ite_eq_left hinside, show O = ∅ from Finset.eq_empty_iff_forall_notMem.mpr fun u hu => by
      simp only [O, Finset.mem_compl, gaussianOverlapNodes, Finset.mem_filter, Finset.mem_univ,
        true_and] at hu
      have hlt := (dyadicLeft_lt_dyadicMid (inp := gaussianNodeInput inst j u) hj).trans
        (dyadicMid_lt_dyadicRight hj)
      have := dyadic_bounds_of_clip_ge inst hj hinside u
      omega, Finset.sum_empty]
  · rw [ite_eq_right hinside]
    set s := Real.sqrt (inst.sSq : ℝ)
    set Z := gaussianRootMass (inst.sSq : ℝ) inst.depth
    have hsSq_r : (0 : ℝ) < (inst.sSq : ℝ) := by exact_mod_cast hsSq
    have hZ : 0 < Z := gaussianRootMass_pos _ _
    have hZ_mass := half_gaussianMass_le_gaussianRootMass hsSq
      (sqrt_lt_two_pow_of_clipRadius_le hsSq htail (by omega : R ≤ 2 ^ (inst.depth - 1)))
    have hout_mass : ∑ u ∈ O, gaussianNodeMass inst j u ≤
        2 * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4) *
          ZLattice.gaussianMass ZLattice.intLatticeReal s 0 := by
      let U := O.biUnion fun u =>
        Finset.Ico (dyadicLeft (gaussianNodeInput inst j u))
          (dyadicRight (gaussianNodeInput inst j u))
      rw [show ∑ u ∈ O, gaussianNodeMass inst j u =
          ∑ z ∈ U, Real.exp (-Real.pi * (z : ℝ) ^ 2 / (inst.sSq : ℝ)) from
        (Finset.sum_biUnion fun _ _ _ _ huv => dyadicIco_disjoint inst huv).symm]
      have hR_gt : (inst.tail : ℝ) * s ≤ (R : ℝ) := by
        linarith [lt_gaussianClipRadius_sub_one inst.sSq hsSq inst.tail]
      refine (sum_gaussianExp_outside_le_mass hsSq_r (B := (inst.tail : ℝ) * s)
        (by positivity) U fun z hz => ?_).trans_eq ?_
      · obtain ⟨u, hu, hzu⟩ := Finset.mem_biUnion.mp hz
        simp only [O, Finset.mem_compl, gaussianOverlapNodes, Finset.mem_filter, Finset.mem_univ,
          true_and] at hu
        rw [Finset.mem_Ico] at hzu
        exact hR_gt.trans (by exact_mod_cast (show (R : ℤ) ≤ |z| from le_abs.mpr (by omega)))
      · congr 2
        rw [mul_pow, Real.sq_sqrt hsSq_r.le]
        field_simp [hsSq_r.ne']
    calc _ ≤ ∑ u ∈ O, (gaussianNodeMass inst j u / Z) * 2 := Finset.sum_le_sum fun u _ => by
          have hnm : 0 ≤ gaussianNodeMass inst j u := exactGaussianIntervalMass_nonneg _ _ _
          rw [branchingTreeAmp_ideal inst (by omega) hj.le u, Real.sq_sqrt (div_nonneg hnm hZ.le)]
          exact mul_le_mul_of_nonneg_left (gaussianTreeAngle_err_sq_le_two inst u)
            (div_nonneg hnm hZ.le)
      _ = 2 * (∑ u ∈ O, gaussianNodeMass inst j u) / Z := by
        rw [← Finset.sum_mul, ← Finset.sum_div]
        ring
      _ ≤ 8 * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4) := by
        rw [div_le_iff₀ hZ]
        nlinarith [hout_mass, hZ_mass, Real.exp_pos (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4)]

/-- **`L²` accuracy of Grover–Rudolph branching with `gaussianTreeAngle`**: the `d`-level
branching-tree quantum state formed from `Cslib.GaussianTreeAngles.gaussianTreeAngle` approximates
`truncatedGaussianState W (inst.sSq : ℝ) inst.depth` within `gaussianStatePrepError inst`. -/
theorem norm_gaussianTreeState_sub_le {W : ℕ} (inst : GaussianStatePrepInstance)
    (hW : inst.depth ≤ W) (hsSq : 1 ≤ inst.sSq) (htail : 1 ≤ inst.tail)
    (hquad : 1 ≤ inst.quadPoints) (hdepth : 1 ≤ inst.depth) :
    let φ : (j : ℕ) → BitString j → ℝ := fun j u =>
      dyadicHalfPiAngle inst.prec
        (gaussianTreeAngle ⟨inst.sSq, inst.tail, inst.prec, inst.quadPoints, inst.depth, j,
          bitsToNatBE j u⟩)
    ‖(∑ x : BitString inst.depth,
        (branchingTreeAmp (fun j u => Real.cos (φ j u)) (fun j u => Real.sin (φ j u))
          inst.depth x : ℂ) • ket (inputState W (List.ofFn x))) -
      truncatedGaussianState W (inst.sSq : ℝ) inst.depth‖ ≤
      gaussianStatePrepError inst := by
  intro φ
  rw [truncatedGaussianState_eq_branchingTree W inst hdepth]
  refine (norm_branchingTreeState_sub_le hW
    (fun j u => Real.cos (φ j u)) (fun j u => Real.sin (φ j u))
    (gaussianIdealCos inst) (gaussianIdealSin inst)
    (fun _ _ _ _ => (Real.cos_sq_add_sin_sq _).le)).trans ?_
  unfold gaussianStatePrepError
  dsimp only
  refine Finset.sum_le_sum fun j hj => Real.sqrt_le_sqrt ?_
  have hj' := Finset.mem_range.mp hj
  rw [← Finset.sum_add_sum_compl (gaussianOverlapNodes inst j)]
  have h1 := sum_gaussianTree_clip_err_sq_le inst hsSq htail hquad hj'
  have h2 := sum_gaussianTree_straddling_err_le inst hsSq htail hj'
  have h3 := sum_gaussianTree_outside_err_sq_le inst (lt_of_lt_of_le zero_lt_one hsSq) htail hj'
  dsimp only [φ, gaussianNodeInput] at h1 h2 h3 ⊢
  split_ifs at h1 h2 h3 ⊢ <;> linarith


/-- Every centered window `[-2^(d-1), 2^(d-1))` whose half-width is at most `√sSq` (or with
degenerate `sSq ≤ 0`, where every Gaussian weight is at least `1`) has root mass at least a fifth
of its half-width: each `z` with `2 * |z| ≤ 2^(d-1)` contributes at least `1 - π / 4 ≥ 1 / 5`. -/
private theorem two_pow_le_five_mul_gaussianRootMass {sSq : ℝ} {d : ℕ}
    (h : sSq ≤ 0 ∨ ((2 ^ (d - 1) : ℕ) : ℝ) ^ 2 ≤ sSq) :
    ((2 ^ (d - 1) : ℕ) : ℝ) ≤ 5 * gaussianRootMass sSq d := by
  set K : ℕ := 2 ^ (d - 1)
  have hK : 1 ≤ K := Nat.one_le_two_pow
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK
  set S : Finset ℤ := Finset.Icc (-((K / 2 : ℕ) : ℤ)) ((K / 2 : ℕ) : ℤ)
  have hsub : S ⊆ Finset.Ico (-(K : ℤ)) (K : ℤ) := fun z hz => by
    rw [Finset.mem_Icc] at hz
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hterm : ∀ z ∈ S, (1 / 5 : ℝ) ≤ Real.exp (-Real.pi * (z : ℝ) ^ 2 / sSq) := fun z hz => by
    rw [Finset.mem_Icc] at hz
    have hzK : (2 * (z : ℝ)) ^ 2 ≤ (K : ℝ) ^ 2 :=
      sq_le_sq' (by exact_mod_cast (show -(K : ℤ) ≤ 2 * z by omega))
        (by exact_mod_cast (show 2 * z ≤ (K : ℤ) by omega))
    refine le_trans ?_ (Real.add_one_le_exp _)
    rcases h with hs | hs
    · linarith [div_nonneg_of_nonpos
        (show -Real.pi * (z : ℝ) ^ 2 ≤ 0 by nlinarith [Real.pi_pos, sq_nonneg (z : ℝ)]) hs]
    · have hs0 : 0 < sSq := by nlinarith
      have hdiv : -(4 / 5 : ℝ) ≤ -Real.pi * (z : ℝ) ^ 2 / sSq :=
        (le_div_iff₀ hs0).mpr (by
          nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_lt_d2.le) (sq_nonneg (z : ℝ))])
      linarith
  have hcard : (K : ℝ) ≤ (S.card : ℝ) := by
    have : K ≤ S.card := by
      rw [Int.card_Icc]
      omega
    exact_mod_cast this
  have hsum := (Finset.card_nsmul_le_sum S _ _ hterm).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le)
  rw [nsmul_eq_mul] at hsum
  unfold gaussianRootMass exactGaussianIntervalMass
  linarith

/-- Unconditional ratio bound behind `gaussianStatePrepError_le`: the clipped node budget
`min (2^(d-1)) (5 * R)` is at most `10 * (tail + 2)` times the root mass, for every `inst`. -/
private theorem min_clipRadius_le_mul_gaussianRootMass (inst : GaussianStatePrepInstance) :
    ((min (2 ^ (inst.depth - 1)) (5 * gaussianClipRadius inst.sSq inst.tail) : ℕ) : ℝ) ≤
      10 * ((inst.tail : ℝ) + 2) * gaussianRootMass (inst.sSq : ℝ) inst.depth := by
  have hK0 : (0 : ℝ) < ((2 ^ (inst.depth - 1) : ℕ) : ℝ) := by positivity
  set K : ℕ := 2 ^ (inst.depth - 1)
  set R := gaussianClipRadius inst.sSq inst.tail
  set Z := gaussianRootMass (inst.sSq : ℝ) inst.depth
  have hZ1 : 1 ≤ Z := one_le_gaussianRootMass _ _
  have htail0 : (0 : ℝ) ≤ (inst.tail : ℝ) := Nat.cast_nonneg _
  have hMK : ((min K (5 * R) : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.min_le_left K (5 * R)
  have hMR : ((min K (5 * R) : ℕ) : ℝ) ≤ 5 * (R : ℝ) := by
    exact_mod_cast Nat.min_le_right K (5 * R)
  by_cases h : (inst.sSq : ℝ) ≤ 0 ∨ (K : ℝ) ^ 2 ≤ (inst.sSq : ℝ)
  · nlinarith [two_pow_le_five_mul_gaussianRootMass h, mul_nonneg htail0 (zero_le_one.trans hZ1)]
  · rw [not_or, not_le, not_le] at h
    have hsSq : 0 < inst.sSq := by exact_mod_cast h.1
    have hZs := half_sqrt_le_gaussianRootMass hsSq (d := inst.depth)
      ((Real.sqrt_lt' hK0).mpr h.2)
    nlinarith [gaussianClipRadius_le inst.sSq hsSq inst.tail,
      mul_le_mul_of_nonneg_left hZs htail0]

/-- **Width-independent `L²` upper bound on `gaussianStatePrepError`**: for every parameter record
`inst` (with no side condition on `inst.sSq`, `inst.tail`, or the clipping radius), the `L²` error
bound is at most an expression independent of `s = √sSq`, even for exponentially large `s`. -/
theorem gaussianStatePrepError_le (inst : GaussianStatePrepInstance) :
    gaussianStatePrepError inst ≤
      (inst.depth : ℝ) * Real.sqrt (
        4 / (2 : ℝ) ^ (2 * inst.prec) +
        136 * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4) +
        80 * ((inst.tail : ℝ) + 2) / (2 : ℝ) ^ inst.prec +
        320 * ((inst.tail : ℝ) + 2) / (inst.quadPoints : ℝ)) := by
  set R := gaussianClipRadius inst.sSq inst.tail
  set Z := gaussianRootMass (inst.sSq : ℝ) inst.depth
  have hZ : 0 < Z := gaussianRootMass_pos _ _
  have hM_div_Z : ((min (2 ^ (inst.depth - 1)) (5 * R) : ℕ) : ℝ) / Z ≤
      10 * ((inst.tail : ℝ) + 2) :=
    (div_le_iff₀ hZ).mpr (min_clipRadius_le_mul_gaussianRootMass inst)
  unfold gaussianStatePrepError
  dsimp only
  calc
    _ ≤ ∑ _j ∈ Finset.range inst.depth,
          Real.sqrt (
            4 / (2 : ℝ) ^ (2 * inst.prec) +
            136 * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4) +
            80 * ((inst.tail : ℝ) + 2) / (2 : ℝ) ^ inst.prec +
            320 * ((inst.tail : ℝ) + 2) / (inst.quadPoints : ℝ)) := by
      refine Finset.sum_le_sum fun j _ => Real.sqrt_le_sqrt ?_
      have htail_le :
          (if 2 ^ (inst.depth - 1) ≤ R then (0 : ℝ)
            else 136 * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4)) ≤
          136 * Real.exp (-3 * Real.pi * (inst.tail : ℝ) ^ 2 / 4) := by
        split_ifs
        · positivity
        · exact le_rfl
      have hp_le : 8 * ((min (2 ^ (inst.depth - 1)) (5 * R) : ℕ) : ℝ) /
            (2 : ℝ) ^ inst.prec / Z ≤
          80 * ((inst.tail : ℝ) + 2) / (2 : ℝ) ^ inst.prec := by
        rw [show 8 * ((min (2 ^ (inst.depth - 1)) (5 * R) : ℕ) : ℝ) / (2 : ℝ) ^ inst.prec / Z =
            8 * (((min (2 ^ (inst.depth - 1)) (5 * R) : ℕ) : ℝ) / Z) / (2 : ℝ) ^ inst.prec by ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hq_le :
          (if min (2 ^ (inst.depth - j - 1)) (2 * R) ≤ inst.quadPoints then (0 : ℝ)
            else 32 * ((min (2 ^ (inst.depth - 1)) (5 * R) : ℕ) : ℝ) /
              (inst.quadPoints : ℝ)) / Z ≤
          320 * ((inst.tail : ℝ) + 2) / (inst.quadPoints : ℝ) := by
        split_ifs
        · rw [zero_div]
          positivity
        · rw [show 32 * ((min (2 ^ (inst.depth - 1)) (5 * R) : ℕ) : ℝ) /
              (inst.quadPoints : ℝ) / Z =
              32 * (((min (2 ^ (inst.depth - 1)) (5 * R) : ℕ) : ℝ) / Z) /
                (inst.quadPoints : ℝ) by ring]
          exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      rw [add_div]
      linarith
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### 3. Uniform polynomial-time 1-D discrete Gaussian state-preparation family -/

private theorem dyadicAngle_ofList_lowBits_eq_halfPiAngle (prec m : ℕ) (hm : m ≤ 2 ^ prec) :
    dyadicAngle ((BitString.equivFin (prec + 1)
        (BitString.ofList (prec + 1) (BitString.lowBits (prec + 1) m)) : ℕ) : ℤ) (prec + 1) / 2 =
      dyadicHalfPiAngle prec m := by
  have hm_lt : m < 2 ^ (prec + 1) := by
    have hpos : 0 < 2 ^ prec := Nat.two_pow_pos prec
    rw [pow_succ']
    omega
  rw [BitString.lowBits_eq_ofFn_equivFin_symm (prec + 1) ⟨m, hm_lt⟩,
    BitString.ofList_ofFn, Equiv.apply_symm_apply, dyadicAngle, dyadicHalfPiAngle]
  push_cast
  ring

/-- Intermediate step toward `#1213` (`ROADMAP.md` line 45, Regev's quantum worst-case to
average-case LWE reduction, after `[Regev2009]`): uniform polynomial-time 1-D Grover–Rudolph
discrete Gaussian quantum state preparation over the unbounded-precision dyadic gate set
`DyadicGateCode`.

Produces a polynomial-time uniform circuit family `(width, gates)` parameterized by
`GaussianStatePrepInstance` (binary `sSq`, unary `tail`, `prec`, `quadPoints`, `depth`) with
polynomial qubit and gate-count bounds, well-formed `DyadicGateCode` circuits, and certified `L²`
amplitude accuracy `≤ gaussianStatePrepError inst` against `truncatedGaussianState` (with every
angle and ancilla qubit cleanly restored to `|0⟩`).

**Scope.** Uses unbounded-precision dyadic rotations (`DyadicGateCode`), not a finite universal
gate set; prepares a finite-parameter 1-D truncated discrete Gaussian state, not `n`-D
lattice/coset states, QFT/BDD-to-DGS steps, or asymptotic `GapSVP`/`SIVP` reductions (tracked in
`#1213`). -/
theorem exists_gaussianStatePrepFamily :
    ∃ (width : GaussianStatePrepInstance → ℕ)
      (gates : GaussianStatePrepInstance → List DyadicGateCode)
      (polyWidth polyGates : Polynomial ℕ),
      ComputableInPolyTime width encGaussianStatePrepInstance encUnary ∧
      ComputableInPolyTime gates encGaussianStatePrepInstance (encList encDyadicGateCode) ∧
      (∀ inst, inst.depth + (inst.prec + 1) ≤ width inst) ∧
      (∀ inst, width inst ≤ polyWidth.eval (encGaussianStatePrepInstance inst).length) ∧
      (∀ inst, (gates inst).length ≤ polyGates.eval (encGaussianStatePrepInstance inst).length) ∧
      (∀ inst, ∀ g ∈ gates inst, g.WellFormed (width inst)) ∧
      (∀ inst, 1 ≤ inst.sSq → 1 ≤ inst.tail → 1 ≤ inst.quadPoints → 1 ≤ inst.depth →
        ‖Circuit.run (Circuit.ofDyadicCodes (width inst) (gates inst))
            (inputState (width inst) []) -
          truncatedGaussianState (width inst) (inst.sSq : ℝ) inst.depth‖ ≤
          gaussianStatePrepError inst) := by
  obtain ⟨w₀, C₀, _, hw₀, hC₀, _, _, hcls₀, hket₀⟩ := exists_reversibleXorFamily_param
    (enc := encProd encGaussianStatePrepInstance encUnary)
    (n := fun p => p.1.depth) (m := fun p => p.1.prec + 1)
    (F := fun p => gaussianLevelAngleBits p.1.1 p.1.2 p.2)
    (by polytime) (by polytime) computableInPolyTime_gaussianLevelAngleBits
  let width : GaussianStatePrepInstance → ℕ := fun inst =>
    max (inst.depth + (inst.prec + 1))
      (((List.range inst.depth).map fun j => w₀ (inst, j)).foldl max 0)
  let gates : GaussianStatePrepInstance → List DyadicGateCode := fun inst =>
    groverRudolphCodes inst.depth (inst.prec + 1) (inst.prec + 1) fun j => C₀ (inst, j)
  have hwidth_pt : ComputableInPolyTime width encGaussianStatePrepInstance encUnary :=
    ComputableInPolyTime.unary_max' (by polytime)
      ((ComputableInPolyTime.unary_foldl_max 0).comp
        (ComputableInPolyTime.mapWithInput (by polytime) hw₀))
  have hgates_pt : ComputableInPolyTime gates encGaussianStatePrepInstance
      (encList encDyadicGateCode) :=
    computableInPolyTime_groverRudolphCodes (by polytime) (by polytime) (by polytime) hC₀
  obtain ⟨polyWidth, hpolyWidth⟩ := (ComputableInPolyTime.polyBounded hwidth_pt).exists_polynomial
  obtain ⟨polyGates, hpolyGates⟩ := (ComputableInPolyTime.polyBounded
    ((ComputableInPolyTime.length_list encDyadicGateCode).comp hgates_pt)).exists_polynomial
  have hw_le (inst : GaussianStatePrepInstance) {j : ℕ} (hj : j < inst.depth) :
      w₀ (inst, j) ≤ width inst :=
    ((List.max_le_iff (l := 0 :: (List.range inst.depth).map fun j => w₀ (inst, j)) (by simp)).mp
      le_rfl _ (List.mem_cons_of_mem 0 (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))).trans
      (le_max_right _ _)
  refine ⟨width, gates, polyWidth, polyGates, hwidth_pt, hgates_pt,
    fun inst => le_max_left _ _, hpolyWidth, hpolyGates, fun inst =>
      wellFormed_groverRudolphCodes (le_max_left _ _) fun j hj g hg =>
        (hcls₀ (inst, j) g hg).2.mono (hw_le inst hj),
    fun inst hsSq htail hquad hdepth => ?_⟩
  let angleBits : (j : ℕ) → BitString j → BitString (inst.prec + 1) := fun j u =>
    BitString.ofList (inst.prec + 1)
      (BitString.lowBits (inst.prec + 1) (gaussianTreeAngle (gaussianNodeInput inst j u)))
  have horacles : ∀ j (hj : j < inst.depth) (x : BitString inst.depth)
      (y : BitString (inst.prec + 1)),
      (Circuit.ofCodes (width inst) (C₀ (inst, j))).eval
        (ket (inputState (width inst) (List.ofFn x ++ List.ofFn y))) =
      ket (inputState (width inst) (List.ofFn x ++
        List.ofFn (y + angleBits j (fun i : Fin j => x ⟨i.val, by omega⟩)))) := fun j hj x y => by
    have htake : (List.ofFn x).take j = List.ofFn (fun i : Fin j => x ⟨i.val, by omega⟩) :=
      List.ext_getElem (by simp [hj.le]) fun _ _ _ => by simp
    simpa only [angleBits, gaussianLevelAngleBits, gaussianNodeInput, htake,
      bitsToNatBE_eq_binaryValue] using hket₀ (inst, j) (width inst) (hw_le inst hj) x y
  have hphi (j : ℕ) (u : BitString j) :
      dyadicAngle ((BitString.equivFin (inst.prec + 1) (angleBits j u) : ℕ) : ℤ)
          (inst.prec + 1) / 2 =
        dyadicHalfPiAngle inst.prec (gaussianTreeAngle (gaussianNodeInput inst j u)) :=
    dyadicAngle_ofList_lowBits_eq_halfPiAngle inst.prec _
      (show gaussianTreeAngle (gaussianNodeInput inst j u) ≤ 2 ^ inst.prec from
        gaussianTreeAngle_le _)
  rw [run_groverRudolphCodes (le_max_left _ _) (Nat.le_succ _) horacles]
  simp_rw [hphi]
  exact norm_gaussianTreeState_sub_le inst ((Nat.le_add_right _ _).trans (le_max_left _ _))
    hsSq htail hquad hdepth

end Cslib.Quantum

end -- close `public section`

/-! ### 4. Concrete non-vacuous witnesses -/

namespace Cslib.Quantum

open Cslib.GaussianWeight

/-- Concrete measurement-law and `1 ≤ d` boundary witness (`W = d`, `sSq = 1`): for `d ≤ 1` the
root window is `{-1, 0}` with mass `exp(-π) + 1`. At `d = 1` the register string `[true]` decodes
to `0` and measuring the unit vector `truncatedGaussianState 1 1 1` returns it with probability
`1 / (exp(-π) + 1)`; at `d = 0` the single register string decodes to `-1`, so the state has
squared norm `exp(-π) / (exp(-π) + 1) < 1` and `1 ≤ d` cannot be dropped from
`norm_truncatedGaussianState`. -/
private example :
    ‖truncatedGaussianState 1 1 1‖ = 1 ∧
    measureProb (truncatedGaussianState 1 1 1) {inputState 1 (List.ofFn ![true])} =
      1 / (Real.exp (-Real.pi) + 1) ∧
    ‖truncatedGaussianState 0 1 0‖ < 1 := by
  have hZ (d : ℕ) (hd : d ≤ 1) : gaussianRootMass 1 d = Real.exp (-Real.pi) + 1 := by
    have hpow : 2 ^ (d - 1) = 1 := by interval_cases d <;> rfl
    have hIco : Finset.Ico (-1 : ℤ) 1 = {-1, 0} := by decide
    simp [gaussianRootMass, Cslib.GaussianTreeAngles.exactGaussianIntervalMass, hpow, hIco]
  have hx1 : dyadicInt 1 ![true] = 0 := by decide
  have hx0 (x : BitString 0) : dyadicInt 0 x = -1 := by simp [dyadicInt, bitsToNatBE]
  have hpos := Real.exp_pos (-Real.pi)
  refine ⟨norm_truncatedGaussianState le_rfl le_rfl 1, ?_, ?_⟩
  · rw [measureProb_truncatedGaussianState_eq le_rfl zero_le_one, hZ 1 le_rfl, hx1]
    simp [ProbabilityTheory.gaussianWeight]
  · rw [truncatedGaussianState, norm_sum_smul_ket_of_injOn (S := Finset.univ)
      (Function.injective_of_subsingleton _).injOn, Real.sqrt_lt' one_pos, Fintype.sum_unique,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, hZ 0 zero_le_one, hx0,
      Real.sq_sqrt (div_nonneg (Real.exp_pos _).le (by positivity)), one_pow,
      div_lt_one (by positivity)]
    norm_num

/-- Degenerate-parameter witness for `gaussianStatePrepError_le` (`sSq = 0`, `tail = 0`,
`prec = 0`, `quadPoints = 0`, `depth = 1`): none of `1 ≤ sSq`, `1 ≤ tail`, or
`gaussianClipRadius sSq tail ≤ 2 ^ (depth - 1)` holds, and the bound still evaluates to the finite
value `√300`. -/
private example :
    ¬ gaussianClipRadius 0 0 ≤ 2 ^ (1 - 1) ∧
    gaussianStatePrepError ⟨0, 0, 0, 0, 1⟩ ≤ Real.sqrt 300 := by
  refine ⟨fun h => ?_, (gaussianStatePrepError_le ⟨0, 0, 0, 0, 1⟩).trans_eq ?_⟩
  · have := two_le_gaussianClipRadius 0 0
    omega
  · norm_num

/-- End-to-end exact-sum regime witness (`sSq = 16, tail = 2, prec = 14, quadPoints = 8,
depth = 4`): `2^(d-1) = 8 ≤ R = 10` and `L ≤ quadPoints`, so tail and quadrature errors vanish,
`gaussianStatePrepError` is strictly below `1 / 2`, and `exists_gaussianStatePrepFamily` yields a
well-formed dyadic circuit within `L²` distance `1 / 2` of `truncatedGaussianState W 16 4`. -/
private example :
    ∃ (W : ℕ) (gates : List DyadicGateCode), (∀ g ∈ gates, g.WellFormed W) ∧
      ‖Circuit.run (Circuit.ofDyadicCodes W gates) (inputState W []) -
        truncatedGaussianState W 16 4‖ < 1 / 2 := by
  have herr : gaussianStatePrepError ⟨16, 2, 14, 8, 4⟩ < 1 / 2 := by
    have hR : gaussianClipRadius (16 : ℚ) 2 = 10 := by
      norm_num [gaussianClipRadius]
      exact Nat.sqrt_eq' 8
    have hZ := one_le_gaussianRootMass ((16 : ℚ) : ℝ) 4
    unfold gaussianStatePrepError
    dsimp only
    calc
      _ < ∑ _j ∈ Finset.range 4, (1 / 8 : ℝ) := by
        refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
          fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        have hpow : 2 ^ (4 - j - 1) ≤ 8 := by interval_cases j <;> norm_num
        have hmin_q : min (2 ^ (4 - j - 1)) (2 * 10) ≤ 8 := (Nat.min_le_left _ _).trans hpow
        rw [hR, ite_eq_left (by norm_num : 2 ^ (4 - 1) ≤ 10), ite_eq_left hmin_q, add_zero,
          add_zero]
        refine (Real.sqrt_lt' (by norm_num)).mpr ?_
        have hmin8 : ((min (2 ^ (4 - 1)) (5 * 10) : ℕ) : ℝ) = 8 := by norm_num
        rw [hmin8]
        have hdiv : 8 * (8 : ℝ) / (2 : ℝ) ^ 14 / gaussianRootMass ((16 : ℚ) : ℝ) 4 ≤
            64 / (2 : ℝ) ^ 14 :=
          (div_le_self (by positivity) hZ).trans_eq (by norm_num)
        linarith [hdiv, show (4 : ℝ) / (2 : ℝ) ^ (2 * 14) + 64 / (2 : ℝ) ^ 14 <
          (1 / 8 : ℝ) ^ 2 by norm_num]
      _ = 1 / 2 := by norm_num
  obtain ⟨width, gates, _, _, -, -, -, -, -, hwf, hacc⟩ := exists_gaussianStatePrepFamily
  have h := hacc ⟨16, 2, 14, 8, 4⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (((16 : ℚ) : ℝ)) = 16 by norm_num] at h
  exact ⟨width ⟨16, 2, 14, 8, 4⟩, gates ⟨16, 2, 14, 8, 4⟩, hwf _, h.trans_lt herr⟩

/-- Exponentially large width witness (`sSq = 2 ^ 200`, i.e., `s = 2 ^ 100`, `depth = 104`,
`tail = 4`, `prec = 30`, `quadPoints = 10 ^ 10`): `gaussianStatePrepError_le` certifies `L²` error
strictly below `1 / 10` even when `s` is exponential in the bit-length. -/
private example :
    gaussianStatePrepError ⟨(2 ^ 200 : ℚ), 4, 30, 10 ^ 10, 104⟩ < 1 / 10 := by
  have hexp : Real.exp (-3 * Real.pi * (4 : ℝ) ^ 2 / 4) ≤ 1 / 10 ^ 9 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    have hge : (10 ^ 9 : ℝ) ≤ Real.exp 36 := by
      calc (10 ^ 9 : ℝ) ≤ (20 : ℝ) ^ 9 := by norm_num
        _ ≤ Real.exp 4 ^ 9 := pow_le_pow_left₀ (by norm_num) (by linarith) 9
        _ = Real.exp 36 := by
          rw [← Real.exp_natCast_mul]
          norm_num
    have hle : Real.exp (-3 * Real.pi * (4 : ℝ) ^ 2 / 4) ≤ Real.exp (-36) :=
      Real.exp_le_exp.mpr (by linarith [Real.pi_gt_three])
    rw [one_div]
    exact hle.trans (Real.exp_neg 36 ▸ inv_anti₀ (by positivity) hge)
  refine (gaussianStatePrepError_le _).trans_lt ?_
  have hsqrt_lt : Real.sqrt (
      4 / (2 : ℝ) ^ (2 * 30) + 136 * Real.exp (-3 * Real.pi * (4 : ℝ) ^ 2 / 4) +
      80 * ((4 : ℝ) + 2) / (2 : ℝ) ^ 30 + 320 * ((4 : ℝ) + 2) / (10 ^ 10 : ℝ)) < 1 / 1040 := by
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    have hnum : (4 : ℝ) / (2 : ℝ) ^ (2 * 30) + 136 * (1 / 10 ^ 9) +
        80 * ((4 : ℝ) + 2) / (2 : ℝ) ^ 30 + 320 * ((4 : ℝ) + 2) / (10 ^ 10 : ℝ) <
        (1 / 1040 : ℝ) ^ 2 := by norm_num
    linarith
  push_cast
  linarith [hsqrt_lt]

end Cslib.Quantum
