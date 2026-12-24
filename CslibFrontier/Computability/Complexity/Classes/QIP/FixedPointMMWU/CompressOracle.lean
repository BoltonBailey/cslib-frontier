/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU.Space
public import CslibFrontier.Computability.Complexity.Classes.QIP.Parallelization

import CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU.Internal.CompressOracle
import CslibFrontier.Computability.Complexity.Classes.QIP.Parallelization.Internal.UnitaryHelpers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.GaussianInt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Space Entry-Oracle Lift Through `QIP` Round Compression

This module is an unregistered, oracle-parameterized intermediate step toward `QIP = PSPACE`
(`ROADMAP.md`). It lifts any polynomial-space entry oracle supplying exact `GaussianInt / (√2) ^ h`
matrix entries of an `m`-message finite-dimensional `Cslib.Quantum.QIPVerifier` (`1 ≤ m`) directly
through the iterated round-halving verifier `Cslib.Quantum.compressToThreeVerifier`
(`CslibFrontier.Computability.Complexity.Classes.QIP.Parallelization`, after [KitaevWatrous2000]
and [Watrous2008]) into a `Cslib.Quantum.QIP3PolySpaceOracle`
(`CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU.Space`), without compiling the
halved verifier back into a gate set.

## Idea and scope

By `Cslib.Quantum.halveVerifier_step_zero_apply` and `Cslib.Quantum.halveVerifier_step_succ_apply`,
every matrix entry of a halved verifier is a single term with no summation: `0`, `1` (from the
padded identity branch `.mkConst false 0` in `unhalveStepSucc`), `±1 / √2`, or `±1 / (√2) ^ e`
(`e ∈ {0, 1}`) times a single entry (or conjugated transposed entry) of the underlying verifier.
The privately imported
`CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU.Internal.CompressOracle` iterates
this reduction `O(log m)` times in polynomial time (plus at most one call to the base
accepting-state predicate at the bottom halving layer) and rounds the resulting exact amplitude
`g / (√2) ^ h` to the exact componentwise floor `⌊Re/Im · 2 ^ p⌋` via `Nat.sqrt`. This reproduces
`Cslib.Quantum.QIP3FixedPointInput.ofVerifier` at any polynomially bounded precision `p`, with no
polynomial value bound required on `h` (exponents at least the bit length of
`(x.natAbs * 2 ^ p) ^ 2` collapse to `0` or `-1`).

Composing with `Cslib.Quantum.kitaevWatrous_m_to_three` and
`Cslib.Complexity.mem_promiseClass_PSPACE_of_qip3Oracle` places every promise problem separated by
a polynomially many-message (`1 ≤ m`), perfectly complete verifier family in
`promiseClass (PSPACE enc)`, given a polynomial-space rational soundness threshold `s < 1` with an
inverse-polynomial gap (polynomially bounded `qip3FpGapInv 1 s`) and a polynomial-space exact
entry oracle (`Cslib.Quantum.QIPMultiRoundOracle`) representing the verifier wherever `0 ≤ s`.

This module does **not** prove uniform `Cslib.Complexity.QIP ⊆ Cslib.Complexity.PSPACE` or
`QIP = PSPACE`: constructing a `Cslib.Quantum.QIPMultiRoundOracle` from
`Cslib.Quantum.UniformInteractiveVerifier` circuits, padding `0`-message verifiers, and reducing
imperfect completeness to perfect completeness remain outside this module.

## Main definitions

* `Cslib.Quantum.QIPEntryQuery`, `Cslib.Quantum.encQIPEntryQuery`: binary-encoded multi-round
  verifier-step entry coordinates `(stepIdx, rowV, rowM, colV, colM)`.
* `Cslib.Quantum.QIPSqrt2Entry`, `Cslib.Quantum.encQIPSqrt2Entry`,
  `Cslib.Quantum.QIPSqrt2Entry.toComplex`, `Cslib.Quantum.QIPSqrt2Entry.roundToFp`: exact
  amplitudes `num / (√2) ^ sqrt2Exp` and their exact `2 ^ (-p)` componentwise floor rounding.
* `Cslib.Quantum.compressedDimV`, `Cslib.Quantum.compressedDimM`, `Cslib.Quantum.compressedV0`,
  `Cslib.Quantum.compressedAcc`: register dimensions, initial private-state index, and
  accepting-state predicate of the `3`-message compressed verifier.
* `Cslib.Quantum.compressedVRegEquiv`, `Cslib.Quantum.compressedMRegEquiv`,
  `Cslib.Quantum.compressToThreeVerifierFin`: explicit `Fin` indexings of `CompressedVReg` and
  `CompressedMReg` and the reindexed `3`-message verifier (`Cslib.Quantum.QIPVerifier.reindex`).
* `Cslib.Quantum.QIPMultiRoundOracle`, `Cslib.Quantum.QIPMultiRoundOracle.Represents`,
  `Cslib.Quantum.QIPMultiRoundOracle.compressedStepEntry`, `Cslib.Quantum.compressToThreeOracle`:
  polynomial-space exact `GaussianInt / (√2) ^ h` entry-oracle contract and its lift to
  `QIP3PolySpaceOracle`.

## Main results

* `Cslib.Quantum.QIPSqrt2Entry.roundToFp_eq`: `roundToFp p e` computes the exact componentwise
  floor `⟨⌊e.toComplex.re * 2 ^ p⌋, ⌊e.toComplex.im * 2 ^ p⌋⟩`.
* `Cslib.Quantum.computableInPolySpace_compressedDimV`,
  `Cslib.Quantum.computableInPolySpace_compressedDimM`: polynomial-space computability of the
  compressed binary register dimensions.
* `Cslib.Quantum.compressToThreeVerifierFin_v0`,
  `Cslib.Quantum.qipUnitaryValue_compressToThreeVerifierFin`: initial-state index of
  `compressToThreeVerifierFin` and preservation of `qipUnitaryValue` under `Fin` reindexing.
* `Cslib.Quantum.QIPMultiRoundOracle.compressedStepEntry_eq`,
  `Cslib.Quantum.compressToThreeOracle_toInput_eq`,
  `Cslib.Quantum.compressToThreeOracle_approximates`: `compressToThreeOracle` computes
  `QIP3FixedPointInput.ofVerifier` of `compressToThreeVerifierFin` and satisfies its
  `L2Operator`-norm approximation contract.
* `Cslib.Complexity.mem_promiseClass_PSPACE_of_qipMultiRoundOracle`: promise-`PSPACE` containment
  for perfectly complete, polynomial-message (`1 ≤ m`) verifier families given a polynomial-space
  rational soundness threshold `s < 1` with an inverse-polynomial gap and a `QIPMultiRoundOracle`
  representing the verifier wherever `0 ≤ s`.

## References

* [A. Kitaev, J. Watrous, *Parallelization, Amplification, and Exponential Time Simulation of
  Quantum Interactive Proof Systems*][KitaevWatrous2000]
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008]
-/

public section

namespace Cslib.Quantum

open Finset _root_.Matrix Turing.MultiTapeTM
open Cslib.Matrix.GaussianDyadic
open Cslib.Quantum.FixedPointMMWU.Internal
open Cslib.Quantum.Parallelization.Internal
open scoped Matrix.Norms.L2Operator Kronecker

/-! ### Entry Queries and Exact `GaussianInt / (√2) ^ h` Amplitudes -/

/-- Coordinates of a single entry of step `stepIdx` of a multi-round verifier on
`Fin dimV × Fin dimM`. -/
structure QIPEntryQuery where
  /-- Verifier step index (below `messages / 2 + 1` for in-bounds queries). -/
  stepIdx : ℕ
  /-- Row index in the verifier private register. -/
  rowV : ℕ
  /-- Row index in the message register. -/
  rowM : ℕ
  /-- Column index in the verifier private register. -/
  colV : ℕ
  /-- Column index in the message register. -/
  colM : ℕ
  deriving @[expose] DecidableEq, Inhabited

/-- Right-nested framed binary encoding of `QIPEntryQuery`: `stepIdx`, `rowV`, `rowM`, `colV`,
`colM` in declaration order, each encoded with `encNat`. -/
enc_structure encQIPEntryQuery : QIPEntryQuery where
  stepIdx : encNat, rowV : encNat, rowM : encNat, colV : encNat, colM : encNat

/-- Exact complex amplitude `num / (√2) ^ sqrt2Exp` with Gaussian-integer numerator and natural
power-of-`√2` denominator. -/
structure QIPSqrt2Entry where
  /-- Gaussian-integer numerator. -/
  num : GaussianInt
  /-- Exponent `h` in the denominator `(√2) ^ h`. -/
  sqrt2Exp : ℕ
  deriving @[expose] DecidableEq, Inhabited

/-- Right-nested framed binary encoding of `QIPSqrt2Entry`: `num` via `encGaussianInt`, then
`sqrt2Exp` via `encNat`. -/
enc_structure encQIPSqrt2Entry : QIPSqrt2Entry where
  num : encGaussianInt, sqrt2Exp : encNat

/-- Exact complex value `num / (√2) ^ sqrt2Exp` represented by `e`. -/
@[expose] noncomputable def QIPSqrt2Entry.toComplex (e : QIPSqrt2Entry) : ℂ :=
  (e.num : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) ^ e.sqrt2Exp

/-- Exact componentwise `2 ^ (-p)` floor rounding of `e.toComplex`, matching the entrywise formula
of `Cslib.Matrix.GaussianDyadic.fpRoundMatrix`. -/
def QIPSqrt2Entry.roundToFp (p : ℕ) (e : QIPSqrt2Entry) : GaussianInt :=
  ⟨floorMulTwoPowDivSqrt2 e.num.re p e.sqrt2Exp,
    floorMulTwoPowDivSqrt2 e.num.im p e.sqrt2Exp⟩

/-- `QIPSqrt2Entry.roundToFp` computes the exact componentwise floor of `e.toComplex * 2 ^ p`. -/
theorem QIPSqrt2Entry.roundToFp_eq (p : ℕ) (e : QIPSqrt2Entry) :
    e.roundToFp p = ⟨⌊e.toComplex.re * (2 : ℝ) ^ p⌋, ⌊e.toComplex.im * (2 : ℝ) ^ p⌋⟩ := by
  have hden : ((Real.sqrt 2 : ℝ) : ℂ) ^ e.sqrt2Exp = (((Real.sqrt 2) ^ e.sqrt2Exp : ℝ) : ℂ) :=
    (Complex.ofReal_pow _ _).symm
  have hre : e.toComplex.re = (e.num.re : ℝ) / (Real.sqrt 2) ^ e.sqrt2Exp := by
    rw [QIPSqrt2Entry.toComplex, hden, Complex.div_ofReal_re, GaussianInt.re_toComplex]
  have him : e.toComplex.im = (e.num.im : ℝ) / (Real.sqrt 2) ^ e.sqrt2Exp := by
    rw [QIPSqrt2Entry.toComplex, hden, Complex.div_ofReal_im, GaussianInt.im_toComplex]
  rw [QIPSqrt2Entry.roundToFp, hre, him, floorMulTwoPowDivSqrt2_eq_floor,
    floorMulTwoPowDivSqrt2_eq_floor]

private def applyReducedEntry (rq : ReducedQuery) (e : QIPSqrt2Entry) : QIPSqrt2Entry :=
  match rq.kind with
  | .zero => ⟨0, 0⟩
  | .const => ⟨if rq.neg then -1 else 1, rq.hPow⟩
  | .base =>
    let g := if rq.conj then star e.num else e.num
    ⟨if rq.neg then -g else g, rq.hPow + e.sqrt2Exp⟩

private theorem toComplex_applyReducedEntry (rq : ReducedQuery) (e : QIPSqrt2Entry)
    {f : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ}
    (h : rq.kind = .base → e.toComplex = f rq.stepIdx rq.rowV rq.rowM rq.colV rq.colM) :
    (applyReducedEntry rq e).toComplex = rq.eval f := by
  rcases rq with ⟨k, neg, hPow, conj, t, rV, rM, cV, cM⟩
  cases k with
  | zero => simp [applyReducedEntry, QIPSqrt2Entry.toComplex, ReducedQuery.eval]
  | const =>
    cases neg <;>
      simp [applyReducedEntry, QIPSqrt2Entry.toComplex, ReducedQuery.eval, sqrt2Factor]
  | base =>
    have he := h rfl
    have hstar : star e.toComplex =
        ((star e.num : GaussianInt) : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) ^ e.sqrt2Exp := by
      rw [QIPSqrt2Entry.toComplex, Complex.star_def, map_div₀, map_pow, Complex.conj_ofReal,
        ← GaussianInt.toComplex_star]
    simp only [applyReducedEntry, ReducedQuery.eval, sqrt2Factor, ← he, hstar]
    cases conj <;> cases neg <;>
      simp only [Bool.false_eq_true, ↓reduceIte, QIPSqrt2Entry.toComplex,
        GaussianInt.toComplex_neg, pow_add, div_mul_div_comm, one_mul, neg_one_mul]

/-! ### Compressed Register Dimensions and Initial State -/

/-- Private-register dimension of the `3`-message compressed verifier for an `m`-message verifier
with register dimensions `dV` and `dM` (leaving `m ∈ {0, 1, 3}` unchanged, matching
`CompressedRegs`). -/
def compressedDimV (m dV dM : ℕ) : ℕ :=
  (compressedMeta m dV dM 0 0).dV

/-- Message-register dimension of the `3`-message compressed verifier for an `m`-message verifier
with register dimensions `dV` and `dM` (leaving `m ∈ {0, 1, 3}` unchanged, matching
`CompressedRegs`). -/
def compressedDimM (m dV dM : ℕ) : ℕ :=
  (compressedMeta m dV dM 0 0).dM

/-- Initial private-register index of the `3`-message compressed verifier under
`compressedVRegEquiv` (leaving `m ∈ {0, 1, 3}` unchanged). -/
def compressedV0 (m dV dM v0 m0 : ℕ) : ℕ :=
  (compressedMeta m dV dM v0 m0).v0

/-- Accepting-state predicate of the `3`-message compressed verifier on `compressedVRegEquiv`
indices, given the base accepting predicate `accBase` (leaving `m ∈ {0, 1, 3}` unchanged). -/
def compressedAcc (m dM : ℕ) (accBase : ℕ → Bool) (v : ℕ) : Bool :=
  if 4 ≤ m then halveOkBit v else if m = 2 then accBase (v / dM) else accBase v

/-- Explicit branch formula for `compressedAcc`. -/
theorem compressedAcc_eq (m dM : ℕ) (accBase : ℕ → Bool) (v : ℕ) :
    compressedAcc m dM accBase v =
      if 4 ≤ m then decide (v / 2 % 2 = 1)
      else if m = 2 then accBase (v / dM)
      else accBase v := by
  rfl

private theorem compressedDimV_of_ne_two_lt_four {m : ℕ} (hm : m < 4) (h2 : m ≠ 2) (dV dM : ℕ) :
    compressedDimV m dV dM = dV := by
  match m with
  | 0 | 1 | 3 => simp [compressedDimV]
  | 2 => exact absurd rfl h2
  | _ + 4 => omega

private theorem compressedDimM_of_lt_four {m : ℕ} (hm : m < 4) (dV dM : ℕ) :
    compressedDimM m dV dM = dM := by
  match m with
  | 0 | 1 | 2 | 3 => simp [compressedDimM]
  | _ + 4 => omega

/-- `compressedDimV` on `1` message equals `dV`. -/
@[simp] theorem compressedDimV_one (dV dM : ℕ) : compressedDimV 1 dV dM = dV :=
  compressedDimV_of_ne_two_lt_four (by omega) (by omega) dV dM

/-- `compressedDimV` on `2` messages equals `dV * dM`. -/
@[simp] theorem compressedDimV_two (dV dM : ℕ) : compressedDimV 2 dV dM = dV * dM := by
  simp [compressedDimV]

/-- `compressedDimV` on `3` messages equals `dV`. -/
@[simp] theorem compressedDimV_three (dV dM : ℕ) : compressedDimV 3 dV dM = dV :=
  compressedDimV_of_ne_two_lt_four (by omega) (by omega) dV dM

/-- One-step recursion equation for `compressedDimV` when `4 ≤ m`. -/
theorem compressedDimV_of_four_le {m : ℕ} (hm : 4 ≤ m) (dV dM : ℕ) :
    compressedDimV m dV dM = compressedDimV (halveMessages m) (8 * dV) (2 * (dV * dM)) := by
  simpa only [compressedDimV, mul_zero, zero_mul, add_zero] using
    congrArg LevelMeta.dV (compressedMeta_of_four_le hm dV dM 0 0)

/-- `compressedDimM` on `1` message equals `dM`. -/
@[simp] theorem compressedDimM_one (dV dM : ℕ) : compressedDimM 1 dV dM = dM :=
  compressedDimM_of_lt_four (by omega) dV dM

/-- `compressedDimM` on `2` messages equals `dM`. -/
@[simp] theorem compressedDimM_two (dV dM : ℕ) : compressedDimM 2 dV dM = dM :=
  compressedDimM_of_lt_four (by omega) dV dM

/-- `compressedDimM` on `3` messages equals `dM`. -/
@[simp] theorem compressedDimM_three (dV dM : ℕ) : compressedDimM 3 dV dM = dM :=
  compressedDimM_of_lt_four (by omega) dV dM

/-- One-step recursion equation for `compressedDimM` when `4 ≤ m`. -/
theorem compressedDimM_of_four_le {m : ℕ} (hm : 4 ≤ m) (dV dM : ℕ) :
    compressedDimM m dV dM = compressedDimM (halveMessages m) (8 * dV) (2 * (dV * dM)) := by
  simpa only [compressedDimM, mul_zero, zero_mul, add_zero] using
    congrArg LevelMeta.dM (compressedMeta_of_four_le hm dV dM 0 0)

private theorem compressedV0_of_four_le {m : ℕ} (hm : 4 ≤ m) (dV dM v0 m0 : ℕ) :
    compressedV0 m dV dM v0 m0 =
      compressedV0 (halveMessages m) (8 * dV) (2 * (dV * dM)) (8 * v0) (2 * (m0 * dV + v0)) :=
  congrArg LevelMeta.v0 (compressedMeta_of_four_le hm dV dM v0 m0)

/-- `compressedV0` stays strictly below `compressedDimV` whenever `v0 < dV` and `m0 < dM`. -/
theorem compressedV0_lt (m : ℕ) {dV dM v0 m0 : ℕ} (hv : v0 < dV) (hm0 : m0 < dM) :
    compressedV0 m dV dM v0 m0 < compressedDimV m dV dM := by
  induction m using Nat.strong_induction_on generalizing dV dM v0 m0 with
  | ind m ih =>
    by_cases h4 : 4 ≤ m
    · rw [compressedV0_of_four_le h4, compressedDimV_of_four_le h4]
      refine ih (halveMessages m) (halveMessages_lt h4) (by omega) ?_
      have hlt : dV * m0 + v0 < dM * dV := Nat.mul_add_lt_mul_of_lt_of_lt hm0 hv
      rw [mul_comm dV m0, mul_comm dM dV] at hlt
      omega
    · match m with
      | 0 | 1 | 3 => simpa [compressedV0, compressedDimV] using hv
      | 2 =>
        simpa [compressedV0, compressedDimV, mul_comm] using
          Nat.mul_add_lt_mul_of_lt_of_lt hv hm0
      | _ + 4 => omega

/-- `compressedDimV` is computable in polynomial space in binary whenever `m`, `dV`, and `dM`
are. -/
theorem computableInPolySpace_compressedDimV {α : Type} {enc : α ↪ List Bool} {m dV dM : α → ℕ}
    (hm : ComputableInPolySpace m enc encNat) (hdV : ComputableInPolySpace dV enc encNat)
    (hdM : ComputableInPolySpace dM enc encNat) :
    ComputableInPolySpace (fun a => compressedDimV (m a) (dV a) (dM a)) enc encNat :=
  (ComputableInPolySpace.of_polyTime (encLevelMeta_dV_polyTime compressedMeta_pt)).comp
    (mkLevelMeta_ps hm hdV hdM (.of_polyTime (.const 0)) (.of_polyTime (.const 0)))

/-- `compressedDimM` is computable in polynomial space in binary whenever `m`, `dV`, and `dM`
are. -/
theorem computableInPolySpace_compressedDimM {α : Type} {enc : α ↪ List Bool} {m dV dM : α → ℕ}
    (hm : ComputableInPolySpace m enc encNat) (hdV : ComputableInPolySpace dV enc encNat)
    (hdM : ComputableInPolySpace dM enc encNat) :
    ComputableInPolySpace (fun a => compressedDimM (m a) (dV a) (dM a)) enc encNat :=
  (ComputableInPolySpace.of_polyTime (encLevelMeta_dM_polyTime compressedMeta_pt)).comp
    (mkLevelMeta_ps hm hdV hdM (.of_polyTime (.const 0)) (.of_polyTime (.const 0)))

/-! ### Register Equivalences, Query Soundness, and Verifier Reindexing -/

section Soundness

universe u

private def packLowBit {α : Type*} {d : ℕ} (e : α ≃ Fin d) : Bool × α ≃ Fin (2 * d) :=
  ((Equiv.prodComm Bool α).trans (e.prodCongr finTwoEquiv.symm)).trans
    (finProdFinEquiv.trans (finCongr (mul_comm d 2)))

private theorem packLowBit_apply_val {α : Type*} {d : ℕ} (e : α ≃ Fin d) (b : Bool) (a : α) :
    (packLowBit e (b, a)).val = 2 * (e a).val + b.toNat := by
  have hb : (finTwoEquiv.symm b).val = b.toNat := by cases b <;> rfl
  simp only [packLowBit, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Equiv.prodCongr_apply, Prod.map_apply, finCongr_apply_coe, finProdFinEquiv_apply_val, hb,
    add_comm]

private theorem packLowBit_symm {α : Type*} {d : ℕ} (e : α ≃ Fin d) (x : Fin (2 * d)) :
    (packLowBit e).symm x = (decide (x.val % 2 = 1), e.symm ⟨x.val / 2, by omega⟩) := by
  have hbit (i : Fin 2) : finTwoEquiv i = decide (i.val = 1) := by fin_cases i <;> decide
  simp only [packLowBit, Equiv.symm_trans_apply, finCongr_symm, finProdFinEquiv_symm_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.symm_symm, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.map_apply, Prod.swap_prod_mk, hbit]
  rfl

private def halveVEquiv {VReg : Type u} {dV : ℕ} (eV : VReg ≃ Fin dV) :
    HalveVReg VReg ≃ Fin (8 * dV) :=
  (packLowBit (packLowBit (packLowBit eV))).trans (finCongr (by ring))

private def halveMEquiv {VReg MReg : Type u} {dV dM : ℕ}
    (eV : VReg ≃ Fin dV) (eM : MReg ≃ Fin dM) :
    HalveMReg VReg MReg ≃ Fin (2 * (dV * dM)) :=
  packLowBit (((Equiv.prodComm VReg MReg).trans (eM.prodCongr eV)).trans
    (finProdFinEquiv.trans (finCongr (mul_comm dM dV))))

private theorem halveVEquiv_symm {VReg : Type u} {dV : ℕ} (eV : VReg ≃ Fin dV)
    (x : Fin (8 * dV)) :
    (halveVEquiv eV).symm x =
      (decide (x.val % 2 = 1), decide (x.val / 2 % 2 = 1), decide (x.val / 4 % 2 = 1),
        eV.symm ⟨x.val / 8, by omega⟩) := by
  change ((packLowBit (packLowBit (packLowBit eV))).symm ⟨x.val, by omega⟩ :
    Bool × Bool × Bool × VReg) = _
  simp only [packLowBit_symm, Nat.div_div_eq_div_mul]

private theorem halveMEquiv_symm {VReg MReg : Type u} {dV dM : ℕ}
    (eV : VReg ≃ Fin dV) (eM : MReg ≃ Fin dM) (hdV : 0 < dV) (y : Fin (2 * (dV * dM))) :
    (halveMEquiv eV eM).symm y =
      (decide (y.val % 2 = 1), eV.symm ⟨y.val / 2 % dV, Nat.mod_lt _ hdV⟩,
        eM.symm ⟨y.val / 2 / dV, Nat.div_lt_of_lt_mul (by omega)⟩) := by
  change ((packLowBit (((Equiv.prodComm VReg MReg).trans (eM.prodCongr eV)).trans
    (finProdFinEquiv.trans (finCongr (mul_comm dM dV))))).symm y : Bool × VReg × MReg) = _
  rw [packLowBit_symm]
  rfl

private theorem halveEquiv_init_acc {m dV dM : ℕ} {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m) (eV : VReg ≃ Fin dV) (eM : MReg ≃ Fin dM) :
    (halveVEquiv eV (halveVerifier V hm).v0).val = 8 * (eV V.v0).val ∧
    (halveMEquiv eV eM (halveVerifier V hm).m0).val =
      2 * ((eM V.m0).val * dV + (eV V.v0).val) ∧
    ∀ v : Fin (8 * dV),
      halveOkBit v.val = decide ((halveVEquiv eV).symm v ∈ (halveVerifier V hm).acc) := by
  refine ⟨?_, ?_, fun v => ?_⟩
  · rw [halveVerifier_v0]
    change (packLowBit (packLowBit (packLowBit eV)) (false, false, false, V.v0)).val = _
    simp only [packLowBit_apply_val, Bool.toNat_false]
    ring
  · rw [halveVerifier_m0]
    change (packLowBit (((Equiv.prodComm VReg MReg).trans (eM.prodCongr eV)).trans
      (finProdFinEquiv.trans (finCongr (mul_comm dM dV)))) (false, V.v0, V.m0)).val = _
    rw [packLowBit_apply_val]
    change 2 * ((eV V.v0).val + dV * (eM V.m0).val) + 0 = _
    ring
  · have hmem : (halveVEquiv eV).symm v ∈ (halveVerifier V hm).acc ↔
        decide (v.val / 2 % 2 = 1) = true := by
      rw [halveVEquiv_symm]
      exact mem_halveVerifier_acc V hm _ _ _ _
    exact Bool.eq_iff_iff.mpr
      ⟨fun h => decide_eq_true (hmem.mpr h), fun h => hmem.mp (of_decide_eq_true h)⟩

/-- Explicit `Fin` indexing of `CompressedVReg VReg MReg m` induced by indexings `eV` and `eM` of
the base registers. -/
def compressedVRegEquiv {VReg MReg : Type u} {dV dM : ℕ}
    (eV : VReg ≃ Fin dV) (eM : MReg ≃ Fin dM) :
    (m : ℕ) → CompressedVReg VReg MReg m ≃ Fin (compressedDimV m dV dM)
  | 0 => eV.trans (finCongr (compressedDimV_of_ne_two_lt_four (by omega) (by omega) dV dM).symm)
  | 1 => eV.trans (finCongr (compressedDimV_one dV dM).symm)
  | 2 => ((eV.prodCongr eM).trans finProdFinEquiv).trans (finCongr (compressedDimV_two dV dM).symm)
  | 3 => eV.trans (finCongr (compressedDimV_three dV dM).symm)
  | k + 4 =>
    (Equiv.cast (CompressedVReg_of_four_le VReg MReg (by omega))).trans
      ((compressedVRegEquiv (halveVEquiv eV) (halveMEquiv eV eM) (halveMessages (k + 4))).trans
        (finCongr (compressedDimV_of_four_le (by omega) dV dM).symm))
termination_by m => m
decreasing_by exact halveMessages_lt (by omega)

/-- Explicit `Fin` indexing of `CompressedMReg VReg MReg m` induced by indexings `eV` and `eM` of
the base registers. -/
def compressedMRegEquiv {VReg MReg : Type u} {dV dM : ℕ}
    (eV : VReg ≃ Fin dV) (eM : MReg ≃ Fin dM) :
    (m : ℕ) → CompressedMReg VReg MReg m ≃ Fin (compressedDimM m dV dM)
  | 0 => eM.trans (finCongr (compressedDimM_of_lt_four (by omega) dV dM).symm)
  | 1 => eM.trans (finCongr (compressedDimM_one dV dM).symm)
  | 2 => eM.trans (finCongr (compressedDimM_two dV dM).symm)
  | 3 => eM.trans (finCongr (compressedDimM_three dV dM).symm)
  | k + 4 =>
    (Equiv.cast (CompressedMReg_of_four_le VReg MReg (by omega))).trans
      ((compressedMRegEquiv (halveVEquiv eV) (halveMEquiv eV eM) (halveMessages (k + 4))).trans
        (finCongr (compressedDimM_of_four_le (by omega) dV dM).symm))
termination_by m => m
decreasing_by exact halveMessages_lt (by omega)

private theorem compressed_heq_transport {V₁ M₁ V₂ M₂ : Type u}
    [fV₁ : Fintype V₁] [dV₁ : DecidableEq V₁] [fM₁ : Fintype M₁] [dM₁ : DecidableEq M₁]
    [fV₂ : Fintype V₂] [dV₂ : DecidableEq V₂] [fM₂ : Fintype M₂] [dM₂ : DecidableEq M₂]
    {W₁ : @QIPVerifier 3 V₁ M₁ fV₁ dV₁ fM₁ dM₁}
    {W₂ : @QIPVerifier 3 V₂ M₂ fV₂ dV₂ fM₂ dM₂}
    (hV : V₁ = V₂) (hM : M₁ = M₂) (hW : HEq W₁ W₂)
    {nV₁ nV₂ nM₁ nM₂ : ℕ} (hnV : nV₁ = nV₂) (hnM : nM₁ = nM₂)
    (eV₂ : V₂ ≃ Fin nV₂) (eM₂ : M₂ ≃ Fin nM₂) :
    let eV₁ := (Equiv.cast hV).trans (eV₂.trans (finCongr hnV.symm))
    let eM₁ := (Equiv.cast hM).trans (eM₂.trans (finCongr hnM.symm))
    (eV₁ W₁.v0).val = (eV₂ W₂.v0).val ∧
    (∀ v : Fin nV₁, eV₁.symm v ∈ W₁.acc ↔ eV₂.symm (finCongr hnV v) ∈ W₂.acc) ∧
    (∀ (t : Fin 2) (rV cV : Fin nV₁) (rM cM : Fin nM₁),
      (W₁.step t : Matrix _ _ ℂ) (eV₁.symm rV, eM₁.symm rM) (eV₁.symm cV, eM₁.symm cM) =
        (W₂.step t : Matrix _ _ ℂ)
          (eV₂.symm (finCongr hnV rV), eM₂.symm (finCongr hnM rM))
          (eV₂.symm (finCongr hnV cV), eM₂.symm (finCongr hnM cM))) := by
  subst hV hM hnV hnM
  obtain rfl : fV₁ = fV₂ := Subsingleton.elim _ _
  obtain rfl : dV₁ = dV₂ := Subsingleton.elim _ _
  obtain rfl : fM₁ = fM₂ := Subsingleton.elim _ _
  obtain rfl : dM₁ = dM₂ := Subsingleton.elim _ _
  obtain rfl : W₁ = W₂ := eq_of_heq hW
  exact ⟨rfl, fun _ => Iff.rfl, fun _ _ _ _ _ => rfl⟩

private noncomputable def verifierEntry {m dV dM : ℕ} {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier m VReg MReg) (eV : VReg ≃ Fin dV) (eM : MReg ≃ Fin dM)
    (t rV rM cV cM : ℕ) : ℂ :=
  if h : t < m / 2 + 1 ∧ rV < dV ∧ rM < dM ∧ cV < dV ∧ cM < dM then
    match h with
    | ⟨ht, hrV, hrM, hcV, hcM⟩ =>
      (V.step ⟨t, ht⟩ : Matrix _ _ ℂ)
        (eV.symm ⟨rV, hrV⟩, eM.symm ⟨rM, hrM⟩)
        (eV.symm ⟨cV, hcV⟩, eM.symm ⟨cM, hcM⟩)
  else 0

private theorem verifierEntry_of_lt {m dV dM : ℕ} {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier m VReg MReg) (eV : VReg ≃ Fin dV) (eM : MReg ≃ Fin dM)
    {t rV rM cV cM : ℕ} (ht : t < m / 2 + 1) (hrV : rV < dV) (hrM : rM < dM)
    (hcV : cV < dV) (hcM : cM < dM) :
    verifierEntry V eV eM t rV rM cV cM =
      (V.step ⟨t, ht⟩ : Matrix _ _ ℂ)
        (eV.symm ⟨rV, hrV⟩, eM.symm ⟨rM, hrM⟩) (eV.symm ⟨cV, hcV⟩, eM.symm ⟨cM, hcM⟩) := by
  simp [verifierEntry, ht, hrV, hrM, hcV, hcM]

private def rqMatches (m dV dM hMax : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ)
    (rq : ReducedQuery) (val : ℂ) : Prop :=
  (rq.kind = .base → coordsInBounds m dV dM rq.stepIdx rq.rowV rq.rowM rq.colV rq.colM) ∧
    rq.hPow ≤ hMax ∧ rq.eval f = val

private theorem rqMatches_id {m dV dM h hMax : ℕ} {VReg MReg : Type u}
    [DecidableEq VReg] [DecidableEq MReg] (eV : VReg ≃ Fin dV) (eM : MReg ≃ Fin dM)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) (hh : h ≤ hMax) (v₁ v₂ : Fin dV) (m₁ m₂ : Fin dM) :
    rqMatches m dV dM hMax f
      (if decide (v₁.val = v₂.val) && decide (m₁.val = m₂.val) then .mkConst false h else .mkZero)
      (sqrt2Factor false h *
        (1 : Matrix (VReg × MReg) (VReg × MReg) ℂ)
          (eV.symm v₁, eM.symm m₁) (eV.symm v₂, eM.symm m₂)) := by
  have heq : (eV.symm v₁, eM.symm m₁) = (eV.symm v₂, eM.symm m₂) ↔
      v₁.val = v₂.val ∧ m₁.val = m₂.val := by
    simp [Prod.mk.injEq, eV.symm.injective.eq_iff, eM.symm.injective.eq_iff, Fin.ext_iff]
  rw [Matrix.one_apply]
  by_cases hid : v₁.val = v₂.val ∧ m₁.val = m₂.val
  · simp [rqMatches, hid, heq.mpr hid, ReducedQuery.mkConst, ReducedQuery.eval, hh]
  · have hb : (decide (v₁.val = v₂.val) && decide (m₁.val = m₂.val)) = false := by
      simpa [Bool.and_eq_false_iff, not_and_or] using hid
    have hne : (eV.symm v₁, eM.symm m₁) ≠ (eV.symm v₂, eM.symm m₂) := mt heq.mp hid
    simp [rqMatches, hb, hne, ReducedQuery.mkZero, ReducedQuery.eval]

private theorem rqMatches_ite {m dV dM hMax : ℕ} {f : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ}
    {P Q : Prop} [Decidable P] [Decidable Q] {rq : ReducedQuery} {val : ℂ}
    (hPQ : P ↔ Q) (ht : Q → rqMatches m dV dM hMax f rq val) :
    rqMatches m dV dM hMax f (if P then rq else .mkZero) (if Q then val else 0) := by
  by_cases hQ : Q
  · rw [ite_eq_left (hPQ.mpr hQ), ite_eq_left hQ]
    exact ht hQ
  · rw [ite_eq_right (mt hPQ.mp hQ), ite_eq_right hQ]
    exact ⟨(fun h => nomatch h), Nat.zero_le _, rfl⟩

private theorem rqMatches_ofCoords {m dV dM hMax : ℕ} {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier m VReg MReg) (eV : VReg ≃ Fin dV) (eM : MReg ≃ Fin dM)
    (t : Fin (m / 2 + 1)) (rV cV : Fin dV) (rM cM : Fin dM) :
    rqMatches m dV dM hMax (verifierEntry V eV eM)
      (.ofCoords t.val rV.val rM.val cV.val cM.val)
      ((V.step t : Matrix _ _ ℂ) (eV.symm rV, eM.symm rM) (eV.symm cV, eM.symm cM)) := by
  refine ⟨fun _ => ⟨t.isLt, rV.isLt, rM.isLt, cV.isLt, cM.isLt⟩, Nat.zero_le _, ?_⟩
  simp [ReducedQuery.ofCoords, ReducedQuery.eval, sqrt2Factor,
    verifierEntry_of_lt V eV eM t.isLt rV.isLt rM.isLt cV.isLt cM.isLt]

private theorem unhalveStepZero_spec {m dV dM : ℕ} {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m) (eV : VReg ≃ Fin dV) (eM : MReg ≃ Fin dM)
    (rV cV : Fin (8 * dV)) (rM cM : Fin (2 * (dV * dM))) :
    rqMatches m dV dM 1 (verifierEntry V eV eM)
      (unhalveStepZero ⟨m, dV, dM, (eV V.v0).val, (eM V.m0).val⟩ rV.val rM.val cV.val cM.val)
      (((halveVerifier V hm).step ⟨0, Nat.succ_pos _⟩ : Matrix _ _ ℂ)
        ((halveVEquiv eV).symm rV, (halveMEquiv eV eM).symm rM)
        ((halveVEquiv eV).symm cV, (halveMEquiv eV eM).symm cM)) := by
  have hdV : 0 < dV := Nat.zero_lt_of_lt (eV V.v0).isLt
  have hrv : rV.val / 8 < dV := by omega
  have hrmm : rM.val / 2 / dV < dM := Nat.div_lt_of_lt_mul (by omega)
  have hcmm : cM.val / 2 / dV < dM := Nat.div_lt_of_lt_mul (by omega)
  rw [halveVEquiv_symm, halveVEquiv_symm, halveMEquiv_symm _ _ hdV, halveMEquiv_symm _ _ hdV,
    halveVerifier_step_zero_apply]
  dsimp only [unhalveStepZero, HalveSideCoords.decode]
  refine rqMatches_ite (by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, eV.symm.injective.eq_iff,
      Fin.ext_iff, and_assoc]) fun _ => ?_
  by_cases hcoin : decide (rV.val % 2 = 1) = true
  · simp only [hcoin, ↓reduceIte]
    refine ⟨fun _ => ⟨show m / 2 / 2 < m / 2 + 1 by omega, hrv, hrmm, Nat.mod_lt _ hdV, hcmm⟩,
      le_rfl, ?_⟩
    simp only [ReducedQuery.eval, sqrt2Factor, Bool.false_eq_true, ↓reduceIte, pow_one,
      verifierEntry_of_lt V eV eM (t := m / 2 / 2) (by omega) hrv hrmm (Nat.mod_lt _ hdV) hcmm,
      Gate.hadamardMatrix, Bool.true_and, Complex.ofReal_inv, div_eq_mul_inv]
  · have hcoinF : decide (rV.val % 2 = 1) = false := Bool.eq_false_iff.mpr hcoin
    have hhad : Gate.hadamardMatrix false (decide (cV.val % 2 = 1)) = sqrt2Factor false 1 := by
      simp [Gate.hadamardMatrix, sqrt2Factor, div_eq_mul_inv]
    simp only [hcoinF, Bool.false_eq_true, ↓reduceIte, OneMemClass.coe_one, hhad]
    exact rqMatches_id eV eM _ le_rfl ⟨_, hrv⟩ ⟨_, Nat.mod_lt _ hdV⟩ ⟨_, hrmm⟩ ⟨_, hcmm⟩

private theorem unhalve_flip_eq {m dV dM : ℕ} {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier m VReg MReg) (eV : VReg ≃ Fin dV) (eM : MReg ≃ Fin dM)
    {accBase : ℕ → Bool} (hacc : ∀ v : Fin dV, accBase v.val = decide (eV.symm v ∈ V.acc))
    (coin : Bool) (t : ℕ) (v : Fin dV) (mm : Fin dM) :
    (if coin then decide (t = halveMessages m / 2) && accBase v.val
      else decide (t = m / 2 / 2) && decide (v.val = (eV V.v0).val) &&
        (!decide (m % 2 = 0) || decide (mm.val = (eM V.m0).val))) =
    (if coin then decide (t = halveMessages m / 2 ∧ eV.symm v ∈ V.acc)
      else decide (t = m / 2 / 2 ∧ eV.symm v = V.v0 ∧ (m % 2 = 0 → eM.symm mm = V.m0))) := by
  have hv0 : eV.symm v = V.v0 ↔ v.val = (eV V.v0).val := by
    rw [Equiv.symm_apply_eq, Fin.ext_iff]
  have hm0 : eM.symm mm = V.m0 ↔ mm.val = (eM V.m0).val := by
    rw [Equiv.symm_apply_eq, Fin.ext_iff]
  rw [hacc v]
  cases coin <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, hv0, hm0]
  tauto

private theorem unhalveStepSucc_spec {m dV dM : ℕ} {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m) (eV : VReg ≃ Fin dV) (eM : MReg ≃ Fin dM)
    {accBase : ℕ → Bool} (hacc : ∀ v : Fin dV, accBase v.val = decide (eV.symm v ∈ V.acc))
    (t : Fin (halveMessages m / 2 + 1)) (ht : t.val ≠ 0)
    (rV cV : Fin (8 * dV)) (rM cM : Fin (2 * (dV * dM))) :
    rqMatches m dV dM 1 (verifierEntry V eV eM)
      (unhalveStepSucc ⟨m, dV, dM, (eV V.v0).val, (eM V.m0).val⟩ (accBase (rV.val / 8))
        t.val rV.val rM.val cV.val cM.val)
      (((halveVerifier V hm).step t : Matrix _ _ ℂ)
        ((halveVEquiv eV).symm rV, (halveMEquiv eV eM).symm rM)
        ((halveVEquiv eV).symm cV, (halveMEquiv eV eM).symm cM)) := by
  have hdV : 0 < dV := Nat.zero_lt_of_lt (eV V.v0).isLt
  have hrv : rV.val / 8 < dV := by omega
  have hcv : cV.val / 8 < dV := by omega
  have hrmm : rM.val / 2 / dV < dM := Nat.div_lt_of_lt_mul (by omega)
  have hcmm : cM.val / 2 / dV < dM := Nat.div_lt_of_lt_mul (by omega)
  rw [halveVEquiv_symm, halveVEquiv_symm, halveMEquiv_symm _ _ hdV, halveMEquiv_symm _ _ hdV,
    halveVerifier_step_succ_apply V hm t ht]
  dsimp only [unhalveStepSucc, HalveSideCoords.decode]
  rw [unhalve_flip_eq V eV eM hacc (decide (rV.val % 2 = 1)) t.val ⟨_, hrv⟩ ⟨_, hrmm⟩]
  refine rqMatches_ite (by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, eV.symm.injective.eq_iff,
      Fin.ext_iff, and_assoc]) fun _ => ?_
  by_cases hcoin : decide (rV.val % 2 = 1) = true
  · have ht_add : m / 2 / 2 + t.val < m / 2 + 1 := by
      have := t.isLt
      have := halveMessages_div_two m
      omega
    simp only [hcoin, ↓reduceIte]
    exact rqMatches_ofCoords V eV eM ⟨_, ht_add⟩ ⟨_, hrv⟩ ⟨_, hcv⟩ ⟨_, hrmm⟩ ⟨_, hcmm⟩
  · have hcoinF : decide (rV.val % 2 = 1) = false := Bool.eq_false_iff.mpr hcoin
    simp only [hcoinF, Bool.false_eq_true, ↓reduceIte]
    by_cases hle : t.val ≤ m / 2 / 2
    · simp only [hle, ↓reduceIte, ↓reduceDIte]
      refine ⟨fun _ => ⟨show m / 2 / 2 - t.val < m / 2 + 1 by omega, hcv, hcmm, hrv, hrmm⟩,
        Nat.zero_le 1, ?_⟩
      simp only [ReducedQuery.eval, sqrt2Factor, Bool.false_eq_true, ↓reduceIte, pow_zero,
        div_one, one_mul,
        verifierEntry_of_lt V eV eM (t := m / 2 / 2 - t.val) (by omega) hcv hcmm hrv hrmm]
      rfl
    · simp only [hle, ↓reduceIte, ↓reduceDIte, OneMemClass.coe_one]
      simpa [sqrt2Factor] using
        rqMatches_id (m := m) eV eM (verifierEntry V eV eM) (Nat.zero_le 1)
          ⟨_, hrv⟩ ⟨_, hcv⟩ ⟨_, hrmm⟩ ⟨_, hcmm⟩

private theorem unhalveEntry_spec {m dV dM : ℕ} {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier m VReg MReg) (hm : 4 ≤ m) (eV : VReg ≃ Fin dV) (eM : MReg ≃ Fin dM)
    {accBase : ℕ → Bool} (hacc : ∀ v : Fin dV, accBase v.val = decide (eV.symm v ∈ V.acc))
    {t rV rM cV cM : ℕ}
    (hq : coordsInBounds (halveMessages m) (8 * dV) (2 * (dV * dM)) t rV rM cV cM) :
    rqMatches m dV dM 1 (verifierEntry V eV eM)
      (unhalveEntry ⟨m, dV, dM, (eV V.v0).val, (eM V.m0).val⟩ (accBase (rV / 8)) t rV rM cV cM)
      (verifierEntry (halveVerifier V hm) (halveVEquiv eV) (halveMEquiv eV eM) t rV rM cV cM) := by
  rcases hq with ⟨ht, hrV, hrM, hcV, hcM⟩
  rw [verifierEntry_of_lt _ _ _ ht hrV hrM hcV hcM]
  dsimp only [unhalveEntry]
  by_cases h0 : t = 0
  · subst h0
    simpa only [↓reduceIte] using
      unhalveStepZero_spec V hm eV eM ⟨rV, hrV⟩ ⟨cV, hcV⟩ ⟨rM, hrM⟩ ⟨cM, hcM⟩
  · simpa only [h0, ↓reduceIte] using
      unhalveStepSucc_spec V hm eV eM hacc ⟨t, ht⟩ h0 ⟨rV, hrV⟩ ⟨cV, hcV⟩ ⟨rM, hrM⟩ ⟨cM, hcM⟩

private theorem padOneQuery_spec {dV dM : ℕ} {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 1 VReg MReg) (hm : 1 ≤ 1) (eV : VReg ≃ Fin dV) (eM : MReg ≃ Fin dM)
    (t : Fin 2) (rV cV : Fin (compressedDimV 1 dV dM)) (rM cM : Fin (compressedDimM 1 dV dM)) :
    rqMatches 1 dV dM 0 (verifierEntry V eV eM)
      (padOneQuery t.val rV.val rM.val cV.val cM.val)
      (((compressToThreeVerifier V hm).step t : Matrix _ _ ℂ)
        ((compressedVRegEquiv eV eM 1).symm rV, (compressedMRegEquiv eV eM 1).symm rM)
        ((compressedVRegEquiv eV eM 1).symm cV, (compressedMRegEquiv eV eM 1).symm cM)) := by
  let rV' : Fin dV := ⟨rV.val, by simpa using rV.isLt⟩
  let cV' : Fin dV := ⟨cV.val, by simpa using cV.isLt⟩
  let rM' : Fin dM := ⟨rM.val, by simpa using rM.isLt⟩
  let cM' : Fin dM := ⟨cM.val, by simpa using cM.isLt⟩
  rw [compressedVRegEquiv, compressedMRegEquiv, compressToThreeVerifier_one_step]
  by_cases ht0 : t.val = 0
  · simp only [padOneQuery, ht0, ↓reduceIte]
    exact rqMatches_ofCoords V eV eM ⟨0, Nat.succ_pos _⟩ rV' cV' rM' cM'
  · simp only [padOneQuery, ht0, ↓reduceIte, OneMemClass.coe_one]
    have hid := rqMatches_id (m := 1) eV eM (verifierEntry V eV eM) (le_rfl : 0 ≤ 0) rV' cV' rM' cM'
    simp only [sqrt2Factor, Bool.false_eq_true, ↓reduceIte, pow_zero, div_one, one_mul] at hid
    exact hid

private theorem padTwoQuery_spec {dV dM : ℕ} {VReg MReg : Type u}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 2 VReg MReg) (hm : 1 ≤ 2) (eV : VReg ≃ Fin dV) (eM : MReg ≃ Fin dM)
    (t : Fin 2) (rV cV : Fin (compressedDimV 2 dV dM)) (rM cM : Fin (compressedDimM 2 dV dM)) :
    rqMatches 2 dV dM 0 (verifierEntry V eV eM)
      (padTwoQuery dM t.val rV.val rM.val cV.val cM.val)
      (((compressToThreeVerifier V hm).step t : Matrix _ _ ℂ)
        ((compressedVRegEquiv eV eM 2).symm rV, (compressedMRegEquiv eV eM 2).symm rM)
        ((compressedVRegEquiv eV eM 2).symm cV, (compressedMRegEquiv eV eM 2).symm cM)) := by
  have hdM : 0 < dM := Nat.zero_lt_of_lt (eM V.m0).isLt
  let rv : Fin dV := ⟨rV.val / dM, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using rV.isLt)⟩
  let cv : Fin dV := ⟨cV.val / dM, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using cV.isLt)⟩
  let rt : Fin dM := ⟨rV.val % dM, Nat.mod_lt _ hdM⟩
  let ct : Fin dM := ⟨cV.val % dM, Nat.mod_lt _ hdM⟩
  let rm : Fin dM := ⟨rM.val, by simpa using rM.isLt⟩
  let cm : Fin dM := ⟨cM.val, by simpa using cM.isLt⟩
  have hstep_eq (k : Fin 2) (mC hcond : Fin dM) :=
    rqMatches_ite (hMax := 0) (P := rt.val = hcond.val) (Q := eM.symm rt = eM.symm hcond)
      (by rw [eM.symm.injective.eq_iff, Fin.ext_iff])
      fun _ => rqMatches_ofCoords V eV eM k rv cv rm mC
  rw [compressedVRegEquiv, compressedMRegEquiv]
  fin_cases t
  · exact (compressToThreeVerifier_two_step_zero_apply V hm (eV.symm rv) (eM.symm rt)
      (eM.symm rm) (eV.symm cv) (eM.symm ct) (eM.symm cm)).symm ▸ hstep_eq ⟨0, by omega⟩ ct cm
  · exact (compressToThreeVerifier_two_step_one_apply V hm (eV.symm rv) (eM.symm rt)
      (eM.symm rm) (eV.symm cv) (eM.symm ct) (eM.symm cm)).symm ▸ hstep_eq ⟨1, by omega⟩ cm ct

private theorem compress_v0_acc_spec :
    ∀ {m dV dM : ℕ} {VReg MReg : Type u}
      [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
      (V : QIPVerifier m VReg MReg) (hm : 1 ≤ m) (eV : VReg ≃ Fin dV) (eM : MReg ≃ Fin dM)
      {accBase : ℕ → Bool}, (∀ v : Fin dV, accBase v.val = decide (eV.symm v ∈ V.acc)) →
      let W := compressToThreeVerifier V hm
      let eV₃ := compressedVRegEquiv eV eM m
      (eV₃ W.v0).val = compressedV0 m dV dM (eV V.v0).val (eM V.m0).val ∧
      ∀ v : Fin (compressedDimV m dV dM),
        decide (eV₃.symm v ∈ W.acc) = compressedAcc m dM accBase v.val := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro dV dM VReg MReg _ _ _ _ V hm eV eM accBase hacc
    dsimp only
    match m with
    | 0 => omega
    | 1 =>
      rw [compressedVRegEquiv]
      refine ⟨?_, fun v => ?_⟩
      · rw [compressToThreeVerifier_one_v0, compressedV0, compressedMeta_one]
        rfl
      have hv : v.val < dV := by simpa using v.isLt
      rw [compressToThreeVerifier_one_acc]
      exact (hacc ⟨v.val, hv⟩).symm
    | 2 =>
      rw [compressedVRegEquiv]
      refine ⟨?_, fun v => ?_⟩
      · rw [compressToThreeVerifier_two_v0, compressedV0, compressedMeta_two]
        change (eM V.m0).val + dM * (eV V.v0).val = (eV V.v0).val * dM + (eM V.m0).val
        ring
      · have hdM : 0 < dM := Nat.zero_lt_of_lt (eM V.m0).isLt
        have hv : v.val / dM < dV := Nat.div_lt_of_lt_mul <| by
          rw [mul_comm]
          simpa using v.isLt
        have hmem : ((((eV.prodCongr eM).trans finProdFinEquiv).trans
            (finCongr (compressedDimV_two dV dM).symm)).symm v) ∈
            (compressToThreeVerifier V hm).acc ↔ eV.symm ⟨v.val / dM, hv⟩ ∈ V.acc :=
          mem_compressToThreeVerifier_two_acc V hm
            (eV.symm ⟨v.val / dM, hv⟩) (eM.symm ⟨v.val % dM, Nat.mod_lt _ hdM⟩)
        exact (decide_eq_decide.mpr hmem).trans (hacc ⟨v.val / dM, hv⟩).symm
    | 3 =>
      rw [compressedVRegEquiv, compressToThreeVerifier_three]
      refine ⟨?_, fun v => ?_⟩
      · rw [compressedV0, compressedMeta_three]
        rfl
      have hv : v.val < dV := by simpa using v.isLt
      exact (hacc ⟨v.val, hv⟩).symm
    | k + 4 =>
      have h4 : 4 ≤ k + 4 := by omega
      have h3 := three_le_halveMessages h4
      obtain ⟨hv0', hm0', hacc'⟩ := halveEquiv_init_acc V h4 eV eM
      obtain ⟨ih_v0, ih_acc⟩ := ih (halveMessages (k + 4)) (halveMessages_lt h4)
        (halveVerifier V h4) (by omega) (halveVEquiv eV) (halveMEquiv eV eM) hacc'
      obtain ⟨ht_v0, ht_acc, _⟩ := compressed_heq_transport
        (CompressedVReg_of_four_le VReg MReg h4) (CompressedMReg_of_four_le VReg MReg h4)
        (compressToThreeVerifier_heq_of_four_le V h4)
        (compressedDimV_of_four_le h4 dV dM) (compressedDimM_of_four_le h4 dV dM)
        (compressedVRegEquiv (halveVEquiv eV) (halveMEquiv eV eM) (halveMessages (k + 4)))
        (compressedMRegEquiv (halveVEquiv eV) (halveMEquiv eV eM) (halveMessages (k + 4)))
      rw [compressedVRegEquiv]
      refine ⟨by rw [ht_v0, ih_v0, hv0', hm0', compressedV0_of_four_le h4], fun v => ?_⟩
      rw [decide_eq_decide.mpr (ht_acc v), ih_acc]
      by_cases h4' : 4 ≤ halveMessages (k + 4) <;>
        simp [compressedAcc, h4, h4', show halveMessages (k + 4) ≠ 2 by omega]

private theorem compressStepQuery_spec {m : ℕ} :
    ∀ {dV dM : ℕ} {VReg MReg : Type u}
      [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
      (V : QIPVerifier m VReg MReg) (hm : 1 ≤ m) (eV : VReg ≃ Fin dV) (eM : MReg ≃ Fin dM)
      {accBase : ℕ → Bool}, (∀ v : Fin dV, accBase v.val = decide (eV.symm v ∈ V.acc)) →
      ∀ (t : Fin 2) (rV cV : Fin (compressedDimV m dV dM))
        (rM cM : Fin (compressedDimM m dV dM)),
      rqMatches m dV dM (halvingDepth m) (verifierEntry V eV eM)
        (compressStepQuery m dV dM (eV V.v0).val (eM V.m0).val accBase
          t.val rV.val rM.val cV.val cM.val)
        (((compressToThreeVerifier V hm).step t : Matrix _ _ ℂ)
          ((compressedVRegEquiv eV eM m).symm rV, (compressedMRegEquiv eV eM m).symm rM)
          ((compressedVRegEquiv eV eM m).symm cV, (compressedMRegEquiv eV eM m).symm cM)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro dV dM VReg MReg _ _ _ _ V hm eV eM accBase hacc t rV cV rM cM
    match m with
    | 0 => omega
    | 1 =>
      rw [halvingDepth_of_lt_four (by omega)]
      exact padOneQuery_spec V hm eV eM t rV cV rM cM
    | 2 =>
      rw [halvingDepth_of_lt_four (by omega)]
      exact padTwoQuery_spec V hm eV eM t rV cV rM cM
    | 3 =>
      rw [compressedVRegEquiv, compressedMRegEquiv, compressToThreeVerifier_three]
      exact rqMatches_ofCoords V eV eM t ⟨rV.val, by simpa using rV.isLt⟩
        ⟨cV.val, by simpa using cV.isLt⟩ ⟨rM.val, by simpa using rM.isLt⟩
        ⟨cM.val, by simpa using cM.isLt⟩
    | k + 4 =>
      have h4 : 4 ≤ k + 4 := by omega
      have h3 := three_le_halveMessages h4
      obtain ⟨hv0', hm0', hacc'⟩ := halveEquiv_init_acc V h4 eV eM
      let hnV := compressedDimV_of_four_le h4 dV dM
      let hnM := compressedDimM_of_four_le h4 dV dM
      obtain ⟨ih_bd, ih_h, ih_ev⟩ := ih (halveMessages (k + 4)) (halveMessages_lt h4)
        (halveVerifier V h4) (by omega) (halveVEquiv eV) (halveMEquiv eV eM) hacc' t
        (finCongr hnV rV) (finCongr hnV cV) (finCongr hnM rM) (finCongr hnM cM)
      obtain ⟨_, _, ht_step⟩ := compressed_heq_transport
        (CompressedVReg_of_four_le VReg MReg h4) (CompressedMReg_of_four_le VReg MReg h4)
        (compressToThreeVerifier_heq_of_four_le V h4) hnV hnM
        (compressedVRegEquiv (halveVEquiv eV) (halveMEquiv eV eM) (halveMessages (k + 4)))
        (compressedMRegEquiv (halveVEquiv eV) (halveMEquiv eV eM) (halveMessages (k + 4)))
      simp only [hv0', hm0', finCongr_apply_coe] at ih_bd ih_h ih_ev
      rw [compressStepQuery_of_four_le h4, halvingDepth_of_four_le h4,
        compressedVRegEquiv, compressedMRegEquiv, ht_step t rV cV rM cM, ← ih_ev]
      dsimp only
      obtain ⟨hbd, hh⟩ := ReducedQuery.compose_bounds _ _ ih_h fun hb => by
        obtain ⟨b, h, _⟩ := unhalveEntry_spec V h4 eV eM hacc (ih_bd hb)
        exact ⟨b, h⟩
      refine ⟨hbd, hh, ReducedQuery.eval_compose _ _ fun hb => ?_⟩
      obtain ⟨_, _, hev⟩ := unhalveEntry_spec V h4 eV eM hacc (ih_bd hb)
      exact hev.symm

/-- `compressToThreeVerifier V hm` reindexed onto `Fin (compressedDimV m dV dM)` and
`Fin (compressedDimM m dV dM)` along `compressedVRegEquiv` and `compressedMRegEquiv`. -/
@[expose] noncomputable def compressToThreeVerifierFin {m dV dM : ℕ}
    (V : QIPVerifier m (Fin dV) (Fin dM)) (hm : 1 ≤ m) :
    QIPVerifier 3 (Fin (compressedDimV m dV dM)) (Fin (compressedDimM m dV dM)) :=
  (compressToThreeVerifier V hm).reindex
    (compressedVRegEquiv (Equiv.refl (Fin dV)) (Equiv.refl (Fin dM)) m)
    (compressedMRegEquiv (Equiv.refl (Fin dV)) (Equiv.refl (Fin dM)) m)

/-- The initial private-register index of `compressToThreeVerifierFin V hm` is `compressedV0`. -/
theorem compressToThreeVerifierFin_v0 {m dV dM : ℕ}
    (V : QIPVerifier m (Fin dV) (Fin dM)) (hm : 1 ≤ m) :
    (compressToThreeVerifierFin V hm).v0.val = compressedV0 m dV dM V.v0.val V.m0.val :=
  (compress_v0_acc_spec V hm (Equiv.refl _) (Equiv.refl _)
    (accBase := fun n => if h : n < dV then decide (⟨n, h⟩ ∈ V.acc) else false)
    (fun v => by
      simp only [v.isLt, ↓reduceDIte, Equiv.refl_symm, Equiv.refl_apply]
      exact decide_eq_decide.mpr Iff.rfl)).1

/-- Reindexing `compressToThreeVerifier` onto `Fin` registers preserves `qipUnitaryValue`. -/
theorem qipUnitaryValue_compressToThreeVerifierFin {m dV dM : ℕ}
    (V : QIPVerifier m (Fin dV) (Fin dM)) (hm : 1 ≤ m) :
    qipUnitaryValue (compressToThreeVerifierFin V hm) =
      qipUnitaryValue (compressToThreeVerifier V hm) :=
  qipUnitaryValue_reindex _ _ (compressToThreeVerifier V hm)

end Soundness

/-! ### Multi-Round Entry-Oracle Contract and Compression Lift -/

/-- Polynomial-space exact `GaussianInt / (√2) ^ h` entry oracle specifying a family of
`messages a`-message `QIPVerifier` instances on `Fin (dimV a)` and `Fin (dimM a)`. Message counts,
dimensions, indices, and `√2` exponents are encoded in binary (`encNat`), so register dimensions
may be exponential in `(enc a).length`. -/
structure QIPMultiRoundOracle {α : Type} (enc : α ↪ List Bool) where
  /-- Number of messages in the protocol on input `a`. -/
  messages : α → ℕ
  /-- Dimension of the verifier private register. -/
  dimV : α → ℕ
  /-- Dimension of the message register. -/
  dimM : α → ℕ
  /-- Index of the initial verifier private basis state. -/
  v0 : α → ℕ
  /-- Index of the initial message basis state. -/
  m0 : α → ℕ
  /-- The initial private basis state lies within `Fin (dimV a)`. -/
  v0_lt : ∀ a, v0 a < dimV a
  /-- The initial message basis state lies within `Fin (dimM a)`. -/
  m0_lt : ∀ a, m0 a < dimM a
  /-- Membership predicate for the accepting subset of `Fin (dimV a)`. -/
  acc : α → ℕ → Bool
  /-- Exact `GaussianInt / (√2) ^ h` entry oracle for the verifier's step unitaries. -/
  step : α → QIPEntryQuery → QIPSqrt2Entry
  /-- `messages` is computable in polynomial space in binary. -/
  computableInPolySpace_messages : ComputableInPolySpace messages enc encNat
  /-- `dimV` is computable in polynomial space in binary. -/
  computableInPolySpace_dimV : ComputableInPolySpace dimV enc encNat
  /-- `dimM` is computable in polynomial space in binary. -/
  computableInPolySpace_dimM : ComputableInPolySpace dimM enc encNat
  /-- `v0` is computable in polynomial space in binary. -/
  computableInPolySpace_v0 : ComputableInPolySpace v0 enc encNat
  /-- `m0` is computable in polynomial space in binary. -/
  computableInPolySpace_m0 : ComputableInPolySpace m0 enc encNat
  /-- `acc` is computable in polynomial space on binary indices. -/
  computableInPolySpace_acc :
    ComputableInPolySpace (fun q : α × ℕ => acc q.1 q.2) (encProd enc encNat) encBool
  /-- `step` is computable in polynomial space on binary entry queries. -/
  computableInPolySpace_step :
    ComputableInPolySpace (fun q : α × QIPEntryQuery => step q.1 q.2)
      (encProd enc encQIPEntryQuery) encQIPSqrt2Entry

/-- Exactness contract stating that `O` represents the verifier `V` at input `a` on all in-bounds
indices and step entries (out-of-bounds queries are unconstrained). -/
structure QIPMultiRoundOracle.Represents {α : Type} {enc : α ↪ List Bool}
    (O : QIPMultiRoundOracle enc) (a : α)
    (V : QIPVerifier (O.messages a) (Fin (O.dimV a)) (Fin (O.dimM a))) : Prop where
  /-- Initial private-state index matches `V.v0`. -/
  v0_eq : O.v0 a = V.v0.val
  /-- Initial message-state index matches `V.m0`. -/
  m0_eq : O.m0 a = V.m0.val
  /-- Accepting predicate matches `V.acc` on `Fin (O.dimV a)`. -/
  acc_eq : ∀ v : Fin (O.dimV a), O.acc a v.val = decide (v ∈ V.acc)
  /-- Every in-bounds step-matrix entry matches `V.step` exactly in `ℂ`. -/
  step_eq : ∀ (t : Fin (O.messages a / 2 + 1)) (r c : Fin (O.dimV a) × Fin (O.dimM a)),
    (O.step a ⟨t.val, r.1.val, r.2.val, c.1.val, c.2.val⟩).toComplex =
      (V.step t : Matrix _ _ ℂ) r c

/-- Single `p`-bit floor-rounded entry of step `stepIdx` of the `3`-message compressed verifier
represented by `O` at input `a` and query `q` (characterized on in-bounds entries by
`QIPMultiRoundOracle.compressedStepEntry_eq`). -/
def QIPMultiRoundOracle.compressedStepEntry {α : Type} {enc : α ↪ List Bool}
    (O : QIPMultiRoundOracle enc) (p stepIdx : ℕ) (a : α) (q : QIP3EntryQuery) : GaussianInt :=
  let rq := compressStepQuery (O.messages a) (O.dimV a) (O.dimM a) (O.v0 a) (O.m0 a) (O.acc a)
    stepIdx q.rowV q.rowM q.colV q.colM
  (applyReducedEntry rq (O.step a ⟨rq.stepIdx, rq.rowV, rq.rowM, rq.colV, rq.colM⟩)).roundToFp p

section OracleLift

open ComputableInPolyTime

attribute [local irreducible] encGaussianInt encNat encIntBin encRat

private theorem applyReducedEntry_pt :
    ComputableInPolyTime (fun p : ReducedQuery × QIPSqrt2Entry => applyReducedEntry p.1 p.2)
      (encProd encReducedQuery encQIPSqrt2Entry) encQIPSqrt2Entry := by
  refine (ComputableInPolyTime.finite_cases
    (tag := fun p : ReducedQuery × QIPSqrt2Entry => p.1.kind)
    (branch := fun k p => applyReducedEntry { p.1 with kind := k } p.2)
    (encReducedQuery_kind_polyTime (fst encReducedQuery encQIPSqrt2Entry))
    fun k => ?_).of_enc_eq fun _ => rfl
  cases k <;> polytime [applyReducedEntry]

private theorem roundToFp_ps {α : Type} {enc : α ↪ List Bool}
    {e : α → QIPSqrt2Entry} {p : α → ℕ}
    (he : ComputableInPolySpace e enc encQIPSqrt2Entry)
    (htwoP : ComputableInPolySpace (fun a => 2 ^ p a) enc encNat) :
    ComputableInPolySpace (fun a => (e a).roundToFp (p a)) enc encGaussianInt := by
  have hnum := (ComputableInPolySpace.of_polyTime (encQIPSqrt2Entry_num_polyTime .id')).comp he
  have hh := (ComputableInPolySpace.of_polyTime (encQIPSqrt2Entry_sqrt2Exp_polyTime .id')).comp he
  have hre := floorMulTwoPowDivSqrt2_ps
    ((ComputableInPolySpace.of_polyTime gaussianInt_re).comp hnum) htwoP hh
  have him := floorMulTwoPowDivSqrt2_ps
    ((ComputableInPolySpace.of_polyTime gaussianInt_im).comp hnum) htwoP hh
  exact (ComputableInPolySpace.of_polyTime
    (gaussianInt_mk (fst encIntBin encIntBin) (snd encIntBin encIntBin))).comp (hre.prod him)

private theorem compressStep_ps {α : Type} {enc : α ↪ List Bool}
    (O : QIPMultiRoundOracle enc) {p : α → ℕ}
    (hp : ComputableInPolySpace p enc encNat)
    (hp_poly : PolyBounded (fun a => (enc a).length) p) (stepIdx : ℕ) :
    ComputableInPolySpace
      (fun x : α × QIP3EntryQuery => O.compressedStepEntry (p x.1) stepIdx x.1 x.2)
      (encProd enc encQIP3EntryQuery) encGaussianInt := by
  let pt {γ δ : Type} {e₁ : γ ↪ List Bool} {e₂ : δ ↪ List Bool} {f : γ → δ} :=
    @ComputableInPolySpace.of_polyTime γ δ f e₁ e₂
  have ha : ComputableInPolySpace (fun x : α × QIP3EntryQuery => x.1)
      (encProd enc encQIP3EntryQuery) enc := pt (fst enc encQIP3EntryQuery)
  have hmeta := (mkLevelMeta_ps O.computableInPolySpace_messages O.computableInPolySpace_dimV
    O.computableInPolySpace_dimM O.computableInPolySpace_v0 O.computableInPolySpace_m0).comp ha
  have hsnd := snd enc encQIP3EntryQuery
  have hq0 := pt (encReducedQuery_mk_polyTime (const .base) (const false) (const 0) (const false)
    (const stepIdx) (encQIP3EntryQuery_rowV_polyTime hsnd) (encQIP3EntryQuery_rowM_polyTime hsnd)
    (encQIP3EntryQuery_colV_polyTime hsnd) (encQIP3EntryQuery_colM_polyTime hsnd))
  have hmq := hmeta.prod hq0
  have hrq1 := (pt unhalvePure_pt).comp hmq
  have hv := (pt (binary_div' (encReducedQuery_rowV_polyTime .id') (const 8))).comp hrq1
  have haccBit := O.computableInPolySpace_acc.comp (ha.prod hv)
  have hge4 := (pt (finishUnhalve_pt.comp packFinishIn_pt)).comp (hmeta.prod (hrq1.prod haccBit))
  have hlt4 := (pt padQuery_pt).comp hmq
  have hcond := (pt (binary_le' (const 4) (encLevelMeta_msg_polyTime .id'))).comp hmeta
  have hrq : ComputableInPolySpace
      (fun x : α × QIP3EntryQuery =>
        compressStepQuery (O.messages x.1) (O.dimV x.1) (O.dimM x.1) (O.v0 x.1) (O.m0 x.1)
          (O.acc x.1) stepIdx x.2.rowV x.2.rowM x.2.colV x.2.colM)
      (encProd enc encQIP3EntryQuery) encReducedQuery :=
    (hcond.ite hge4 hlt4).congr fun x => by
      dsimp only [compressStepQuery, ReducedQuery.ofCoords]
      by_cases h4 : 4 ≤ O.messages x.1 <;> simp [h4]
  have hbaseQ := (pt (encQIPEntryQuery_mk_polyTime (encReducedQuery_stepIdx_polyTime .id')
    (encReducedQuery_rowV_polyTime .id') (encReducedQuery_rowM_polyTime .id')
    (encReducedQuery_colV_polyTime .id') (encReducedQuery_colM_polyTime .id'))).comp hrq
  have happ := (pt applyReducedEntry_pt).comp
    (hrq.prod (O.computableInPolySpace_step.comp (ha.prod hbaseQ)))
  exact roundToFp_ps happ ((ComputableInPolySpace.twoPow hp hp_poly).comp ha)

private theorem compressAcc_ps {α : Type} {enc : α ↪ List Bool} (O : QIPMultiRoundOracle enc) :
    ComputableInPolySpace
      (fun x : α × ℕ => compressedAcc (O.messages x.1) (O.dimM x.1) (O.acc x.1) x.2)
      (encProd enc encNat) encBool := by
  let pt {γ δ : Type} {e₁ : γ ↪ List Bool} {e₂ : δ ↪ List Bool} {f : γ → δ} :=
    @ComputableInPolySpace.of_polyTime γ δ f e₁ e₂
  have ha := pt (fst enc encNat)
  have hv := pt (snd enc encNat)
  have hm := O.computableInPolySpace_messages.comp ha
  have h4 := (pt (binary_le' (const 4) .id')).comp hm
  have h2 := (pt (decide_eq' .id' (const 2))).comp hm
  have hok := (pt (decide_eq' (binary_mod' (binary_div' .id' (const 2)) (const 2))
    (const 1))).comp hv
  have hacc2 := O.computableInPolySpace_acc.comp
    (ha.prod ((pt binary_div).comp (hv.prod (O.computableInPolySpace_dimM.comp ha))))
  exact (h4.ite hok (h2.ite hacc2 O.computableInPolySpace_acc)).congr fun x => by
    by_cases hc4 : 4 ≤ O.messages x.1 <;> by_cases hc2 : O.messages x.1 = 2 <;>
      simp [compressedAcc, halveOkBit, hc4, hc2]

/-- Lift a multi-round `QIPMultiRoundOracle` through `compressToThreeVerifier` and exact `p`-bit
componentwise floor rounding into a `QIP3PolySpaceOracle`, for any polynomial-space, polynomially
bounded precision function `p`. (On inputs with `O.messages a = 0`, outside
`compressToThreeVerifier`'s domain, dimensions and queries pass through unpadded.) -/
@[expose] def compressToThreeOracle {α : Type} {enc : α ↪ List Bool}
    (O : QIPMultiRoundOracle enc) (p : α → ℕ)
    (hp : ComputableInPolySpace p enc encNat)
    (hp_poly : PolyBounded (fun a => (enc a).length) p) :
    QIP3PolySpaceOracle enc where
  dimV a := compressedDimV (O.messages a) (O.dimV a) (O.dimM a)
  dimM a := compressedDimM (O.messages a) (O.dimV a) (O.dimM a)
  v0 a := compressedV0 (O.messages a) (O.dimV a) (O.dimM a) (O.v0 a) (O.m0 a)
  v0_lt a := compressedV0_lt (O.messages a) (O.v0_lt a) (O.m0_lt a)
  acc a v := compressedAcc (O.messages a) (O.dimM a) (O.acc a) v
  step0 a q := O.compressedStepEntry (p a) 0 a q
  step1 a q := O.compressedStepEntry (p a) 1 a q
  computableInPolySpace_dimV :=
    computableInPolySpace_compressedDimV O.computableInPolySpace_messages
      O.computableInPolySpace_dimV O.computableInPolySpace_dimM
  computableInPolySpace_dimM :=
    computableInPolySpace_compressedDimM O.computableInPolySpace_messages
      O.computableInPolySpace_dimV O.computableInPolySpace_dimM
  computableInPolySpace_v0 := by
    exact (ComputableInPolySpace.of_polyTime (encLevelMeta_v0_polyTime compressedMeta_pt)).comp
      (mkLevelMeta_ps O.computableInPolySpace_messages O.computableInPolySpace_dimV
        O.computableInPolySpace_dimM O.computableInPolySpace_v0 O.computableInPolySpace_m0)
  computableInPolySpace_acc := by exact compressAcc_ps O
  computableInPolySpace_step0 := by exact compressStep_ps O hp hp_poly 0
  computableInPolySpace_step1 := by exact compressStep_ps O hp hp_poly 1

/-- Whenever `O` represents `V` at `a` with `1 ≤ O.messages a`, `O.compressedStepEntry` computes
the exact `p`-bit `fpRoundMatrix` entry of `compressToThreeVerifierFin V hm` on every in-bounds
query. -/
theorem QIPMultiRoundOracle.compressedStepEntry_eq {α : Type} {enc : α ↪ List Bool}
    (O : QIPMultiRoundOracle enc) (p : ℕ) {a : α} (hm : 1 ≤ O.messages a)
    {V : QIPVerifier (O.messages a) (Fin (O.dimV a)) (Fin (O.dimM a))}
    (hrep : O.Represents a V) (t : Fin 2)
    (r c : Fin (compressedDimV (O.messages a) (O.dimV a) (O.dimM a)) ×
      Fin (compressedDimM (O.messages a) (O.dimV a) (O.dimM a))) :
    O.compressedStepEntry p t.val a ⟨r.1.val, r.2.val, c.1.val, c.2.val⟩ =
      fpRoundMatrix p ((compressToThreeVerifierFin V hm).step t : Matrix _ _ ℂ) r c := by
  obtain ⟨hbd, _, hev⟩ := compressStepQuery_spec V hm (Equiv.refl _) (Equiv.refl _)
    hrep.acc_eq t r.1 c.1 r.2 c.2
  simp only [Equiv.refl_apply] at hbd hev
  dsimp only [QIPMultiRoundOracle.compressedStepEntry]
  rw [hrep.v0_eq, hrep.m0_eq, QIPSqrt2Entry.roundToFp_eq]
  set rq := compressStepQuery (O.messages a) (O.dimV a) (O.dimM a) V.v0.val V.m0.val (O.acc a)
    t.val r.1.val r.2.val c.1.val c.2.val
  have hval := toComplex_applyReducedEntry rq
    (O.step a ⟨rq.stepIdx, rq.rowV, rq.rowM, rq.colV, rq.colM⟩)
    (f := verifierEntry V (Equiv.refl _) (Equiv.refl _)) fun hb => by
      obtain ⟨ht, hrV, hrM, hcV, hcM⟩ := hbd hb
      rw [verifierEntry_of_lt V _ _ ht hrV hrM hcV hcM]
      exact hrep.step_eq ⟨_, ht⟩ (⟨_, hrV⟩, ⟨_, hrM⟩) (⟨_, hcV⟩, ⟨_, hcM⟩)
  rw [hval, hev]
  rfl

/-- Whenever `O` represents `V` at `a` with `1 ≤ O.messages a`, the fixed-point input produced by
`compressToThreeOracle` equals `QIP3FixedPointInput.ofVerifier` of
`compressToThreeVerifierFin V hm` at precision `p a`. -/
theorem compressToThreeOracle_toInput_eq {α : Type} {enc : α ↪ List Bool}
    (O : QIPMultiRoundOracle enc) (p : α → ℕ)
    (hp : ComputableInPolySpace p enc encNat)
    (hp_poly : PolyBounded (fun a => (enc a).length) p)
    {a : α} (hm : 1 ≤ O.messages a)
    {V : QIPVerifier (O.messages a) (Fin (O.dimV a)) (Fin (O.dimM a))}
    (hrep : O.Represents a V) :
    (compressToThreeOracle O p hp hp_poly).toInput a =
      QIP3FixedPointInput.ofVerifier (compressToThreeVerifierFin V hm) (p a) := by
  obtain ⟨_, hacc⟩ := compress_v0_acc_spec V hm (Equiv.refl _) (Equiv.refl _) hrep.acc_eq
  dsimp only [QIP3PolySpaceOracle.toInput, QIP3FixedPointInput.ofVerifier, compressToThreeOracle]
  congr 1
  · apply Fin.ext
    dsimp only
    rw [hrep.v0_eq, hrep.m0_eq, compressToThreeVerifierFin_v0 V hm]
  · ext v
    have hmem : v ∈ (compressToThreeVerifierFin V hm).acc ↔
        (compressedVRegEquiv (Equiv.refl _) (Equiv.refl _) (O.messages a)).symm v ∈
          (compressToThreeVerifier V hm).acc := by
      simp [compressToThreeVerifierFin, QIPVerifier.reindex]
    rw [mem_filter, hmem]
    simp only [mem_univ, true_and, ← hacc v, decide_eq_true_eq]
  · exact Matrix.ext fun r c => O.compressedStepEntry_eq (p a) hm hrep ⟨0, by decide⟩ r c
  · exact Matrix.ext fun r c => O.compressedStepEntry_eq (p a) hm hrep ⟨1, by decide⟩ r c

/-- `compressToThreeOracle` satisfies the `QIP3FixedPointInput.Approximates` contract of
`compressToThreeVerifierFin V hm` within `2 * |VReg₃| * |MReg₃| / 2 ^ p a` in `L2Operator` norm. -/
theorem compressToThreeOracle_approximates {α : Type} {enc : α ↪ List Bool}
    (O : QIPMultiRoundOracle enc) (p : α → ℕ)
    (hp : ComputableInPolySpace p enc encNat)
    (hp_poly : PolyBounded (fun a => (enc a).length) p)
    {a : α} (hm : 1 ≤ O.messages a)
    {V : QIPVerifier (O.messages a) (Fin (O.dimV a)) (Fin (O.dimM a))}
    (hrep : O.Represents a V) :
    let O₃ := compressToThreeOracle O p hp hp_poly
    (O₃.toInput a).Approximates (compressToThreeVerifierFin V hm) (p a)
      (2 * (Fintype.card (Fin (O₃.dimV a)) * Fintype.card (Fin (O₃.dimM a)) : ℝ) /
        (2 : ℝ) ^ p a) := by
  dsimp only
  rw [compressToThreeOracle_toInput_eq O p hp hp_poly hm hrep]
  exact QIP3FixedPointInput.approximates_ofVerifier (compressToThreeVerifierFin V hm) (p a)

end OracleLift

/-! ### Inline Boundary Witnesses for Rounding and Query Reduction -/

/-- Even, odd, negative (exact and inexact), zero, and large-exponent `roundToFp` evaluations via
`QIPSqrt2Entry.roundToFp_eq`. -/
private example :
    (QIPSqrt2Entry.mk ⟨3, -1⟩ 2).roundToFp 1 = ⟨3, -1⟩ ∧
    (QIPSqrt2Entry.mk ⟨-1, 0⟩ 2).roundToFp 0 = ⟨-1, 0⟩ ∧
    (QIPSqrt2Entry.mk ⟨3, -3⟩ 3).roundToFp 2 = ⟨4, -5⟩ ∧
    (QIPSqrt2Entry.mk ⟨1, -1⟩ 1).roundToFp 4 = ⟨11, -12⟩ ∧
    (QIPSqrt2Entry.mk ⟨1, -1⟩ 20).roundToFp 2 = ⟨0, -1⟩ := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h3_lo : (4 : ℝ) < 3 * Real.sqrt 2 := by
    linarith [Real.lt_sqrt_of_sq_lt (show ((4 / 3 : ℝ) ^ 2) < 2 by norm_num)]
  have h3_hi : 3 * Real.sqrt 2 < 5 := by
    linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < (5 / 3) ^ 2)]
  have h8_lo : (11 : ℝ) < 8 * Real.sqrt 2 := by
    linarith [Real.lt_sqrt_of_sq_lt (show ((11 / 8 : ℝ) ^ 2) < 2 by norm_num)]
  have h8_hi : 8 * Real.sqrt 2 < 12 := by
    linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < (12 / 8) ^ 2)]
  have hcube : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by
    rw [pow_succ, hsq]
  have h20 : (Real.sqrt 2) ^ 20 = 1024 := by
    rw [show (Real.sqrt 2) ^ 20 = ((Real.sqrt 2) ^ 2) ^ 10 by ring, hsq]
    norm_num
  have h3_val : (3 : ℝ) * 2 ^ 2 / (Real.sqrt 2) ^ 3 = 3 * Real.sqrt 2 := by
    rw [hcube]
    field_simp
    exact hsq.symm
  have h1_val : (1 : ℝ) * 2 ^ 4 / (Real.sqrt 2) ^ 1 = 8 * Real.sqrt 2 := by
    rw [pow_one]
    field_simp
    rw [hsq]
    norm_num
  have hre_im (a b : ℤ) (h p : ℕ) :
      (QIPSqrt2Entry.mk ⟨a, b⟩ h).roundToFp p =
        ⟨⌊(a : ℝ) * (2 : ℝ) ^ p / (Real.sqrt 2) ^ h⌋,
         ⌊(b : ℝ) * (2 : ℝ) ^ p / (Real.sqrt 2) ^ h⌋⟩ := by
    rw [QIPSqrt2Entry.roundToFp_eq, QIPSqrt2Entry.toComplex, ← Complex.ofReal_pow,
      Complex.div_ofReal_re, Complex.div_ofReal_im, GaussianInt.re_toComplex,
      GaussianInt.im_toComplex, div_mul_eq_mul_div, div_mul_eq_mul_div]
  simp only [hre_im]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> congr 1 <;> rw [Int.floor_eq_iff] <;> push_cast
  · rw [hsq]
    norm_num
  · rw [hsq]
    norm_num
  · rw [hsq]
    norm_num
  · rw [hsq]
    norm_num
  · rw [h3_val]
    constructor <;> linarith
  · rw [show (-3 : ℝ) * 2 ^ 2 / (Real.sqrt 2) ^ 3 = -(3 * Real.sqrt 2) by
      rw [← h3_val]
      ring]
    constructor <;> linarith
  · rw [h1_val]
    constructor <;> linarith
  · rw [show (-1 : ℝ) * 2 ^ 4 / (Real.sqrt 2) ^ 1 = -(8 * Real.sqrt 2) by
      rw [← h1_val]
      ring]
    constructor <;> linarith
  · rw [h20]
    norm_num
  · rw [h20]
    norm_num

/-- Concrete `compressedDimV`, `compressedDimM`, and `compressedAcc` evaluations across
`m ∈ {0, 1, 2, 3, 4, 6}` (including the `m = 1` vs `m = 2` vs `m ≥ 4` acceptance branches). -/
private example :
    compressedDimV 0 2 3 = 2 ∧ compressedDimM 0 2 3 = 3 ∧
    compressedDimV 1 2 3 = 2 ∧ compressedDimM 1 2 3 = 3 ∧
    compressedDimV 2 2 3 = 6 ∧ compressedDimM 2 2 3 = 3 ∧
    compressedDimV 3 2 3 = 2 ∧ compressedDimM 3 2 3 = 3 ∧
    compressedDimV 4 2 2 = 16 ∧ compressedDimM 4 2 2 = 8 ∧
    compressedDimV 6 1 1 = 64 ∧ compressedDimM 6 1 1 = 32 ∧
    compressedAcc 1 3 (fun v => decide (v = 2)) 2 = true ∧
    compressedAcc 2 3 (fun v => decide (v = 1)) 5 = true ∧
    compressedAcc 3 3 (fun v => decide (v = 2)) 2 = true ∧
    compressedAcc 4 2 (fun _ => false) 2 = true ∧
    compressedAcc 4 2 (fun _ => true) 1 = false := by
  have hm4 : halveMessages 4 = 3 := rfl
  have hm5 : halveMessages 5 = 3 := rfl
  have hm6 : halveMessages 6 = 5 := rfl
  simp only [compressedDimV_of_ne_two_lt_four (by decide : 0 < 4) (by decide : 0 ≠ 2),
    compressedDimM_of_lt_four (by decide : 0 < 4),
    compressedDimV_one, compressedDimV_two, compressedDimV_three,
    compressedDimM_one, compressedDimM_two, compressedDimM_three,
    compressedDimV_of_four_le (by decide : 4 ≤ 4),
    compressedDimV_of_four_le (by decide : 4 ≤ 6),
    compressedDimV_of_four_le (by decide : 4 ≤ 5),
    compressedDimM_of_four_le (by decide : 4 ≤ 4),
    compressedDimM_of_four_le (by decide : 4 ≤ 6),
    compressedDimM_of_four_le (by decide : 4 ≤ 5),
    compressedAcc_eq, hm4, hm5, hm6]
  decide

end Cslib.Quantum

/-! ### Promise-`PSPACE` Containment from a Multi-Round Entry Oracle -/

namespace Cslib.Complexity

open Cslib.Quantum Turing.MultiTapeTM
open Cslib.Quantum.FixedPointMMWU.Internal
open Cslib.Quantum.Parallelization.Internal

private theorem clamped_gapInv_polyBounded {α : Type} {sz m : α → ℕ} {s : α → ℚ} (dflt : ℚ)
    (hm : ∀ a, 1 ≤ m a) (hs1 : ∀ a, s a < 1)
    (hm_poly : PolyBounded sz m) (hgap : PolyBounded sz fun a => qip3FpGapInv 1 (s a)) :
    PolyBounded sz fun a =>
      qip3FpGapInv 1 (if s a < 0 then dflt else 1 - (1 - s a) / (m a : ℚ) ^ 2) := by
  refine (show PolyBounded sz fun a =>
      m a ^ 2 * qip3FpGapInv 1 (s a) + (qip3FpGapInv 1 dflt + 1) by growth_poly).mono fun a => ?_
  split_ifs
  · omega
  · exact (qip3FpGapInv_compressed_le (hs1 a) (hm a)).trans (by omega)

section Containment

attribute [local irreducible] encNat encRat qip3FpPrecision qip3FpGapInv

/-- **Promise-`PSPACE` containment from a multi-round `QIP` entry oracle** (an oracle-parameterized
intermediate step toward `QIP = PSPACE` in `ROADMAP.md`; does not construct the oracle from uniform
circuits or reduce imperfect completeness to `1`): if a promise problem `X` is separated by a
family of `O.messages a`-message verifiers `V a` (`1 ≤ O.messages a`, with `O.messages`
polynomially bounded) with perfect completeness `qipUnitaryValue (V a) = 1` on `X.yes` and
soundness `qipUnitaryValue (V a) ≤ s a` on `X.no` for a polynomial-space rational `s a < 1` with
polynomially bounded `qip3FpGapInv 1 (s a)`, and `O` represents `V a` whenever `0 ≤ s a`, then
`X ∈ promiseClass (PSPACE enc)`.

Inputs with `s a < 0` are handled without consulting `hrep` because `0 ≤ qipUnitaryValue (V a)`. -/
theorem mem_promiseClass_PSPACE_of_qipMultiRoundOracle {α : Type} {enc : α ↪ List Bool}
    {X : PromiseProblem α} (O : QIPMultiRoundOracle enc)
    (hm : ∀ a, 1 ≤ O.messages a)
    (hm_poly : PolyBounded (fun a => (enc a).length) O.messages)
    (V : ∀ a, QIPVerifier (O.messages a) (Fin (O.dimV a)) (Fin (O.dimM a)))
    {s : α → ℚ} (hs : ComputableInPolySpace s enc encRat)
    (hs1 : ∀ a, s a < 1)
    (hgap : PolyBounded (fun a => (enc a).length) fun a => qip3FpGapInv 1 (s a))
    (hrep : ∀ a, 0 ≤ s a → O.Represents a (V a))
    (hyes : ∀ a ∈ X.yes, qipUnitaryValue (V a) = 1)
    (hno : ∀ a ∈ X.no, qipUnitaryValue (V a) ≤ (s a : ℝ)) :
    X ∈ promiseClass (PSPACE enc) := by
  have hdV₃ := computableInPolySpace_compressedDimV O.computableInPolySpace_messages
    O.computableInPolySpace_dimV O.computableInPolySpace_dimM
  have hdM₃ := computableInPolySpace_compressedDimM O.computableInPolySpace_messages
    O.computableInPolySpace_dimV O.computableInPolySpace_dimM
  let sRaw (a : α) : ℚ := 1 - (1 - s a) / (O.messages a : ℚ) ^ 2
  have hsRaw : ComputableInPolySpace sRaw enc encRat :=
    ((ComputableInPolySpace.of_polyTime compressedSoundness_pt).comp
      (hs.prod O.computableInPolySpace_messages)).congr fun _ => rfl
  have hsNeg : ComputableInPolySpace (fun a => decide (s a < 0)) enc encBool :=
    ((ComputableInPolySpace.of_polyTime ComputableInPolyTime.rat_lt).comp
      (hs.prod (.of_polyTime (.const 0)))).congr fun _ => rfl
  have hclamp (d : ℚ) : ComputableInPolySpace (fun a => if s a < 0 then d else sRaw a) enc encRat :=
    (hsNeg.ite (.of_polyTime (.const d)) hsRaw).congr fun a => by simp
  let s' (a : α) : ℚ := if s a < 0 then -1 else sRaw a
  let sCl (a : α) : ℚ := if s a < 0 then 0 else sRaw a
  have hc1 : ComputableInPolySpace (fun _ : α => (1 : ℚ)) enc encRat := .of_polyTime (.const 1)
  let p (a : α) := qip3FpPrecision (Fin (compressedDimV (O.messages a) (O.dimV a) (O.dimM a)))
    (Fin (compressedDimM (O.messages a) (O.dimV a) (O.dimM a))) 1 (sCl a)
  have hp : ComputableInPolySpace p enc encNat :=
    computableInPolySpace_qip3FpPrecision hdV₃ hdM₃ hc1 (hclamp 0)
  have hp_poly : PolyBounded (fun a => (enc a).length) p :=
    polyBounded_qip3FpPrecision (c := fun _ => 1) (s := sCl)
      (by simpa only [length_encNat_eq_size] using hdV₃.polyBounded_length)
      (by simpa only [length_encNat_eq_size] using hdM₃.polyBounded_length)
      (fun a => by
        dsimp only [sCl, sRaw]
        split_ifs with hneg
        · norm_num
        · obtain ⟨hlt, hnn⟩ := compressedSoundness_bounds (hs1 a) (hm a)
          rw [abs_of_pos (sub_pos.mpr hlt)]
          exact sub_le_self 1 (hnn (not_lt.mp hneg)))
      (clamped_gapInv_polyBounded 0 hm hs1 hm_poly hgap)
  refine mem_promiseClass_PSPACE_of_qip3Oracle (X := X) (compressToThreeOracle O p hp hp_poly)
    (fun a => compressToThreeVerifierFin (V a) (hm a)) (c := fun _ => 1) (s := s')
    hc1 (hclamp (-1))
    (fun a => by
      dsimp only [s', sRaw]
      split_ifs
      · norm_num
      · exact (compressedSoundness_bounds (hs1 a) (hm a)).1)
    (clamped_gapInv_polyBounded (-1) hm hs1 hm_poly hgap)
    (fun a hs'0 _ => ?_) (fun a ha => ?_) (fun a ha => ?_)
  · have h0 : 0 ≤ s a := le_of_not_gt fun hlt =>
      absurd (hs'0.trans_eq (ite_eq_left hlt)) (by norm_num)
    have hpeq : p a = qip3FpPrecision (Fin (compressedDimV (O.messages a) (O.dimV a) (O.dimM a)))
        (Fin (compressedDimM (O.messages a) (O.dimV a) (O.dimM a))) 1 (s' a) :=
      congrArg (qip3FpPrecision _ _ 1) (by simp only [s', sCl, not_lt.mpr h0, ↓reduceIte])
    exact hpeq ▸ compressToThreeOracle_approximates O p hp hp_poly (hm a) (hrep a h0)
  · obtain ⟨_, hcomp, _⟩ := kitaevWatrous_m_to_three (V a) (hm a)
    have hv := (qipUnitaryValue_compressToThreeVerifierFin (V a) (hm a)).trans (hcomp (hyes a ha))
    exact le_of_eq (Rat.cast_one.trans hv.symm)
  · have h0 : 0 ≤ s a := le_of_not_gt fun hlt =>
      absurd (hno a ha) (not_le.mpr <|
        (show (s a : ℝ) < 0 by exact_mod_cast hlt).trans_le (qipUnitaryValue_nonneg (V a)))
    obtain ⟨_, _, hsnd⟩ := kitaevWatrous_m_to_three (V a) (hm a)
    refine (qipUnitaryValue_compressToThreeVerifierFin (V a) (hm a)).le.trans
      ((hsnd (hno a ha)).trans_eq ?_)
    simp only [s', sRaw, not_lt.mpr h0, ↓reduceIte, Rat.cast_sub, Rat.cast_one, Rat.cast_div,
      Rat.cast_pow, Rat.cast_natCast]

end Containment

/-! ### Inline Non-Vacuity and Boundary Witnesses -/

private noncomputable def witnessHadamard : _root_.Matrix.unitaryGroup (Fin 2) ℂ :=
  reindexUnitary finTwoEquiv.symm ⟨Gate.hadamardMatrix, Gate.hadamardMatrix_mem_unitaryGroup⟩

private noncomputable def witnessVerifier (w : List Bool) :
    QIPVerifier (w.length + 1) (Fin 2) (Fin 1) where
  v0 := 0
  m0 := 0
  acc := {0}
  step t :=
    if t.val = 0 then (if w.headD false then 1 else kronUnitary witnessHadamard 1) else 1

private def witnessOracle : QIPMultiRoundOracle encBits where
  messages w := w.length + 1
  dimV _ := 2
  dimM _ := 1
  v0 _ := 0
  m0 _ := 0
  v0_lt _ := by decide
  m0_lt _ := by decide
  acc _ v := decide (v = 0)
  step w q :=
    if !w.headD false && decide (q.stepIdx = 0) then
      ⟨if decide (q.rowV = 1) && decide (q.colV = 1) then -1 else 1, 1⟩
    else ⟨if q.rowV = q.colV then 1 else 0, 0⟩
  computableInPolySpace_messages := .of_polyTime (ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.encoding_length encBits)) (.const 1))
  computableInPolySpace_dimV := .of_polyTime (.const 2)
  computableInPolySpace_dimM := .of_polyTime (.const 1)
  computableInPolySpace_v0 := .of_polyTime (.const 0)
  computableInPolySpace_m0 := .of_polyTime (.const 0)
  computableInPolySpace_acc := .of_polyTime
    (ComputableInPolyTime.decide_eq' (.snd encBits encNat) (.const 0))
  computableInPolySpace_step := .of_polyTime <| by
    have hhd := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
      (ComputableInPolyTime.fst encBits encQIPEntryQuery)
    have hq := ComputableInPolyTime.snd encBits encQIPEntryQuery
    have hr := encQIPEntryQuery_rowV_polyTime hq
    have hc := encQIPEntryQuery_colV_polyTime hq
    have hcond := ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_not.comp hhd)
      (ComputableInPolyTime.decide_eq' (encQIPEntryQuery_stepIdx_polyTime hq) (.const 0))
    have hhad := encQIPSqrt2Entry_mk_polyTime
      ((ComputableInPolyTime.bool_and' (ComputableInPolyTime.decide_eq' hr (.const 1))
        (ComputableInPolyTime.decide_eq' hc (.const 1))).ite' (.const (-1)) (.const 1))
      (.const 1)
    have hid := encQIPSqrt2Entry_mk_polyTime
      ((ComputableInPolyTime.decide_eq' hr hc).ite_decide (.const 1) (.const 0)) (.const 0)
    exact hcond.ite' hhad hid

private theorem witnessOracle_represents (w : List Bool) :
    witnessOracle.Represents w (witnessVerifier w) := by
  have hf0 : finTwoEquiv 0 = false := by decide
  have hf1 : finTwoEquiv 1 = true := by decide
  refine ⟨rfl, rfl, fun v => by fin_cases v <;> rfl, ?_⟩
  intro (t : Fin ((w.length + 1) / 2 + 1)) (r : Fin 2 × Fin 1) (c : Fin 2 × Fin 1)
  rcases r with ⟨rv, rm⟩
  rcases c with ⟨cv, cm⟩
  obtain rfl : rm = 0 := Subsingleton.elim _ _
  obtain rfl : cm = 0 := Subsingleton.elim _ _
  dsimp only [witnessOracle, witnessVerifier]
  by_cases ht : t.val = 0 <;> cases hhd : w.headD false <;>
    fin_cases rv <;> fin_cases cv <;>
    simp [witnessHadamard, ht, hf0, hf1, QIPSqrt2Entry.toComplex, Gate.hadamardMatrix,
      reindexUnitary_coe, kronUnitary_coe, div_eq_mul_inv]

private theorem witnessVerifier_acceptProb_keep (w : List Bool) {PReg : Type}
    [Fintype PReg] [DecidableEq PReg] (P : UnitaryProver (witnessVerifier w) PReg)
    (t : ℕ) (ht : t ≤ (w.length + 1) / 2) :
    acceptProbVec (witnessVerifier w).acc (P.stateAfter t ht) =
      acceptProbVec (witnessVerifier w).acc (P.stateAfter 0 (Nat.zero_le _)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    conv_lhs => rw [UnitaryProver.stateAfter]
    rw [show (witnessVerifier w).step ⟨t + 1, Nat.lt_succ_of_le ht⟩ = 1 by simp [witnessVerifier],
      unitaryLeft_one, unitaryEquiv_one, acceptProbVec_unitaryRight,
      ih (Nat.le_of_succ_le ht)]

/-- Non-trivial witness across unbounded input lengths `w : List Bool` with growing message count
`w.length + 1` (covering `m = 1, 2, 3, 4, 6, …`), an interior rational soundness threshold
`s = 1 / 2`, and a Hadamard step carrying odd exponent `sqrt2Exp = 1` on `no`-instances. -/
private example :
    PromiseProblem.ofSet {w : List Bool | w.headD false = true} ∈
      promiseClass (PSPACE encBits) := by
  have hf0 : finTwoEquiv 0 = false := by decide
  have hinit1 (w : List Bool) {PReg : Type} [Fintype PReg] [DecidableEq PReg]
      (P : UnitaryProver (witnessVerifier w) PReg) (mm : Fin 1) (p : PReg) :
      P.initVec.ofLp ((1, mm), p) = 0 := by
    unfold UnitaryProver.initVec
    split_ifs <;> simp [witnessVerifier, reindexVec_apply, prodState_apply, ket_apply]
  refine mem_promiseClass_PSPACE_of_qipMultiRoundOracle witnessOracle (fun _ => Nat.succ_pos _)
    ((PolyBounded.self.add (.const 1)).mono fun _ => le_rfl)
    witnessVerifier (s := fun _ => 1 / 2) (.of_polyTime (.const (1 / 2 : ℚ)))
    (fun _ => by norm_num) (.const _) (fun w _ => witnessOracle_represents w)
    (fun w hw => ?_) (fun w hw => ?_)
  · have hhd : w.headD false = true := hw
    refine le_antisymm (qipUnitaryValue_le_one _) ?_
    let P := trivialUnitaryProver (witnessVerifier w)
    refine le_trans (le_of_eq ?_) (acceptProb_le_qipUnitaryValue _ P)
    unfold UnitaryProver.acceptProb UnitaryProver.finalState
    rw [witnessVerifier_acceptProb_keep w P, UnitaryProver.stateAfter,
      show (witnessVerifier w).step ⟨0, Nat.succ_pos _⟩ = 1 by
        simp only [witnessVerifier, ↓reduceIte, hhd], unitaryLeft_one, unitaryEquiv_one]
    have hsum : acceptProbVec (witnessVerifier w).acc P.initVec =
        measureProb P.initVec Finset.univ := by
      unfold acceptProbVec measureProb
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ⟨⟨v, mm⟩, p⟩ _ => ?_
      fin_cases v
      · simp [witnessVerifier]
      · have h1 : P.initVec.ofLp ((⟨1, by decide⟩, mm), p) = 0 := hinit1 w P mm p
        dsimp only
        rw [h1]
        simp [witnessVerifier]
    rw [hsum, measureProb_univ, P.norm_initVec, one_pow]
  · have hhd : w.headD false = false := Bool.eq_false_iff.mpr hw
    refine (qipUnitaryValue_le_iff (witnessVerifier w)).mpr fun d P => ?_
    unfold UnitaryProver.acceptProb UnitaryProver.finalState
    rw [witnessVerifier_acceptProb_keep w P, UnitaryProver.stateAfter,
      show (witnessVerifier w).step ⟨0, Nat.succ_pos _⟩ = kronUnitary witnessHadamard 1 by
        simp only [witnessVerifier, ↓reduceIte, hhd, Bool.false_eq_true]]
    have hhalf : acceptProbVec (witnessVerifier w).acc
        (unitaryEquiv (unitaryLeft (kronUnitary witnessHadamard 1)) P.initVec) =
        (1 / 2 : ℝ) * acceptProbVec (witnessVerifier w).acc P.initVec := by
      unfold acceptProbVec measureProb
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ⟨⟨v, mm⟩, p⟩ hx => ?_
      obtain rfl : v = 0 := by simpa [witnessVerifier] using hx
      obtain rfl : mm = 0 := Subsingleton.elim _ _
      have hcoord : (unitaryEquiv (unitaryLeft (kronUnitary witnessHadamard 1)) P.initVec).ofLp
          ((0, 0), p) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * P.initVec.ofLp ((0, 0), p) := by
        simp [unitaryEquiv_apply, _root_.Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          unitaryLeft_apply, kronUnitary_coe, witnessHadamard, reindexUnitary_coe,
          Gate.hadamardMatrix, hf0, Fin.sum_univ_two, hinit1 w P 0 p]
      rw [hcoord, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), inv_pow, Real.sq_sqrt zero_le_two, one_div]
    rw [hhalf, show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num]
    linarith [acceptProbVec_le_one (witnessVerifier w).acc P.norm_initVec]

/-- Out-of-range `s < 0` boundary: `mem_promiseClass_PSPACE_of_qipMultiRoundOracle` does not require
`hrep` when `s a < 0`, so an all-zero (non-representing) oracle suffices. -/
private example :
    PromiseProblem.ofSet (Set.univ : Set Bool) ∈ promiseClass (PSPACE encBool) := by
  let V : QIPVerifier 1 (Fin 1) (Fin 1) :=
    { v0 := 0, m0 := 0, acc := {0}, step := fun _ => 1 }
  let zeroO : QIPMultiRoundOracle encBool :=
    { messages := fun _ => 1, dimV := fun _ => 1, dimM := fun _ => 1
      v0 := fun _ => 0, m0 := fun _ => 0
      v0_lt := fun _ => Nat.zero_lt_one, m0_lt := fun _ => Nat.zero_lt_one
      acc := fun _ _ => false, step := fun _ _ => ⟨0, 0⟩
      computableInPolySpace_messages := .of_polyTime (.const 1)
      computableInPolySpace_dimV := .of_polyTime (.const 1)
      computableInPolySpace_dimM := .of_polyTime (.const 1)
      computableInPolySpace_v0 := .of_polyTime (.const 0)
      computableInPolySpace_m0 := .of_polyTime (.const 0)
      computableInPolySpace_acc := .of_polyTime (.const false)
      computableInPolySpace_step := .of_polyTime (.const (QIPSqrt2Entry.mk 0 0)) }
  refine mem_promiseClass_PSPACE_of_qipMultiRoundOracle zeroO (fun _ => le_rfl) (.const 1)
    (fun _ => V) (s := fun _ => -1) (.of_polyTime (.const (-1 : ℚ))) (fun _ => by norm_num)
    (.const _) (fun _ h0 => by norm_num at h0) (fun _ _ => ?_) (fun _ hno => absurd trivial hno)
  refine le_antisymm (qipUnitaryValue_le_one V) ?_
  let P := trivialUnitaryProver V
  refine le_trans (le_of_eq ?_) (acceptProb_le_qipUnitaryValue V P)
  have hall : (Finset.univ : Finset ((Fin 1 × Fin 1) × Fin 1)).filter
      (fun ⟨⟨v, _⟩, _⟩ => v ∈ V.acc) = Finset.univ := by
    ext ⟨⟨v, _⟩, _⟩
    simp [V, Subsingleton.elim v 0]
  unfold UnitaryProver.acceptProb UnitaryProver.finalState acceptProbVec
  rw [hall, measureProb_univ, P.norm_stateAfter, one_pow]

end Cslib.Complexity
