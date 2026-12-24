/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP
public import CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU.Space
public import CslibFrontier.Computability.Complexity.Classes.QIP.UniformBridge
public import CslibFrontier.Foundations.Data.BitString.Counter
public import CslibFrontier.Foundations.Data.BitString.List.Binary

import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.PathSum
import CslibFrontier.Computability.Complexity.Classes.BQP.Counting
import CslibFrontier.Computability.Complexity.Classes.QIP.Parallelization.Internal.PadToThree
import CslibFrontier.Computability.Complexity.Classes.QIP.Parallelization.Internal.UnitaryHelpers
import CslibFrontier.Computability.Complexity.Classes.QIP.PerfectCompleteness
import CslibFrontier.Computability.Complexity.Classes.SharpP.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.GaussianInt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial-Space Entry Oracle for Uniform `QIP(3)` Verifiers

This module instantiates `Cslib.Quantum.QIP3PolySpaceOracle`
(`CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU.Space`) for uniform quantum
interactive proof verifiers (`Cslib.Quantum.UniformInteractiveVerifier`) and composes it with
`Cslib.Complexity.mem_promiseClass_PSPACE_of_qip3Oracle` to prove that every promise problem or
language decided by a uniform verifier exchanging at most `3` messages — with polynomial-space
computable rational thresholds `c, s` separated by an inverse-polynomial gap — lies in `PSPACE`.

Each verifier turn is a list of `Cslib.Quantum.PhaseGateCode` gates (Hadamard, NOT, CNOT, Toffoli,
and `S`, `Λ(S)` with their inverses). Rather than building a separate Feynman-path evaluator, we
reuse:
1. Aharonov's real simulation `Cslib.Quantum.PhaseGateCode.toRealCodes` ([Aharonov2003]), which
   expresses the real and imaginary parts of every matrix entry as amplitudes of a Hadamard–Toffoli
   circuit on one extra qubit;
2. the path-sum identity `Cslib.Quantum.run_ofCodes_apply`, `Cslib.Complexity.pathGap_mem_GapP`
   ([FortnowRogers1999]), and `Cslib.Complexity.GapP.computableInPolySpace`, giving the exact
   integer numerator `g` of `g / √(2 ^ h)` in deterministic polynomial space;
3. exact integer square root (`Turing.MultiTapeTM.ComputableInPolyTime.binary_sqrt'`) to compute
   `⌊g * 2 ^ p / √(2 ^ h)⌋` for both even and odd `h`, matching
   `Cslib.Matrix.GaussianDyadic.fpRoundMatrix` and `Cslib.Quantum.QIP3FixedPointInput.ofVerifier`
   entry-for-entry;
4. the exact value-preserving `0`-to-`2` and `2`-to-`3` message paddings (plus dropping an empty
   initial verifier turn for prover-first `3`-message protocols) and `QIPVerifier.reindex` along
   least-significant-bit-first `Cslib.BitString.equivFin`, composed with the fixed-point MMWU solver
   ([AroraHazanKale2012], [KitaevWatrous2000], [Watrous2008], [Watrous2018]).

## Scope

This is an unregistered intermediate step toward `QIP = PSPACE` (`ROADMAP.md`, following the
Jain–Ji–Upadhyay–Watrous `QIP(3) ⊆ PSPACE` step). It defines bounded-message classes
`Cslib.Complexity.PromiseQIPMessages` and `Cslib.Complexity.QIPMessages` (leaving the unbounded
polynomial-round `Cslib.Complexity.PromiseQIP` and `Cslib.Complexity.QIP` in
`CslibFrontier.Computability.Complexity.Classes.QIP` untouched) and proves `QIP(3) ⊆ PSPACE` for
both promise problems and languages. Following
`CslibFrontier.Computability.Circuit.Quantum.Interactive`, a prover-first (odd-message) protocol is
encoded by an empty initial verifier turn `[]`; `messageCount` counts `[]` as `0`, `[[]]` as `1`,
`[g₀]` (`g₀ ≠ []`) as `2`, and `[[], g₁]` as `3`. Uniform `QIP(m) = QIP(3)` round reduction and
gate compilation (and hence full `Cslib.Complexity.QIP ⊆ Cslib.Complexity.PSPACE`) are outside the
scope of this module.

## Main definitions

* `Cslib.Quantum.PhaseGateCode.fpRoundEntry`: computable exact `p`-bit Gaussian-dyadic rounding of a
  single matrix entry of `Circuit.ofPhaseCodes m gs`.
* `Cslib.Quantum.UniformInteractiveVerifier.messageCount`: message count of a uniform verifier at
  input length `n` under the empty-initial-turn convention for prover-first protocols.
* `Cslib.Quantum.UniformInteractiveVerifier.qip3PrivateWidth`,
  `Cslib.Quantum.UniformInteractiveVerifier.toQIP3Verifier`: private-register qubit width and
  `Fin`-indexed `QIPVerifier 3` compilation of a uniform verifier on input `x`.
* `Cslib.Quantum.UniformInteractiveVerifier.toQIP3Oracle`: polynomial-space `QIP3PolySpaceOracle`
  computing `QIP3FixedPointInput.ofVerifier (V.toQIP3Verifier (enc a)) (p a)` at any
  polynomial-space, polynomially bounded precision `p`.
* `Cslib.Complexity.PromiseQIPMessages`, `Cslib.Complexity.QIPMessages`: promise and language
  classes of uniform quantum interactive proofs exchanging at most `m` messages.

## Main results

* `Cslib.Quantum.PhaseGateCode.fpRoundEntry_eq_fpRoundMatrix`: exact equality of `fpRoundEntry` with
  `fpRoundMatrix` on well-formed `PhaseGateCode` lists.
* `Cslib.Quantum.PhaseGateCode.computableInPolySpace_fpRoundEntry`: polynomial-space computability
  of `fpRoundEntry` for polynomially bounded binary precision `p`.
* `Cslib.Quantum.UniformInteractiveVerifier.qipUnitaryValue_toQIP3Verifier`: `toQIP3Verifier`
  preserves `qipUnitaryValue (V.toQIPVerifier x)` whenever `V.messageCount x.length ≤ 3`.
* `Cslib.Quantum.UniformInteractiveVerifier.toQIP3Oracle_toInput`,
  `Cslib.Quantum.UniformInteractiveVerifier.toQIP3Oracle_approximates`: `toQIP3Oracle` represents
  `QIP3FixedPointInput.ofVerifier` exactly and satisfies `QIP3FixedPointInput.Approximates`.
* `Cslib.Complexity.mem_promiseClass_PSPACE_of_uniformQIP3`,
  `Cslib.Complexity.mem_PSPACE_of_uniformQIP3`: `PSPACE` containment for uniform verifiers with at
  most `3` messages and polynomial-space rational thresholds `c, s` with inverse-polynomial gap.
* `Cslib.Complexity.PromiseQIPMessages_three_subset_promiseClass_PSPACE`,
  `Cslib.Complexity.QIPMessages_three_subset_PSPACE`: `PromiseQIP(3) ⊆ promiseClass (PSPACE enc)`
  and `QIP(3) ⊆ PSPACE enc`.

## References

* [D. Aharonov, *A Simple Proof that Toffoli and Hadamard are Quantum Universal*][Aharonov2003]
* [S. Arora, E. Hazan, S. Kale, *The Multiplicative Weights Update Method: a Meta-Algorithm and
  Applications*][AroraHazanKale2012]
* [L. Fortnow, J. Rogers, *Complexity Limitations on Quantum Computation*][FortnowRogers1999]
* [A. Kitaev, J. Watrous, *Parallelization, Amplification, and Exponential Time Simulation of
  Quantum Interactive Proof Systems*][KitaevWatrous2000]
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008]
* [J. Watrous, *The Theory of Quantum Information*][Watrous2018]
-/

public section

namespace Cslib.Quantum

open Finset _root_.Matrix Turing.MultiTapeTM
open Cslib.Matrix.GaussianDyadic
open Cslib.Quantum.Parallelization.Internal

/-! ### Exact `p`-bit rounded matrix entries of `PhaseGateCode` circuits -/

/-- Exact integer floor of `g * scale / √den` for `0 < den`, computed via `Nat.sqrt`. -/
private def floorScaledDivSqrt (g : ℤ) (scale den : ℕ) : ℤ :=
  let num := g.natAbs * scale
  let q := Nat.sqrt (num * num / den)
  if g < 0 then
    if q * q * den = num * num then -(q : ℤ) else -((q + 1 : ℕ) : ℤ)
  else
    (q : ℤ)

private theorem floorScaledDivSqrt_eq_floor (g : ℤ) (scale : ℕ) {den : ℕ} (hden : 0 < den) :
    floorScaledDivSqrt g scale den = ⌊(g : ℝ) * (scale : ℝ) / Real.sqrt (den : ℝ)⌋ := by
  set num := g.natAbs * scale
  set q := Nat.sqrt (num * num / den)
  set r := Real.sqrt (den : ℝ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hden)
  have hr_sq : r * r = (den : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg den)
  have hq_le_nat : q * q * den ≤ num * num :=
    (Nat.le_div_iff_mul_le hden).mp (Nat.sqrt_le (num * num / den))
  have hq_lt_nat : num * num < (q + 1) * (q + 1) * den :=
    (Nat.div_lt_iff_lt_mul hden).mp (Nat.lt_succ_sqrt (num * num / den))
  have hmul_sq (t : ℝ) : (t * r) ^ 2 = t * t * (den : ℝ) := by
    rw [← hr_sq]
    ring
  have hq_le : (q : ℝ) ≤ (num : ℝ) / r := by
    rw [le_div_iff₀ hr_pos, ← sq_le_sq₀ (by positivity) (by positivity), hmul_sq, sq]
    exact_mod_cast hq_le_nat
  have hq_lt : (num : ℝ) / r < (q : ℝ) + 1 := by
    rw [div_lt_iff₀ hr_pos, ← sq_lt_sq₀ (by positivity) (by positivity), hmul_sq, sq]
    exact_mod_cast hq_lt_nat
  have hnum_cast : (num : ℝ) = (g.natAbs : ℝ) * (scale : ℝ) := by
    simp [num, Nat.cast_mul]
  symm
  rw [Int.floor_eq_iff]
  dsimp only [floorScaledDivSqrt]
  by_cases hg : g < 0
  · have hgc : (g : ℝ) = -(g.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (Int.cast_lt_zero.mpr hg), neg_neg]
    have hval : (g : ℝ) * (scale : ℝ) / r = -((num : ℝ) / r) := by
      rw [hgc, hnum_cast, neg_mul, neg_div]
    rw [ite_eq_left hg, hval]
    by_cases heq : q * q * den = num * num
    · have hqr : (q : ℝ) = (num : ℝ) / r := by
        rw [eq_div_iff hr_pos.ne', ← sq_eq_sq₀ (by positivity) (by positivity), hmul_sq, sq]
        exact_mod_cast heq
      rw [ite_eq_left heq]
      constructor <;> cast_linarith
    · have hqr : (q : ℝ) < (num : ℝ) / r := by
        rw [lt_div_iff₀ hr_pos, ← sq_lt_sq₀ (by positivity) (by positivity), hmul_sq, sq]
        exact_mod_cast lt_of_le_of_ne hq_le_nat heq
      rw [ite_eq_right heq]
      constructor <;> cast_linarith
  · have hgc : (g : ℝ) = (g.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast not_lt.mp hg)]
    rw [ite_eq_right hg, hgc, ← hnum_cast]
    push_cast
    exact ⟨hq_le, hq_lt⟩

private theorem computableInPolyTime_floorScaledDivSqrt :
    ComputableInPolyTime (fun t : ℤ × ℕ × ℕ => floorScaledDivSqrt t.1 t.2.1 t.2.2)
      (encProd encIntBin (encProd encNat encNat)) encIntBin := by
  let encIn := encProd encIntBin (encProd encNat encNat)
  have hnumSq : ComputableInPolyTime
      (fun t : ℤ × ℕ × ℕ => t.1.natAbs * t.2.1 * (t.1.natAbs * t.2.1)) encIn encNat := by
    polytime
  have hq : ComputableInPolyTime
      (fun t : ℤ × ℕ × ℕ => Nat.sqrt (t.1.natAbs * t.2.1 * (t.1.natAbs * t.2.1) / t.2.2))
      encIn encNat :=
    ComputableInPolyTime.binary_sqrt' (by polytime)
  have hqSqDen : ComputableInPolyTime
      (fun t : ℤ × ℕ × ℕ =>
        Nat.sqrt (t.1.natAbs * t.2.1 * (t.1.natAbs * t.2.1) / t.2.2) *
          Nat.sqrt (t.1.natAbs * t.2.1 * (t.1.natAbs * t.2.1) / t.2.2) * t.2.2)
      encIn encNat := by
    polytime
  have hqInt := ComputableInPolyTime.intBin_natCast.comp hq
  have hq1Int := ComputableInPolyTime.intBin_natCast.comp
    (ComputableInPolyTime.binary_add' hq (.const 1))
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.intBin_isNeg.comp (by polytime))
    (ComputableInPolyTime.ite_decide (ComputableInPolyTime.decide_eq' hqSqDen hnumSq)
      (ComputableInPolyTime.intBin_neg.comp hqInt)
      (ComputableInPolyTime.intBin_neg.comp hq1Int))
    hqInt

/-- Computable exact `p`-bit Gaussian-dyadic rounding of the `(row, col)` entry of
`Circuit.ofPhaseCodes m gs`, obtained by applying `PhaseGateCode.toRealCodes` on encoding qubit `m`
and rounding the resulting `pathGap / √(2 ^ h)` real and imaginary parts via `Nat.sqrt`.

For well-formed `gs` and `m`-bit `row`, `col`, this equals `fpRoundMatrix` exactly
(`PhaseGateCode.fpRoundEntry_eq_fpRoundMatrix`). -/
def PhaseGateCode.fpRoundEntry (m : ℕ) (gs : List PhaseGateCode) (p : ℕ)
    (row col : List Bool) : GaussianInt :=
  let rgs := PhaseGateCode.toRealCodes m gs
  let scale := 2 ^ p
  let den := 2 ^ hadamardCount rgs
  ⟨floorScaledDivSqrt (pathGap rgs (col ++ [false]) (row ++ [false])) scale den,
   floorScaledDivSqrt (pathGap rgs (col ++ [false]) (row ++ [true])) scale den⟩

private theorem ofFn_snoc {m : ℕ} (x : Fin m → Bool) (b : Bool) :
    List.ofFn (Fin.snoc x b) = List.ofFn x ++ [b] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- **Exactness of `PhaseGateCode.fpRoundEntry`**: for well-formed phase-gate codes on `m` qubits,
`fpRoundEntry` computes the exact `fpRoundMatrix p` entry of `Circuit.ofPhaseCodes m gs`. -/
theorem PhaseGateCode.fpRoundEntry_eq_fpRoundMatrix {m : ℕ} {gs : List PhaseGateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed m) (p : ℕ) (row col : Fin m → Bool) :
    PhaseGateCode.fpRoundEntry m gs p (List.ofFn row) (List.ofFn col) =
      fpRoundMatrix p ((Circuit.ofPhaseCodes m gs).matrix : Matrix _ _ ℂ) row col := by
  set rgs := PhaseGateCode.toRealCodes m gs
  set z : ℂ := ((Circuit.ofPhaseCodes m gs).matrix : Matrix _ _ ℂ) row col
  have hpart (b : Bool) :
      (if b then z.im else z.re) * (2 : ℝ) ^ p =
        (pathGap rgs (List.ofFn col ++ [false]) (List.ofFn row ++ [b]) : ℝ) *
          ((2 ^ p : ℕ) : ℝ) / Real.sqrt ((2 ^ hadamardCount rgs : ℕ) : ℝ) := by
    have hsim := congrArg (fun ψ : Qubits (m + 1) => ψ.ofLp (Fin.snoc row b))
      ((PhaseGateCode.realSimulates_toRealCodes hgs).run_snoc_false col)
    have hcol_eq : ((Circuit.ofPhaseCodes m gs).run col).ofLp row = z :=
      Circuit.eval_ket_apply _ col row
    rw [realEncode_apply_snoc, hcol_eq] at hsim
    have hrun := run_ofCodes_apply rgs (PhaseGateCode.wellFormed_toRealCodes hgs)
      (Fin.snoc col false) (Fin.snoc row b)
    rw [ofFn_snoc, ofFn_snoc] at hrun
    have hre := congrArg Complex.re (hsim.symm.trans hrun)
    have hlhs : (if b then (z.im : ℂ) else (z.re : ℂ)).re = if b then z.im else z.re := by
      cases b <;> simp
    have hrhs :
        ((pathGap rgs (List.ofFn col ++ [false]) (List.ofFn row ++ [b]) : ℂ) *
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ hadamardCount rgs).re =
        (pathGap rgs (List.ofFn col ++ [false]) (List.ofFn row ++ [b]) : ℝ) *
          (Real.sqrt 2)⁻¹ ^ hadamardCount rgs := by
      rw [← Complex.ofReal_intCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hlhs, hrhs] at hre
    have hsqrt : Real.sqrt ((2 ^ hadamardCount rgs : ℕ) : ℝ) =
        Real.sqrt 2 ^ hadamardCount rgs :=
      (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr <| by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num), Nat.cast_pow, Nat.cast_ofNat]
    rw [hre, hsqrt, Nat.cast_pow, Nat.cast_ofNat, inv_pow, div_eq_mul_inv]
    ring
  have hre := hpart false
  have him := hpart true
  simp only [Bool.false_eq_true, ↓reduceIte] at hre him
  simp only [PhaseGateCode.fpRoundEntry, fpRoundMatrix, Matrix.map_apply,
    floorScaledDivSqrt_eq_floor _ _ (Nat.two_pow_pos _), ← hre, ← him, rgs, z]

/-- **Polynomial-space computability of `PhaseGateCode.fpRoundEntry`**: when the unary width `m`,
gate list `gs`, binary precision `p`, and basis words `row`, `col` are computable in polynomial
space and `p` is polynomially bounded in the encoded input length, `fpRoundEntry` is computable in
polynomial space. -/
theorem PhaseGateCode.computableInPolySpace_fpRoundEntry {α : Type} {enc : α ↪ List Bool}
    {m p : α → ℕ} {gs : α → List PhaseGateCode} {row col : α → List Bool}
    (hm : ComputableInPolySpace m enc encUnary)
    (hgs : ComputableInPolySpace gs enc (encList encPhaseGateCode))
    (hp : ComputableInPolySpace p enc encNat)
    (hp_bd : PolyBounded (fun a => (enc a).length) p)
    (hrow : ComputableInPolySpace row enc encBits)
    (hcol : ComputableInPolySpace col enc encBits) :
    ComputableInPolySpace
      (fun a => PhaseGateCode.fpRoundEntry (m a) (gs a) (p a) (row a) (col a))
      enc encGaussianInt := by
  have hrgs : ComputableInPolySpace (fun a => PhaseGateCode.toRealCodes (m a) (gs a))
      enc (encList encGateCode) :=
    (ComputableInPolySpace.of_polyTime
      (PhaseGateCode.computableInPolyTime_toRealCodes (.fst _ _) (.snd _ _))).comp (hm.prod hgs)
  have hscale : ComputableInPolySpace (fun a => 2 ^ p a) enc encNat := hp.twoPow hp_bd
  have hdenPT : ComputableInPolyTime (fun l : List GateCode => 2 ^ hadamardCount l)
      (encList encGateCode) encNat := by
    simp only [hadamardCount_eq_countP]
    polytime
  have hden := (ComputableInPolySpace.of_polyTime hdenPT).comp hrgs
  have hsnoc (b : Bool) : ComputableInPolySpace (fun w : List Bool => w ++ [b]) encBits encBits :=
    .of_polyTime (by polytime)
  have hgap : ComputableInPolySpace
      (fun t : List GateCode × List Bool × List Bool => pathGap t.1 t.2.1 t.2.2)
      (encProd (encList encGateCode) (encProd encBits encBits)) encIntBin :=
    Cslib.Complexity.GapP.computableInPolySpace
      (Cslib.Complexity.pathGap_mem_GapP (by polytime) (by polytime) (by polytime))
  have hcolF := (hsnoc false).comp hcol
  have hfloor := ComputableInPolySpace.of_polyTime computableInPolyTime_floorScaledDivSqrt
  have hcoord (b : Bool) :=
    hfloor.comp ((hgap.comp (hrgs.prod (hcolF.prod ((hsnoc b).comp hrow)))).prod (hscale.prod hden))
  have hmk : ComputableInPolySpace (fun z : ℤ × ℤ => (⟨z.1, z.2⟩ : GaussianInt))
      (encProd encIntBin encIntBin) encGaussianInt :=
    .of_polyTime (by polytime)
  exact (hmk.comp ((hcoord false).prod (hcoord true))).congr fun _ => rfl

/-! ### Message count and `QIPVerifier 3` compilation for at most `3` messages -/

/-- Drop the initial verifier step of a `4`-message verifier to obtain a `3`-message verifier. -/
private noncomputable def dropInitStep {VReg MReg : Type*}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 4 VReg MReg) : QIPVerifier 3 VReg MReg where
  v0 := V.v0
  m0 := V.m0
  acc := V.acc
  step t := V.step ⟨t.val + 1, by omega⟩

private theorem acceptProb_dropInitStep {VReg MReg PReg : Type*}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    [Fintype PReg] [DecidableEq PReg]
    (V : QIPVerifier 4 VReg MReg) (h0 : V.step ⟨0, by decide⟩ = 1)
    (Q : UnitaryProver (dropInitStep V) PReg) (P : UnitaryProver V PReg)
    (hinit : unitaryEquiv (P.turn ⟨0, by decide⟩) (ket (V.m0, P.p0)) = Q.initState)
    (hturn : P.turn ⟨1, by decide⟩ = Q.turn ⟨0, by decide⟩) :
    Q.acceptProb = P.acceptProb := by
  have hket :
      (reindexVec (Equiv.prodAssoc VReg MReg PReg).symm).symm (ket ((V.v0, V.m0), P.p0)) =
        prodState (ket V.v0) (ket (V.m0, P.p0)) := by
    apply (reindexVec (Equiv.prodAssoc VReg MReg PReg).symm).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext ⟨⟨v, k⟩, q⟩
    simp only [reindexVec_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, prodState_apply, ket_apply,
      Prod.mk.injEq]
    by_cases hv : v = V.v0 <;> by_cases hk : k = V.m0 <;> by_cases hq : q = P.p0 <;>
      simp [hv, hk, hq]
  have hprep :
      unitaryEquiv (unitaryRight (ι := VReg) (P.turn ⟨0, by decide⟩))
          (P.stateAfter 0 (Nat.zero_le _)) = Q.initVec := by
    rw [UnitaryProver.stateAfter, h0, unitaryLeft_one, unitaryEquiv_one]
    simp only [UnitaryProver.initVec, show (4 : ℕ) % 2 ≠ 1 by decide,
      show (3 : ℕ) % 2 = 1 by decide, ↓reduceIte, dropInitStep, unitaryRight,
      unitaryEquiv_reindexUnitary, hket, unitaryEquiv_kronUnitary_prodState, unitaryEquiv_one,
      hinit]
  have hs1 : P.stateAfter 1 (by decide) = Q.stateAfter 0 (Nat.zero_le _) := by
    change P.stateAfter (0 + 1) (by decide) = _
    conv_lhs => rw [UnitaryProver.stateAfter]
    rw [hprep, UnitaryProver.stateAfter]
    rfl
  have hs2 : P.finalState = Q.finalState := by
    change P.stateAfter (1 + 1) le_rfl = Q.stateAfter (0 + 1) le_rfl
    conv_lhs => rw [UnitaryProver.stateAfter]
    rw [hs1, hturn, UnitaryProver.stateAfter]
    rfl
  unfold UnitaryProver.acceptProb
  rw [hs2]
  rfl

private theorem qipUnitaryValue_dropInitStep {VReg MReg : Type*}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (V : QIPVerifier 4 VReg MReg) (h0 : V.step ⟨0, by decide⟩ = 1) :
    qipUnitaryValue (dropInitStep V) = qipUnitaryValue V := by
  refine le_antisymm ((qipUnitaryValue_le_iff _).mpr fun d Q => ?_)
    ((qipUnitaryValue_le_iff _).mpr fun d P => ?_)
  · obtain ⟨U0, hU0⟩ := exists_unitary_ket_eq (V.m0, Q.p0) Q.norm_initState
    let P : UnitaryProver V (Fin (d + 1)) :=
      ⟨Q.p0, Q.initState, Q.norm_initState,
        fun t => if t.val = 0 then U0 else Q.turn ⟨0, by decide⟩⟩
    exact (acceptProb_dropInitStep V h0 Q P hU0 rfl) ▸ acceptProb_le_qipUnitaryValue V P
  · let Q : UnitaryProver (dropInitStep V) (Fin (d + 1)) :=
      ⟨P.p0, unitaryEquiv (P.turn ⟨0, by decide⟩) (ket (V.m0, P.p0)),
        by rw [LinearIsometryEquiv.norm_map, norm_ket], fun _ => P.turn ⟨1, by decide⟩⟩
    exact (acceptProb_dropInitStep V h0 Q P rfl rfl).symm ▸ acceptProb_le_qipUnitaryValue _ Q

private theorem qipUnitaryValue_eq_of_fields {m₁ m₂ : ℕ} {VReg MReg : Type*}
    [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (hm : m₁ = m₂) (V₁ : QIPVerifier m₁ VReg MReg) (V₂ : QIPVerifier m₂ VReg MReg)
    (hv0 : V₁.v0 = V₂.v0) (hm0 : V₁.m0 = V₂.m0) (hacc : V₁.acc = V₂.acc)
    (hstep : ∀ (i : ℕ) (h₁ : i < m₁ / 2 + 1) (h₂ : i < m₂ / 2 + 1),
      V₁.step ⟨i, h₁⟩ = V₂.step ⟨i, h₂⟩) :
    qipUnitaryValue V₁ = qipUnitaryValue V₂ := by
  subst hm
  congr 1
  rcases V₁ with ⟨v₁, k₁, a₁, s₁⟩
  rcases V₂ with ⟨v₂, k₂, a₂, s₂⟩
  dsimp only at hv0 hm0 hacc hstep
  subst hv0 hm0 hacc
  congr 1
  exact funext fun ⟨i, hi⟩ => hstep i hi hi

private noncomputable def turnUnitary (v w : ℕ) (gs : List PhaseGateCode) :
    unitaryGroup ((Fin v → Bool) × (Fin w → Bool)) ℂ :=
  reindexUnitary (Fin.appendEquiv v w).symm (Circuit.ofPhaseCodes (v + w) gs).matrix

private theorem turnUnitary_nil (v w : ℕ) : turnUnitary v w [] = 1 := by
  apply Subtype.ext
  simp [turnUnitary, Circuit.ofPhaseCodes, reindexUnitary_coe, submatrix_one_equiv]

private noncomputable def twoStepVerifier (m v w : ℕ) (x : List Bool)
    (g0 g1 : List PhaseGateCode) : QIPVerifier m (Fin v → Bool) (Fin w → Bool) where
  v0 := inputState v x
  m0 := fun _ => false
  acc := accepting v
  step t := if t.val = 0 then turnUnitary v w g0 else turnUnitary v w g1

private def padPrivateEquiv (v w : ℕ) :
    (Fin v → Bool) × (Fin w → Bool) ≃ Fin (2 ^ (v + w)) :=
  (Fin.appendEquiv v w).trans (BitString.equivFin (v + w))

private theorem val_equivFin_inputState {v : ℕ} {x : List Bool} (hx : x.length ≤ v) :
    (BitString.equivFin v (inputState v x) : ℕ) = BitString.lsbValue x := by
  rw [← BitString.lsbValue_ofFn, ofFn_inputState hx, BitString.lsbValue_append,
    BitString.lsbValue_replicate_false, mul_zero, add_zero]

private theorem val_padPrivateEquiv_inputState {v w : ℕ} {x : List Bool} (hx : x.length ≤ v) :
    (padPrivateEquiv v w (inputState v x, fun _ => false) : ℕ) = BitString.lsbValue x := by
  have happ : Fin.appendEquiv v w (inputState v x, fun _ => false) = inputState (v + w) x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [Fin.appendEquiv, inputState]
    · simp [Fin.appendEquiv, inputState, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none_iff.mpr (show x.length ≤ v + j.val by omega)]
  change (BitString.equivFin (v + w) (Fin.appendEquiv v w (inputState v x, fun _ => false)) : ℕ) = _
  rw [happ, val_equivFin_inputState (by omega)]

private theorem padPrivateEquiv_symm_fst_apply (v w : ℕ) (k : Fin (2 ^ (v + w))) (i : Fin v) :
    ((padPrivateEquiv v w).symm k).1 i = k.val.testBit i.val := by
  simp [padPrivateEquiv, Fin.appendEquiv]

private theorem padPrivateEquiv_symm_snd (v w : ℕ) (k : Fin (2 ^ (v + w))) :
    ((padPrivateEquiv v w).symm k).2 =
      (BitString.equivFin w).symm
        ⟨k.val / 2 ^ v, Nat.div_lt_of_lt_mul (pow_add 2 v w ▸ k.isLt)⟩ := by
  funext j
  simp [padPrivateEquiv, Fin.appendEquiv, Nat.testBit_div_two_pow, Nat.add_comm]

private theorem ofFn_padPrivateEquiv_symm_fst (v w : ℕ) (k : Fin (2 ^ (v + w))) :
    List.ofFn ((padPrivateEquiv v w).symm k).1 = BitString.lowBits v k.val := by
  rw [BitString.lowBits_eq_ofFn]
  exact congrArg List.ofFn (funext fun i => padPrivateEquiv_symm_fst_apply v w k i)

private theorem fpRoundEntry_turnUnitary {v w : ℕ} {gs : List PhaseGateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed (v + w)) (p : ℕ)
    (rv cv : Fin v → Bool) (rm cm : Fin w → Bool) :
    PhaseGateCode.fpRoundEntry (v + w) gs p
        (List.ofFn rv ++ List.ofFn rm) (List.ofFn cv ++ List.ofFn cm) =
      fpRoundMatrix p (turnUnitary v w gs : Matrix _ _ ℂ) (rv, rm) (cv, cm) := by
  rw [← List.ofFn_fin_append, ← List.ofFn_fin_append,
    PhaseGateCode.fpRoundEntry_eq_fpRoundMatrix hgs]
  simp [fpRoundMatrix, turnUnitary, reindexUnitary_coe, Fin.appendEquiv]

namespace UniformInteractiveVerifier

/-- The number of messages exchanged by `V` on inputs of length `n`, using the empty-initial-turn
convention for prover-first (odd-message) protocols: `[]` has `0` messages, `[] :: rest` has
`2 * rest.length + 1` messages, and `g₀ :: rest` with `g₀ ≠ []` has `2 * rest.length + 2`
messages. -/
@[expose] def messageCount (V : UniformInteractiveVerifier) (n : ℕ) : ℕ :=
  match V.exchangeTurns n with
  | [] => 0
  | [] :: rest => 2 * rest.length + 1
  | (_ :: _) :: rest => 2 * rest.length + 2

/-- Private-register qubit width of `V.toQIP3Verifier` on inputs of length `n`: when `V` has fewer
than two exchange turns, one extra `V.messageWidth n`-qubit ancilla register absorbs the prover's
initial message during `2`-to-`3` padding; otherwise it is `V.privateWidth n`. -/
@[expose] def qip3PrivateWidth (V : UniformInteractiveVerifier) (n : ℕ) : ℕ :=
  if (V.exchangeTurns n).length < 2 then V.privateWidth n + V.messageWidth n else V.privateWidth n

private def qip3Turn0 (V : UniformInteractiveVerifier) (n : ℕ) : List PhaseGateCode :=
  let ts := V.exchangeTurns n
  if ts.length = 0 then V.finalTurn n else if ts.length = 1 then ts.getD 0 [] else ts.getD 1 []

private def qip3Turn1 (V : UniformInteractiveVerifier) (n : ℕ) : List PhaseGateCode :=
  if (V.exchangeTurns n).length = 0 then [] else V.finalTurn n

private theorem wellFormed_getD_exchangeTurns (V : UniformInteractiveVerifier) (n i : ℕ) :
    ∀ g ∈ (V.exchangeTurns n).getD i [], g.WellFormed (V.privateWidth n + V.messageWidth n) := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < (V.exchangeTurns n).length
  · rw [List.getElem?_eq_getElem hi, Option.getD_some]
    exact V.wellFormed n _ (List.mem_append_left _ (List.getElem_mem hi))
  · rw [List.getElem?_eq_none (not_lt.mp hi), Option.getD_none]
    simp

private theorem wellFormed_qip3Turn0 (V : UniformInteractiveVerifier) (n : ℕ) :
    ∀ g ∈ V.qip3Turn0 n, g.WellFormed (V.privateWidth n + V.messageWidth n) := by
  dsimp only [qip3Turn0]
  split_ifs
  · exact V.wellFormed n _ (List.mem_append_right _ (List.mem_singleton_self _))
  · exact V.wellFormed_getD_exchangeTurns n 0
  · exact V.wellFormed_getD_exchangeTurns n 1

private theorem wellFormed_qip3Turn1 (V : UniformInteractiveVerifier) (n : ℕ) :
    ∀ g ∈ V.qip3Turn1 n, g.WellFormed (V.privateWidth n + V.messageWidth n) := by
  dsimp only [qip3Turn1]
  split_ifs
  · simp
  · exact V.wellFormed n _ (List.mem_append_right _ (List.mem_singleton_self _))

/-- Compile `V` on input `x` into a `Fin`-indexed `3`-message verifier (using
least-significant-bit-first indexing). When `V.messageCount x.length ≤ 3`, this preserves
`qipUnitaryValue (V.toQIPVerifier x)` exactly (`qipUnitaryValue_toQIP3Verifier`). For `≥ 4`
messages it remains a valid `QIPVerifier 3` keeping only the second exchange turn and final turn,
so `toQIP3Oracle_toInput` holds without a message-count hypothesis. -/
noncomputable def toQIP3Verifier (V : UniformInteractiveVerifier) (x : List Bool) :
    QIPVerifier 3 (Fin (2 ^ V.qip3PrivateWidth x.length))
      (Fin (2 ^ V.messageWidth x.length)) :=
  let n := x.length
  let v := V.privateWidth n
  let w := V.messageWidth n
  if h : (V.exchangeTurns n).length < 2 then
    have hw : V.qip3PrivateWidth n = v + w := ite_eq_left h
    (padTwoToThreeVerifier (twoStepVerifier 2 v w x (V.qip3Turn0 n) (V.qip3Turn1 n))).reindex
      ((padPrivateEquiv v w).trans (finCongr (congrArg (2 ^ ·) hw.symm))) (BitString.equivFin w)
  else
    have hw : V.qip3PrivateWidth n = v := ite_eq_right h
    (twoStepVerifier 3 v w x (V.qip3Turn0 n) (V.qip3Turn1 n)).reindex
      ((BitString.equivFin v).trans (finCongr (congrArg (2 ^ ·) hw.symm))) (BitString.equivFin w)

private theorem toQIPVerifier_step_eq_turnUnitary (V : UniformInteractiveVerifier) (x : List Bool)
    {i : ℕ} (hi : i < 2 * (V.exchangeTurns x.length).length / 2 + 1) :
    (V.toQIPVerifier x).step ⟨i, hi⟩ =
      turnUnitary (V.privateWidth x.length) (V.messageWidth x.length)
        ((V.exchangeTurns x.length).getD i (V.finalTurn x.length)) := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hlt : i < (V.exchangeTurns x.length).length
  · rw [V.toQIPVerifier_step_lt x ⟨i, hi⟩ hlt, List.getElem?_eq_getElem hlt, Option.getD_some]
    rfl
  · have hlen : i = (V.exchangeTurns x.length).length := by
      rw [Nat.mul_div_right _ two_pos] at hi
      omega
    subst hlen
    rw [V.toQIPVerifier_step_last x, List.getElem?_eq_none le_rfl, Option.getD_none]
    rfl

/-- **Value preservation of `toQIP3Verifier`**: whenever `V` exchanges at most `3` messages at
length `x.length`, `V.toQIP3Verifier x` has the exact same optimal unitary acceptance probability
as `V.toQIPVerifier x`. -/
theorem qipUnitaryValue_toQIP3Verifier (V : UniformInteractiveVerifier) (x : List Bool)
    (hmsg : V.messageCount x.length ≤ 3) :
    qipUnitaryValue (V.toQIP3Verifier x) = qipUnitaryValue (V.toQIPVerifier x) := by
  let v := V.privateWidth x.length
  let w := V.messageWidth x.length
  obtain ⟨ts, hts⟩ : ∃ ts, V.exchangeTurns x.length = ts := ⟨_, rfl⟩
  match ts with
  | [] =>
    have hlt : (V.exchangeTurns x.length).length < 2 := by simp [hts]
    rw [toQIP3Verifier, dite_eq_left hlt, qipUnitaryValue_reindex, padTwoToThreeVerifier_value]
    have hpad := qipUnitaryValue_eq_of_fields rfl
      (twoStepVerifier 2 v w x (V.qip3Turn0 x.length) (V.qip3Turn1 x.length))
      (padZeroToTwo (twoStepVerifier 0 v w x (V.finalTurn x.length) []))
      (by simp [twoStepVerifier]) (by simp [twoStepVerifier]) (by simp [twoStepVerifier])
      (fun i h₁ _ => by
        interval_cases i
        · simp [twoStepVerifier, qip3Turn0, hts]
        · simp [twoStepVerifier, qip3Turn1, hts, turnUnitary_nil])
    rw [hpad, qipUnitaryValue_padZeroToTwo]
    refine qipUnitaryValue_eq_of_fields (by simp [hts]) _ _ (V.toQIPVerifier_v0 x).symm
      (V.toQIPVerifier_m0 x).symm (V.toQIPVerifier_acc x).symm fun i h₁ h₂ => ?_
    rw [V.toQIPVerifier_step_eq_turnUnitary x h₂]
    interval_cases i
    simp [twoStepVerifier, hts, v, w]
  | [t0] =>
    have hlt : (V.exchangeTurns x.length).length < 2 := by simp [hts]
    rw [toQIP3Verifier, dite_eq_left hlt, qipUnitaryValue_reindex, padTwoToThreeVerifier_value]
    refine qipUnitaryValue_eq_of_fields (by simp [hts]) _ _ (V.toQIPVerifier_v0 x).symm
      (V.toQIPVerifier_m0 x).symm (V.toQIPVerifier_acc x).symm fun i h₁ h₂ => ?_
    rw [V.toQIPVerifier_step_eq_turnUnitary x h₂]
    interval_cases i <;> simp [twoStepVerifier, qip3Turn0, qip3Turn1, hts]
  | [[], t1] =>
    have hge : ¬ (V.exchangeTurns x.length).length < 2 := by simp [hts]
    rw [toQIP3Verifier, dite_eq_right hge, qipUnitaryValue_reindex]
    let V4 : QIPVerifier 4 (Fin v → Bool) (Fin w → Bool) :=
      ⟨inputState v x, fun _ => false, accepting v, fun t =>
        if t.val = 0 then 1
        else if t.val = 1 then turnUnitary v w t1 else turnUnitary v w (V.finalTurn x.length)⟩
    have hdrop := qipUnitaryValue_eq_of_fields rfl
      (twoStepVerifier 3 v w x (V.qip3Turn0 x.length) (V.qip3Turn1 x.length)) (dropInitStep V4)
      rfl rfl rfl fun i h₁ _ => by
        interval_cases i <;> simp [twoStepVerifier, dropInitStep, V4, qip3Turn0, qip3Turn1, hts]
    rw [hdrop, qipUnitaryValue_dropInitStep V4 rfl]
    refine qipUnitaryValue_eq_of_fields (by simp [hts]) _ _ (V.toQIPVerifier_v0 x).symm
      (V.toQIPVerifier_m0 x).symm (V.toQIPVerifier_acc x).symm fun i h₁ h₂ => ?_
    rw [V.toQIPVerifier_step_eq_turnUnitary x h₂]
    interval_cases i <;> simp [V4, hts, turnUnitary_nil, v, w]
  | (_ :: _) :: _ :: _ =>
    simp only [messageCount, hts, List.length_cons] at hmsg
    omega
  | [] :: _ :: _ :: _ =>
    simp only [messageCount, hts, List.length_cons] at hmsg
    omega

/-! ### `QIP3PolySpaceOracle` instantiation -/

private theorem computableInPolyTime_qip3PrivateWidth (V : UniformInteractiveVerifier) :
    ComputableInPolyTime V.qip3PrivateWidth encUnary encUnary := by
  have hlen := ComputableInPolyTime.length_list' V.computableInPolyTime_exchangeTurns
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_lt' hlen (.const 2))
    (ComputableInPolyTime.unary_add'
      V.computableInPolyTime_privateWidth V.computableInPolyTime_messageWidth)
    V.computableInPolyTime_privateWidth

private theorem computableInPolyTime_qip3Turn0 (V : UniformInteractiveVerifier) :
    ComputableInPolyTime V.qip3Turn0 encUnary (encList encPhaseGateCode) := by
  have hts := V.computableInPolyTime_exchangeTurns
  have hlen := ComputableInPolyTime.length_list' hts
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq' hlen (.const 0))
    V.computableInPolyTime_finalTurn
    (ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' hlen (.const 1))
      (ComputableInPolyTime.listGetDWithInput hts (.const 0) [])
      (ComputableInPolyTime.listGetDWithInput hts (.const 1) []))

private theorem computableInPolyTime_qip3Turn1 (V : UniformInteractiveVerifier) :
    ComputableInPolyTime V.qip3Turn1 encUnary (encList encPhaseGateCode) := by
  have hlen := ComputableInPolyTime.length_list' V.computableInPolyTime_exchangeTurns
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq' hlen (.const 0))
    (.const []) V.computableInPolyTime_finalTurn

private theorem computableInPolySpace_qip3Step (V : UniformInteractiveVerifier)
    {α : Type} (enc : α ↪ List Bool) {p : α → ℕ}
    (hp : ComputableInPolySpace p enc encNat)
    (hp_bd : PolyBounded (fun a => (enc a).length) p)
    {gs : ℕ → List PhaseGateCode}
    (hgs : ComputableInPolyTime gs encUnary (encList encPhaseGateCode))
    (swapCol : Bool) :
    ComputableInPolySpace
      (fun aq : α × QIP3EntryQuery =>
        let n := (enc aq.1).length
        let v := V.privateWidth n
        let w := V.messageWidth n
        let isPad := decide ((V.exchangeTurns n).length < 2)
        let rhs := if swapCol then aq.2.colM else aq.2.colV / 2 ^ v
        let colM' := if isPad && swapCol then aq.2.colV / 2 ^ v else aq.2.colM
        if isPad && !decide (aq.2.rowV / 2 ^ v = rhs) then 0
        else PhaseGateCode.fpRoundEntry (v + w) (gs n) (p aq.1)
          (BitString.lowBits v aq.2.rowV ++ BitString.lowBits w aq.2.rowM)
          (BitString.lowBits v aq.2.colV ++ BitString.lowBits w colM'))
      (encProd enc encQIP3EntryQuery) encGaussianInt := by
  let encIn := encProd enc encQIP3EntryQuery
  let ha : ComputableInPolyTime (fun aq : α × QIP3EntryQuery => aq.1) encIn enc := .fst _ _
  let hq : ComputableInPolyTime (fun aq : α × QIP3EntryQuery => aq.2) encIn encQIP3EntryQuery :=
    .snd _ _
  let hn := (ComputableInPolyTime.encoding_length enc).comp ha
  let hv := V.computableInPolyTime_privateWidth.comp hn
  let hw := V.computableInPolyTime_messageWidth.comp hn
  let htwoV := ComputableInPolyTime.binary_two_pow.comp hv
  let hrowV := encQIP3EntryQuery_rowV_polyTime hq
  let hrowM := encQIP3EntryQuery_rowM_polyTime hq
  let hcolV := encQIP3EntryQuery_colV_polyTime hq
  let hcolM := encQIP3EntryQuery_colM_polyTime hq
  let hrowT := ComputableInPolyTime.binary_div' hrowV htwoV
  let hcolT := ComputableInPolyTime.binary_div' hcolV htwoV
  let hpad := ComputableInPolyTime.unary_lt'
    (ComputableInPolyTime.length_list' (V.computableInPolyTime_exchangeTurns.comp hn)) (.const 2)
  let hrhs : ComputableInPolyTime
      (fun aq : α × QIP3EntryQuery =>
        if swapCol then aq.2.colM else aq.2.colV / 2 ^ V.privateWidth (enc aq.1).length)
      encIn encNat :=
    if h : swapCol then by simpa [h] using hcolM else by simpa [h] using hcolT
  let hswapCond :=
    (ComputableInPolyTime.of_finite (encOut := encBool) fun b : Bool => b && swapCol).comp hpad
  let hcolM' := ComputableInPolyTime.ite hswapCond hcolT hcolM
  let hzeroCond :=
    (ComputableInPolyTime.of_finite (encOut := encBool) fun q : Bool × Bool => q.1 && !q.2).comp
      (hpad.prod (ComputableInPolyTime.decide_eq' hrowT hrhs))
  have hrow : ComputableInPolyTime
      (fun aq : α × QIP3EntryQuery =>
        BitString.lowBits (V.privateWidth (enc aq.1).length) aq.2.rowV ++
          BitString.lowBits (V.messageWidth (enc aq.1).length) aq.2.rowM) encIn encBits := by
    polytime
  have hcol : ComputableInPolyTime
      (fun aq : α × QIP3EntryQuery =>
        BitString.lowBits (V.privateWidth (enc aq.1).length) aq.2.colV ++
          BitString.lowBits (V.messageWidth (enc aq.1).length)
            (if decide ((V.exchangeTurns (enc aq.1).length).length < 2) && swapCol then
              aq.2.colV / 2 ^ V.privateWidth (enc aq.1).length else aq.2.colM))
      encIn encBits := by
    polytime
  have ha_bd : PolyBounded (fun aq : α × QIP3EntryQuery => (encIn aq).length)
      (fun aq => (enc aq.1).length) := by
    growth_poly
  have hentry := PhaseGateCode.computableInPolySpace_fpRoundEntry
    (.of_polyTime (ComputableInPolyTime.unary_add' hv hw))
    (.of_polyTime (hgs.comp hn))
    (hp.comp (.of_polyTime ha)) (hp_bd.comp ha_bd)
    (.of_polyTime hrow) (.of_polyTime hcol)
  exact (ComputableInPolySpace.of_polyTime hzeroCond).ite (.of_polyTime (.const 0)) hentry

/-- **Polynomial-space `QIP(3)` entry oracle for a uniform interactive verifier**: given any
polynomial-space computable, polynomially bounded binary precision `p`, produces a computable
`QIP3PolySpaceOracle enc` whose `toInput a` equals
`QIP3FixedPointInput.ofVerifier (V.toQIP3Verifier (enc a)) (p a)` exactly
(`toQIP3Oracle_toInput`).

Exposed so that `dimV` and `dimM` reduce definitionally to `2 ^ V.qip3PrivateWidth (enc a).length`
and `2 ^ V.messageWidth (enc a).length` for external `module` callers. -/
@[expose] def toQIP3Oracle (V : UniformInteractiveVerifier) {α : Type} (enc : α ↪ List Bool)
    {p : α → ℕ} (hp : ComputableInPolySpace p enc encNat)
    (hp_bd : PolyBounded (fun a => (enc a).length) p) : QIP3PolySpaceOracle enc where
  dimV a := 2 ^ V.qip3PrivateWidth (enc a).length
  dimM a := 2 ^ V.messageWidth (enc a).length
  v0 a := BitString.lsbValue (enc a)
  v0_lt a := by
    refine (BitString.lsbValue_lt (enc a)).trans_le (Nat.pow_le_pow_right (by omega) ?_)
    have hle := V.le_privateWidth (enc a).length
    dsimp only [qip3PrivateWidth]
    split_ifs <;> omega
  acc _ k := k.testBit 0
  step0 a q :=
    let n := (enc a).length
    let v := V.privateWidth n
    let w := V.messageWidth n
    let ts := V.exchangeTurns n
    let g0 := if ts.length = 0 then V.finalTurn n
      else if ts.length = 1 then ts.getD 0 [] else ts.getD 1 []
    let isPad := decide (ts.length < 2)
    let colM' := if isPad then q.colV / 2 ^ v else q.colM
    if isPad && !decide (q.rowV / 2 ^ v = q.colM) then 0
    else PhaseGateCode.fpRoundEntry (v + w) g0 (p a)
      (BitString.lowBits v q.rowV ++ BitString.lowBits w q.rowM)
      (BitString.lowBits v q.colV ++ BitString.lowBits w colM')
  step1 a q :=
    let n := (enc a).length
    let v := V.privateWidth n
    let w := V.messageWidth n
    let ts := V.exchangeTurns n
    let g1 := if ts.length = 0 then [] else V.finalTurn n
    let isPad := decide (ts.length < 2)
    if isPad && !decide (q.rowV / 2 ^ v = q.colV / 2 ^ v) then 0
    else PhaseGateCode.fpRoundEntry (v + w) g1 (p a)
      (BitString.lowBits v q.rowV ++ BitString.lowBits w q.rowM)
      (BitString.lowBits v q.colV ++ BitString.lowBits w q.colM)
  computableInPolySpace_dimV := by
    exact .of_polyTime (ComputableInPolyTime.binary_two_pow.comp
      (V.computableInPolyTime_qip3PrivateWidth.comp (.encoding_length enc)))
  computableInPolySpace_dimM := by
    exact .of_polyTime (ComputableInPolyTime.binary_two_pow.comp
      (V.computableInPolyTime_messageWidth.comp (.encoding_length enc)))
  computableInPolySpace_v0 := by
    exact .of_polyTime (ComputableInPolyTime.bitsLsbValue (.of_eq fun _ => rfl))
  computableInPolySpace_acc := by
    exact .of_polyTime (ComputableInPolyTime.binary_testBit_binary (.snd _ _) (.const 0))
  computableInPolySpace_step0 := by
    exact (V.computableInPolySpace_qip3Step enc hp hp_bd
      V.computableInPolyTime_qip3Turn0 true).congr fun _ => by
        simp [qip3Turn0]
  computableInPolySpace_step1 := by
    exact (V.computableInPolySpace_qip3Step enc hp hp_bd
      V.computableInPolyTime_qip3Turn1 false).congr fun _ => by
        simp [qip3Turn1]

private theorem fpRoundEntry_padStep {v w : ℕ} {gs : List PhaseGateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed (v + w)) (p : ℕ)
    (rv cv : Fin (2 ^ (v + w))) (rm rhs cm : Fin (2 ^ w)) {z : ℂ}
    (hz : z =
      if ((padPrivateEquiv v w).symm rv).2 = (BitString.equivFin w).symm rhs then
        (turnUnitary v w gs : Matrix _ _ ℂ)
          (((padPrivateEquiv v w).symm rv).1, (BitString.equivFin w).symm rm)
          (((padPrivateEquiv v w).symm cv).1, (BitString.equivFin w).symm cm)
      else 0) :
    (if !decide (rv.val / 2 ^ v = rhs.val) then (0 : GaussianInt)
      else PhaseGateCode.fpRoundEntry (v + w) gs p
        (BitString.lowBits v rv.val ++ BitString.lowBits w rm.val)
        (BitString.lowBits v cv.val ++ BitString.lowBits w cm.val)) =
      ⟨⌊z.re * (2 : ℝ) ^ p⌋, ⌊z.im * (2 : ℝ) ^ p⌋⟩ := by
  subst hz
  have hcond : ((padPrivateEquiv v w).symm rv).2 = (BitString.equivFin w).symm rhs ↔
      rv.val / 2 ^ v = rhs.val := by
    rw [padPrivateEquiv_symm_snd, EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]
  by_cases heq : rv.val / 2 ^ v = rhs.val
  · have hL := fpRoundEntry_turnUnitary hgs p
      ((padPrivateEquiv v w).symm rv).1 ((padPrivateEquiv v w).symm cv).1
      ((BitString.equivFin w).symm rm) ((BitString.equivFin w).symm cm)
    rw [ofFn_padPrivateEquiv_symm_fst, ofFn_padPrivateEquiv_symm_fst,
      ← BitString.lowBits_eq_ofFn_equivFin_symm,
      ← BitString.lowBits_eq_ofFn_equivFin_symm] at hL
    simpa [heq, hcond.mpr heq, fpRoundMatrix] using hL
  · simp only [heq, decide_false, Bool.not_false, ↓reduceIte, mt hcond.mp heq]
    ext <;> simp

private theorem fpRoundEntry_unpadStep {v w : ℕ} {gs : List PhaseGateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed (v + w)) (p : ℕ)
    (rv cv : Fin (2 ^ v)) (rm cm : Fin (2 ^ w)) :
    PhaseGateCode.fpRoundEntry (v + w) gs p
        (BitString.lowBits v rv.val ++ BitString.lowBits w rm.val)
        (BitString.lowBits v cv.val ++ BitString.lowBits w cm.val) =
      fpRoundMatrix p (turnUnitary v w gs : Matrix _ _ ℂ)
        ((BitString.equivFin v).symm rv, (BitString.equivFin w).symm rm)
        ((BitString.equivFin v).symm cv, (BitString.equivFin w).symm cm) := by
  simpa only [← BitString.lowBits_eq_ofFn_equivFin_symm] using
    fpRoundEntry_turnUnitary hgs p ((BitString.equivFin v).symm rv)
      ((BitString.equivFin v).symm cv) ((BitString.equivFin w).symm rm)
      ((BitString.equivFin w).symm cm)

/-- **Exactness of `toQIP3Oracle`**: `toQIP3Oracle` represents
`QIP3FixedPointInput.ofVerifier (V.toQIP3Verifier (enc a)) (p a)` entry-for-entry on every
instance `a` (with no message-count hypothesis). -/
theorem toQIP3Oracle_toInput (V : UniformInteractiveVerifier) {α : Type} (enc : α ↪ List Bool)
    {p : α → ℕ} (hp : ComputableInPolySpace p enc encNat)
    (hp_bd : PolyBounded (fun a => (enc a).length) p) (a : α) :
    (V.toQIP3Oracle enc hp hp_bd).toInput a =
      QIP3FixedPointInput.ofVerifier (V.toQIP3Verifier (enc a)) (p a) := by
  dsimp only [QIP3PolySpaceOracle.toInput, QIP3FixedPointInput.ofVerifier, toQIP3Oracle,
    toQIP3Verifier]
  refine (QIP3FixedPointInput.mk.injEq _ _ _ _ _ _ _ _).mpr ?_
  let n := (enc a).length
  let v := V.privateWidth n
  let w := V.messageWidth n
  have hv0 : 0 < V.privateWidth (enc a).length := V.privateWidth_pos _
  by_cases hpad : (V.exchangeTurns (enc a).length).length < 2
  · have hw : V.qip3PrivateWidth n = v + w := ite_eq_left hpad
    let castV (k : Fin (2 ^ V.qip3PrivateWidth n)) : Fin (2 ^ (v + w)) :=
      Fin.cast (congrArg (2 ^ ·) hw) k
    let hiV (k : Fin (2 ^ (v + w))) : Fin (2 ^ w) :=
      ⟨k.val / 2 ^ v, Nat.div_lt_of_lt_mul (pow_add 2 v w ▸ k.isLt)⟩
    simp only [dite_eq_left hpad, hpad, decide_true, Bool.true_and, ↓reduceIte, QIPVerifier.reindex]
    refine ⟨Fin.ext ?_, ?_, ?_, ?_⟩
    · simp only [padTwoToThreeVerifier_v0, twoStepVerifier, Equiv.trans_apply, finCongr_apply,
        Fin.val_cast]
      exact (val_padPrivateEquiv_inputState (V.le_privateWidth n)).symm
    · ext k
      simp only [mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.symm_trans_apply,
        finCongr_symm, finCongr_apply]
      exact ((mem_padTwoToThreeVerifier_acc _
          ((padPrivateEquiv v w).symm (castV k)).1 ((padPrivateEquiv v w).symm (castV k)).2).trans
        ((mem_accepting hv0).trans (by
          rw [show ((padPrivateEquiv v w).symm (castV k)).1 ⟨0, hv0⟩ = k.val.testBit 0 from
            padPrivateEquiv_symm_fst_apply v w (castV k) ⟨0, hv0⟩]))).symm
    · refine Matrix.ext fun ⟨rv, rm⟩ ⟨cv, cm⟩ => ?_
      refine fpRoundEntry_padStep (V.wellFormed_qip3Turn0 n) (p a)
        (castV rv) (castV cv) rm cm (hiV (castV cv)) ?_
      exact (padTwoToThreeVerifier_step_zero_apply _
          ((padPrivateEquiv v w).symm (castV rv)).1 ((padPrivateEquiv v w).symm (castV rv)).2 _
          ((padPrivateEquiv v w).symm (castV cv)).1 ((padPrivateEquiv v w).symm (castV cv)).2
          _).trans (by
        simp only [twoStepVerifier, ↓reduceIte, padPrivateEquiv_symm_snd, hiV, v, w, n])
    · refine Matrix.ext fun ⟨rv, rm⟩ ⟨cv, cm⟩ => ?_
      refine fpRoundEntry_padStep (V.wellFormed_qip3Turn1 n) (p a)
        (castV rv) (castV cv) rm (hiV (castV cv)) cm ?_
      exact (padTwoToThreeVerifier_step_one_apply _
          ((padPrivateEquiv v w).symm (castV rv)).1 ((padPrivateEquiv v w).symm (castV rv)).2 _
          ((padPrivateEquiv v w).symm (castV cv)).1 ((padPrivateEquiv v w).symm (castV cv)).2
          _).trans (by
        simp only [twoStepVerifier, one_ne_zero, ↓reduceIte, padPrivateEquiv_symm_snd,
          hiV, v, w, n])
  · have hw : V.qip3PrivateWidth n = v := ite_eq_right hpad
    let castV (k : Fin (2 ^ V.qip3PrivateWidth n)) : Fin (2 ^ v) :=
      Fin.cast (congrArg (2 ^ ·) hw) k
    simp only [dite_eq_right hpad, hpad, decide_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, QIPVerifier.reindex, twoStepVerifier]
    refine ⟨Fin.ext ?_, ?_, ?_, ?_⟩
    · simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
      exact (val_equivFin_inputState (V.le_privateWidth n)).symm
    · ext k
      simp only [mem_filter, mem_univ, true_and, mem_map_equiv, Equiv.symm_trans_apply,
        finCongr_symm, finCongr_apply, mem_accepting hv0, BitString.equivFin_symm_apply,
        Fin.val_cast]
    · refine Matrix.ext fun ⟨rv, rm⟩ ⟨cv, cm⟩ =>
        fpRoundEntry_unpadStep (V.wellFormed_qip3Turn0 n) (p a) (castV rv) (castV cv) rm cm
    · refine Matrix.ext fun ⟨rv, rm⟩ ⟨cv, cm⟩ =>
        fpRoundEntry_unpadStep (V.wellFormed_qip3Turn1 n) (p a) (castV rv) (castV cv) rm cm

/-- `V.toQIP3Oracle` satisfies the `QIP3FixedPointInput.Approximates` contract for
`V.toQIP3Verifier (enc a)` at precision `p a` on every instance `a`. -/
theorem toQIP3Oracle_approximates (V : UniformInteractiveVerifier) {α : Type} (enc : α ↪ List Bool)
    {p : α → ℕ} (hp : ComputableInPolySpace p enc encNat)
    (hp_bd : PolyBounded (fun a => (enc a).length) p) (a : α) :
    ((V.toQIP3Oracle enc hp hp_bd).toInput a).Approximates (V.toQIP3Verifier (enc a)) (p a)
      (2 * (Fintype.card (Fin (2 ^ V.qip3PrivateWidth (enc a).length)) *
          Fintype.card (Fin (2 ^ V.messageWidth (enc a).length)) : ℝ) / (2 : ℝ) ^ p a) := by
  rw [V.toQIP3Oracle_toInput enc hp hp_bd a]
  exact QIP3FixedPointInput.approximates_ofVerifier (V.toQIP3Verifier (enc a)) (p a)

end UniformInteractiveVerifier

end Cslib.Quantum

/-! ### Bounded-message `QIP` classes and `QIP(3) ⊆ PSPACE` -/

namespace Cslib.Complexity

open Cslib.Quantum Turing.MultiTapeTM

/-- Quantum interactive proofs with at most `m` messages for promise problems, with standard
completeness `2 / 3` and soundness `1 / 3` (matching `Cslib.Complexity.PromiseQIP`). -/
@[expose] def PromiseQIPMessages {α : Type} (m : ℕ) (enc : α ↪ List Bool) :
    Set (PromiseProblem α) :=
  {X | ∃ V : UniformInteractiveVerifier,
    (∀ n, V.messageCount n ≤ m) ∧
    (∀ a ∈ X.yes, ∃ (p : ℕ) (strategy : V.Strategy (enc a).length p),
      2 / 3 ≤ V.acceptProb (enc a) strategy) ∧
    (∀ a ∈ X.no, ∀ (p : ℕ) (strategy : V.Strategy (enc a).length p),
      V.acceptProb (enc a) strategy ≤ 1 / 3)}

/-- Quantum interactive proofs with at most `m` messages for languages, with soundness on the
complement (matching `Cslib.Complexity.QIP`). -/
@[expose] def QIPMessages {α : Type} (m : ℕ) (enc : α ↪ List Bool) : Set (Set α) :=
  {A | PromiseProblem.ofSet A ∈ PromiseQIPMessages m enc}

/-- `PromiseQIPMessages` is monotone in the message bound `m`. -/
theorem PromiseQIPMessages_mono {α : Type} {enc : α ↪ List Bool} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    PromiseQIPMessages m₁ enc ⊆ PromiseQIPMessages m₂ enc := by
  rintro X ⟨V, hmsg, hyes, hno⟩
  exact ⟨V, fun n => (hmsg n).trans h, hyes, hno⟩

/-- `QIPMessages` is monotone in the message bound `m`. -/
theorem QIPMessages_mono {α : Type} {enc : α ↪ List Bool} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    QIPMessages m₁ enc ⊆ QIPMessages m₂ enc :=
  fun _ hA => PromiseQIPMessages_mono h hA

/-- Every bounded-message promise quantum interactive proof lies in `PromiseQIP`. -/
theorem PromiseQIPMessages_subset_PromiseQIP {α : Type} (m : ℕ) (enc : α ↪ List Bool) :
    PromiseQIPMessages m enc ⊆ PromiseQIP enc := by
  rintro X ⟨V, _, hyes, hno⟩
  exact ⟨V, hyes, hno⟩

/-- Every bounded-message quantum interactive proof lies in `QIP`. -/
theorem QIPMessages_subset_QIP {α : Type} (m : ℕ) (enc : α ↪ List Bool) :
    QIPMessages m enc ⊆ QIP enc :=
  fun _ hA => PromiseQIPMessages_subset_PromiseQIP m enc hA

private theorem lt_and_qip3FpGapInv_le {c s : ℚ} {q : ℕ}
    (h : (1 : ℚ) ≤ (c - s) * (q : ℚ)) : s < c ∧ qip3FpGapInv c s ≤ q + 1 := by
  have hpos : 0 < c - s := by
    by_contra hle
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (Nat.cast_nonneg (α := ℚ) q)
    linarith
  refine ⟨sub_pos.mp hpos, Nat.add_le_add_right ?_ 1⟩
  have hnum_pos : 0 < (c - s).num := Rat.num_pos.mpr hpos
  have hden_pos : (0 : ℚ) < ((c - s).den : ℚ) := Nat.cast_pos.mpr (c - s).den_pos
  have habs : ((c - s).num : ℚ) = ((c - s).num.natAbs : ℚ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (Int.cast_pos.mpr hnum_pos)]
  rw [← Rat.num_div_den (c - s), habs, div_mul_eq_mul_div, le_div_iff₀ hden_pos, one_mul] at h
  exact Nat.div_le_of_le_mul (by exact_mod_cast h)

/-- Global-gap form of `mem_promiseClass_PSPACE_of_uniformQIP3`, kept as a separate declaration so
that the off-promise gap clamping and the oracle construction each stay within the default
heartbeat budget. -/
private theorem mem_promiseClass_PSPACE_of_uniformQIP3_of_gap {α : Type} {enc : α ↪ List Bool}
    {X : PromiseProblem α} (V : UniformInteractiveVerifier)
    (hmsg : ∀ a ∈ X.promise, V.messageCount (enc a).length ≤ 3)
    {c s : α → ℚ} {q : α → ℕ}
    (hc : ComputableInPolySpace c enc encRat) (hs : ComputableInPolySpace s enc encRat)
    (hq : PolyBounded (fun a => (enc a).length) q)
    (hgap : ∀ a, (1 : ℚ) ≤ (c a - s a) * (q a : ℚ))
    (hyes : ∀ a ∈ X.yes, ∃ (p : ℕ) (strategy : V.Strategy (enc a).length p),
      (c a : ℝ) ≤ V.acceptProb (enc a) strategy)
    (hno : ∀ a ∈ X.no, ∀ (p : ℕ) (strategy : V.Strategy (enc a).length p),
      V.acceptProb (enc a) strategy ≤ (s a : ℝ)) :
    X ∈ promiseClass (PSPACE enc) := by
  have hsc : ∀ a, s a < c a := fun a => (lt_and_qip3FpGapInv_le (hgap a)).1
  have hgapInv_le : ∀ a, qip3FpGapInv (c a) (s a) ≤ q a + 1 :=
    fun a => (lt_and_qip3FpGapInv_le (hgap a)).2
  have hgapInv : PolyBounded (fun a => (enc a).length) fun a => qip3FpGapInv (c a) (s a) := by
    growth_poly [hgapInv_le]
  let inR (a : α) : Bool := !decide (s a < 0) && !decide (1 < c a)
  have hlt0 : ComputableInPolyTime (fun p : ℚ × ℚ => decide (p.2 < 0))
      (encProd encRat encRat) encBool := .rat_lt' (by fun_prop) (by fun_prop)
  have hgt1 : ComputableInPolyTime (fun p : ℚ × ℚ => decide (1 < p.1))
      (encProd encRat encRat) encBool := .rat_lt' (by fun_prop) (by fun_prop)
  have hinR : ComputableInPolySpace inR enc encBool :=
    (ComputableInPolySpace.of_polyTime
      ((ComputableInPolyTime.of_finite fun b : Bool × Bool => !b.1 && !b.2).comp
        (hlt0.prod hgt1))).comp (hc.prod hs)
  let c' (a : α) : ℚ := if inR a then c a else 2 / 3
  let s' (a : α) : ℚ := if inR a then s a else 1 / 3
  have hc' : ComputableInPolySpace c' enc encRat :=
    hinR.ite hc (.of_polyTime (.const (2 / 3 : ℚ)))
  have hs' : ComputableInPolySpace s' enc encRat :=
    hinR.ite hs (.of_polyTime (.const (1 / 3 : ℚ)))
  let O0 := V.toQIP3Oracle enc (p := fun _ => 0) (.of_polyTime (.const 0)) (.const 0)
  have hdV := O0.computableInPolySpace_dimV
  have hdM := O0.computableInPolySpace_dimM
  have hdV_sz : PolyBounded (fun a => (enc a).length) fun a => (O0.dimV a).size := by
    simpa only [length_encNat_eq_size] using hdV.polyBounded_length
  have hdM_sz : PolyBounded (fun a => (enc a).length) fun a => (O0.dimM a).size := by
    simpa only [length_encNat_eq_size] using hdM.polyBounded_length
  have hgap_le : ∀ a, |c' a - s' a| ≤ 1 := fun a => by
    cases hr : inR a
    · simp only [c', s', hr, Bool.false_eq_true, ↓reduceIte]
      norm_num
    · have h01 : 0 ≤ s a ∧ c a ≤ 1 := by
        simpa only [inR, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
          using hr
      simp only [c', s', hr, ↓reduceIte, abs_of_pos (sub_pos.mpr (hsc a))]
      linarith
  have hgapInv'_le : ∀ a, qip3FpGapInv (c' a) (s' a) ≤
      qip3FpGapInv (c a) (s a) + qip3FpGapInv (2 / 3) (1 / 3) := fun a => by
    cases hr : inR a <;> simp [c', s', hr]
  have hgapInv' : PolyBounded (fun a => (enc a).length) fun a => qip3FpGapInv (c' a) (s' a) := by
    growth_poly [hgapInv'_le]
  have hp := computableInPolySpace_qip3FpPrecision hdV hdM hc' hs'
  have hp_bd := polyBounded_qip3FpPrecision hdV_sz hdM_sz hgap_le hgapInv'
  refine mem_promiseClass_PSPACE_of_qip3Oracle (V.toQIP3Oracle enc hp hp_bd)
    (fun a => V.toQIP3Verifier (enc a)) hc hs hsc hgapInv (fun a hs0 hc1 => ?_)
    (fun a ha => ?_) (fun a ha => ?_)
  · have hr : inR a = true := by simp [inR, not_lt.mpr hs0, not_lt.mpr hc1]
    have hpeq : qip3FpPrecision (Fin (O0.dimV a)) (Fin (O0.dimM a)) (c' a) (s' a) =
        qip3FpPrecision (Fin (O0.dimV a)) (Fin (O0.dimM a)) (c a) (s a) := by
      simp [c', s', hr]
    have hap := V.toQIP3Oracle_approximates enc hp hp_bd a
    rw [hpeq] at hap
    exact hap
  · obtain ⟨_, strat, hstrat⟩ := hyes a ha
    exact (hstrat.trans (V.acceptProb_le_qipUnitaryValue_toQIPVerifier (enc a) strat)).trans_eq
      (V.qipUnitaryValue_toQIP3Verifier (enc a) (hmsg a (Or.inl ha))).symm
  · exact (V.qipUnitaryValue_toQIP3Verifier (enc a) (hmsg a (Or.inr ha))).trans_le
      ((V.qipUnitaryValue_toQIPVerifier_le_iff (enc a)).mpr (hno a ha))

/-- **Promise-`PSPACE` containment for uniform `≤ 3`-message quantum interactive proofs with
inverse-polynomial gap**: if a uniform verifier `V` exchanges at most `3` messages on every promise
instance and separates `X` at polynomial-space computable rational thresholds `c, s` satisfying
`1 ≤ (c a - s a) * q a` on every promise instance `a ∈ X.promise` for a polynomially bounded `q`
(which implies `s a < c a` and `1 / (c a - s a) ≤ q a` without division), then
`X ∈ promiseClass (PSPACE enc)`.

Off the promise the gap may fail (even `c a ≤ s a`): there `(c a, s a)` is replaced by
`(2 / 3, 1 / 3)` whenever the polynomial-space test `1 ≤ (c a - s a) * Q a` fails for an explicit
polynomial `Q ≥ q + 3`. Thresholds outside `[0, 1]` are permitted and handled by clamping the oracle
precision to `(2 / 3, 1 / 3)` while delegating the unclamped thresholds to
`mem_promiseClass_PSPACE_of_qip3Oracle`. -/
theorem mem_promiseClass_PSPACE_of_uniformQIP3 {α : Type} {enc : α ↪ List Bool}
    {X : PromiseProblem α} (V : UniformInteractiveVerifier)
    (hmsg : ∀ a ∈ X.promise, V.messageCount (enc a).length ≤ 3)
    {c s : α → ℚ} {q : α → ℕ}
    (hc : ComputableInPolySpace c enc encRat) (hs : ComputableInPolySpace s enc encRat)
    (hq : PolyBounded (fun a => (enc a).length) q)
    (hgap : ∀ a ∈ X.promise, (1 : ℚ) ≤ (c a - s a) * (q a : ℚ))
    (hyes : ∀ a ∈ X.yes, ∃ (p : ℕ) (strategy : V.Strategy (enc a).length p),
      (c a : ℝ) ≤ V.acceptProb (enc a) strategy)
    (hno : ∀ a ∈ X.no, ∀ (p : ℕ) (strategy : V.Strategy (enc a).length p),
      V.acceptProb (enc a) strategy ≤ (s a : ℝ)) :
    X ∈ promiseClass (PSPACE enc) := by
  obtain ⟨C, d, hqC⟩ := hq.exists_le
  let Q (a : α) : ℕ := C * ((enc a).length + 1) ^ d + 3
  have hQ : ComputableInPolySpace (fun a => (Q a : ℚ)) enc encRat :=
    .of_polyTime (ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp
      (((ComputableInPolyTime.unary_eval (.C C * (.X + 1) ^ d + 3)).comp
        (.encoding_length enc)).of_enc_eq fun a => by simp)))
  have hle : ComputableInPolyTime (fun p : ℚ × ℚ × ℚ => decide (1 ≤ (p.1 - p.2.1) * p.2.2))
      (encProd encRat (encProd encRat encRat)) encBool :=
    .rat_le' (.const 1) (.rat_mul' (.rat_sub' (.fst _ _) ((ComputableInPolyTime.fst _ _).comp
      (.snd _ _))) ((ComputableInPolyTime.snd _ _).comp (.snd _ _)))
  let ok (a : α) : Bool := decide ((1 : ℚ) ≤ (c a - s a) * (Q a : ℚ))
  have hok : ComputableInPolySpace ok enc encBool :=
    ((ComputableInPolySpace.of_polyTime hle).comp (hc.prod (hs.prod hQ)) :)
  have hokP : ∀ a ∈ X.promise, ok a = true := fun a ha => by
    have hcs := (lt_and_qip3FpGapInv_le (hgap a ha)).1
    have hqQ : (q a : ℚ) ≤ Q a := by exact_mod_cast (hqC a).trans (Nat.le_add_right _ 3)
    exact decide_eq_true ((hgap a ha).trans (mul_le_mul_of_nonneg_left hqQ (by linarith)))
  refine mem_promiseClass_PSPACE_of_uniformQIP3_of_gap V hmsg
    (c := fun a => if ok a then c a else 2 / 3) (s := fun a => if ok a then s a else 1 / 3)
    (q := Q) (hok.ite hc (.of_polyTime (.const _))) (hok.ite hs (.of_polyTime (.const _)))
    (.of_forall_le (C + 3) d fun a => ?_) (fun a => ?_) (fun a ha => ?_) (fun a ha => ?_)
  · rw [add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right 3 (pow_pos (Nat.succ_pos _) d)) _
  · cases h : ok a
    · have h3 : (3 : ℚ) ≤ Q a := by exact_mod_cast Nat.le_add_left 3 _
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith
    · simpa only [↓reduceIte, ok, decide_eq_true_eq] using h
  · simpa only [hokP a (Or.inl ha), ↓reduceIte] using hyes a ha
  · simpa only [hokP a (Or.inr ha), ↓reduceIte] using hno a ha

/-- **`PSPACE` containment for languages with uniform `≤ 3`-message quantum interactive proofs and
inverse-polynomial gap**. -/
theorem mem_PSPACE_of_uniformQIP3 {α : Type} {enc : α ↪ List Bool}
    {A : Set α} (V : UniformInteractiveVerifier)
    (hmsg : ∀ a, V.messageCount (enc a).length ≤ 3)
    {c s : α → ℚ} {q : α → ℕ}
    (hc : ComputableInPolySpace c enc encRat) (hs : ComputableInPolySpace s enc encRat)
    (hq : PolyBounded (fun a => (enc a).length) q)
    (hgap : ∀ a, (1 : ℚ) ≤ (c a - s a) * (q a : ℚ))
    (hyes : ∀ a ∈ A, ∃ (p : ℕ) (strategy : V.Strategy (enc a).length p),
      (c a : ℝ) ≤ V.acceptProb (enc a) strategy)
    (hno : ∀ a ∉ A, ∀ (p : ℕ) (strategy : V.Strategy (enc a).length p),
      V.acceptProb (enc a) strategy ≤ (s a : ℝ)) :
    A ∈ PSPACE enc :=
  ofSet_mem_promiseClass.mp <|
    mem_promiseClass_PSPACE_of_uniformQIP3 (X := PromiseProblem.ofSet A) V
      (fun a _ => hmsg a) hc hs hq (fun a _ => hgap a) hyes hno

/-- **`PromiseQIP(3) ⊆ promiseClass (PSPACE enc)`**: every promise problem decided by a uniform
quantum interactive proof with at most `3` messages lies in `promiseClass (PSPACE enc)`. -/
theorem PromiseQIPMessages_three_subset_promiseClass_PSPACE {α : Type} {enc : α ↪ List Bool} :
    PromiseQIPMessages 3 enc ⊆ promiseClass (PSPACE enc) := by
  rintro X ⟨V, hmsg, hyes, hno⟩
  refine mem_promiseClass_PSPACE_of_uniformQIP3 V (fun a _ => hmsg _)
    (c := fun _ => 2 / 3) (s := fun _ => 1 / 3) (q := fun _ => 3)
    (.of_polyTime (.const _)) (.of_polyTime (.const _)) (.const 3)
    (fun _ _ => by norm_num) (fun a ha => ?_) (fun a ha p strat => ?_)
  · obtain ⟨p, strat, hstrat⟩ := hyes a ha
    exact ⟨p, strat, by simpa using hstrat⟩
  · simpa using hno a ha p strat

/-- **`QIP(3) ⊆ PSPACE`**: every language decided by a uniform quantum interactive proof with at
most `3` messages lies in `PSPACE`. -/
theorem QIPMessages_three_subset_PSPACE {α : Type} {enc : α ↪ List Bool} :
    QIPMessages 3 enc ⊆ PSPACE enc :=
  fun _ hA => ofSet_mem_promiseClass.mp (PromiseQIPMessages_three_subset_promiseClass_PSPACE hA)

end Cslib.Complexity

end

/-! ### Concrete boundary, sharpness, and non-vacuity witnesses -/

namespace Cslib.Complexity

section Witnesses

open Cslib.Quantum Cslib.Complexity Cslib.Matrix.GaussianDyadic Turing.MultiTapeTM

/-- Structural sum over `k`-bit lists for fast kernel reduction of small `pathGap` witnesses. -/
private def sumBits : ℕ → (List Bool → ℤ) → ℤ
  | 0, f => f []
  | k + 1, f => sumBits k fun w => f (w ++ [false]) + f (w ++ [true])

private theorem sum_ofFn_eq_sumBits :
    ∀ (k : ℕ) (f : List Bool → ℤ), (∑ π : Fin k → Bool, f (List.ofFn π)) = sumBits k f
  | 0, f => by simp [sumBits]
  | k + 1, f => by
    rw [sum_bitString_succ]
    simp only [ofFn_snoc, sumBits]
    exact sum_ofFn_eq_sumBits k fun w => f (w ++ [false]) + f (w ++ [true])

private theorem pathGap_eq_sumBits (gs : List GateCode) (x y : List Bool) :
    pathGap gs x y = sumBits (hadamardCount gs) (pathTerm gs x y) :=
  sum_ofFn_eq_sumBits _ _

private theorem floorScaledDivSqrt_eq_of_cert {g out : ℤ} {scale den : ℕ} (q : ℕ)
    (h : let num := g.natAbs * scale
      q * q ≤ num * num / den ∧ num * num / den < (q + 1) * (q + 1) ∧
      (if g < 0 then (if q * q * den = num * num then -(q : ℤ) else -((q + 1 : ℕ) : ℤ))
        else (q : ℤ)) = out) :
    floorScaledDivSqrt g scale den = out := by
  rcases h with ⟨h1, h2, hout⟩
  have hq : Nat.sqrt (g.natAbs * scale * (g.natAbs * scale) / den) = q :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr h2)) (Nat.le_sqrt.mpr h1)
  simpa only [floorScaledDivSqrt, hq] using hout

private theorem fpRoundEntry_eq_of_cert {m p : ℕ} {gs : List PhaseGateCode}
    {row col : List Bool} {re im : ℤ} (qRe qIm : ℕ)
    (h : let rgs := PhaseGateCode.toRealCodes m gs
      let scale := 2 ^ p
      let den := 2 ^ hadamardCount rgs
      let gRe := sumBits (hadamardCount rgs) (pathTerm rgs (col ++ [false]) (row ++ [false]))
      let gIm := sumBits (hadamardCount rgs) (pathTerm rgs (col ++ [false]) (row ++ [true]))
      let nRe := gRe.natAbs * scale
      let nIm := gIm.natAbs * scale
      (qRe * qRe ≤ nRe * nRe / den ∧ nRe * nRe / den < (qRe + 1) * (qRe + 1) ∧
        (if gRe < 0 then (if qRe * qRe * den = nRe * nRe then -(qRe : ℤ)
          else -((qRe + 1 : ℕ) : ℤ)) else (qRe : ℤ)) = re) ∧
      (qIm * qIm ≤ nIm * nIm / den ∧ nIm * nIm / den < (qIm + 1) * (qIm + 1) ∧
        (if gIm < 0 then (if qIm * qIm * den = nIm * nIm then -(qIm : ℤ)
          else -((qIm + 1 : ℕ) : ℤ)) else (qIm : ℤ)) = im)) :
    PhaseGateCode.fpRoundEntry m gs p row col = ⟨re, im⟩ := by
  simp only [PhaseGateCode.fpRoundEntry, pathGap_eq_sumBits,
    floorScaledDivSqrt_eq_of_cert qRe h.1, floorScaledDivSqrt_eq_of_cert qIm h.2]

/-- Executable checks of `PhaseGateCode.fpRoundEntry` on `H`, `S`, `S⁻¹`, `S ∘ H`, `H ∘ H`, and the
empty `0`-qubit circuit (covering odd and even Hadamard counts, negative irrational rounding, and
imaginary entries). -/
private example :
    let h0 : PhaseGateCode := ⟨false, ⟨true, 0, []⟩⟩
    let s0 : PhaseGateCode := ⟨true, ⟨false, 0, []⟩⟩
    let sInv0 : PhaseGateCode := ⟨true, ⟨true, 0, []⟩⟩
    PhaseGateCode.fpRoundEntry 1 [h0] 4 [false] [false] = ⟨11, 0⟩ ∧
    PhaseGateCode.fpRoundEntry 1 [h0] 4 [true] [true] = ⟨-12, 0⟩ ∧
    PhaseGateCode.fpRoundEntry 1 [s0] 2 [true] [true] = ⟨0, 4⟩ ∧
    PhaseGateCode.fpRoundEntry 1 [sInv0] 2 [true] [true] = ⟨0, -4⟩ ∧
    PhaseGateCode.fpRoundEntry 1 [h0, s0] 4 [true] [true] = ⟨0, -12⟩ ∧
    PhaseGateCode.fpRoundEntry 1 [h0, h0] 2 [false] [false] = ⟨4, 0⟩ ∧
    PhaseGateCode.fpRoundEntry 1 [h0, h0] 2 [true] [false] = ⟨0, 0⟩ ∧
    PhaseGateCode.fpRoundEntry 0 [] 0 [] [] = ⟨1, 0⟩ :=
  ⟨fpRoundEntry_eq_of_cert 11 0 (by decide),
   fpRoundEntry_eq_of_cert 11 0 (by decide),
   fpRoundEntry_eq_of_cert 0 4 (by decide),
   fpRoundEntry_eq_of_cert 0 4 (by decide),
   fpRoundEntry_eq_of_cert 0 11 (by decide),
   fpRoundEntry_eq_of_cert 4 0 (by decide),
   fpRoundEntry_eq_of_cert 0 0 (by decide),
   fpRoundEntry_eq_of_cert 1 0 (by decide)⟩

/-- Sharpness of `WellFormed` in `PhaseGateCode.fpRoundEntry_eq_fpRoundMatrix`: an out-of-range
Hadamard code is skipped by `Circuit.ofPhaseCodes` (`⟨4, 0⟩`) but still counted by `pathGap`
(`⟨5, 0⟩`). -/
private example :
    let gs : List PhaseGateCode := [⟨false, ⟨true, 5, []⟩⟩]
    let z : Fin 1 → Bool := fun _ => false
    PhaseGateCode.fpRoundEntry 1 gs 2 (List.ofFn z) (List.ofFn z) ≠
      fpRoundMatrix 2 ((Circuit.ofPhaseCodes 1 gs).matrix : Matrix _ _ ℂ) z z := by
  intro gs z
  have hlhs : PhaseGateCode.fpRoundEntry 1 gs 2 (List.ofFn z) (List.ofFn z) = ⟨5, 0⟩ :=
    fpRoundEntry_eq_of_cert 5 0 (by decide)
  have hnone : PhaseGateCode.toPlacedGate? 1 ⟨false, ⟨true, 5, []⟩⟩ = none :=
    Option.not_isSome_iff_eq_none.mp (mt PhaseGateCode.isSome_toPlacedGate?_iff.mp (by decide))
  have hrhs :
      fpRoundMatrix 2 ((Circuit.ofPhaseCodes 1 gs).matrix : Matrix _ _ ℂ) z z = ⟨4, 0⟩ := by
    simp only [gs, Circuit.ofPhaseCodes, List.filterMap_cons, hnone, List.filterMap_nil,
      Circuit.matrix_nil, OneMemClass.coe_one, fpRoundMatrix, Matrix.map_apply,
      Matrix.one_apply_eq]
    ext <;> norm_num
  rw [hlhs, hrhs]
  decide

/-- Constant-turn helper verifier for `messageCount` boundary and sharpness witnesses. -/
private def constTurnVerifier (ts : List (List PhaseGateCode))
    (hts : ∀ gs ∈ ts, ∀ g ∈ gs, g.WellFormed 1) : UniformInteractiveVerifier where
  privateWidth n := n + 1
  messageWidth _ := 0
  exchangeTurns _ := ts
  finalTurn _ := []
  computableInPolyTime_privateWidth :=
    ComputableInPolyTime.unary_add' (.of_eq fun _ => rfl) (.const 1)
  computableInPolyTime_messageWidth := .const 0
  computableInPolyTime_exchangeTurns := .const ts
  computableInPolyTime_finalTurn := .const []
  le_privateWidth n := Nat.le_succ n
  privateWidth_pos n := Nat.succ_pos n
  wellFormed n gs hgs g hg := by
    rcases List.mem_append.mp hgs with hmem | hmem
    · have hw := hts gs hmem g hg
      rcases g with ⟨_ | _, gc⟩
      · change GateCode.WellFormed (n + 1 + 0) gc
        simpa using GateCode.WellFormed.shift (o := 0) (N := n + 1 + 0) (by omega) hw
      · exact ⟨hw.1, hw.2.1, fun i hi => lt_of_lt_of_le (hw.2.2 i hi) (by omega)⟩
    · simp only [List.mem_singleton] at hmem
      subst hmem
      simp at hg

/-- `messageCount` boundaries for `0, 1, 2, 3, 4` messages (with `messageWidth = 0`). -/
private example :
    let not0 : PhaseGateCode := ⟨false, ⟨false, 0, []⟩⟩
    let wfNot : ∀ g ∈ [not0], g.WellFormed 1 := by decide
    (constTurnVerifier [] (by simp)).messageCount 0 = 0 ∧
    (constTurnVerifier [[]] (by simp)).messageCount 0 = 1 ∧
    (constTurnVerifier [[not0]] (by simpa using wfNot)).messageCount 0 = 2 ∧
    (constTurnVerifier [[], [not0]] (by
      intro gs hgs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hgs
      rcases hgs with rfl | rfl
      · simp
      · exact wfNot)).messageCount 0 = 3 ∧
    (constTurnVerifier [[not0], []] (by
      intro gs hgs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hgs
      rcases hgs with rfl | rfl
      · exact wfNot
      · simp)).messageCount 0 = 4 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Sharpness of `V.messageCount x.length ≤ 3` in `qipUnitaryValue_toQIP3Verifier`: a `4`-message
verifier flipping qubit `0` in its first turn has value `1` on `[]`, while `toQIP3Verifier` drops
that first turn and has value `0`. -/
private example :
    let not0 : PhaseGateCode := ⟨false, ⟨false, 0, []⟩⟩
    let V := constTurnVerifier [[not0], []] (by
      intro gs hgs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hgs
      rcases hgs with rfl | rfl
      · decide
      · simp)
    V.messageCount 0 = 4 ∧
    qipUnitaryValue (V.toQIP3Verifier []) ≠ qipUnitaryValue (V.toQIPVerifier []) := by
  intro not0 V
  refine ⟨rfl, ?_⟩
  have hzero : qipUnitaryValue (V.toQIP3Verifier []) ≤ 0 := by
    have hge : ¬ (V.exchangeTurns ([] : List Bool).length).length < 2 := by decide
    rw [UniformInteractiveVerifier.toQIP3Verifier, dite_eq_right hge, qipUnitaryValue_reindex]
    change qipUnitaryValue (twoStepVerifier 3 1 0 [] [] []) ≤ 0
    refine (qipUnitaryValue_le_iff _).mpr fun d Q => ?_
    have hstep (t : Fin (3 / 2 + 1)) : (twoStepVerifier 3 1 0 [] [] []).step t = 1 := by
      simp [twoStepVerifier, turnUnitary_nil]
    have hfin : Q.finalState =
        unitaryEquiv (unitaryRight (Q.turn ⟨0, by decide⟩)) Q.initVec := by
      change Q.stateAfter (0 + 1) le_rfl = _
      rw [UnitaryProver.stateAfter, UnitaryProver.stateAfter, hstep, hstep,
        unitaryLeft_one, unitaryEquiv_one, unitaryEquiv_one]
    rw [UnitaryProver.acceptProb, hfin, Parallelization.Internal.acceptProbVec_unitaryRight]
    unfold acceptProbVec measureProb
    rw [Finset.sum_eq_zero]
    rintro ⟨⟨rv, rm⟩, q⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, twoStepVerifier,
      mem_accepting Nat.zero_lt_one] at hmem
    have hne : rv ≠ inputState 1 [] := fun heq => by
      simp [heq, inputState] at hmem
    simp [UnitaryProver.initVec, twoStepVerifier, reindexVec_apply, prodState_apply, ket_apply, hne]
  have hone : 1 ≤ qipUnitaryValue (V.toQIPVerifier []) := by
    let strat : V.Strategy 0 0 := fun _ => 1
    refine le_trans ?_ (V.acceptProb_le_qipUnitaryValue_toQIPVerifier [] strat)
    have hmap (C : Circuit 1) : C.mapWires (Fin.castAddEmb 0) = C := by
      have hid : PlacedGate.mapWires (Fin.castAddEmb (n := 1) 0) = id :=
        funext fun ⟨_, _, _⟩ => rfl
      simp only [Circuit.mapWires, hid, List.map_id]
    have hprob : V.acceptProb [] strat =
        Cslib.Quantum.acceptProb 1 [⟨false, 0, []⟩] [] := by
      let pg : PlacedGate 1 := ⟨0, 1, V.proverWires 0 0⟩
      let c0 : Circuit 1 := Circuit.ofCodes 1 [⟨false, 0, []⟩]
      have hint : (V.interaction 0 strat : Circuit 1) = c0 ++ ([pg, pg] : Circuit 1) := by
        change (Circuit.ofPhaseCodes 1 [not0]).mapWires (Fin.castAddEmb 0) ++ [pg] ++
            ((Circuit.ofPhaseCodes 1 []).mapWires (Fin.castAddEmb 0) ++ [pg] ++ []) ++
            (Circuit.ofPhaseCodes 1 []).mapWires (Fin.castAddEmb 0) = _
        rw [hmap, hmap]
        rfl
      change measureProb (Circuit.eval (n := 1) (V.interaction 0 strat : Circuit 1)
          (ket (inputState 1 []))) (accepting 1) =
        measureProb (Circuit.eval (n := 1) c0 (ket (inputState 1 []))) (accepting 1)
      rw [hint, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil]
      simp only [pg, PlacedGate.eval, PlacedGate.matrix, map_one, unitaryEquiv_one]
    have hnil : Cslib.Quantum.acceptProb 1 [] [] = 0 := by
      change measureProb (Circuit.eval [] (ket (inputState 1 []))) (accepting 1) = 0
      rw [Circuit.eval_nil, measureProb_ket]
      simp [mem_accepting Nat.zero_lt_one, inputState]
    rw [hprob, show ([⟨false, 0, []⟩] : List GateCode) = [] ++ [⟨false, 0, []⟩] from rfl,
      acceptProb_append_not Nat.zero_lt_one [] [], hnil]
    norm_num
  linarith

/-- Concrete input-reading exact `3`-message verifier using `H` and `S` on the message qubit
`n + 1` (leaving private qubit `0` equal to `x.headD false`). -/
private def headBitQIP3Verifier : UniformInteractiveVerifier where
  privateWidth n := n + 1
  messageWidth _ := 1
  exchangeTurns n := [[], [⟨false, ⟨true, n + 1, []⟩⟩, ⟨true, ⟨false, n + 1, []⟩⟩]]
  finalTurn _ := []
  computableInPolyTime_privateWidth := by fun_prop
  computableInPolyTime_messageWidth := .const 1
  computableInPolyTime_exchangeTurns := by fun_prop
  computableInPolyTime_finalTurn := .const []
  le_privateWidth n := Nat.le_succ n
  privateWidth_pos n := Nat.succ_pos n
  wellFormed n gs hgs g hg := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hgs
    rcases hgs with (rfl | rfl) | rfl
    · simp at hg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp [PhaseGateCode.WellFormed, GateCode.WellFormed]
    · simp at hg

private theorem headBitQIP3Verifier_acceptProb (x : List Bool) {p : ℕ}
    (strat : headBitQIP3Verifier.Strategy x.length p) :
    headBitQIP3Verifier.acceptProb x strat = if x.headD false then 1 else 0 := by
  let n := x.length
  let N := n + 1 + 1 + p
  have hN : 0 < N := by omega
  have h1 {k : ℕ} (e : Fin k ↪ Fin N) (U : Gate k) (he : ∀ i, e i ≠ ⟨0, hN⟩) (φ : Qubits N) :
      measureProb (unitaryEquiv (place e U) φ) (accepting N) = measureProb φ (accepting N) :=
    measureProb_unitaryEquiv_place_of_agreeOff e U φ fun y z hyz => by
      rw [mem_accepting hN, mem_accepting hN, hyz ⟨0, hN⟩ he]
  have hlt : n + 1 < n + 1 + 1 := Nat.lt_succ_self _
  let e1 : Fin 1 ↪ Fin (n + 1 + 1) :=
    ⟨![⟨n + 1, hlt⟩], fun i j _ => Subsingleton.elim i j⟩
  let vw : Fin (n + 1 + 1) ↪ Fin N := Fin.castAddEmb p
  let pw : Fin (1 + p) ↪ Fin N := blockEmb (n + 1) (Nat.add_assoc _ _ _).ge
  let s0 : Gate (1 + p) := strat ⟨0, show 0 < 2 by omega⟩
  let s1 : Gate (1 + p) := strat ⟨1, show 1 < 2 by omega⟩
  let gList : Circuit N :=
    [⟨1 + p, s0, pw⟩, (⟨1, Gate.hadamard, e1⟩ : PlacedGate (n + 1 + 1)).mapWires vw,
     (PlacedGate.ctrlPhase false e1).mapWires vw, ⟨1 + p, s1, pw⟩]
  have hint : (headBitQIP3Verifier.interaction x.length strat : Circuit N) = gList := by
    change Circuit.mapWires vw [] ++ [⟨1 + p, s0, pw⟩] ++
        (Circuit.mapWires vw (Circuit.ofPhaseCodes (n + 1 + 1)
          [⟨false, ⟨true, n + 1, []⟩⟩, ⟨true, ⟨false, n + 1, []⟩⟩]) ++
          [⟨1 + p, s1, pw⟩] ++ []) ++ Circuit.mapWires vw [] = _
    simp only [Circuit.ofPhaseCodes, List.filterMap_cons, List.filterMap_nil,
      PhaseGateCode.toPlacedGate?, GateCode.toPlacedGate?, dite_eq_left hlt,
      Circuit.mapWires, List.map_nil, List.map_cons, List.nil_append, List.append_nil,
      List.cons_append, gList, e1]
  have hpw : ∀ j : Fin (1 + p), pw j ≠ ⟨0, hN⟩ := fun j h => by
    have hv : j.val + (n + 1) = 0 := congrArg Fin.val h
    omega
  have he1 : ∀ j : Fin 1, (e1.trans vw) j ≠ ⟨0, hN⟩ := fun j h => by
    fin_cases j
    have hv : n + 1 = 0 := congrArg Fin.val h
    omega
  change measureProb (Circuit.eval (n := N)
    (headBitQIP3Verifier.interaction x.length strat : Circuit N)
    (ket (inputState N x))) (accepting N) = _
  rw [hint]
  dsimp only [gList]
  rw [Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil]
  dsimp only [PlacedGate.eval, PlacedGate.matrix, PlacedGate.mapWires, PlacedGate.ctrlPhase]
  rw [h1 pw s1 hpw, h1 (e1.trans vw) _ he1, h1 (e1.trans vw) _ he1, h1 pw s0 hpw, measureProb_ket]
  have h0 : inputState N x ⟨0, hN⟩ = x.headD false := by
    simp [inputState, List.getD_eq_getElem?_getD, List.head?_eq_getElem?]
  simp only [mem_accepting hN, h0]

/-- Non-vacuity of `QIPMessages_three_subset_PSPACE` and `mem_promiseClass_PSPACE_of_uniformQIP3`:
`{x | x.headD false = true}` (nonempty with nonempty complement) is witnessed by an exact
`3`-message `H`+`S` verifier, and `mem_promiseClass_PSPACE_of_uniformQIP3` also applies at a
non-constant inverse-polynomial gap `c x = 1 / 2 + 1 / (x.length + 2)`, `s x = 1 / 2`. -/
private example :
    let A : Set (List Bool) := {x | x.headD false = true}
    (∀ n, headBitQIP3Verifier.messageCount n = 3) ∧
    [true] ∈ A ∧ [] ∉ A ∧
    A ∈ QIPMessages 3 encBits ∧
    A ∈ PSPACE encBits ∧
    PromiseProblem.ofSet A ∈ promiseClass (PSPACE encBits) := by
  intro A
  have hmem : A ∈ QIPMessages 3 encBits := by
    refine ⟨headBitQIP3Verifier, fun _ => le_rfl, fun x hx => ⟨0, fun _ => 1, ?_⟩,
      fun x hx _ strat => ?_⟩
    · have hx' : x.headD false = true := hx
      change (2 / 3 : ℝ) ≤ headBitQIP3Verifier.acceptProb x (fun _ => 1)
      rw [headBitQIP3Verifier_acceptProb, hx']
      norm_num
    · have hx' : x.headD false = false := Bool.eq_false_iff.mpr hx
      exact (headBitQIP3Verifier_acceptProb x strat).trans_le (by
        rw [hx']
        norm_num)
  have hqPT : ComputableInPolyTime (fun x : List Bool => x.length + 2) encBits encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (.encoding_length encBits) (.const 2))
  have hcPT : ComputableInPolyTime
      (fun x : List Bool => (1 / 2 : ℚ) + ((x.length + 2 : ℕ) : ℚ)⁻¹) encBits encRat :=
    ComputableInPolyTime.rat_add' (.const (1 / 2 : ℚ))
      (ComputableInPolyTime.rat_inv' (ComputableInPolyTime.rat_natCast.comp hqPT))
  have hinv : PromiseProblem.ofSet A ∈ promiseClass (PSPACE encBits) :=
    mem_promiseClass_PSPACE_of_uniformQIP3 headBitQIP3Verifier (fun _ _ => le_rfl)
      (c := fun x => 1 / 2 + ((x.length + 2 : ℕ) : ℚ)⁻¹) (s := fun _ => 1 / 2)
      (q := fun x => x.length + 2)
      (.of_polyTime hcPT) (.of_polyTime (.const (1 / 2 : ℚ)))
      ⟨fun n => n + 2, by fun_prop, fun _ => le_rfl⟩
      (fun x _ => by
        have hne : ((x.length + 2 : ℕ) : ℚ) ≠ 0 := by positivity
        rw [add_sub_cancel_left, inv_mul_cancel₀ hne])
      (fun x hx => ⟨0, fun _ => 1, by
        have hx' : x.headD false = true := hx
        have hle : (((x.length + 2 : ℕ) : ℝ))⁻¹ ≤ 1 / 2 := by
          rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]
          exact_mod_cast Nat.le_add_left 2 x.length
        change _ ≤ headBitQIP3Verifier.acceptProb x (fun _ => 1)
        rw [headBitQIP3Verifier_acceptProb, hx']
        simp only [↓reduceIte, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
          Rat.cast_inv, Rat.cast_natCast]
        linarith⟩)
      (fun x hx _ strat => by
        have hx' : x.headD false = false := Bool.eq_false_iff.mpr hx
        exact (headBitQIP3Verifier_acceptProb x strat).trans_le (by
          rw [hx']
          norm_num))
  exact ⟨fun _ => rfl, rfl, by simp [A], hmem, QIPMessages_three_subset_PSPACE hmem, hinv⟩

/-- Out-of-`[0, 1]` threshold clamping witness (with exponentially large `c x = 2 ^ x.length + 1`
on no-instances and `s x = -1 / 2` on yes-instances) for `mem_promiseClass_PSPACE_of_uniformQIP3`,
plus `0`-message (`messageWidth = 0`) verifier. -/
private example :
    let V0 := constTurnVerifier [] (by simp)
    (∀ n, V0.messageCount n = 0) ∧
    PromiseProblem.ofSet {x : List Bool | x.headD false = true} ∈
      promiseClass (PSPACE encBits) := by
  intro V0
  refine ⟨fun _ => rfl, ?_⟩
  let c : List Bool → ℚ := fun x => if x.headD false then 0 else ((2 ^ x.length : ℕ) : ℚ) + 1
  let s : List Bool → ℚ := fun x => if x.headD false then -1 / 2 else 1
  have hhd : ComputableInPolyTime (fun x : List Bool => x.headD false) encBits encBool :=
    (ComputableInPolyTime.bitsGetDWithInput (.of_eq fun _ => rfl) (.const 0) false).of_enc_eq
      fun x => by cases x <;> rfl
  have hc : ComputableInPolyTime c encBits encRat :=
    ComputableInPolyTime.ite hhd (.const 0)
      (ComputableInPolyTime.rat_add'
        (ComputableInPolyTime.rat_natCast.comp
          (ComputableInPolyTime.binary_two_pow.comp (.encoding_length encBits)))
        (.const 1))
  have hs : ComputableInPolyTime s encBits encRat :=
    ComputableInPolyTime.ite hhd (.const (-1 / 2 : ℚ)) (.const 1)
  refine mem_promiseClass_PSPACE_of_uniformQIP3 V0 (fun _ _ => Nat.zero_le 3)
    (c := c) (s := s) (q := fun _ => 2)
    (.of_polyTime hc) (.of_polyTime hs) (.const 2)
    (fun x _ => by
      cases hx : x.headD false
      · have h1 : (1 : ℚ) ≤ ((2 ^ x.length : ℕ) : ℚ) := by exact_mod_cast Nat.one_le_two_pow
        simp only [c, s, hx, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat]
        linarith
      · simp only [c, s, hx, ↓reduceIte, Nat.cast_ofNat]
        norm_num)
    (fun x hx => ⟨0, fun i => Fin.elim0 i, by
      have hx' : x.headD false = true := hx
      simp only [c, hx', ↓reduceIte, Rat.cast_zero]
      exact V0.acceptProb_nonneg x (fun i => Fin.elim0 i)⟩)
    (fun x hx _ strat => by
      have hx' : x.headD false = false := Bool.eq_false_iff.mpr hx
      simp only [s, hx', Bool.false_eq_true, ↓reduceIte, Rat.cast_one]
      exact V0.acceptProb_le_one x strat)

/-- Off-promise gap-violation boundary for `mem_promiseClass_PSPACE_of_uniformQIP3`: the gap is
only required on `X.promise`, so equal thresholds `c = s = 0` are accepted off the promise. -/
private example : (⟨∅, ∅, disjoint_bot_left⟩ : PromiseProblem (List Bool)) ∈
    promiseClass (PSPACE encBits) :=
  mem_promiseClass_PSPACE_of_uniformQIP3 (constTurnVerifier [] (by simp)) (fun _ _ => Nat.zero_le 3)
    (c := fun _ => 0) (s := fun _ => 0) (q := fun _ => 1) (.of_polyTime (.const 0))
    (.of_polyTime (.const 0)) (.const 1) (fun _ h => h.elim (·.elim) (·.elim)) (fun _ h => h.elim)
    (fun _ h => h.elim)

end Witnesses

end Cslib.Complexity
