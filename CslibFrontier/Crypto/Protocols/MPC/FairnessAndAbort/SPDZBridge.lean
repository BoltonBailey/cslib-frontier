/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.SPDZ
public import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.MacCheck
public import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit.Active
public import CslibFrontier.Crypto.Protocols.MPC.FairnessAndAbort.Hierarchy
public import CslibFrontier.Languages.Probabilistic.Sharing

import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Algebra.Field.ZMod

/-!
# Static-Shift Single-Batch SPDZ Unanimous Abort and Per-Party MAC Output-Opening Gadget

This module provides three components over prime fields `ZMod q`:

1. **`ℝ` / `ℝ≥0` lifts of `SPDZ.macCheckProtocol`** (`spdz_macCheck_honest_complete_prob`,
   `spdz_macCheck_forged_output_prob_le`, `spdz_macCheck_forged_output_succProbability_le`).
2. **Intermediate step — static-shift single-batch SPDZ unanimous abort (`#5293`):** wraps
   `SPDZCircuit.Active.spdzStaticShiftSingleBatchReal_closeTo_sim` into `UnanimousAbort`
   (`spdzStaticShiftSingleBatchRealModel`, `spdzStaticShiftSingleBatch_unanimousAbort`, error
   `2 / q`). As documented in `CslibFrontier/Crypto/Protocols/MPC/SPDZCircuit/Active.lean`, this is
   an **intermediate step** tracked under `#5293` (static opening shifts, load-bearing withheld
   check, abstracted `MACCheck` transport), **not** the full active SPDZ online-phase security
   theorem of [DamgardPastroSmartZakarias2012], Fig. 1 or
   [DamgardKellerLarraiaPastroSchollSmart2013], Fig. 10.
3. **Original standalone trusted-dealer per-party MAC output-opening gadget (`1 / q`):**
   models a standalone broadcast output-opening phase (NOT an arithmetic-circuit MPC evaluation
   protocol and NOT attributed to [DamgardPastroSmartZakarias2012] or
   [DamgardKellerLarraiaPastroSchollSmart2013]) where an ideal dealer distributes fresh additive
   shares `v` of a target output `y` via `Cslib.ProbComp.sampleAdditiveShares` together with
   per-party MAC tags `t_{j, w} = α · v_{j, w} + β_{j, w}` under uniform global MAC key `α` and
   hidden uniform blinding offsets `β`. A realizable rushing opening adversary
   (`PerPartyMacOpeningAdversary`) observes `(v, t)` — never `α` or `β` — before fixing corrupt
   broadcasts `(v̂_{j, w}, t̂_{j, w})`; only after broadcasts are fixed are `(α, β)` revealed for
   purely public verification (`publicPerPartyMacCheck`, `publicPerPartyMacBlame`,
   `publicPerPartyMacReconstruct`, zero coalition or adversary oracle arguments). Achieves honest
   completeness (`Pr = 1`), deterministic zero false accusation (`Pr = 0`), forged-output soundness
   (`≤ 1 / q`), and `IdentifiableAbort k ((1 : ℝ≥0) / q)` for every corruption threshold `k`.

## References

* A step toward [I. Damgård, V. Pastro, N. Smart, S. Zakarias, *Multiparty Computation from
  Somewhat Homomorphic Encryption*][DamgardPastroSmartZakarias2012], §2 and Fig. 1 (Section 2 only;
  full active SPDZ online security remains open under `#5293`).
* A step toward [I. Damgård, M. Keller, E. Larraia, V. Pastro, P. Scholl, N. P. Smart, *Practical
  Covertly Secure MPC for Dishonest Majority — Or: Breaking the SPDZ
  Limits*][DamgardKellerLarraiaPastroSchollSmart2013], §5.1, Lemma 1; App. D.1, Fig. 10 (Section 2
  only; tracked under `#5293`).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.FairnessAndAbort

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Malicious Cslib.Crypto.Protocols.MPC.SPDZ Cslib.Probability
open scoped NNReal

/-! ### 1. `ℝ` / `ℝ≥0` Lifts of `SPDZ.macCheckProtocol` Completeness & Soundness -/

section SPDZMacCheckLifts

variable {q m inCount outCount : ℕ}

/-- Real-valued honest completeness (`Pr[...] = 1`) of `SPDZ.macCheckProtocol` on any honestly
evaluated arithmetic circuit `C` (lifting `eval_snd_macCheckProtocol_circuit_eq_pure_true`). -/
theorem spdz_macCheck_honest_complete_prob [NeZero m]
    {Coins Comm : Type} [AddCommMonoid Coins] [AddCommMonoid Comm] [DecidableEq Comm]
    (sampleCoins : ProbComp Coins) (commit : ZMod q → Coins → Comm)
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {alpha : ZMod q}
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (keyShares : Fin m → ZMod q)
    (weights : Fin (circuitBatchLen C) → ZMod q)
    (hinputs : ∀ i, (inputs i).Valid alpha)
    (htriples : ∀ g, (triples g).Valid alpha)
    (hkey : (∑ i : Fin m, keyShares i) = alpha) :
    Pr[((macCheckProtocol q m (circuitBatchLen C) sampleCoins commit).evalWith noOracleWorld
      (circuitPartyCheckInput (evalAuthCircuit C inputs triples) keyShares weights)).map
      fun res => decide (∀ i : Fin m, res.2 i = true)] = 1 := by
  have h := eval_snd_macCheckProtocol_circuit_eq_pure_true sampleCoins commit C inputs triples
    keyShares weights hinputs htriples hkey
  have hcomp :
      ((macCheckProtocol q m (circuitBatchLen C) sampleCoins commit).evalWith noOracleWorld
        (circuitPartyCheckInput (evalAuthCircuit C inputs triples) keyShares weights)).map
        (fun res => decide (∀ i : Fin m, res.2 i = true)) =
      (((macCheckProtocol q m (circuitBatchLen C) sampleCoins commit).evalWith noOracleWorld
        (circuitPartyCheckInput (evalAuthCircuit C inputs triples) keyShares weights)).map
        Prod.snd).map (fun f => decide (∀ i : Fin m, f i = true)) := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, h, PMF.pure_map]
  simp

/-- Real-valued `≤ 2 / q` forged-output acceptance bound for `SPDZ.macCheckSoundnessGame` on an
arithmetic circuit `C` (lifting `probability_macCheckSoundnessGame_le` to `Pr[...] : ℝ`). -/
theorem spdz_macCheck_forged_output_prob_le [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    (htriples : ∀ g, (triples g).c.secret = (triples g).a.secret * (triples g).b.secret)
    (hne : ∃ j, (evalAuthCircuitWith C inputs triples mulShifts outShifts).openedOutputs j ≠
      C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret) j)
    (deltaShift : (Fin (circuitBatchLen C) → ZMod q) → ZMod q) :
    Pr[macCheckSoundnessGame q (circuitBatchLen C)
      (circuitBatchError (evalAuthCircuitWith C inputs triples mulShifts outShifts))
      deltaShift] ≤ 2 / (q : ℝ) :=
  probability_macCheckSoundnessGame_le
    (circuitBatchError_ne_zero_of_output_ne C inputs triples mulShifts outShifts htriples hne)
    deltaShift

/-- `ℝ≥0` `Game.succProbability ≤ 2 / q` forged-output bound for `SPDZ.macCheckSoundnessGame`. -/
theorem spdz_macCheck_forged_output_succProbability_le [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    (htriples : ∀ g, (triples g).c.secret = (triples g).a.secret * (triples g).b.secret)
    (hne : ∃ j, (evalAuthCircuitWith C inputs triples mulShifts outShifts).openedOutputs j ≠
      C.eval (arithInterpretation (ZMod q)) (fun i => (inputs i).secret) j)
    (deltaShift : (Fin (circuitBatchLen C) → ZMod q) → ZMod q) :
    Game.succProbability (ProbComp.eval (macCheckSoundnessGame q (circuitBatchLen C)
      (circuitBatchError (evalAuthCircuitWith C inputs triples mulShifts outShifts))
      deltaShift)) ≤ (2 : ℝ≥0) / q := by
  have h := spdz_macCheck_forged_output_prob_le C inputs triples mulShifts outShifts htriples
    hne deltaShift
  rw [← NNReal.coe_le_coe]
  simpa [Game.succProbability, NNReal.coe_div] using h

/-- For every modulus `q ≥ 3`, the SPDZ soundness error `(2 : ℝ≥0) / q` is strictly below `1`. -/
theorem spdz_error_lt_one {q : ℕ} (hq : 3 ≤ q) : ((2 : ℝ≥0) / q) < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_natCast, NNReal.coe_one]
  have hpos : (0 : ℝ) < (q : ℝ) := by positivity
  rw [div_lt_one hpos]
  exact_mod_cast (show 2 < q by omega)

scoped grind_pattern spdz_error_lt_one => (2 : ℝ≥0) / q

/-- For every modulus `q ≥ 2`, the per-party MAC error `(1 : ℝ≥0) / q` is strictly less than `1`. -/
theorem perPartyMac_error_lt_one {q : ℕ} (hq : 2 ≤ q) : ((1 : ℝ≥0) / q) < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
  have hpos : (0 : ℝ) < (q : ℝ) := by positivity
  rw [div_lt_one hpos]
  exact_mod_cast (show 1 < q by omega)

scoped grind_pattern perPartyMac_error_lt_one => (1 : ℝ≥0) / q

end SPDZMacCheckLifts

/-! ### 2. Intermediate Step: Static-Shift Single-Batch SPDZ Unanimous Abort (`#5293`) -/

section SPDZStaticShiftUnanimousAbort

variable {q m inCount outCount : ℕ}

/-- Per-party input type for evaluating an arithmetic circuit with wire ownership `owner`: party `i`
supplies field elements for all input wires `j` with `owner j = i`. -/
abbrev SPDZPartyInput (q : ℕ) {m inCount : ℕ} (owner : Fin inCount → Fin m) (i : Fin m) : Type :=
  {j : Fin inCount // owner j = i} → ZMod q

/-- Assemble the global circuit input vector `Fin inCount → ZMod q` from per-party inputs. -/
@[expose] def assembleSPDZInputs (owner : Fin inCount → Fin m)
    (t : ∀ i : Fin m, SPDZPartyInput q owner i) : Fin inCount → ZMod q :=
  fun j => t (owner j) ⟨j, rfl⟩

/-- Projection lemma for `assembleSPDZInputs`. -/
@[simp, scoped grind =]
theorem assembleSPDZInputs_apply (owner : Fin inCount → Fin m)
    (t : ∀ i : Fin m, SPDZPartyInput q owner i) (j : Fin inCount) :
    assembleSPDZInputs owner t j = t (owner j) ⟨j, rfl⟩ := rfl

/-- Deterministic ideal `OptFunctionality` computing arithmetic circuit `C` over `ZMod q`
(defaulting missing corrupted inputs to `0`). -/
@[expose] noncomputable def spdzCircuitFunctionality
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m) :
    OptFunctionality (Fin m) (SPDZPartyInput q owner) (fun _ => Fin outCount → ZMod q) :=
  OptFunctionality.ofDeterministic fun xOpt _ =>
    C.eval (arithInterpretation (ZMod q)) fun j =>
      match xOpt (owner j) with
      | some f => f ⟨j, rfl⟩
      | none => 0

private theorem spdzCircuitFunctionality_patch_self
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    (I : Finset (Fin m)) (t : ∀ i : Fin m, SPDZPartyInput q owner i) :
    spdzCircuitFunctionality C owner (patchOptInput I t (fun i => some (t i.val))) =
      PMF.pure fun _ => C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t) := by
  simp only [spdzCircuitFunctionality, OptFunctionality.ofDeterministic, patchOptInput_some_self]
  rfl

/-- Pre-check online transcript and public `MACCheck` weights emitted to a nonempty corrupt
coalition `I` in the static-shift single-batch SPDZ model (`SPDZCircuit.Active`, `#5293`). -/
@[ext] structure SPDZAdversaryView (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) where
  /-- Corrupt pre-check online transcript (with `openedOutputs` withheld per `#5293`). -/
  transcript : AuthCircuitStaticShiftTranscript C I
  /-- Public random `MACCheck` weights. -/
  macWeights : Fin (circuitBatchLen C) → ZMod q

/-- Adversary output view for the static-shift single-batch SPDZ model: `none` when `I = ∅` and
`some view` when `I.Nonempty`. -/
abbrev SPDZStaticShiftAdvOut (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) : Type :=
  Option (SPDZAdversaryView C I)

/-- Honest (zero-shift) static-shift adversary for `SPDZCircuit.Active`. -/
@[expose] def AuthCircuitStaticShiftAdversary.honest
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (I : Finset (Fin m)) :
    AuthCircuitStaticShiftAdversary C I where
  mulShifts := fun _ => (0, 0)
  outShifts := fun _ => 0
  deltaShift := fun _ _ => 0

/-- Convert an `AuthCircuitStaticShiftView` into an `ExecutionOutcome` with unanimous abort
(no blame oracle). -/
@[expose] def spdzStaticShiftViewToOutcome {C : Circuit (arithSignature (ZMod q)) inCount outCount}
    {I : Finset (Fin m)} (v : AuthCircuitStaticShiftView C I) :
    ExecutionOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I (SPDZStaticShiftAdvOut C I) :=
  let a : SPDZStaticShiftAdvOut C I :=
    if I.Nonempty then some ⟨v.transcript, v.macWeights⟩ else none
  match v.outcome with
  | some y => ⟨fun _ _ => some y, a⟩
  | none => ⟨fun _ _ => none, a⟩

/-- **Intermediate step (`#5293`)**: `RealModel` wrapping
`SPDZCircuit.Active.spdzStaticShiftSingleBatchReal` (static opening shifts, single-batch check
with load-bearing withheld `openedOutputs`, abstracted `MACCheck` transport, unanimous delivery or
abort with zero blame oracle). For `I = ∅` (all parties honest), executes with zero shifts. -/
@[expose] noncomputable def spdzStaticShiftSingleBatchRealModel [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m) :
    RealModel.{0, 0} (Fin m) (SPDZPartyInput q owner) (fun _ => Fin outCount → ZMod q) where
  Adv I := if I.Nonempty then AuthCircuitStaticShiftAdversary C I else PUnit
  baseline I :=
    if h : I.Nonempty then
      cast (by simp [h]) (AuthCircuitStaticShiftAdversary.honest C I)
    else
      cast (by simp [h]) PUnit.unit
  AdvOut {I} _ := SPDZStaticShiftAdvOut C I
  exec {I} adv t :=
    let rawAdv : AuthCircuitStaticShiftAdversary C I :=
      if h : I.Nonempty then cast (by simp [h]) adv
      else AuthCircuitStaticShiftAdversary.honest C I
    (ProbComp.eval (spdzStaticShiftSingleBatchReal C I (assembleSPDZInputs owner t) rawAdv)).map
      spdzStaticShiftViewToOutcome

/-- Honest zero-shift adversary in `spdzStaticShiftSingleBatchRealModel C owner`. -/
@[expose] def spdzStaticShiftSingleBatchHonestAdv [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    (I : Finset (Fin m)) : (spdzStaticShiftSingleBatchRealModel C owner).Adv I :=
  if h : I.Nonempty then
    cast (by simp [spdzStaticShiftSingleBatchRealModel, h])
      (AuthCircuitStaticShiftAdversary.honest C I)
  else
    cast (by simp [spdzStaticShiftSingleBatchRealModel, h]) PUnit.unit

private theorem spdzStaticShiftSingleBatchRealModel_exec_honest [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    (I : Finset (Fin m)) (t : ∀ i : Fin m, SPDZPartyInput q owner i) :
    (spdzStaticShiftSingleBatchRealModel C owner).exec
        (spdzStaticShiftSingleBatchHonestAdv C owner I) t =
      (ProbComp.eval (spdzStaticShiftSingleBatchReal C I (assembleSPDZInputs owner t)
        (AuthCircuitStaticShiftAdversary.honest C I))).map spdzStaticShiftViewToOutcome := by
  by_cases h : I.Nonempty
  · simp only [spdzStaticShiftSingleBatchRealModel, spdzStaticShiftSingleBatchHonestAdv, h,
      ↓reduceDIte]
    refine congrArg (PMF.map spdzStaticShiftViewToOutcome) (congrArg ProbComp.eval
      (congrArg (spdzStaticShiftSingleBatchReal C I (assembleSPDZInputs owner t)) ?_))
    exact (cast_cast _ _ _).trans (cast_eq _ _)
  · simp only [spdzStaticShiftSingleBatchRealModel, spdzStaticShiftSingleBatchHonestAdv, h,
      ↓reduceDIte]

private theorem ne_univ_of_card_le_sub_one [NeZero m] {I : Finset (Fin m)} (hI : I.card ≤ m - 1) :
    I ≠ Finset.univ := by
  intro huniv
  subst huniv
  have hcard : (Finset.univ : Finset (Fin m)).card = m := Fintype.card_fin m
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  omega

/-- **Intermediate step (`#5293`) — honest completeness (`Pr = 1`)**: under the honest zero-shift
adversary, `spdzStaticShiftSingleBatchRealModel` delivers the exact circuit output `C.eval ...` to
every honest party with probability `1`. -/
theorem spdzStaticShiftSingleBatch_honest_complete_prob [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    {I : Finset (Fin m)} (hI : I.card ≤ m - 1)
    (t : ∀ i : Fin m, SPDZPartyInput q owner i) :
    Pr[(spdzStaticShiftSingleBatchRealModel C owner).exec
        (spdzStaticShiftSingleBatchHonestAdv C owner I) t,
      {o | ∀ (i : Fin m) (hi : i ∉ I),
        o.honestOut i hi =
          some (C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t))}] = 1 := by
  have heq := eval_spdzStaticShiftSingleBatchReal_eq_sim_of_zero_shifts C I
    (ne_univ_of_card_le_sub_one hI) (assembleSPDZInputs owner t)
    (AuthCircuitStaticShiftAdversary.honest C I) rfl rfl
  let y := C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t)
  let E : Set (ExecutionOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I
      (SPDZStaticShiftAdvOut C I)) :=
    {o | ∀ (i : Fin m) (hi : i ∉ I), o.honestOut i hi = some y}
  let μ := (ProbComp.eval (spdzStaticShiftSingleBatchSim C I y
    (AuthCircuitStaticShiftAdversary.honest C I))).map spdzStaticShiftViewToOutcome
  have hto : μ.toOuterMeasure E = 1 := by
    rw [PMF.toOuterMeasure_apply]
    have hcongr : (∑' o, E.indicator μ o) = ∑' o, μ o := tsum_congr fun o => by
      by_cases hm : μ o = 0
      · by_cases hmem : o ∈ E <;> simp [Set.indicator, hmem, hm]
      · have ho : o ∈ μ.support := (PMF.mem_support_iff μ o).mpr hm
        supp_cases ho [μ] with ⟨v, hv, rfl⟩
        have hvout := outcome_of_mem_support_spdzStaticShiftSingleBatchSim C I y
          (AuthCircuitStaticShiftAdversary.honest C I) hv
        simp only [AuthCircuitStaticShiftAdversary.honest, and_self, decide_true,
          ↓reduceIte] at hvout
        exact Set.indicator_of_mem (fun _ _ => by simp [spdzStaticShiftViewToOutcome, hvout]) _
    rw [hcongr, μ.tsum_coe]
  rw [spdzStaticShiftSingleBatchRealModel_exec_honest, heq]
  exact (congrArg ENNReal.toReal hto).trans ENNReal.toReal_one

/-- **Intermediate step (`#5293`) — forged-output soundness (`Pr ≤ 2 / q`)**: in the static-shift
single-batch withheld-output model (`SPDZCircuit.Active`), for any coalition of size `≤ m - 1`,
the probability that any honest party accepts an output differing from `C.eval ...` is at most
`2 / q`. -/
theorem spdzStaticShiftSingleBatch_forged_output_prob_le [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    {I : Finset (Fin m)} (hI : I.card ≤ m - 1)
    (adv : (spdzStaticShiftSingleBatchRealModel C owner).Adv I)
    (t : ∀ i : Fin m, SPDZPartyInput q owner i) :
    let y := C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t)
    Pr[(spdzStaticShiftSingleBatchRealModel C owner).exec adv t,
      {o | ∃ (i : Fin m) (hi : i ∉ I) (y' : Fin outCount → ZMod q),
        o.honestOut i hi = some y' ∧ y' ≠ y}] ≤ (2 : ℝ) / q := by
  intro y
  let rawAdv : AuthCircuitStaticShiftAdversary C I :=
    if h : I.Nonempty then cast (by simp [spdzStaticShiftSingleBatchRealModel, h]) adv
    else AuthCircuitStaticShiftAdversary.honest C I
  have hclose := (spdzStaticShiftSingleBatchReal_closeTo_sim C I (ne_univ_of_card_le_sub_one hI)
    (assembleSPDZInputs owner t) rawAdv).map spdzStaticShiftViewToOutcome
  have hle : ((ProbComp.eval (spdzStaticShiftSingleBatchReal C I (assembleSPDZInputs owner t)
        rawAdv)).map spdzStaticShiftViewToOutcome).toOuterMeasure
      {o | ∃ (i : Fin m) (hi : i ∉ I) (y' : Fin outCount → ZMod q),
        o.honestOut i hi = some y' ∧ y' ≠ y} ≤ (2 : ENNReal) / q := by
    have hnot := hclose.toOuterMeasure_not_le_of_support
      (P := fun o => ¬ ∃ (i : Fin m) (hi : i ∉ I) (y' : Fin outCount → ZMod q),
        o.honestOut i hi = some y' ∧ y' ≠ y) fun o ho => by
      supp_cases ho with ⟨v, hv, rfl⟩
      rintro ⟨i, hi, y', hsome, hne⟩
      have hvout := outcome_of_mem_support_spdzStaticShiftSingleBatchSim C I y rawAdv hv
      split_ifs at hvout
      · simp only [spdzStaticShiftViewToOutcome, hvout, Option.some.injEq] at hsome
        exact hne hsome.symm
      · simp [spdzStaticShiftViewToOutcome, hvout] at hsome
    simpa only [not_not] using hnot
  have hq0 : (q : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero
  ennreal_to_real at hle
  exact hle

private noncomputable def spdzStaticShiftNonemptySim [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m)
    {I : Finset (Fin m)} (hIne : I.Nonempty) (adv : AuthCircuitStaticShiftAdversary C I) :
    UnanimousAbortSimulator (Fin m) (SPDZPartyInput q owner) (fun _ => Fin outCount → ZMod q)
      I (SPDZStaticShiftAdvOut C I) where
  State := PUnit
  chooseInput tC := PMF.pure (fun i => some (tC i), ())
  decideUnanimous _ yC :=
    let y := yC ⟨I.min' hIne, Finset.min'_mem I hIne⟩
    (ProbComp.eval (spdzStaticShiftSingleBatchSim C I y adv)).map fun v =>
      (v.outcome.isSome, some ⟨v.transcript, v.macWeights⟩)

private noncomputable def spdzStaticShiftEmptySim
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m) :
    UnanimousAbortSimulator (Fin m) (SPDZPartyInput q owner) (fun _ => Fin outCount → ZMod q)
      (∅ : Finset (Fin m)) (SPDZStaticShiftAdvOut C (∅ : Finset (Fin m))) where
  State := PUnit
  chooseInput _ := PMF.pure (fun i => some (Finset.notMem_empty i.val i.property |>.elim), ())
  decideUnanimous _ _ := PMF.pure (true, none)

/-- **Intermediate step (`#5293`) — static-shift single-batch SPDZ `UnanimousAbort`**: wraps
`SPDZCircuit.Active.spdzStaticShiftSingleBatchReal_closeTo_sim` into `UnanimousAbort (m - 1)
((2 : ℝ≥0) / q)` over any prime field `ZMod q` (static opening shifts, single-batch check with
load-bearing withheld `openedOutputs`, abstracted `MACCheck` transport; a step toward
[DamgardPastroSmartZakarias2012], Fig. 1 and [DamgardKellerLarraiaPastroSchollSmart2013], Fig. 10,
not the full active SPDZ online-phase security theorem). -/
theorem spdzStaticShiftSingleBatch_unanimousAbort [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount) (owner : Fin inCount → Fin m) :
    UnanimousAbort (m - 1) ((2 : ℝ≥0) / q)
      (spdzStaticShiftSingleBatchRealModel C owner) (spdzCircuitFunctionality C owner) := by
  intro I hI adv
  have hIne := ne_univ_of_card_le_sub_one hI
  by_cases hCne : I.Nonempty
  · let rawAdv : AuthCircuitStaticShiftAdversary C I :=
      cast (by simp [spdzStaticShiftSingleBatchRealModel, hCne]) adv
    refine ⟨spdzStaticShiftNonemptySim C owner hCne rawAdv, fun t => ?_⟩
    let y := C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t)
    have hmapEq : (ProbComp.eval (spdzStaticShiftSingleBatchSim C I y rawAdv)).map
        spdzStaticShiftViewToOutcome =
        idealUnanimousAbort (spdzCircuitFunctionality C owner) I
          (spdzStaticShiftNonemptySim C owner hCne rawAdv) t := by
      simp only [idealUnanimousAbort, spdzStaticShiftNonemptySim,
        spdzCircuitFunctionality_patch_self, pmf_norm]
      refine PMF.map_congr_on_support _ _ _ fun v hv => ?_
      have hvout := outcome_of_mem_support_spdzStaticShiftSingleBatchSim C I y rawAdv hv
      split_ifs at hvout <;> simp [spdzStaticShiftViewToOutcome, hvout, hCne, y]
    have hq : (((2 : ℝ≥0) / q : ℝ≥0) : ENNReal) = 2 / (q : ENNReal) := by
      rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero),
        ENNReal.coe_ofNat, ENNReal.coe_natCast]
    have hclose : CloseTo
        ((ProbComp.eval (spdzStaticShiftSingleBatchReal C I (assembleSPDZInputs owner t)
          rawAdv)).map spdzStaticShiftViewToOutcome)
        (idealUnanimousAbort (spdzCircuitFunctionality C owner) I
          (spdzStaticShiftNonemptySim C owner hCne rawAdv) t)
        ((2 : ℝ≥0) / q : ℝ≥0) := by
      rw [← hmapEq, hq]
      exact (spdzStaticShiftSingleBatchReal_closeTo_sim C I hIne
        (assembleSPDZInputs owner t) rawAdv).map spdzStaticShiftViewToOutcome
    simpa [spdzStaticShiftSingleBatchRealModel, hCne, rawAdv] using hclose
  · have hempty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCne
    subst hempty
    refine ⟨spdzStaticShiftEmptySim C owner, fun t => ?_⟩
    have heq := eval_spdzStaticShiftSingleBatchReal_eq_sim_of_zero_shifts C ∅ hIne
      (assembleSPDZInputs owner t) (AuthCircuitStaticShiftAdversary.honest C ∅) rfl rfl
    have hfun : (fun i : (∅ : Finset (Fin m)) =>
        some ((Finset.notMem_empty i.val i.property).elim : SPDZPartyInput q owner i.val)) =
        fun i : (∅ : Finset (Fin m)) => some (t i.val) :=
      funext fun i => (Finset.notMem_empty i.val i.property).elim
    have hreal : (spdzStaticShiftSingleBatchRealModel C owner).exec adv t =
        idealUnanimousAbort (spdzCircuitFunctionality C owner) ∅
          (spdzStaticShiftEmptySim C owner) t := by
      simp only [spdzStaticShiftSingleBatchRealModel, Finset.not_nonempty_empty, ↓reduceDIte, heq,
        idealUnanimousAbort, spdzStaticShiftEmptySim, hfun, spdzCircuitFunctionality_patch_self,
        pmf_norm]
      refine (PMF.bind_pure_comp _ _).symm.trans
        ((PMF.bind_congr_on_support _ _ _ fun v hv => ?_).trans (PMF.bind_const _ _))
      have hvout := outcome_of_mem_support_spdzStaticShiftSingleBatchSim C ∅
        (C.eval (arithInterpretation (ZMod q)) (assembleSPDZInputs owner t))
        (AuthCircuitStaticShiftAdversary.honest C ∅) hv
      simp only [AuthCircuitStaticShiftAdversary.honest, and_self, decide_true, ↓reduceIte] at hvout
      simp [spdzStaticShiftViewToOutcome, hvout]
    rw [hreal]
    exact (CloseTo.refl _).mono zero_le

end SPDZStaticShiftUnanimousAbort

/-! ### 3. Original Standalone Trusted-Dealer Per-Party MAC Output-Opening Gadget (`1 / q`) -/

section PerPartyMacOpeningGadget

variable {q m outCount : ℕ}

/-- Public broadcast transcript of the standalone trusted-dealer per-party MAC output-opening
gadget over `ZMod q`:
* `alpha`: global MAC key `α` revealed in the public verification phase after broadcasts are fixed;
* `offsets`: per-party MAC blinding offsets `β_{j, w}` committed in preprocessing and revealed only
  during public verification (never seen by the adversary prior to broadcasting);
* `opened`: each party `j`'s publicly broadcast `(v̂_{j, w}, t̂_{j, w})` share-and-MAC pair. -/
structure PerPartyMacOpeningTranscript (q m outCount : ℕ) where
  /-- Global MAC key `α` revealed during MAC verification. -/
  alpha : ZMod q
  /-- Per-party random MAC blinding offsets `β_{j, w}` revealed during MAC verification. -/
  offsets : Fin m → Fin outCount → ZMod q
  /-- Publicly broadcast value and MAC shares `(v̂_{j, w}, t̂_{j, w})`. -/
  opened : Fin m → Fin outCount → ZMod q × ZMod q

/-- **Purely public** per-party MAC verification predicate (zero coalition `I` and zero adversary
`adv` parameters): party `j` passes iff `t̂_{j, w} = α · v̂_{j, w} + β_{j, w}` for every output
wire `w : Fin outCount`. -/
@[expose] def publicPerPartyMacCheck (tr : PerPartyMacOpeningTranscript q m outCount) (j : Fin m) :
    Bool :=
  decide (∀ w : Fin outCount,
    (tr.opened j w).2 = tr.alpha * (tr.opened j w).1 + tr.offsets j w)

/-- **Purely public** blame identification function (zero coalition `I` and zero adversary `adv`
parameters): returns `none` if every party `j : Fin m` passes `publicPerPartyMacCheck`, and
otherwise returns `some j*` for the least party index `j* : Fin m` failing the MAC equation. -/
@[expose] def publicPerPartyMacBlame (tr : PerPartyMacOpeningTranscript q m outCount) :
    Option (Fin m) :=
  let bad : Finset (Fin m) := Finset.univ.filter fun j => !publicPerPartyMacCheck tr j
  if h : bad.Nonempty then some (bad.min' h) else none

/-- **Purely public** output reconstruction and blame decision (zero coalition `I` and zero
adversary `adv` parameters): if `publicPerPartyMacBlame tr = none`, reconstructs the additive
output vector `w ↦ ∑ j, (tr.opened j w).1`; otherwise aborts and outputs the blamed party. -/
@[expose] def publicPerPartyMacReconstruct (tr : PerPartyMacOpeningTranscript q m outCount) :
    Option (Fin outCount → ZMod q) × Option (Fin m) :=
  match publicPerPartyMacBlame tr with
  | none => (some (fun w => ∑ j : Fin m, (tr.opened j w).1), none)
  | some cheater => (none, some cheater)

/-- Realizable rushing opening adversary for the standalone per-party MAC output-opening gadget:
receives the additive output shares `v` and actual per-party MAC tags `t`
(`t_{j, w} = α · v_{j, w} + β_{j, w}`) — with both `α` and `β` hidden until verification — and
chooses each corrupt party `j ∈ I`'s broadcast pair `(v̂_{j, w}, t̂_{j, w})`. -/
structure PerPartyMacOpeningAdversary (q m outCount : ℕ) (I : Finset (Fin m)) where
  /-- Rushing opening broadcast `(v̂_{j, w}, t̂_{j, w})` chosen from `(v, t)` before `(α, β)` are
  opened. -/
  broadcast :
    (Fin m → Fin outCount → ZMod q) → (Fin m → Fin outCount → ZMod q) →
      (j : I) → Fin outCount → ZMod q × ZMod q

/-- Honest adversary for `PerPartyMacOpeningAdversary`: broadcasts every party's true `(v, t)`. -/
@[expose] def PerPartyMacOpeningAdversary.honest (q m outCount : ℕ) (I : Finset (Fin m)) :
    PerPartyMacOpeningAdversary q m outCount I where
  broadcast v t j w := (v j.val w, t j.val w)

/-- Build the public broadcast transcript from shares `v`, revealed blinding offsets `β`, revealed
key `α`, true tags `tTag`, and corrupt broadcasts `broad`. Honest parties `j ∉ I` faithfully
broadcast `(v j w, tTag j w)`. -/
@[expose] def mkPerPartyOpeningTranscript {I : Finset (Fin m)}
    (v β : Fin m → Fin outCount → ZMod q) (α : ZMod q)
    (tTag : Fin m → Fin outCount → ZMod q)
    (broad : (j : I) → Fin outCount → ZMod q × ZMod q) :
    PerPartyMacOpeningTranscript q m outCount where
  alpha := α
  offsets := β
  opened j w := if hj : j ∈ I then broad ⟨j, hj⟩ w else (v j w, tTag j w)

/-- Every honest party `j ∉ I` always passes `publicPerPartyMacCheck` when `tTag = α · v + β`. -/
theorem publicPerPartyMacCheck_honest {I : Finset (Fin m)}
    (v β : Fin m → Fin outCount → ZMod q) (α : ZMod q)
    (broad : (j : I) → Fin outCount → ZMod q × ZMod q) {j : Fin m} (hj : j ∉ I) :
    publicPerPartyMacCheck
      (mkPerPartyOpeningTranscript v β α (fun k w => α * v k w + β k w) broad) j = true := by
  simp [publicPerPartyMacCheck, mkPerPartyOpeningTranscript, hj]

/-- **Deterministic zero false accusation** of the purely public blame check: whenever
`publicPerPartyMacBlame` outputs `some cheater`, `cheater` necessarily belongs to `I` (derived
solely from honest MAC completeness, with zero coalition oracle in `publicPerPartyMacBlame`). -/
theorem publicPerPartyMacBlame_mem {I : Finset (Fin m)}
    (v β : Fin m → Fin outCount → ZMod q) (α : ZMod q)
    (broad : (j : I) → Fin outCount → ZMod q × ZMod q) {cheater : Fin m}
    (h : publicPerPartyMacBlame
      (mkPerPartyOpeningTranscript v β α (fun k w => α * v k w + β k w) broad) = some cheater) :
    cheater ∈ I := by
  unfold publicPerPartyMacBlame at h
  by_cases hbad : (Finset.univ.filter fun j =>
      !publicPerPartyMacCheck
        (mkPerPartyOpeningTranscript v β α (fun k w => α * v k w + β k w) broad) j).Nonempty
  · rw [dite_eq_left hbad] at h
    have hEq := Option.some.inj h
    have hmem := Finset.min'_mem _ hbad
    rw [hEq, Finset.mem_filter] at hmem
    by_contra hnot
    simp [publicPerPartyMacCheck_honest v β α broad hnot] at hmem
  · rw [dite_eq_right hbad] at h
    cases h

private theorem publicPerPartyMacBlame_eq_none_of_all_true
    (tr : PerPartyMacOpeningTranscript q m outCount)
    (hall : ∀ j, publicPerPartyMacCheck tr j = true) :
    publicPerPartyMacBlame tr = none := by
  unfold publicPerPartyMacBlame
  have hnot : ¬ (Finset.univ.filter fun j => !publicPerPartyMacCheck tr j).Nonempty := by
    intro ⟨j, hj⟩
    rw [Finset.mem_filter] at hj
    simp [hall j] at hj
  rw [dite_eq_right hnot]

/-- **Original standalone trusted-dealer per-party MAC output-opening gadget** (NOT an
arithmetic-circuit MPC evaluation protocol and NOT attributed to
[DamgardPastroSmartZakarias2012] or [DamgardKellerLarraiaPastroSchollSmart2013]):
given an arbitrary output function `fOut`, an ideal dealer samples fresh uniform additive shares
`v ← ProbComp.sampleAdditiveShares m y` of `y = fOut (fun i => some (t i))`, a uniform MAC key
`α ← U(ZMod q)`, and hidden uniform blinding offsets `β`, computes actual tags
`tTag_{j, w} = α · v_{j, w} + β_{j, w}`, gives `(v, tTag)` (never `α` or `β`) to the rushing
opening adversary `adv.broadcast`, and reveals `(α, β)` only during purely public verification
`publicPerPartyMacReconstruct`. -/
@[expose] noncomputable def perPartyMacOpeningRealModel [NeZero q]
    {In : Fin m → Type} (fOut : (∀ i : Fin m, Option (In i)) → Fin outCount → ZMod q) :
    DetectableFairModel.{0, 0} (Fin m) In (fun _ => Fin outCount → ZMod q) where
  Adv I := PerPartyMacOpeningAdversary q m outCount I
  baseline I := PerPartyMacOpeningAdversary.honest q m outCount I
  AdvOut _ := Option (PerPartyMacOpeningTranscript q m outCount)
  exec {I} adv t :=
    let y := fOut (fun i => some (t i))
    (ProbComp.eval (ProbComp.sampleAdditiveShares m y)).bind fun v =>
      (PMF.uniformOfFintype (ZMod q)).bind fun α =>
        (PMF.uniformOfFintype (Fin m → Fin outCount → ZMod q)).map fun β =>
          let tTag : Fin m → Fin outCount → ZMod q := fun j w => α * v j w + β j w
          let tr := mkPerPartyOpeningTranscript v β α tTag (adv.broadcast v tTag)
          let dec := publicPerPartyMacReconstruct tr
          ⟨⟨fun _ _ => dec.1, if I.Nonempty then some tr else none⟩, dec.2⟩

/-- **Honest completeness (`Pr = 1`)** of the standalone per-party MAC output-opening gadget: under
the honest adversary, every honest party receives `some (fOut ...)` with `blame = none` with
probability `1`. -/
theorem perPartyMacOpeningGadget_honest_complete_prob [NeZero q] [NeZero m]
    {In : Fin m → Type} (fOut : (∀ i : Fin m, Option (In i)) → Fin outCount → ZMod q)
    (I : Finset (Fin m)) (t : ∀ i : Fin m, In i) :
    let y := fOut (fun i => some (t i))
    Pr[(perPartyMacOpeningRealModel (q := q) fOut).exec
        (PerPartyMacOpeningAdversary.honest q m outCount I) t,
      {o | (∀ (i : Fin m) (hi : i ∉ I), o.outcome.honestOut i hi = some y) ∧ o.blame = none}] =
      1 := by
  intro y
  let μ : PMF (DetectableOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I
      (Option (PerPartyMacOpeningTranscript q m outCount))) :=
    (perPartyMacOpeningRealModel (q := q) fOut).exec
      (PerPartyMacOpeningAdversary.honest q m outCount I) t
  let E : Set (DetectableOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I
      (Option (PerPartyMacOpeningTranscript q m outCount))) :=
    {o | (∀ (i : Fin m) (hi : i ∉ I), o.outcome.honestOut i hi = some y) ∧ o.blame = none}
  have hall : ∀ o ∈ μ.support, o ∈ E := by
    intro o ho
    supp_cases ho [μ, perPartyMacOpeningRealModel] with ⟨v, hv, α, β, rfl⟩
    have hchk : ∀ j : Fin m,
        publicPerPartyMacCheck (mkPerPartyOpeningTranscript (I := I) v β α
          (fun k w => α * v k w + β k w)
          ((PerPartyMacOpeningAdversary.honest q m outCount I).broadcast v
            (fun k w => α * v k w + β k w))) j = true := fun j => by
      simp [publicPerPartyMacCheck, mkPerPartyOpeningTranscript,
        PerPartyMacOpeningAdversary.honest]
    have hblame := publicPerPartyMacBlame_eq_none_of_all_true _ hchk
    have hsum : (fun w => ∑ j : Fin m,
        ((mkPerPartyOpeningTranscript (I := I) v β α (fun k w => α * v k w + β k w)
          ((PerPartyMacOpeningAdversary.honest q m outCount I).broadcast v
            (fun k w => α * v k w + β k w))).opened j w).1) = y := by
      funext w
      have hval : (∑ j : Fin m, ((mkPerPartyOpeningTranscript (I := I) v β α
          (fun k w => α * v k w + β k w)
          ((PerPartyMacOpeningAdversary.honest q m outCount I).broadcast v
            (fun k w => α * v k w + β k w))).opened j w).1) = ∑ j : Fin m, v j w :=
        Finset.sum_congr rfl fun j _ => by
          simp [mkPerPartyOpeningTranscript, PerPartyMacOpeningAdversary.honest]
      rw [hval, ← Finset.sum_apply w Finset.univ v, ProbComp.sum_sampleAdditiveShares y hv]
    refine ⟨fun _ _ => ?_, ?_⟩
    · simp only [publicPerPartyMacReconstruct, hblame, hsum]
    · simp only [publicPerPartyMacReconstruct, hblame]
  have hto : μ.toOuterMeasure E = 1 := by
    rw [PMF.toOuterMeasure_apply]
    have hcongr : (∑' o, E.indicator μ o) = ∑' o, μ o := tsum_congr fun o => by
      by_cases hm : μ o = 0
      · by_cases hmem : o ∈ E <;> simp [Set.indicator, hmem, hm]
      · exact Set.indicator_of_mem (hall o ((PMF.mem_support_iff μ o).mpr hm)) _
    rw [hcongr, μ.tsum_coe]
  exact (congrArg ENNReal.toReal hto).trans ENNReal.toReal_one

/-- **Deterministic zero false accusation (`Pr = 0`)** of the standalone per-party MAC
output-opening gadget: for every coalition `I` and every rushing opening adversary `adv`,
`publicPerPartyMacBlame` never accuses an honest party. -/
theorem perPartyMacOpeningGadget_noFalseAccusation_prob [NeZero q]
    {In : Fin m → Type} (fOut : (∀ i : Fin m, Option (In i)) → Fin outCount → ZMod q)
    {I : Finset (Fin m)} (adv : PerPartyMacOpeningAdversary q m outCount I)
    (t : ∀ i : Fin m, In i) :
    Pr[(perPartyMacOpeningRealModel (q := q) fOut).exec adv t,
      {o | ¬ o.NoFalseAccusation}] = 0 := by
  have hz : ((perPartyMacOpeningRealModel (q := q) fOut).exec adv t).toOuterMeasure
      {o | ¬ o.NoFalseAccusation} = 0 := by
    refine PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun o ho hbad => hbad ?_
    supp_cases ho [perPartyMacOpeningRealModel] with ⟨v, -, α, β, rfl⟩
    intro cheater hc
    unfold publicPerPartyMacReconstruct at hc
    cases hbl : publicPerPartyMacBlame (mkPerPartyOpeningTranscript v β α
        (fun j w => α * v j w + β j w) (adv.broadcast v fun j w => α * v j w + β j w)) with
    | none => simp [hbl] at hc
    | some c =>
      simp only [hbl, Option.some.injEq] at hc
      exact hc ▸ publicPerPartyMacBlame_mem v β α _ hbl
  exact (congrArg ENNReal.toReal hz).trans ENNReal.toReal_zero

private theorem perPartyMacOpening_reparam_tags [NeZero q] {γ : Type}
    (v : Fin m → Fin outCount → ZMod q)
    (F : ZMod q → (Fin m → Fin outCount → ZMod q) → (Fin m → Fin outCount → ZMod q) → γ) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun α =>
      (PMF.uniformOfFintype (Fin m → Fin outCount → ZMod q)).map fun β =>
        F α β (fun j w => α * v j w + β j w)) =
    (PMF.uniformOfFintype (Fin m → Fin outCount → ZMod q)).bind fun tTag =>
      (PMF.uniformOfFintype (ZMod q)).map fun α =>
        F α (fun j w => tTag j w - α * v j w) tTag := by
  have hinner (α : ZMod q) :
      ((PMF.uniformOfFintype (Fin m → Fin outCount → ZMod q)).map fun β =>
          F α β (fun j w => α * v j w + β j w)) =
        (PMF.uniformOfFintype (Fin m → Fin outCount → ZMod q)).map fun tTag =>
          F α (fun j w => tTag j w - α * v j w) tTag := by
    relabel_uniform ← (Equiv.subRight (fun j w => α * v j w)) with tTag
    have htag : (fun j w => α * v j w + (tTag j w - α * v j w)) = tTag :=
      funext₂ fun j w => add_sub_cancel _ _
    simp only [Equiv.subRight_apply, Pi.sub_apply, htag]
    rfl
  simp_rw [hinner, ← PMF.bind_pure_comp]
  exact PMF.bind_comm _ _ _

private theorem publicPerPartyMacBlame_isSome_of_ne_badAlpha [Fact (Nat.Prime q)]
    {I : Finset (Fin m)} (v tTag : Fin m → Fin outCount → ZMod q)
    (broad : (j : I) → Fin outCount → ZMod q × ZMod q)
    {j₀ : I} {w₀ : Fin outCount} (hδ : (broad j₀ w₀).1 ≠ v j₀.val w₀) {α : ZMod q}
    (hα : α ≠ ((broad j₀ w₀).2 - tTag j₀.val w₀) * ((broad j₀ w₀).1 - v j₀.val w₀)⁻¹) :
    (publicPerPartyMacBlame
      (mkPerPartyOpeningTranscript v (fun j w => tTag j w - α * v j w) α tTag broad)).isSome := by
  have hδ' : (broad j₀ w₀).1 - v j₀.val w₀ ≠ 0 := sub_ne_zero.mpr hδ
  have hfail : publicPerPartyMacCheck
      (mkPerPartyOpeningTranscript v (fun j w => tTag j w - α * v j w) α tTag broad)
      j₀.val = false := by
    rw [publicPerPartyMacCheck, decide_eq_false_iff_not]; intro hall
    have heq := hall w₀; simp only [mkPerPartyOpeningTranscript, j₀.property, ↓reduceDIte] at heq
    have hmul : α * ((broad j₀ w₀).1 - v j₀.val w₀) = (broad j₀ w₀).2 - tTag j₀.val w₀ := by
      rw [mul_sub, sub_eq_iff_eq_add, heq]; ring
    exact hα (by rw [← mul_inv_cancel_right₀ hδ' α, hmul])
  have hbad : (Finset.univ.filter fun j =>
      !publicPerPartyMacCheck
        (mkPerPartyOpeningTranscript v (fun j w => tTag j w - α * v j w) α tTag broad)
        j).Nonempty := ⟨j₀.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfail]⟩⟩
  unfold publicPerPartyMacBlame; rw [dite_eq_left hbad]; rfl

private theorem sum_opened_eq_of_eq_shares {I : Finset (Fin m)}
    {y : Fin outCount → ZMod q} {v β tTag : Fin m → Fin outCount → ZMod q} (α : ZMod q)
    (broad : (j : I) → Fin outCount → ZMod q × ZMod q)
    (hv : ∑ j : Fin m, v j = y) (heq : ∀ j w, (broad j w).1 = v j.val w) :
    (fun w => ∑ j : Fin m, ((mkPerPartyOpeningTranscript v β α tTag broad).opened j w).1) = y := by
  funext w
  rw [← hv, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ I <;> simp [mkPerPartyOpeningTranscript, hj, heq]

private def perPartyMacOpeningSimDec {I : Finset (Fin m)}
    (v β : Fin m → Fin outCount → ZMod q) (α : ZMod q)
    (broad : (j : I) → Fin outCount → ZMod q × ZMod q) :
    Sum (I × Option (PerPartyMacOpeningTranscript q m outCount))
      (Option (PerPartyMacOpeningTranscript q m outCount)) :=
  let tr := mkPerPartyOpeningTranscript v β α (fun j w => α * v j w + β j w) broad
  match hbl : publicPerPartyMacBlame tr with
  | none => .inr (if I.Nonempty then some tr else none)
  | some cheater =>
    .inl (⟨cheater, publicPerPartyMacBlame_mem v β α broad hbl⟩,
      if I.Nonempty then some tr else none)

private noncomputable def perPartyMacOpeningSim [NeZero q] {In : Fin m → Type}
    {I : Finset (Fin m)} (hIne : I.Nonempty)
    (adv : PerPartyMacOpeningAdversary q m outCount I) :
    IdentifiableAbortSimulator (Fin m) In (fun _ => Fin outCount → ZMod q)
      I (Option (PerPartyMacOpeningTranscript q m outCount)) where
  State := PUnit
  chooseInput tC := PMF.pure (fun i => some (tC i), ())
  decideOutcome _ yC :=
    let y := yC ⟨I.min' hIne, Finset.min'_mem I hIne⟩
    (ProbComp.eval (ProbComp.sampleAdditiveShares m y)).bind fun v =>
      (PMF.uniformOfFintype (ZMod q)).bind fun α =>
        (PMF.uniformOfFintype (Fin m → Fin outCount → ZMod q)).map fun β =>
          perPartyMacOpeningSimDec v β α (adv.broadcast v fun j w => α * v j w + β j w)

private theorem perPartyMacOpeningSimDec_eq_of_blame_none {I : Finset (Fin m)}
    (v β : Fin m → Fin outCount → ZMod q) (α : ZMod q)
    (broad : (j : I) → Fin outCount → ZMod q × ZMod q)
    (h : publicPerPartyMacBlame (mkPerPartyOpeningTranscript v β α
      (fun j w => α * v j w + β j w) broad) = none) :
    perPartyMacOpeningSimDec v β α broad =
      .inr (if I.Nonempty then some (mkPerPartyOpeningTranscript v β α
        (fun j w => α * v j w + β j w) broad) else none) := by
  unfold perPartyMacOpeningSimDec
  dsimp only
  split
  · rfl
  · simp_all

private theorem perPartyMacOpeningSimDec_eq_of_blame_some {I : Finset (Fin m)}
    (v β : Fin m → Fin outCount → ZMod q) (α : ZMod q)
    (broad : (j : I) → Fin outCount → ZMod q × ZMod q) {c : Fin m}
    (h : publicPerPartyMacBlame (mkPerPartyOpeningTranscript v β α
      (fun j w => α * v j w + β j w) broad) = some c) :
    perPartyMacOpeningSimDec v β α broad =
      .inl (⟨c, publicPerPartyMacBlame_mem v β α broad h⟩,
        if I.Nonempty then some (mkPerPartyOpeningTranscript v β α
          (fun j w => α * v j w + β j w) broad) else none) := by
  unfold perPartyMacOpeningSimDec
  dsimp only
  split
  · simp_all
  · rename_i cheater hbl
    have hc : cheater = c := Option.some.inj (hbl.symm.trans h)
    subst hc; rfl

private def perPartyRealOut {I : Finset (Fin m)}
    (v β tTag : Fin m → Fin outCount → ZMod q) (α : ZMod q)
    (broad : (j : I) → Fin outCount → ZMod q × ZMod q) :
    DetectableOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I
      (Option (PerPartyMacOpeningTranscript q m outCount)) :=
  let tr := mkPerPartyOpeningTranscript v β α tTag broad
  let dec := publicPerPartyMacReconstruct tr
  ⟨⟨fun _ _ => dec.1, if I.Nonempty then some tr else none⟩, dec.2⟩

private theorem perPartyMacOpening_alpha_step_close [Fact (Nat.Prime q)] {I : Finset (Fin m)}
    (y : Fin outCount → ZMod q) (v tTag : Fin m → Fin outCount → ZMod q)
    (hv : ∑ j : Fin m, v j = y) (broad : (j : I) → Fin outCount → ZMod q × ZMod q) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod q)).map fun α =>
        perPartyRealOut v (fun j w => tTag j w - α * v j w) tTag α broad)
      ((PMF.uniformOfFintype (ZMod q)).map fun α =>
        match perPartyMacOpeningSimDec v (fun j w => tTag j w - α * v j w) α broad with
        | .inl ⟨cheater, a⟩ => ⟨⟨fun _ _ => none, a⟩, some cheater.val⟩
        | .inr a => ⟨⟨fun _ _ => some y, a⟩, none⟩)
      ((1 : ℝ≥0) / q : ℝ≥0) := by
  have htagEq (α : ZMod q) : (fun j w => α * v j w + (tTag j w - α * v j w)) = tTag :=
    funext₂ fun j w => add_sub_cancel _ _
  by_cases hzero : ∀ j w, (broad j w).1 = v j.val w
  · suffices h : ∀ α, perPartyRealOut v (fun j w => tTag j w - α * v j w) tTag α broad =
        match perPartyMacOpeningSimDec v (fun j w => tTag j w - α * v j w) α broad with
        | .inl ⟨cheater, a⟩ => ⟨⟨fun _ _ => none, a⟩, some cheater.val⟩
        | .inr a => ⟨⟨fun _ _ => some y, a⟩, none⟩ by
      rw [show (fun α => perPartyRealOut v (fun j w => tTag j w - α * v j w) tTag α broad) = _
        from funext h]
      exact (CloseTo.refl _).mono zero_le
    intro α
    have hsum := sum_opened_eq_of_eq_shares (β := fun j w => tTag j w - α * v j w) (tTag := tTag)
      α broad hv hzero
    cases hbl : publicPerPartyMacBlame
        (mkPerPartyOpeningTranscript v (fun j w => tTag j w - α * v j w) α tTag broad) with
    | none =>
      rw [perPartyMacOpeningSimDec_eq_of_blame_none _ _ _ _ (by rw [htagEq α]; exact hbl)]
      simp [perPartyRealOut, publicPerPartyMacReconstruct, hbl, hsum]
    | some c =>
      rw [perPartyMacOpeningSimDec_eq_of_blame_some _ _ _ _ (by rw [htagEq α]; exact hbl)]
      simp [perPartyRealOut, publicPerPartyMacReconstruct, hbl]
  · push Not at hzero
    obtain ⟨j₀, w₀, hδ⟩ := hzero
    let αStar : ZMod q :=
      ((broad j₀ w₀).2 - tTag j₀.val w₀) * ((broad j₀ w₀).1 - v j₀.val w₀)⁻¹
    refine (CloseTo.map_of_bad (PMF.uniformOfFintype (ZMod q)) {αStar} _ _
        fun α _ hne => ?_).mono ?_
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp
        (publicPerPartyMacBlame_isSome_of_ne_badAlpha v tTag broad hδ hne)
      rw [perPartyMacOpeningSimDec_eq_of_blame_some _ _ _ _ (by rw [htagEq α]; exact hc)]
      simp [perPartyRealOut, publicPerPartyMacReconstruct, hc]
    · rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card,
        ENNReal.coe_div (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero),
        ENNReal.coe_one, ENNReal.coe_natCast, one_div]

private theorem perPartyMacOpening_close_to_sim [Fact (Nat.Prime q)] [NeZero m]
    {In : Fin m → Type} (fOut : (∀ i : Fin m, Option (In i)) → Fin outCount → ZMod q)
    {I : Finset (Fin m)} (hCne : I.Nonempty)
    (adv : PerPartyMacOpeningAdversary q m outCount I) (t : ∀ i : Fin m, In i) :
    CloseTo (α := DetectableOutcome (Fin m) (fun _ => Fin outCount → ZMod q) I
        (Option (PerPartyMacOpeningTranscript q m outCount)))
      ((perPartyMacOpeningRealModel (q := q) fOut).exec adv t)
      (idealIdentifiableAbort (OptFunctionality.ofDeterministic fun x _ => fOut x) I
        (perPartyMacOpeningSim hCne adv) t) ((1 : ℝ≥0) / q : ℝ≥0) := by
  simp only [perPartyMacOpeningRealModel, idealIdentifiableAbort,
    OptFunctionality.ofDeterministic, perPartyMacOpeningSim, patchOptInput_some_self,
    PMF.pure_bind]
  rw [PMF.map_bind]
  peel_binds v
  change CloseTo ((PMF.uniformOfFintype (ZMod q)).bind fun α =>
    (PMF.uniformOfFintype (Fin m → Fin outCount → ZMod q)).map fun β =>
      perPartyRealOut v β (fun j w => α * v j w + β j w) α
        (adv.broadcast v fun j w => α * v j w + β j w)) _ _
  rw [perPartyMacOpening_reparam_tags v
      (fun α β tTag => perPartyRealOut v β tTag α (adv.broadcast v tTag)),
    perPartyMacOpening_reparam_tags v
      (fun α β tTag => perPartyMacOpeningSimDec v β α (adv.broadcast v tTag)),
    PMF.map_bind]
  peel_binds tTag
  rw [PMF.map_comp]
  convert perPartyMacOpening_alpha_step_close (fOut fun i => some (t i)) v tTag
    (ProbComp.sum_sampleAdditiveShares _ v_mem) (adv.broadcast v tTag) using 2
  funext α; dsimp only [Function.comp_apply]
  cases perPartyMacOpeningSimDec v (fun j w => tTag j w - α * v j w) α
      (adv.broadcast v tTag) <;> rfl

private theorem perPartyMacOpening_empty_exec [Fact (Nat.Prime q)] [NeZero m]
    {In : Fin m → Type} (fOut : (∀ i : Fin m, Option (In i)) → Fin outCount → ZMod q)
    (adv : PerPartyMacOpeningAdversary q m outCount ∅) (t : ∀ i : Fin m, In i) :
    (perPartyMacOpeningRealModel (q := q) fOut).exec adv t =
      PMF.pure ⟨⟨fun _ _ => some (fOut fun i => some (t i)), none⟩, none⟩ := by
  simp only [perPartyMacOpeningRealModel, Finset.not_nonempty_empty, ↓reduceIte]
  refine (PMF.bind_congr_on_support _ _ _ fun v hv => ?_).trans (PMF.bind_const _ _)
  drop_uniform with α
  refine (congrArg (PMF.map · _) (funext fun β => ?_)).trans (PMF.map_const _ _)
  have hchk : ∀ j : Fin m, publicPerPartyMacCheck (mkPerPartyOpeningTranscript v β α
      (fun k w => α * v k w + β k w) (adv.broadcast v fun k w => α * v k w + β k w)) j =
      true := fun j => publicPerPartyMacCheck_honest v β α _ (Finset.notMem_empty j)
  have hbl := publicPerPartyMacBlame_eq_none_of_all_true _ hchk
  have hsum := sum_opened_eq_of_eq_shares (β := β) (tTag := fun k w => α * v k w + β k w) α
    (adv.broadcast v fun k w => α * v k w + β k w)
    (ProbComp.sum_sampleAdditiveShares _ hv) fun j => (Finset.notMem_empty j.val j.property).elim
  simp [publicPerPartyMacReconstruct, hbl, hsum]

/-- **Original standalone trusted-dealer per-party MAC output-opening `IdentifiableAbort` theorem**:
for any prime field `ZMod q`, `m ≥ 1` parties, any corruption threshold `k : ℕ`, and any target
output function `fOut`, the standalone output-opening gadget `perPartyMacOpeningRealModel fOut`
(with realizable `(v, t)` rushing adversary and purely public `publicPerPartyMacBlame` taking zero
coalition/adversary arguments) achieves `IdentifiableAbort k ((1 : ℝ≥0) / q)`. -/
theorem perPartyMacOpeningGadget_identifiableAbort [Fact (Nat.Prime q)] [NeZero m]
    {In : Fin m → Type} (k : ℕ) (fOut : (∀ i : Fin m, Option (In i)) → Fin outCount → ZMod q) :
    IdentifiableAbort k ((1 : ℝ≥0) / q)
      (perPartyMacOpeningRealModel (q := q) fOut)
      (OptFunctionality.ofDeterministic fun x _ => fOut x) := by
  intro I _ adv
  change PerPartyMacOpeningAdversary q m outCount I at adv
  by_cases hCne : I.Nonempty
  · exact ⟨perPartyMacOpeningSim hCne adv, fun t => perPartyMacOpening_close_to_sim fOut hCne adv t⟩
  · have hempty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCne
    subst hempty
    let S0 : IdentifiableAbortSimulator (Fin m) In (fun _ => Fin outCount → ZMod q)
        ∅ (Option (PerPartyMacOpeningTranscript q m outCount)) :=
      { State := PUnit
        chooseInput := fun _ => PMF.pure (fun i => (Finset.notMem_empty i.val i.property).elim, ())
        decideOutcome := fun _ _ => PMF.pure (.inr none) }
    refine ⟨S0, fun t => ?_⟩
    have hfun : (fun i : (∅ : Finset (Fin m)) =>
        ((Finset.notMem_empty i.val i.property).elim : Option (In i.val))) =
        fun i : (∅ : Finset (Fin m)) => some (t i.val) :=
      funext fun i => (Finset.notMem_empty i.val i.property).elim
    have hideal : idealIdentifiableAbort (OptFunctionality.ofDeterministic fun x _ => fOut x) ∅
        S0 t = PMF.pure ⟨⟨fun _ _ => some (fOut fun i => some (t i)), none⟩, none⟩ := by
      simp only [idealIdentifiableAbort, OptFunctionality.ofDeterministic, S0, hfun,
        patchOptInput_some_self, PMF.map, pmf_norm]
    have hclose : CloseTo (α := DetectableOutcome (Fin m) (fun _ => Fin outCount → ZMod q) ∅
        (Option (PerPartyMacOpeningTranscript q m outCount)))
        ((perPartyMacOpeningRealModel (q := q) fOut).exec adv t)
        (idealIdentifiableAbort (OptFunctionality.ofDeterministic fun x _ => fOut x) ∅ S0 t)
        ((1 : ℝ≥0) / q : ℝ≥0) := by
      rw [perPartyMacOpening_empty_exec, hideal]
      exact (CloseTo.refl _).mono zero_le
    exact hclose

/-- **Per-party MAC forged-output soundness (`Pr ≤ 1 / q`)**: direct corollary of
`perPartyMacOpeningGadget_identifiableAbort` — over any prime field `ZMod q`, for any coalition
`I` and any rushing opening adversary `adv`, the probability that any honest party accepts an
output differing from `fOut (fun i => some (t i))` is at most `1 / q`. -/
theorem perPartyMacOpeningGadget_forged_output_prob_le [Fact (Nat.Prime q)] [NeZero m]
    {In : Fin m → Type} (fOut : (∀ i : Fin m, Option (In i)) → Fin outCount → ZMod q)
    {I : Finset (Fin m)} (adv : PerPartyMacOpeningAdversary q m outCount I)
    (t : ∀ i : Fin m, In i) :
    let y := fOut (fun i => some (t i))
    Pr[(perPartyMacOpeningRealModel (q := q) fOut).exec adv t,
      {o | ∃ (i : Fin m) (hi : i ∉ I) (y' : Fin outCount → ZMod q),
        o.outcome.honestOut i hi = some y' ∧ y' ≠ y}] ≤ (1 : ℝ) / q := by
  intro y
  by_cases hCne : I.Nonempty
  · have hle := (perPartyMacOpening_close_to_sim fOut hCne adv t).toOuterMeasure_not_le_of_support
      (P := fun o => ¬ ∃ (i : Fin m) (hi : i ∉ I) (y' : Fin outCount → ZMod q),
        o.outcome.honestOut i hi = some y' ∧ y' ≠ y) fun o ho => by
      supp_cases ho [idealIdentifiableAbort, OptFunctionality.ofDeterministic,
        perPartyMacOpeningSim, patchOptInput_some_self] with ⟨dec, -, rfl⟩
      rintro ⟨_, _, _, hsome, hne⟩
      cases dec with
      | inl _ => simp at hsome
      | inr _ => exact hne (Option.some.inj hsome).symm
    simp only [not_not] at hle
    ennreal_to_real at hle
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast] at hle
    exact hle
  · have hempty : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hCne
    subst hempty
    have hzero : ((perPartyMacOpeningRealModel (q := q) fOut).exec adv t).toOuterMeasure
        {o | ∃ (i : Fin m) (hi : i ∉ (∅ : Finset (Fin m))) (y' : Fin outCount → ZMod q),
          o.outcome.honestOut i hi = some y' ∧ y' ≠ y} = 0 := by
      rw [perPartyMacOpening_empty_exec, PMF.toOuterMeasure_pure_apply]
      simp [y]
    have hnonneg : (0 : ℝ) ≤ (1 : ℝ) / q := by positivity
    change (((perPartyMacOpeningRealModel (q := q) fOut).exec adv t).toOuterMeasure _).toReal ≤ _
    rw [hzero, ENNReal.toReal_zero]
    exact hnonneg

end PerPartyMacOpeningGadget

end Cslib.Crypto.Protocols.MPC.FairnessAndAbort
