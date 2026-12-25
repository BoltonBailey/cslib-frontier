/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Crypto.Computational.DiscreteLog.Concrete
public import CslibFrontier.Crypto.Computational.NybergRueppelSig.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle.Concrete
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete ROM forking reductions and bounds for Nyberg–Rueppel signatures

This module proves explicit-time concrete security reductions, finite-control resource
transfers, parameter-regime criteria, and concrete parameter-necessity refutations for
`Cslib.Crypto.PrimeOrderGroupFamily.nrNativeROMScheme` (Nyberg–Rueppel signatures with message
recovery in the random-oracle model) against discrete logarithms.

Given a fixed native oracle machine `machine`, a private coin and step clock `clock`, a total
signing-plus-hash query budget `q`, a public-key length bound `pkLen` covering all canonical
group-element encodings `F.encode d u`, and width schedules `width` and `msgWidth`, we define
the concrete forking adversary `Cslib.Crypto.PrimeOrderGroupFamily.nrConcreteForkingAdversary`
(sampling `clock` private bits, `2 * q` simulated `(cWord, sWord)` pairs, and two banks of
`q + 1` uniform challenges) and establish:

* `exists_computesInTimeOn_nrConcreteForkingAdversary`: parameter-independent constants `(C, D)`
  depending only on `(machine, F, width, msgWidth)` such that `nrConcreteForkingAdversary`
  halts within `C * (n + (F.encDesc d).length + pk.length + clock + q + pkLen + 1) ^ D` steps.
* `isPPTOn_nrConcreteForkingAdversary`: uniform `IsPPTOn` certificate for any fixed
  `(clock, q, pkLen)`.
* `nrConcreteError` and `nrConcreteError_lt_one`: explicit `(q, n, w, m, ε_DL)` error surface
  and an arithmetic `< 1` regime criterion.
* `succProbability_wordEufCmaGame_nrNativeROMScheme_le`,
  `exists_nrConcreteForkingReduction_of_computesOracleInTime`, and
  `eufCma_nrNativeROMScheme_of_controlWithin`: concrete finite-query ROM EUF-CMA bounds,
  `ComputesOracleInTime` extraction, and finite-control discrete-logarithm transfer.
* `nrZeroQueryForger`, `nrZeroPointRecoveryForger`, and
  `half_le_succProbability_wordEufCmaGame_nrNativeROMScheme_of_zeroRedundancy`: certified
  `IsOraclePPTOn` and query-bounded witnesses establishing necessity of `2 ^ -width` and
  message-recovery redundancy (while `CslibFrontier/Crypto/Computational/DiscreteLog/Concrete.lean`
  covers bounded-order setups via `inv_le_succProbability_discreteLogGame_zeroGuesser`).

Note on resource model (tracked under `#5285`): `ComputesOracleInTime` and `ComputesInTimeOn`
charge halting step counts on an explicit `MultiTapePTM` without bounding finite-control size
`(k, |Control|)`. Accordingly, explicit-time concrete reductions quantify over `(k, Control,
machine)` first, while `WithinDiscreteLogControl` bridges to finite-control bounds. Asymptotic
`ROMSignature.EUFCMA` under `F.DiscreteLog` is proved in
`CslibFrontier.Crypto.Computational.NybergRueppelSig.Security`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.nrConcreteForkingAdversary`: concrete two-pass solver.
* `Cslib.Crypto.PrimeOrderGroupFamily.nrConcreteError`: concrete `(q, n, w, m, ε_DL)` error.
* `Cslib.Crypto.PrimeOrderGroupFamily.nrZeroQueryForger`,
  `Cslib.Crypto.PrimeOrderGroupFamily.nrZeroPointRecoveryForger`: concrete sharpness witnesses.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.exists_computesInTimeOn_nrConcreteForkingAdversary`
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_nrConcreteForkingAdversary`
* `Cslib.Crypto.PrimeOrderGroupFamily.nrConcreteError_lt_one`
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_wordEufCmaGame_nrNativeROMScheme_le`
* `Cslib.Crypto.PrimeOrderGroupFamily.exists_nrConcreteForkingReduction_of_computesOracleInTime`
* `Cslib.Crypto.PrimeOrderGroupFamily.eufCma_nrNativeROMScheme_of_controlWithin`
* `PrimeOrderGroupFamily.succProbability_wordEufCmaGame_nrNativeROMScheme_nrZeroQueryForger`
* `half_le_succProbability_wordEufCmaGame_nrNativeROMScheme_of_zeroRedundancy`

## References

* [D. Pointcheval, J. Stern,
  *Security Arguments for Digital Signatures and Blind Signatures*][PointchevalStern2000]
* [M. Bellare, G. Neven,
  *Multi-Signatures in the Plain Public-Key Model and a General Forking Lemma*][BellareNeven2006]
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

/-- Input bundle for a single concrete Nyberg–Rueppel forking pass. -/
private structure NRConcretePassInput where
  /-- Security parameter `n` (encoded in unary). -/
  security : ℕ
  /-- Admissible message bit width `msgWidth` (encoded in unary). -/
  msgWidth : ℕ
  /-- Private-coin and step clock bound (encoded in unary). -/
  clock : ℕ
  /-- Total signing-plus-hash query budget (encoded in unary). -/
  queryBound : ℕ
  /-- Maximum encoded public-key length (encoded in unary). -/
  pkLen : ℕ
  /-- Encoded public key bits. -/
  pk : List Bool
  /-- Pre-sampled private random tape bits. -/
  tape : List Bool
  /-- Pre-sampled simulated transcript and challenge banks. -/
  banks : NRForkBanks

/-- Binary encoding of `NRConcretePassInput`, encoding
`(security, msgWidth, clock, queryBound, pkLen, pk, tape, banks)` in field order as right-nested
`encProd`: the five natural bounds in unary (`encUnary`), `pk` and `tape` via `encBits`, and
`banks` via `encNRForkBanks`. -/
private enc_structure encNRConcretePassInput : NRConcretePassInput where
  security : encUnary,
  msgWidth : encUnary,
  clock : encUnary,
  queryBound : encUnary,
  pkLen : encUnary,
  pk : encBits,
  tape : encBits,
  banks : encNRForkBanks

section ConcreteForkPass

private noncomputable def nrConcreteForkPass (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (d : F.Desc) (input : NRConcretePassInput) :
    ProbComp NRForkOut :=
  F.nrForkFinish d input.msgWidth input.pk input.banks.answers <$>
    concreteForkRun machine NRForkState.used
      (F.nrForkStep d input.msgWidth input.pk input.banks) ⟨[], [], 0, 0⟩
      input.pkLen input.clock input.queryBound input.security input.pk input.tape

private theorem isPPTOn_nrConcreteForkPass (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    [Finite Control] (machine : MultiTapePTM k Bool Control Bool) :
    IsPPTOn (encProd F.encDesc encNRConcretePassInput) encNRForkOut
      (fun (d, input) => F.nrConcreteForkPass machine d input) := by
  have _ := F.computableInPolyTime_nrForkStep
  obtain ⟨gC, gD, hgrowth⟩ := F.nrForkStep_state_growth
  have _ : IsPPTOn (encProd F.encDesc encNRConcretePassInput)
      (encProd (encProd encBits encBits) encNRForkState)
      (fun (d, input) =>
        concreteForkRun machine NRForkState.used
          (F.nrForkStep d input.msgWidth input.pk input.banks) ⟨[], [], 0, 0⟩
          input.pkLen input.clock input.queryBound input.security input.pk input.tape) :=
    isPPTOn_concreteForkRun machine (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (fun _ _ => True) (fun _ => trivial) (gC * 2 ^ gD) gD fun ⟨d, input⟩ req st _ => by
        let dummy : NRForkPassInput :=
          ⟨input.security, input.msgWidth, input.pk, [], input.banks⟩
        have hdum : (encProd F.encDesc encNRForkPassInput (d, dummy)).length + req.2.length + 1 ≤
            2 * ((encProd F.encDesc encNRConcretePassInput (d, input)).length +
              req.2.length + 1) := by
          dsimp only [dummy]
          enc_len [encNRForkPassInput_apply, encNRConcretePassInput_apply]
        refine ⟨trivial, (hgrowth d dummy req st).trans (Nat.add_le_add_left ?_ _)⟩
        calc gC * ((encProd F.encDesc encNRForkPassInput (d, dummy)).length + req.2.length + 1) ^ gD
            ≤ gC * (2 * ((encProd F.encDesc encNRConcretePassInput (d, input)).length +
                req.2.length + 1)) ^ gD :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdum gD)
          _ = gC * 2 ^ gD * ((encProd F.encDesc encNRConcretePassInput (d, input)).length +
                req.2.length + 1) ^ gD := by rw [Nat.mul_pow, mul_assoc]
  have _ := F.computableInPolyTime_nrForkFinish
  realize_ppt [nrConcreteForkPass]

end ConcreteForkPass

section Agreement

open OracleComp

private theorem nrForkStep_used (F : PrimeOrderGroupFamily) (d : F.Desc) (msgWidth : ℕ)
    (pk : List Bool) (banks : NRForkBanks) (req : Bool × List Bool) (st : NRForkState) :
    (F.nrForkStep d msgWidth pk banks req st).2.used = st.used + 1 := by
  obtain ⟨hash, word⟩ := req
  cases hash with
  | false =>
    simp only [nrForkStep, Bool.false_eq_true, ite_false]
    split_ifs <;> rfl
  | true =>
    simp only [nrForkStep, ite_true]
    cases st.table.find? (fun entry => entry.point == word) <;>
      cases banks.answers[st.count]? <;> rfl

private theorem run_interpret_handler_concreteForge (F : PrimeOrderGroupFamily) {width k : ℕ}
    {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (msgWidth pkLen clock q n : ℕ) (d : F.Desc) (y : F.Carrier d) (tape : List Bool)
    (fallback : BitString width × List Bool) (st : NRTypedState width) :
    (OracleComp.interpret (F.nrForkHandler d msgWidth (F.encode d y) fallback)
      ((F.nrDecodedForger d
          (concreteCoinForger machine (encBitString width) pkLen clock q n)).forge y
        tape)).run st =
      Prod.map (Prod.map id nrDecodeSigPair) id <$>
        (OracleComp.interpret (nrTypedRawStep F d msgWidth (F.encode d y) fallback)
          (concreteRawProg machine pkLen q n (F.encode d y) tape)).run st := by
  unfold nrTypedRawStep
  simp only [nrDecodedForger, concreteCoinForger_forge_eq_interpret_concreteRawProg,
    OracleComp.interpret_map, OracleComp.interpret_interpret, StateT.run_map]
  rfl

private theorem eval_nrConcreteForkPass (F : PrimeOrderGroupFamily) {width k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (msgWidth pkLen clock q n : ℕ) (d : F.Desc)
    (y : F.Carrier d) (tape : List Bool) (htape : tape.length = clock)
    (trs : List (BitString width × List Bool)) (htrs : q ≤ trs.length)
    (answers : Fin (q + 1) → BitString width) (default : BitString width)
    (fallback : BitString width × List Bool) :
    ProbComp.eval (F.nrConcreteForkPass machine d
        ⟨n, msgWidth, clock, q, pkLen, F.encode d y, tape,
          ⟨trs.map nrTypedSampleWords, (List.ofFn answers).map List.ofFn⟩⟩) =
      PMF.pure (nrForkRunWords (OracleComp.forkingAlgorithm default (q + 1)
        (F.nrForkProgram d msgWidth fallback
          (F.nrDecodedForger d (concreteCoinForger machine (encBitString width)
            pkLen clock q n))) (y, tape, trs) answers)) := by
  rw [nrConcreteForkPass,
    concreteForkRun_eq_run_interpret machine NRForkState.used
      (F.nrForkStep d msgWidth (F.encode d y) _) (F.nrForkStep_used d msgWidth (F.encode d y) _)
      rfl pkLen clock q n (F.encode d y) tape htape.le]
  exact F.eval_nrForkPass_of_raw d msgWidth
    (F.nrDecodedForger d (concreteCoinForger machine (encBitString width) pkLen clock q n))
    y tape trs htrs answers default fallback (concreteRawProg machine pkLen q n (F.encode d y) tape)
    (isQueryBounded_concreteRawProg machine pkLen q n (F.encode d y) tape)
    (F.run_interpret_handler_concreteForge machine msgWidth pkLen clock q n d y tape fallback)

end Agreement

section ConcreteAdversary

private noncomputable def nrConcreteForkCore (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (width msgWidth : ℕ → ℕ)
    (input : (ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool)) : ProbComp (List Bool) := do
  let ((clock, queryBound, pkLen), (n, d, pk)) := input
  let tape ← BitString.sampleList clock
  let transcripts ← OracleComp.replicate (queryBound + queryBound)
    (F.nrSimulatedSample n d (width n))
  let answers ← OracleComp.replicate (queryBound + 1) (BitString.sampleList (width n))
  let answers' ← OracleComp.replicate (queryBound + 1) (BitString.sampleList (width n))
  let first ← F.nrConcreteForkPass machine d
    ⟨n, msgWidth n, clock, queryBound, pkLen, pk, tape, ⟨transcripts, answers⟩⟩
  let second ← F.nrConcreteForkPass machine d
    ⟨n, msgWidth n, clock, queryBound, pkLen, pk, tape,
      ⟨transcripts, answers.take (first.index - 1) ++ answers'.drop (first.index - 1)⟩⟩
  return F.nrForkOutput d answers answers' first second

/-- Concrete `(clock, queryBound, pkLen)`-bounded discrete-logarithm forking adversary for
Nyberg–Rueppel signatures. -/
noncomputable def nrConcreteForkingAdversary (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (width msgWidth : ℕ → ℕ)
    (clock queryBound pkLen : ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) :=
  F.nrConcreteForkCore machine width msgWidth ((clock, queryBound, pkLen), (n, input))

private theorem isPPTOn_nrConcreteForkCore (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    [Finite Control] (machine : MultiTapePTM k Bool Control Bool) {width msgWidth : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hmsgWidth : ComputableInPolyTime msgWidth encUnary encUnary) :
    IsPPTOn (encProd (encProd encUnary (encProd encUnary encUnary)) F.encDiscreteLogInput)
      encBits (F.nrConcreteForkCore machine width msgWidth) := by
  have _ := F.isPPTOn_nrSimulatedSample
  have _ := hwidth
  have _ := hmsgWidth
  have _ := F.isPPTOn_nrConcreteForkPass machine
  have _ := F.computableInPolyTime_nrForkOutput
  realize_ppt [nrConcreteForkCore]

/-- **Explicit parameter-independent runtime bound** for `nrConcreteForkingAdversary`:
there exist constants `(C, D)` depending only on `(machine, F, width, msgWidth)` such that for
every `(clock, queryBound, pkLen)`, `nrConcreteForkingAdversary` halts within
`C * (n + (F.encDesc d).length + pk.length + clock + queryBound + pkLen + 1) ^ D` steps. -/
theorem exists_computesInTimeOn_nrConcreteForkingAdversary (F : PrimeOrderGroupFamily) {k : ℕ}
    {Control : Type} [Finite Control] (machine : MultiTapePTM k Bool Control Bool)
    {width msgWidth : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hmsgWidth : ComputableInPolyTime msgWidth encUnary encUnary) :
    ∃ C D : ℕ, ∀ clock queryBound pkLen : ℕ,
      ComputesInTimeOn F.encDiscreteLogInput encBits
        (fun (n, d, pk) =>
          C * (n + (F.encDesc d).length + pk.length + clock + queryBound + pkLen + 1) ^ D)
        (fun (n, d, pk) =>
          F.nrConcreteForkingAdversary machine width msgWidth clock queryBound pkLen n
            (d, pk)) :=
  F.exists_computesInTimeOn_of_isPPTOn_tripleUnary _
    (F.isPPTOn_nrConcreteForkCore machine hwidth hmsgWidth)

/-- **The concrete forking adversary is uniform strict PPT** for any fixed
`(clock, queryBound, pkLen)`. -/
@[program_certificate]
theorem isPPTOn_nrConcreteForkingAdversary (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    [Finite Control] (machine : MultiTapePTM k Bool Control Bool) {width msgWidth : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hmsgWidth : ComputableInPolyTime msgWidth encUnary encUnary)
    (clock queryBound pkLen : ℕ) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun input => F.nrConcreteForkingAdversary machine width msgWidth clock queryBound pkLen
        input.1 input.2) := by
  have _ := F.isPPTOn_nrConcreteForkCore machine hwidth hmsgWidth
  realize_ppt [nrConcreteForkingAdversary]

end ConcreteAdversary

section ConcreteSecurity

/-- Concrete ROM EUF-CMA security error bound for Nyberg–Rueppel signatures with query budget
`q`, scalar-sampling parameter `n`, challenge bit-width `w`, message bit-width `m`, and
discrete-logarithm bound `ε_DL`:
`ε_DL + √((q + 1) * ε_DL + 2 * (q + 1) * (2 ^ m / 2 ^ w)) + (2 * q + 1) / 2 ^ n +
(2 * q ^ 2 + q + 1) * (2 ^ m / 2 ^ w)`. -/
@[expose] noncomputable def nrConcreteError (q n w m : ℕ) (ε_DL : ℝ≥0) : ℝ≥0 :=
  ε_DL +
    NNReal.sqrt ((q + 1 : ℝ≥0) * ε_DL + (2 * (q + 1) : ℕ) * ((2 ^ m : ℝ≥0) / (2 ^ w : ℝ≥0))) +
    ((2 * q + 1 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) +
    ((2 * q ^ 2 + q + 1 : ℕ) : ℝ≥0) * ((2 ^ m : ℝ≥0) / (2 ^ w : ℝ≥0))

private theorem coe_nrConcreteError (q n w m : ℕ) (ε_DL : ℝ≥0) :
    (nrConcreteError q n w m ε_DL : ℝ) =
      (ε_DL : ℝ) +
        √(((q + 1 : ℕ) : ℝ) * (ε_DL : ℝ) +
          (2 * (q + 1) : ℕ) * ((2 ^ m : ℝ≥0) / (2 ^ w : ℝ≥0) : ℝ)) +
        ((2 * q + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) +
        ((2 * q ^ 2 + q + 1 : ℕ) : ℝ) * ((2 ^ m : ℝ≥0) / (2 ^ w : ℝ≥0) : ℝ) := by
  simp only [nrConcreteError, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_pow, NNReal.coe_ofNat, Real.coe_sqrt]
  push_cast
  rfl

/-- Concrete `< 1` regime criterion for `nrConcreteError`: whenever `(q + 1) * ε_DL < 1 / 8`,
`(2 * q + 1) / 2 ^ n < 1 / 8`, and `(2 * q ^ 2 + 3 * q + 3) * (2 ^ m / 2 ^ w) < 1 / 8`, the
concrete EUF-CMA bound lies strictly below `7 / 8 < 1`. -/
theorem nrConcreteError_lt_one (q n w m : ℕ) (ε_DL : ℝ≥0)
    (hDL : (q + 1 : ℝ≥0) * ε_DL < 1 / 8)
    (hn : ((2 * q + 1 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) < 1 / 8)
    (hm : ((2 * q ^ 2 + 3 * q + 3 : ℕ) : ℝ≥0) * ((2 ^ m : ℝ≥0) / (2 ^ w : ℝ≥0)) < 1 / 8) :
    nrConcreteError q n w m ε_DL < 1 := by
  have hε : ε_DL < 1 / 8 := by
    have hmul : ε_DL ≤ (q + 1 : ℝ≥0) * ε_DL :=
      le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.le_add_left 1 q)
    exact lt_of_le_of_lt hmul hDL
  have hm1 : ((2 * (q + 1) : ℕ) : ℝ≥0) * ((2 ^ m : ℝ≥0) / (2 ^ w : ℝ≥0)) < 1 / 8 := by
    have hc : ((2 * (q + 1) : ℕ) : ℝ≥0) ≤ ((2 * q ^ 2 + 3 * q + 3 : ℕ) : ℝ≥0) := by
      exact_mod_cast (show 2 * (q + 1) ≤ 2 * q ^ 2 + 3 * q + 3 by omega)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (by positivity)) hm
  have hm2 : ((2 * q ^ 2 + q + 1 : ℕ) : ℝ≥0) * ((2 ^ m : ℝ≥0) / (2 ^ w : ℝ≥0)) < 1 / 8 := by
    have hc : ((2 * q ^ 2 + q + 1 : ℕ) : ℝ≥0) ≤ ((2 * q ^ 2 + 3 * q + 3 : ℕ) : ℝ≥0) := by
      exact_mod_cast (show 2 * q ^ 2 + q + 1 ≤ 2 * q ^ 2 + 3 * q + 3 by omega)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (by positivity)) hm
  have hsqrt :
      NNReal.sqrt ((q + 1 : ℝ≥0) * ε_DL +
        (2 * (q + 1) : ℕ) * ((2 ^ m : ℝ≥0) / (2 ^ w : ℝ≥0))) < 1 / 2 := by
    have hsum : ((q + 1 : ℝ≥0) * ε_DL +
        (2 * (q + 1) : ℕ) * ((2 ^ m : ℝ≥0) / (2 ^ w : ℝ≥0)) : ℝ) < (1 / 2 : ℝ) ^ 2 := by
      have h14 : ((q + 1 : ℝ≥0) * ε_DL +
          (2 * (q + 1) : ℕ) * ((2 ^ m : ℝ≥0) / (2 ^ w : ℝ≥0))) < 1 / 4 := by
        calc _ < (1 / 8 : ℝ≥0) + 1 / 8 := add_lt_add hDL hm1
          _ = 1 / 4 := by norm_num
      have h14' : ((1 / 4 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
      exact (NNReal.coe_lt_coe.mpr h14).trans_eq h14'
    rw [← NNReal.coe_lt_coe, Real.coe_sqrt, Real.sqrt_lt' (by positivity)]
    simpa using hsum
  dsimp only [nrConcreteError]
  have h78 : (1 / 8 : ℝ≥0) + 1 / 2 + 1 / 8 + 1 / 8 < 1 := by norm_num
  calc _ < 1 / 8 + 1 / 2 + 1 / 8 + 1 / 8 :=
        add_lt_add (add_lt_add (add_lt_add hε hsqrt) hn) hm2
    _ < 1 := h78

private theorem discreteLogGame_nrConcreteForkingAdversary_eq (F : PrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (width msgWidth : ℕ → ℕ) (n clock q pkLen : ℕ) (d : F.Desc) :
    F.discreteLogGame (fun _ => PMF.pure d)
        (F.nrConcreteForkingAdversary machine width msgWidth clock q pkLen) n =
      F.nrTwoPassExtractGame n d (width n) (msgWidth n) q
        (F.nrDecodedForger d
          (concreteCoinForger machine (encBitString (width n)) pkLen clock q n)) := by
  let fallback : BitString (width n) × List Bool := (Classical.arbitrary _, [])
  let default : BitString (width n) := Classical.arbitrary _
  dsimp only [nrTwoPassExtractGame, nrStageFirst, nrDecodedForger, concreteCoinForger]
  simp only [discreteLogGame, nrConcreteForkingAdversary, nrConcreteForkCore,
    ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, ProbComp.eval_replicate_iid,
    eval_nrSimulatedSample_eq, BitString.uniformList, PMF.iid_map, PMF.bind_map, pmf_norm,
    Function.comp_def]
  rw [Probability.PMF.iid_uniformOfFintype (q + 1)]
  refine congrArg _ (funext fun α => congrArg _ (funext fun tape =>
    congrArg _ (funext fun trs => congrArg _ (funext fun answers =>
      congrArg _ (funext fun answers' => ?_)))))
  have hev1 := F.eval_nrConcreteForkPass machine (msgWidth n) pkLen clock q n d
    (α • F.generator d) (List.ofFn tape) (by simp) (List.ofFn trs) (by simp)
    answers default fallback
  have hev2 := F.eval_nrConcreteForkPass machine (msgWidth n) pkLen clock q n d
    (α • F.generator d) (List.ofFn tape) (by simp) (List.ofFn trs) (by simp)
    (Probability.Forking.splice ((OracleComp.forkingAlgorithm default (q + 1)
      (nrForkProgramWithKey F d (msgWidth n) fallback
        (F.nrDecodedForger d
          (concreteCoinForger machine (encBitString (width n)) pkLen clock q n)))
      (α, List.ofFn tape, List.ofFn trs) answers).1.getD 0) answers answers')
    default fallback
  have hspl := nrTake_append_drop_splice (OracleComp.forkingAlgorithm default (q + 1)
      (nrForkProgramWithKey F d (msgWidth n) fallback
        (F.nrDecodedForger d
          (concreteCoinForger machine (encBitString (width n)) pkLen clock q n)))
      (α, List.ofFn tape, List.ofFn trs) answers) answers answers'
  have hfork_key : ∀ a, OracleComp.forkingAlgorithm default (q + 1)
      (F.nrForkProgramWithKey d (msgWidth n) fallback
        (F.nrDecodedForger d
          (concreteCoinForger machine (encBitString (width n)) pkLen clock q n)))
      (α, List.ofFn tape, List.ofFn trs) a =
      OracleComp.forkingAlgorithm default (q + 1)
        (F.nrForkProgram d (msgWidth n) fallback
          (F.nrDecodedForger d
            (concreteCoinForger machine (encBitString (width n)) pkLen clock q n)))
        (α • F.generator d, List.ofFn tape, List.ofFn trs) a := fun _ => rfl
  simp only [hfork_key, List.map_ofFn, Function.comp_def] at hev1 hev2 hspl ⊢
  rw [hev1, PMF.pure_bind, hspl, hev2, PMF.pure_bind]
  rfl

private theorem nrKeyGen_length_le_of_encode_le (F : PrimeOrderGroupFamily)
    (cm : CanonicalElemMembership F) (n width msgWidth pkLen : ℕ) (d : F.Desc)
    (hpk : ∀ u : F.Carrier d, (F.encode d u).length ≤ pkLen) :
    ∀ keys ∈ (F.nrNativeROMScheme cm n d width msgWidth).keyGen.support, keys.1.length ≤ pkLen := by
  intro keys hkeys
  change keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support at hkeys
  rw [F.eval_schnorrSigKeyGen] at hkeys
  obtain ⟨α, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hkeys
  exact hpk (α • F.generator d)

/-- **Concrete finite-query ROM EUF-CMA reduction for Nyberg–Rueppel signatures.** For any native
word forger `adv` realized on public keys of length at most `pkLen` by `machine.runOracle clock`
and making at most `q` queries, its success probability against
`F.nrNativeROMScheme cm n d (width n) (msgWidth n)` is bounded by `nrConcreteError q n (width n)
(msgWidth n)` applied to the discrete-logarithm advantage of `F.nrConcreteForkingAdversary`
(certified uniform strict PPT by `isPPTOn_nrConcreteForkingAdversary`). -/
theorem succProbability_wordEufCmaGame_nrNativeROMScheme_le (F : PrimeOrderGroupFamily)
    (cm : CanonicalElemMembership F)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (width msgWidth : ℕ → ℕ) (n clock q pkLen : ℕ) (d : F.Desc)
    (hwq : 2 ^ width n ≤ F.order d)
    (hpk : ∀ u : F.Carrier d, (F.encode d u).length ≤ pkLen)
    (adv : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hq : ∀ pk : List Bool, pk.length ≤ pkLen → (adv pk).IsQueryBounded q)
    (hadv : ∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv pk) s =
        ProbOracleComp.runWith oracle
          (machine.runOracle clock (encProd encUnary encBits (n, pk))) s) :
    Game.succProbability (wordEufCmaGame (encBitString (width n))
        (F.nrNativeROMScheme cm n d (width n) (msgWidth n)) adv) ≤
      nrConcreteError q n (width n) (msgWidth n) (Game.succProbability
        (F.discreteLogGame (fun _ => PMF.pure d)
          (F.nrConcreteForkingAdversary machine width msgWidth clock q pkLen) n)) := by
  let A := concreteCoinForger machine (encBitString (width n)) pkLen clock q n
  have heq := wordEufCmaGame_eq_concreteCoinForger (encBitString (width n))
    (F.nrNativeROMScheme cm n d (width n) (msgWidth n)) machine
    (nrKeyGen_length_le_of_encode_le F cm n (width n) (msgWidth n) pkLen d hpk) hq hadv
  have hcall := callBounded_concreteCoinForger machine (encBitString (width n)) pkLen clock q n
  have hworld := Game.coe_succProbability_le_add_of_advantage_le (NNReal.coe_le_coe.mpr
    (Game.closeTo_iff_advantage_le.mp
      (F.closeTo_eufCmaGame_nrNativeROMScheme cm d n (width n) (msgWidth n) A hcall)))
  have hsampled := F.eufCmaGame_nrWordROMScheme_le_nrTwoPassExtractGame n d (width n) (msgWidth n)
    q hwq (F.nrDecodedForger d A) (F.callBounded_nrDecodedForger d hcall)
  have hdl : ((F.nrTwoPassExtractGame n d (width n) (msgWidth n) q
      (F.nrDecodedForger d A)) true).toReal =
      Game.succProbability (F.discreteLogGame (fun _ => PMF.pure d)
        (F.nrConcreteForkingAdversary machine width msgWidth clock q pkLen) n) := by
    rw [Game.succProbability, F.discreteLogGame_nrConcreteForkingAdversary_eq machine width msgWidth
      n clock q pkLen d]
    rfl
  rw [hdl] at hsampled
  have hδ : ((((q + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ) =
      (q + 1 : ℕ) / (2 ^ n : ℝ) := by push_cast; ring
  have hqq : ((q * (q + q) : ℕ) : ℝ) ≤ ((2 * q ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast (show q * (q + q) ≤ 2 * q ^ 2 by nlinarith)
  have hquad : (q : ℝ) * ((q : ℝ) + q) * ((2 ^ msgWidth n : ℝ≥0) / 2 ^ width n : ℝ) ≤
      (2 * (q : ℝ) ^ 2) * ((2 ^ msgWidth n : ℝ≥0) / 2 ^ width n : ℝ) :=
    mul_le_mul_of_nonneg_right (by simpa using hqq) (by positivity)
  rw [← NNReal.coe_le_coe, heq, coe_nrConcreteError]
  dsimp only [A] at hworld hsampled
  rw [hδ] at hworld
  push_cast at hworld hsampled hquad ⊢
  have hdiv_n : (q : ℝ) * (1 / (2 ^ n : ℝ)) + ((q : ℝ) + 1) / (2 ^ n : ℝ) =
      (2 * (q : ℝ) + 1) / (2 ^ n : ℝ) := by ring
  have hdiv_w : (2 * (q : ℝ) ^ 2) * ((2 : ℝ) ^ msgWidth n / (2 : ℝ) ^ width n) +
      ((q : ℝ) + 1) * ((2 : ℝ) ^ msgWidth n / (2 : ℝ) ^ width n) =
      (2 * (q : ℝ) ^ 2 + (q : ℝ) + 1) * ((2 : ℝ) ^ msgWidth n / (2 : ℝ) ^ width n) := by ring
  have hmul_sq : ((q : ℝ) + 1) * (2 * ((2 : ℝ) ^ msgWidth n / (2 : ℝ) ^ width n)) =
      2 * ((q : ℝ) + 1) * ((2 : ℝ) ^ msgWidth n / (2 : ℝ) ^ width n) := by ring
  rw [hmul_sq] at hsampled
  linarith

/-- **Concrete reduction certificate from `ComputesOracleInTime`.** Unpacking
`ComputesOracleInTime` once yields a single machine and uniform runtime constants `(C, D)` valid
for all security parameters `n` and all clocks `clock` bounding the adversary's schedule `t n` on
keys up to `pkLen n`, simultaneously certifying explicit `ComputesInTimeOn` runtime, `IsPPTOn`,
and the concrete ROM EUF-CMA inequality. -/
theorem exists_nrConcreteForkingReduction_of_computesOracleInTime (F : PrimeOrderGroupFamily)
    (cm : CanonicalElemMembership F)
    {description : ℕ → F.Desc} {width msgWidth q pkLen : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hmsgWidth : ComputableInPolyTime msgWidth encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hpk : ∀ n (u : F.Carrier (description n)), (F.encode (description n) u).length ≤ pkLen n)
    {t : ℕ → ℕ → ℕ} {adv : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hcomp : ComputesOracleInTime (encProd encBits encBits) t adv)
    (hq : ∀ n (pk : List Bool), pk.length ≤ pkLen n → (adv n pk).IsQueryBounded (q n)) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
        (machine : MultiTapePTM k Bool Control Bool) (C D : ℕ),
      ∀ n clock : ℕ, (∀ m ≤ pkLen n, t n m ≤ clock) →
        ComputesInTimeOn F.encDiscreteLogInput encBits
          (fun (n', d', pk') =>
            C * (n' + (F.encDesc d').length + pk'.length + clock + q n + pkLen n + 1) ^ D)
          (fun (n', d', pk') =>
            F.nrConcreteForkingAdversary machine width msgWidth clock (q n) (pkLen n) n'
              (d', pk')) ∧
        IsPPTOn F.encDiscreteLogInput encBits
          (fun input =>
            F.nrConcreteForkingAdversary machine width msgWidth clock (q n) (pkLen n)
              input.1 input.2) ∧
        Game.succProbability (wordEufCmaGame (encBitString (width n))
            (F.nrNativeROMScheme cm n (description n) (width n) (msgWidth n)) (adv n)) ≤
          nrConcreteError (q n) n (width n) (msgWidth n) (Game.succProbability
            (F.discreteLogGame (fun _ => PMF.pure (description n))
              (F.nrConcreteForkingAdversary machine width msgWidth clock (q n) (pkLen n)) n)) := by
  obtain ⟨_, k, Control, hfin, machine, hmach⟩ := hcomp
  obtain ⟨C, D, htime⟩ :=
    F.exists_computesInTimeOn_nrConcreteForkingAdversary machine hwidth hmsgWidth
  refine ⟨k, Control, hfin, machine, C, D, fun n clock hclock => ?_⟩
  refine ⟨htime clock (q n) (pkLen n),
    F.isPPTOn_nrConcreteForkingAdversary machine hwidth hmsgWidth clock (q n) (pkLen n),
    F.succProbability_wordEufCmaGame_nrNativeROMScheme_le cm machine width msgWidth n clock (q n)
      (pkLen n) (description n) (hwq n) (hpk n) (adv n) (hq n)
      fun pk hpk_len State oracle s => ?_⟩
  obtain ⟨hlaw, hhalt⟩ := hmach (n, pk) State oracle s
  rw [hlaw, ← run_interpret_runOracle_eq_of_halted machine oracle _ (hclock pk.length hpk_len) s
    hhalt]

/-- **Asymptotic EUF-CMA recovery from finite-control discrete-logarithm bounds.** Combining
`PrimeOrderGroupFamily.discreteLog_of_controlWithin` with `DiscreteLog.eufCma_nrNativeROMScheme`
lifts any `WithinDiscreteLogControl` assumption whose error `ε_DL n B` is negligible on
polynomially bounded `ControlProfile`s to full asymptotic `ROMSignature.EUFCMA`. -/
theorem eufCma_nrNativeROMScheme_of_controlWithin (F : PrimeOrderGroupFamily)
    (cm : CanonicalElemMembership F)
    {description : ℕ → F.Desc} {ε_DL : ℕ → ControlProfile → ℝ≥0}
    (hdlog : Game.SuccWithin (F.discreteLogGame fun n => PMF.pure (description n))
      (WithinDiscreteLogControl F) ε_DL)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile →
      Negligible fun n => ε_DL n b)
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width msgWidth : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hmsgWidth : ComputableInPolyTime msgWidth encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hredundancy : Negligible fun n => (2 ^ msgWidth n : ℝ≥0) / 2 ^ width n) :
    ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => F.nrNativeROMScheme cm n (description n) (width n) (msgWidth n)) :=
  DiscreteLog.eufCma_nrNativeROMScheme cm (F.discreteLog_of_controlWithin hdlog hneg) hdescription
    hwidth hmsgWidth hwq hredundancy

end ConcreteSecurity

section Witnesses

/-- Zero-query constant word forger outputting the all-`false` `msgWidth`-bit message and the
dummy `(r = [], s = [])` signature, winning iff `RO(F.encode d 0)` evaluates to `0`. -/
@[expose] def nrZeroQueryForger (msgWidth : ℕ) (_ : List Bool) :
    FunctionOracleComp Bool (List Bool × List Bool) :=
  pure (List.replicate msgWidth false, encProd encBits encBits ([], []))

/-- `nrZeroQueryForger` makes zero oracle queries. -/
theorem isQueryBounded_nrZeroQueryForger (msgWidth : ℕ) (pk : List Bool) :
    (nrZeroQueryForger msgWidth pk).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

/-- `nrZeroQueryForger` is uniformly oracle-PPT for any polynomial-time `msgWidth`. -/
theorem isOraclePPTOn_nrZeroQueryForger {msgWidth : ℕ → ℕ}
    (hmsgWidth : ComputableInPolyTime msgWidth encUnary encUnary) :
    IsOraclePPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p : ℕ × List Bool => nrZeroQueryForger (msgWidth p.1) p.2) := by
  have hconst : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (List.replicate (msgWidth p.1) false, encProd encBits encBits ([], [])))
      (encProd encUnary encBits) (encProd encBits encBits) := by
    have _ := hmsgWidth
    realize_ppt
  simpa [nrZeroQueryForger] using hconst.isOraclePPTOn

private theorem ofBits_list_ofFn_eq_zero_iff {w : ℕ} (c : BitString w) :
    ofBits (List.ofFn c) = 0 ↔ c = (BitString.equivFin w).symm 0 := by
  rw [ofBits_ofFn, ← (BitString.equivFin w).eq_symm_apply.symm, Fin.ext_iff]
  rfl

private theorem nrSigVerifyBits_zeroMsg_iff (F : PrimeOrderGroupFamily) (d : F.Desc)
    {width msgWidth : ℕ} (hwq : 2 ^ width ≤ F.order d) (c : BitString width) :
    F.nrSigVerifyBits (d, msgWidth, List.replicate msgWidth false, [], List.ofFn c) = true ↔
      c = (BitString.equivFin width).symm 0 := by
  constructor
  · intro hv
    have heq := (F.eq_of_nrSigVerifyBits_eq_true d msgWidth hv).2
    have hzero : (ofBits (List.replicate msgWidth false) : ZMod (F.order d)) = 0 := by
      simp [ofBits_replicate_false]
    have hzeroR : (ofBits ([] : List Bool) : ZMod (F.order d)) = 0 := by
      rw [show ofBits ([] : List Bool) = 0 from rfl, Nat.cast_zero]
    rw [hzero, hzeroR, zero_sub, neg_eq_zero] at heq
    have hlt : ofBits (List.ofFn c) < F.order d :=
      lt_of_lt_of_le (by rw [ofBits_ofFn]; exact (BitString.equivFin width c).isLt) hwq
    have hc0 : ofBits (List.ofFn c) = 0 := by
      have : (ofBits (List.ofFn c) : ZMod (F.order d)).val = 0 := by rw [heq, ZMod.val_zero]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at this
      exact this
    exact (ofBits_list_ofFn_eq_zero_iff c).mp hc0
  · rintro rfl
    have hc0 : ofBits (List.ofFn ((BitString.equivFin width).symm 0)) = 0 :=
      (ofBits_list_ofFn_eq_zero_iff _).mpr rfl
    have hpos : 0 < 2 ^ msgWidth := Nat.one_le_two_pow
    have hzeroR : ofBits ([] : List Bool) = 0 := rfl
    have hmval : (F.order d + ofBits ([] : List Bool) % F.order d -
        ofBits (List.ofFn ((BitString.equivFin width).symm 0)) % F.order d) % F.order d = 0 := by
      simp [hzeroR, hc0]
    have hlow : BitString.lowBits msgWidth 0 = List.replicate msgWidth false := by
      apply List.ext_getElem (by simp [BitString.length_lowBits])
      intro i hi₁ hi₂
      simp [BitString.lowBits]
    simp only [nrSigVerifyBits, nrRecoverMsg, F.isScalarWord_nil, ↓reduceIte, hmval, hpos, hlow,
      beq_self_eq_true]

private theorem wordEufCmaGame_nrNativeROMScheme_eq (F : PrimeOrderGroupFamily)
    (cm : CanonicalElemMembership F) (n width msgWidth : ℕ) (d : F.Desc)
    (adv : List Bool → FunctionOracleComp Bool (List Bool × List Bool)) :
    wordEufCmaGame (encBitString width) (F.nrNativeROMScheme cm n d width msgWidth) adv =
      (F.nrNativeROMScheme cm n d width msgWidth).keyGen.bind fun keys =>
        (ProbOracleComp.runWith (wordLoggedHandler (encBitString width)
            (F.nrNativeROMScheme cm n d width msgWidth) keys.2) (adv keys.1) ([], [])).bind
          fun (msig, pairs, cache) =>
            ((OracleComp.interpret (ROMSignature.oracle (BitString width))
              ((F.nrNativeROMScheme cm n d width msgWidth).verify keys.1 msig.1 msig.2)).run
                cache).map fun verified =>
              verified.1 && !(pairs.map Prod.fst).contains msig.1 := by
  unfold wordEufCmaGame worldGame
  simp only [eval_world_worldRealize, runWith_runLogged_routeWordProgram, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def]
  rfl

private theorem isElem_of_mem_support_nrKeyGen (F : PrimeOrderGroupFamily)
    (cm : CanonicalElemMembership F) (n width msgWidth : ℕ) (d : F.Desc)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (F.nrNativeROMScheme cm n d width msgWidth).keyGen.support) :
    cm.isElem d keys.1 = true := by
  change keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support at hkeys
  rw [F.eval_schnorrSigKeyGen] at hkeys
  obtain ⟨α, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hkeys
  exact cm.isElem_encode d (α • F.generator d)

private theorem verify_nrNativeROMScheme_zeroSig (F : PrimeOrderGroupFamily)
    (cm : CanonicalElemMembership F) (n width msgWidth : ℕ) (d : F.Desc) (pk msg : List Bool)
    (hpk : cm.isElem d pk = true) (cache : List (List Bool × BitString width)) :
    (OracleComp.interpret (ROMSignature.oracle (BitString width))
        ((F.nrNativeROMScheme cm n d width msgWidth).verify pk msg
          (encProd encBits encBits ([], [])))).run cache =
      ((ROMSignature.oracle (BitString width)
          (F.nrRecoverCommitBits (d, pk, [], []))).run cache).map fun (c, cache') =>
        (F.nrSigVerifyBits (d, msgWidth, msg, [], List.ofFn c), cache') := by
  have hdec : (Decoder.bits.pair Decoder.bits).decode (encProd encBits encBits ([], [])) =
      ([], []) := by decide
  simp only [nrNativeROMScheme, nrEncodedROMScheme, hpk, F.nrIsValidSigWord_encProd,
    F.isScalarWord_nil, Bool.and_self, ↓reduceIte, hdec,
    OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map]
  rfl

/-- **Sharpness of the `2 ^ -width` floor:** `nrZeroQueryForger` makes zero oracle queries and
wins `wordEufCmaGame` against `F.nrNativeROMScheme cm n d width msgWidth` with probability exact
`1 / 2 ^ width` whenever `2 ^ width ≤ F.order d`. -/
theorem succProbability_wordEufCmaGame_nrNativeROMScheme_nrZeroQueryForger
    (F : PrimeOrderGroupFamily) (cm : CanonicalElemMembership F) (n width msgWidth : ℕ) (d : F.Desc)
    (hwq : 2 ^ width ≤ F.order d) :
    Game.succProbability (wordEufCmaGame (encBitString width)
        (F.nrNativeROMScheme cm n d width msgWidth) (nrZeroQueryForger msgWidth)) =
      (1 : ℝ≥0) / (2 ^ width : ℝ≥0) := by
  have hgame : wordEufCmaGame (encBitString width)
      (F.nrNativeROMScheme cm n d width msgWidth) (nrZeroQueryForger msgWidth) =
      (PMF.uniformOfFintype (BitString width)).map
        fun c => decide (c = (BitString.equivFin width).symm 0) := by
    rw [wordEufCmaGame_nrNativeROMScheme_eq]
    refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_).trans (PMF.bind_const _ _)
    have hpk := isElem_of_mem_support_nrKeyGen F cm n width msgWidth d hkeys
    simp only [nrZeroQueryForger, ProbOracleComp.runWith_pure, PMF.pure_bind,
      verify_nrNativeROMScheme_zeroSig F cm n width msgWidth d keys.1 _ hpk,
      ROMSignature.run_oracle_of_lookup_eq_none List.lookup_nil,
      PMF.map_bind, PMF.pure_map, List.map_nil, List.contains_nil,
      Bool.not_false, Bool.and_true]
    refine congrArg (PMF.map · (PMF.uniformOfFintype (BitString width))) (funext fun c => ?_)
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact F.nrSigVerifyBits_zeroMsg_iff d hwq c
  rw [Game.succProbability, hgame, Probability.PMF.map_decide_eq_apply_true,
    PMF.uniformOfFintype_apply, BitString.card, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast,
    ← one_div]
  push_cast
  rfl

/-- One-RO-query, zero-signing-query forger attacking insufficient message-recovery redundancy:
it sets `r = []`, `s = []`, queries the random oracle at `point = nrRecoverCommitBits (d, pk, [],
[])` reading `width` bits, and outputs `(nrRecoverMsg (d, msgWidth, [], c)).getD []`. -/
@[expose] def nrZeroPointRecoveryForger (F : PrimeOrderGroupFamily) (width msgWidth : ℕ)
    (d : F.Desc) (pk : List Bool) : FunctionOracleComp Bool (List Bool × List Bool) := do
  let point := F.nrRecoverCommitBits (d, pk, [], [])
  let c ← List.take width <$> ProbOracleComp.query (true, point)
  return ((F.nrRecoverMsg (d, msgWidth, [], c)).getD [], encProd encBits encBits ([], []))

/-- `nrZeroPointRecoveryForger` makes at most one oracle query and zero signing queries. -/
theorem isQueryBounded_nrZeroPointRecoveryForger (F : PrimeOrderGroupFamily)
    (width msgWidth : ℕ) (d : F.Desc) (pk : List Bool) :
    (F.nrZeroPointRecoveryForger width msgWidth d pk).IsQueryBounded 1 := by
  unfold nrZeroPointRecoveryForger
  exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)).bind
    fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `nrZeroPointRecoveryForger` is uniformly oracle-PPT for any polynomial-time `description`,
`width`, and `msgWidth`. -/
theorem isOraclePPTOn_nrZeroPointRecoveryForger (F : PrimeOrderGroupFamily)
    {description : ℕ → F.Desc} {width msgWidth : ℕ → ℕ}
    (hdescription : ComputableInPolyTime description encUnary F.encDesc)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hmsgWidth : ComputableInPolyTime msgWidth encUnary encUnary) :
    IsOraclePPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p : ℕ × List Bool =>
        F.nrZeroPointRecoveryForger (width p.1) (msgWidth p.1) (description p.1) p.2) := by
  have _ := hdescription
  have _ := hwidth
  have _ := hmsgWidth
  ppt [PrimeOrderGroupFamily.nrZeroPointRecoveryForger]

private theorem wordEufCmaGame_nrZeroPointRecoveryForger (F : PrimeOrderGroupFamily)
    (cm : CanonicalElemMembership F) (n width msgWidth : ℕ) (d : F.Desc) :
    wordEufCmaGame (encBitString width) (F.nrNativeROMScheme cm n d width msgWidth)
      (F.nrZeroPointRecoveryForger width msgWidth d) =
      (PMF.uniformOfFintype (BitString width)).map fun c =>
        (F.nrRecoverMsg (d, msgWidth, [], List.ofFn c)).isSome := by
  rw [wordEufCmaGame_nrNativeROMScheme_eq]
  refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_).trans (PMF.bind_const _ _)
  have hpk := isElem_of_mem_support_nrKeyGen F cm n width msgWidth d hkeys
  let pt := F.nrRecoverCommitBits (d, keys.1, [], [])
  have hnone : (ROMSignature.oracle (BitString width) pt).run [] =
      (PMF.uniformOfFintype (BitString width)).bind fun c => PMF.pure (c, [(pt, c)]) :=
    ROMSignature.run_oracle_of_lookup_eq_none rfl
  have hrun : ProbOracleComp.runWith (wordLoggedHandler (encBitString width)
      (F.nrNativeROMScheme cm n d width msgWidth) keys.2)
      (F.nrZeroPointRecoveryForger width msgWidth d keys.1) ([], []) =
      (PMF.uniformOfFintype (BitString width)).map fun c =>
        (((F.nrRecoverMsg (d, msgWidth, [], List.ofFn c)).getD [],
          encProd encBits encBits ([], [])), [], [(pt, c)]) := by
    simp only [nrZeroPointRecoveryForger, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, wordLoggedHandler,
      encBitString_apply, pt, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [show ROMSignature.oracle (BitString width) pt [] =
      (ROMSignature.oracle (BitString width) pt).run [] from rfl, hnone]
    simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.map, id_eq,
      List.take_of_length_le (by simp : (List.ofFn (_ : BitString width)).length ≤ width),
      ← PMF.bind_pure_comp]
    rfl
  rw [hrun, PMF.bind_map, ← PMF.bind_pure_comp]
  simp only [verify_nrNativeROMScheme_zeroSig F cm n width msgWidth d keys.1 _ hpk,
    Function.comp_def]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (BitString width))) (funext fun c => ?_)
  have hlook : @List.lookup (List Bool) (BitString width) instBEqOfDecidableEq pt [(pt, c)] =
      some c := by simp only [List.lookup, beq_self_eq_true]
  rw [ROMSignature.run_oracle_of_lookup_eq_some hlook, PMF.pure_map, PMF.pure_map]
  refine congrArg PMF.pure ?_
  simp only [List.map_nil, List.contains_nil, Bool.not_false, Bool.and_true, nrSigVerifyBits]
  cases F.nrRecoverMsg (d, msgWidth, [], List.ofFn c) <;> simp

private theorem nrRecoverMsg_recovery_isSome_iff (F : PrimeOrderGroupFamily) (d : F.Desc)
    {width msgWidth : ℕ} (hwq : 2 ^ width ≤ F.order d) (c : BitString width) :
    (F.nrRecoverMsg (d, msgWidth, [], List.ofFn c)).isSome ↔
      (BitString.equivFin width c).val = 0 ∨
        F.order d < (BitString.equivFin width c).val + 2 ^ msgWidth := by
  set q := F.order d
  have hc_lt : ofBits (List.ofFn c) < q :=
    lt_of_lt_of_le (by rw [ofBits_ofFn]; exact (BitString.equivFin width c).isLt) hwq
  have hzeroR : ofBits ([] : List Bool) = 0 := rfl
  simp only [nrRecoverMsg, F.isScalarWord_nil, ↓reduceIte, hzeroR, Nat.zero_mod, Nat.add_zero]
  by_cases hc0 : ofBits (List.ofFn c) = 0
  · have h0 : (BitString.equivFin width c).val = 0 := by rwa [← ofBits_ofFn]
    have hlt : 0 < 2 ^ msgWidth := Nat.one_le_two_pow
    simp [hc0, hlt, h0]
  · have h0 : (BitString.equivFin width c).val ≠ 0 := by rwa [← ofBits_ofFn]
    rw [ofBits_ofFn] at hc_lt hc0 ⊢
    have hmval : (q - (BitString.equivFin width c).val % q) % q =
        q - (BitString.equivFin width c).val := by
      rw [Nat.mod_eq_of_lt hc_lt, Nat.mod_eq_of_lt (by omega)]
    rw [hmval]
    by_cases hm : q - (BitString.equivFin width c).val < 2 ^ msgWidth <;> simp [hm, h0] <;> omega

private theorem card_filter_zeroPointRecovery (w m q : ℕ) (hmq : 2 ^ m ≤ q)
    (hlt : q < 2 ^ w + 2 ^ m) :
    (Finset.univ.filter fun c : BitString w =>
      (BitString.equivFin w c).val = 0 ∨ q < (BitString.equivFin w c).val + 2 ^ m).card =
      2 ^ w + 2 ^ m - q := by
  have himg : (Finset.univ.filter fun k : Fin (2 ^ w) =>
      k.val = 0 ∨ q < k.val + 2 ^ m).image Fin.val =
      insert 0 (Finset.Ico (q - 2 ^ m + 1) (2 ^ w)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_Ico]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have := k.isLt
      omega
    · rintro (rfl | ⟨hx1, hx2⟩)
      · exact ⟨⟨0, Nat.one_le_two_pow⟩, Or.inl rfl, rfl⟩
      · exact ⟨⟨x, hx2⟩, Or.inr (by dsimp; omega), rfl⟩
  have hcard : (Finset.univ.filter fun c : BitString w =>
      (BitString.equivFin w c).val = 0 ∨ q < (BitString.equivFin w c).val + 2 ^ m).card =
      (Finset.univ.filter fun k : Fin (2 ^ w) => k.val = 0 ∨ q < k.val + 2 ^ m).card :=
    Finset.card_equiv (BitString.equivFin w) (by simp)
  rw [hcard, ← Finset.card_image_of_injective _ Fin.val_injective, himg,
    Finset.card_insert_of_notMem (by simp), Nat.card_Ico]
  omega

/-- **Exact success probability of `nrZeroPointRecoveryForger`:** whenever `2 ^ width ≤ F.order d`,
`2 ^ msgWidth ≤ F.order d`, and `F.order d < 2 ^ width + 2 ^ msgWidth`, the `1`-query
`IsOraclePPTOn` adversary `nrZeroPointRecoveryForger` wins `wordEufCmaGame` with exact
probability `(2 ^ width + 2 ^ msgWidth - F.order d) / 2 ^ width`. -/
theorem succProbability_wordEufCmaGame_nrNativeROMScheme_nrZeroPointRecoveryForger
    (F : PrimeOrderGroupFamily) (cm : CanonicalElemMembership F) (n width msgWidth : ℕ) (d : F.Desc)
    (hwq : 2 ^ width ≤ F.order d) (hmq : 2 ^ msgWidth ≤ F.order d)
    (hlt : F.order d < 2 ^ width + 2 ^ msgWidth) :
    Game.succProbability (wordEufCmaGame (encBitString width)
        (F.nrNativeROMScheme cm n d width msgWidth)
        (F.nrZeroPointRecoveryForger width msgWidth d)) =
      ((2 ^ width + 2 ^ msgWidth - F.order d : ℕ) : ℝ≥0) / (2 ^ width : ℝ≥0) := by
  have hgame : wordEufCmaGame (encBitString width)
      (F.nrNativeROMScheme cm n d width msgWidth)
      (F.nrZeroPointRecoveryForger width msgWidth d) =
      (PMF.uniformOfFintype (BitString width)).map fun c =>
        decide ((BitString.equivFin width c).val = 0 ∨
          F.order d < (BitString.equivFin width c).val + 2 ^ msgWidth) := by
    rw [wordEufCmaGame_nrZeroPointRecoveryForger]
    refine congrArg (PMF.map · (PMF.uniformOfFintype (BitString width))) (funext fun c => ?_)
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact F.nrRecoverMsg_recovery_isSome_iff d hwq c
  rw [Game.succProbability, hgame, PMF.map_apply, tsum_fintype]
  conv_lhs =>
    arg 1
    simp only [PMF.uniformOfFintype_apply, eq_comm (a := true), decide_eq_true_eq,
      Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero, BitString.card,
      div_eq_mul_inv]
    rw [card_filter_zeroPointRecovery width msgWidth (F.order d) hmq hlt]
  ennreal_to_nnreal
  simp [div_eq_mul_inv]

/-- **Necessity of message-recovery redundancy:** when `msgWidth = width` (zero redundancy),
`1 ≤ width`, and `F.order d ≤ 2 ^ width + 2 ^ (width - 1)`, the `1`-query
`IsOraclePPTOn` adversary `nrZeroPointRecoveryForger` wins `wordEufCmaGame` with probability
at least `1 / 2`. -/
theorem half_le_succProbability_wordEufCmaGame_nrNativeROMScheme_of_zeroRedundancy
    (F : PrimeOrderGroupFamily) (cm : CanonicalElemMembership F) (n width : ℕ) (d : F.Desc)
    (hw : 1 ≤ width) (hle : F.order d ≤ 2 ^ width + 2 ^ (width - 1)) :
    (1 / 2 : ℝ≥0) ≤ Game.succProbability (wordEufCmaGame (encBitString width)
      (F.nrNativeROMScheme cm n d width width) (F.nrZeroPointRecoveryForger width width d)) := by
  by_cases hwq : 2 ^ width ≤ F.order d
  · have hpow : 2 ^ (width - 1) < 2 ^ width :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    have hlt : F.order d < 2 ^ width + 2 ^ width :=
      lt_of_le_of_lt hle (Nat.add_lt_add_left hpow (2 ^ width))
    rw [F.succProbability_wordEufCmaGame_nrNativeROMScheme_nrZeroPointRecoveryForger cm n width
        width d hwq hwq hlt, le_div_iff₀ (by positivity)]
    have h2w_nat : 2 ^ width = 2 * 2 ^ (width - 1) := by
      conv_lhs => rw [show width = (width - 1) + 1 by omega, pow_succ, mul_comm]
    have h2w : (2 ^ width : ℝ≥0) = 2 * (2 ^ (width - 1) : ℝ≥0) := by exact_mod_cast h2w_nat
    have hsub : 2 ^ (width - 1) ≤ 2 ^ width + 2 ^ width - F.order d := by omega
    calc (1 / 2 : ℝ≥0) * (2 ^ width : ℝ≥0) = (2 ^ (width - 1) : ℕ) := by
          rw [h2w]; push_cast; ring
      _ ≤ ((2 ^ width + 2 ^ width - F.order d : ℕ) : ℝ≥0) := Nat.cast_le.mpr hsub
  · have hsome : ∀ c : BitString width,
        (F.nrRecoverMsg (d, width, [], List.ofFn c)).isSome = true := fun c => by
      have hmval : (F.order d + ofBits ([] : List Bool) % F.order d -
          ofBits (List.ofFn c) % F.order d) % F.order d < 2 ^ width :=
        (Nat.mod_lt _ (F.prime_order d).pos).trans (Nat.lt_of_not_ge hwq)
      simp [nrRecoverMsg, hmval]
    have hgame : wordEufCmaGame (encBitString width)
        (F.nrNativeROMScheme cm n d width width)
        (F.nrZeroPointRecoveryForger width width d) = PMF.pure true := by
      rw [wordEufCmaGame_nrZeroPointRecoveryForger, PMF.map]
      simp only [Function.comp_def, hsome, PMF.bind_const]
    rw [Game.succProbability, hgame, PMF.pure_apply_self, ENNReal.toNNReal_one]
    norm_num

end Witnesses

end Cslib.Crypto.PrimeOrderGroupFamily
