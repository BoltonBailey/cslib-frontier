/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Crypto.Computational.DiscreteLog.Concrete
public import CslibFrontier.Crypto.Computational.SchnorrSignature.Security
import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle.Concrete
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Finite-query ROM forking reductions and existential finite-control steps for Schnorr signatures

This module proves finite-query ROM EUF-CMA reduction bounds and existential-overhead
(`IsPPTOn`-level) finite-control realization steps under `#5285` for
`Cslib.Crypto.PrimeOrderGroupFamily.schnorrNativeROMScheme` against discrete logarithms.
It does not prove explicit concrete-time reduction bounds: explicit `(tapes, states, time)`
overheads in `(k, |Control|, clock, q, pkLen)` and curried `F.encDiscreteLogInput` certificates
for superpolynomial clocks remain open under `#5285`.

Given a fixed native oracle machine `machine`, a private coin and step clock `clock`, a total
signing-plus-hash query budget `q`, and a public-key length bound `pkLen` covering all canonical
group-element encodings `F.encode d u`, we define the explicit concrete forking solver
`Cslib.Crypto.PrimeOrderGroupFamily.schnorrConcreteForkingAdversary` (which samples `clock` private
bits, `2 * q` simulated transcripts, and two banks of `q + 1` uniform challenges) and establish:

* `isPPTOn_schnorrConcreteForkingAdversary_uncurried`: uniform single-machine `IsPPTOn`
  certificate for `schnorrConcreteForkingAdversary` uncurried over unary-encoded
  `(clock, q, pkLen)` and `F.encDiscreteLogInput` (`F.encSchnorrConcreteForkInput`).
* `exists_computesInControlTimeOn_schnorrConcreteForkingAdversary`: intermediate
  existential-overhead (`IsPPTOn`-level) finite-control step under `#5285` (not an explicit
  concrete-time bound), unpacking `isPPTOn_schnorrConcreteForkingAdversary_uncurried` on
  `F.encSchnorrConcreteForkInput` to yield existential `(tapes, states, C, D)` depending on
  `(machine, F, width)` such that one fixed finite-control machine halts within
  `C * (n + (F.encDesc d).length + pk.length + clock + q + pkLen + 1) ^ D` steps (raising `clock`
  to an unknown `D` with no explicit bound in `k` or `|Control|`) across all `(clock, q, pkLen)`
  and `(n, d, pk)`.
* `isPPTOn_schnorrConcreteForkingAdversary` and
  `exists_withinDiscreteLogControl_schnorrConcreteForkingAdversary`: schedule-uniform `IsPPTOn`
  certificate and intermediate existential-overhead (`IsPPTOn`-level) finite-control step under
  `#5285` whenever `(width, clock, q, pkLen)` are unary polynomial-time computable in `n` (excluding
  superpolynomial schedules), yielding an existential polynomially bounded `ControlProfile` `B`
  (depending on `(machine, F, width, clock, q, pkLen)` and untied to any explicit concrete runtime)
  satisfying `F.WithinDiscreteLogControl n B` across all `n`.
* `succProbability_wordEufCmaGame_schnorrNativeROMScheme_le`: finite-query concrete advantage bound
  `schnorrConcreteError q n (width n) (Game.succProbability (F.discreteLogGame ...))` for any word
  forger realized by `machine.runOracle clock` on keys up to `pkLen` (valid for arbitrary concrete
  `clock : ℕ`).
* `exists_schnorrConcreteForkingReduction_of_computesOracleInTime`: intermediate
  existential-overhead (`IsPPTOn`-level) finite-control reduction step from `ComputesOracleInTime`
  under `#5285` (not an explicit concrete-time bound), quantifying
  `(k, Control, machine, tapes, states, C, D)` after `(description, width, q, pkLen, t, adv)` and
  certifying the uncurried input `F.encSchnorrConcreteForkInput` (raising `clock` to unknown `D`;
  not `F.encDiscreteLogInput`, so it does not directly discharge `F.WithinDiscreteLogControl`),
  paired with the finite-query ROM EUF-CMA inequality for every `n` and `clock` bounding `t n` up
  to `pkLen n`.
* `exists_uniformSchnorrConcreteForkingReduction_of_computesOracleInTime`: intermediate
  existential-overhead (`IsPPTOn`-level) schedule-uniform finite-control reduction step from
  `ComputesOracleInTime` under `#5285` (not an explicit concrete-time bound) for unary
  polynomial-time computable `(clock, q, pkLen)` (hence polynomially bounded in `n`, excluding
  superpolynomial clocks), quantifying `(k, Control, machine, tapes, states, C, D, B)` after
  `(description, width, clock, q, pkLen, t, adv)` and exporting a single discrete-logarithm
  adversary certified `IsPPTOn` (ready for `F.DiscreteLog`) and `WithinDiscreteLogControl n B`
  across all `n` for an existential `ControlProfile` `B` untied to `(tapes, states, C, D)` or to
  `(clock, q, pkLen)`.

Note on resource model (tracked under `#5285`): `ComputesInControlTimeOn` and
`WithinDiscreteLogControl` fix finite-control dimensions `(tapes, states)` uniformly across all
parameter triples `(clock, q, pkLen)` and security parameters `n`, but the bounds proved here are
existential-overhead (`IsPPTOn`-level) steps rather than explicit concrete-time bounds. In
`exists_computesInControlTimeOn_schnorrConcreteForkingAdversary`, `(tapes, states, C, D)` depend on
`(machine, F, width)`; in `exists_withinDiscreteLogControl_schnorrConcreteForkingAdversary`, the
existential `ControlProfile` `B` is built by preprocessing `(clock, queryBound, pkLen)` and
therefore depends on `(machine, F, width, clock, queryBound, pkLen)`; and in
`exists_schnorrConcreteForkingReduction_of_computesOracleInTime` and
`exists_uniformSchnorrConcreteForkingReduction_of_computesOracleInTime`, the existentials
additionally quantify after `(description, width, q, pkLen, t, adv)` (and `clock` in the uniform
theorem). Crucially, `exists_computesInControlTimeOn_schnorrConcreteForkingAdversary` and
`exists_withinDiscreteLogControl_schnorrConcreteForkingAdversary` take
`machine : MultiTapePTM k Bool Control Bool` directly and are existential because their proofs go
through `IsPPTOn` / `realize_ppt` and the existential polynomial-time bounds on `F` and `width`
(plus `clock`, `queryBound`, `pkLen` in the schedule-uniform theorem), not merely because
`ComputesOracleInTime` omits `(k, |Control|)`. Separately,
`exists_schnorrConcreteForkingReduction_of_computesOracleInTime` certifies only the uncurried
input `F.encSchnorrConcreteForkInput` (not `F.encDiscreteLogInput`, so it cannot directly
discharge `F.WithinDiscreteLogControl`), whereas
`exists_uniformSchnorrConcreteForkingReduction_of_computesOracleInTime` requires unary
polynomial-time `(clock, q, pkLen)`, excluding superpolynomial concrete clocks. Truly explicit
`(tapes, states, time)` bounds in `(k, |Control|, clock, q, pkLen)` tying `B` directly to them,
together with a curried `F.encDiscreteLogInput` certificate for superpolynomial clocks, await the
bounded concrete model (`#5285`) and explicit-time group-operation and width certificates.
Asymptotic `ROMSignature.EUFCMA` under `F.DiscreteLog` is proved in
`CslibFrontier.Crypto.Computational.SchnorrSignature.Security`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.encSchnorrConcreteForkInput`: unary-triple plus
  discrete-logarithm input encoding.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrConcreteForkingAdversary`: concrete forking solver.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrConcreteError`: concrete `(q, n, m, ε_DL)` error term.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_schnorrConcreteForkingAdversary_uncurried`
* `PrimeOrderGroupFamily.exists_computesInControlTimeOn_schnorrConcreteForkingAdversary`
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_schnorrConcreteForkingAdversary`
* `PrimeOrderGroupFamily.exists_withinDiscreteLogControl_schnorrConcreteForkingAdversary`
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrConcreteError_mono`
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_wordEufCmaGame_schnorrNativeROMScheme_le`
* `PrimeOrderGroupFamily.exists_schnorrConcreteForkingReduction_of_computesOracleInTime`
* `PrimeOrderGroupFamily.exists_uniformSchnorrConcreteForkingReduction_of_computesOracleInTime`

## References

* [D. Pointcheval, J. Stern,
  *Security Arguments for Digital Signatures and Blind Signatures*][PointchevalStern2000]
* [M. Bellare, G. Neven,
  *Multi-Signatures in the Plain Public-Key Model and a General Forking Lemma*][BellareNeven2006]
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib Cslib.Probability Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Cslib.Crypto.Protocols.SigmaProtocol
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

/-- Input bundle for a single concrete Schnorr forking pass. -/
private structure SchnorrConcretePassInput where
  /-- Security parameter `n` (encoded in unary). -/
  security : ℕ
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
  /-- Pre-sampled challenge and transcript banks. -/
  banks : SchnorrForkBanks

/-- Binary encoding of `SchnorrConcretePassInput`, encoding
`(security, clock, queryBound, pkLen, pk, tape, banks)` in field order as right-nested `encProd`:
the four natural bounds in unary (`encUnary`), `pk` and `tape` via `encBits`, and `banks` via
`encSchnorrForkBanks`. -/
private enc_structure encSchnorrConcretePassInput : SchnorrConcretePassInput where
  security : encUnary,
  clock : encUnary,
  queryBound : encUnary,
  pkLen : encUnary,
  pk : encBits,
  tape : encBits,
  banks : encSchnorrForkBanks

section ConcreteForkPass

private noncomputable def schnorrConcreteForkPass (F : PrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (d : F.Desc)
    (input : SchnorrConcretePassInput) : ProbComp (ℕ × List Bool × List Bool) :=
  F.schnorrForkFinish d input.pk input.banks.answers <$>
    concreteForkRun machine SchnorrForkState.used (schnorrForkStep input.banks) ⟨[], [], 0, 0⟩
      input.pkLen input.clock input.queryBound input.security input.pk input.tape

private theorem isPPTOn_schnorrConcreteForkPass (F : PrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control] (machine : MultiTapePTM k Bool Control Bool) :
    IsPPTOn (encProd F.encDesc encSchnorrConcretePassInput)
      (encProd encUnary (encProd encBits encBits))
      (fun (d, input) => F.schnorrConcreteForkPass machine d input) := by
  have _ := computableInPolyTime_schnorrForkStep
  have _ : IsPPTOn encSchnorrConcretePassInput
      (encProd (encProd encBits encBits) encSchnorrForkState)
      (fun a : SchnorrConcretePassInput =>
        concreteForkRun machine SchnorrForkState.used (schnorrForkStep a.banks) ⟨[], [], 0, 0⟩
          a.pkLen a.clock a.queryBound a.security a.pk a.tape) :=
    isPPTOn_concreteForkRun machine (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (fun a st => ForkInvariant a.banks st) (fun _ _ => by simp) 40 1 fun a req st hst => by
        obtain ⟨hinv, _, hgrowth⟩ := forkInvariant_schnorrForkStep a.banks req st hst
        have hbanks := encSchnorrConcretePassInput_banks_length_le a
        rw [pow_one]
        exact ⟨hinv, by omega⟩
  have _ := F.computableInPolyTime_schnorrForkFinish
  realize_ppt [schnorrConcreteForkPass]

end ConcreteForkPass

section Agreement

open OracleComp

private theorem run_interpret_handler_concreteForge (F : PrimeOrderGroupFamily) {m k : ℕ}
    {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (pkLen clock q n : ℕ)
    (d : F.Desc) (y : F.Carrier d) (coins : List Bool) (st : SchnorrTypedState m) :
    (OracleComp.interpret (ForkingReduction.handler (FiatShamir.signer (Z := List Bool)
        (encProd encBits encBits)))
      ((F.schnorrDecodedForger d (concreteCoinForger machine (encBitString m)
        pkLen clock q n)).forge y coins)).run st =
      Prod.map (Prod.map id (Decoder.bits.pair Decoder.bits).decode) id <$>
        (OracleComp.interpret schnorrTypedRawStep
          (concreteRawProg machine pkLen q n (F.encode d y) coins)).run st := by
  unfold schnorrTypedRawStep
  simp only [schnorrDecodedForger, concreteCoinForger_forge_eq_interpret_concreteRawProg,
    OracleComp.interpret_map, OracleComp.interpret_interpret, StateT.run_map]
  rfl

private theorem eval_schnorrConcreteForkPass (F : PrimeOrderGroupFamily) {m k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (pkLen clock q n : ℕ) (d : F.Desc)
    (y : F.Carrier d) (tape : List Bool) (htape : tape.length = clock)
    (trs : List (List Bool × BitString m × List Bool)) (htrs : q ≤ trs.length)
    (answers : Fin (q + 1) → BitString m) (default : BitString m) :
    ProbComp.eval (F.schnorrConcreteForkPass machine d
        ⟨n, clock, q, pkLen, F.encode d y, tape,
          ⟨trs.map transcriptWords, (List.ofFn answers).map List.ofFn⟩⟩) =
      PMF.pure (forkRunWords (OracleComp.forkingAlgorithm default (q + 1)
        (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d m)
          (F.schnorrDecodedForger d (concreteCoinForger machine (encBitString m)
            pkLen clock q n))) (y, tape, trs) answers)) := by
  rw [schnorrConcreteForkPass,
    concreteForkRun_eq_run_interpret machine SchnorrForkState.used (schnorrForkStep _)
      (schnorrForkStep_used _) rfl pkLen clock q n (F.encode d y) tape htape.le]
  exact eval_schnorrForkPass_of_raw F d y
    (F.schnorrDecodedForger d (concreteCoinForger machine (encBitString m) pkLen clock q n))
    tape trs htrs answers default (concreteRawProg machine pkLen q n (F.encode d y) tape)
    (isQueryBounded_concreteRawProg machine pkLen q n (F.encode d y) tape)
    (F.run_interpret_handler_concreteForge machine pkLen clock q n d y tape)

end Agreement

section ConcreteAdversary

private noncomputable def schnorrConcreteForkCore (F : PrimeOrderGroupFamily) {k : ℕ}
    {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ)
    (input : (ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool)) : ProbComp (List Bool) := do
  let ((clock, queryBound, pkLen), (n, d, pk)) := input
  let tape ← BitString.sampleList clock
  let transcripts ← OracleComp.replicate (queryBound + queryBound)
    (F.schnorrSimulatedTranscript n d pk (width n))
  let answers ← OracleComp.replicate (queryBound + 1) (BitString.sampleList (width n))
  let answers' ← OracleComp.replicate (queryBound + 1) (BitString.sampleList (width n))
  let first ← F.schnorrConcreteForkPass machine d
    ⟨n, clock, queryBound, pkLen, pk, tape, ⟨transcripts, answers⟩⟩
  let second ← F.schnorrConcreteForkPass machine d
    ⟨n, clock, queryBound, pkLen, pk, tape,
      ⟨transcripts, answers.take (first.1 - 1) ++ answers'.drop (first.1 - 1)⟩⟩
  return F.schnorrForkOutput d answers answers' first second

/-- Encoding of a unary parameter triple `(clock, queryBound, pkLen)` paired with a
discrete-logarithm input `(n, d, pk)`: framed right-nested unary triple
`(clock, (queryBound, pkLen))` followed by `F.encDiscreteLogInput (n, d, pk)`. -/
abbrev encSchnorrConcreteForkInput (F : PrimeOrderGroupFamily) :
    ((ℕ × ℕ × ℕ) × (ℕ × F.Desc × List Bool)) ↪ List Bool :=
  encProd (encProd encUnary (encProd encUnary encUnary)) F.encDiscreteLogInput

/-- Concrete `(clock, queryBound, pkLen)`-bounded discrete-logarithm forking adversary. -/
noncomputable def schnorrConcreteForkingAdversary (F : PrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool) (width : ℕ → ℕ)
    (clock queryBound pkLen : ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) :=
  F.schnorrConcreteForkCore machine width ((clock, queryBound, pkLen), (n, input))

/-- **Uniform single-machine strict PPT certificate** for `schnorrConcreteForkingAdversary`
uncurried over unary-encoded `(clock, queryBound, pkLen)` and `F.encDiscreteLogInput`:
one fixed finite-control machine handles all parameter triples `(clock, queryBound, pkLen)` and
all discrete-logarithm inputs `(n, d, pk)`. -/
theorem isPPTOn_schnorrConcreteForkingAdversary_uncurried (F : PrimeOrderGroupFamily) {k : ℕ}
    {Control : Type} [Finite Control] (machine : MultiTapePTM k Bool Control Bool)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn F.encSchnorrConcreteForkInput encBits
      (fun ((clock, queryBound, pkLen), (n, d, pk)) =>
        F.schnorrConcreteForkingAdversary machine width clock queryBound pkLen n (d, pk)) := by
  have _ : IsPPTOn F.encDiscreteLogInput (encProd encBits (encProd encBits encBits))
      (fun p : ℕ × F.Desc × List Bool =>
        F.schnorrSimulatedTranscript p.1 p.2.1 p.2.2 (width p.1)) :=
    F.isPPTOn_schnorrSimulatedTranscript (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt)
  have _ := F.isPPTOn_schnorrConcreteForkPass machine
  have _ := F.computableInPolyTime_schnorrForkOutput
  realize_ppt [schnorrConcreteForkingAdversary, schnorrConcreteForkCore]

/-- **Intermediate existential-overhead (`IsPPTOn`-level) finite-control step under `#5285`**
(not an explicit concrete-time bound; explicit `(tapes, states, time)` bounds in
`(k, |Control|, clock, queryBound, pkLen)` remain open under `#5285`). Unpacks
`isPPTOn_schnorrConcreteForkingAdversary_uncurried` via
`ControlTime.exists_computesInControlTimeOn_of_isPPTOn` to obtain existential finite-control
bounds `(tapes, states)` and polynomial constants `(C, D)` (depending on `(machine, F, width)` via
`IsPPTOn` / `realize_ppt` and the existential polynomial-time bounds on `F` and `width`, raising
`clock` to unknown `D` with no explicit bound in `k` or `|Control|`) for one fixed finite-control
machine on the uncurried encoding `F.encSchnorrConcreteForkInput` across all
`(clock, queryBound, pkLen)` and `(n, d, pk)`. Because the certificate is on
`F.encSchnorrConcreteForkInput` rather than `F.encDiscreteLogInput`, it does not directly discharge
`F.WithinDiscreteLogControl`. -/
theorem exists_computesInControlTimeOn_schnorrConcreteForkingAdversary
    (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    ∃ tapes states C D : ℕ,
      ComputesInControlTimeOn F.encSchnorrConcreteForkInput encBits tapes states
        (fun ((clock, queryBound, pkLen), (n, d, pk)) =>
          C * (n + (F.encDesc d).length + pk.length + clock + queryBound + pkLen + 1) ^ D)
        (fun ((clock, queryBound, pkLen), (n, d, pk)) =>
          F.schnorrConcreteForkingAdversary machine width clock queryBound pkLen n (d, pk)) := by
  obtain ⟨tapes, states, c, d, -, -, hctrl⟩ := ControlTime.exists_computesInControlTimeOn_of_isPPTOn
    (F.isPPTOn_schnorrConcreteForkingAdversary_uncurried machine hwidth)
  refine ⟨tapes, states, c * 10 ^ d, d,
    hctrl.mono le_rfl le_rfl fun ⟨⟨clock, q, pkLen⟩, n, desc, pk⟩ => ?_⟩
  have hlen : (F.encSchnorrConcreteForkInput ((clock, q, pkLen), (n, desc, pk))).length + 1 ≤
      10 * (n + (F.encDesc desc).length + pk.length + clock + q + pkLen + 1) := by
    enc_len [encSchnorrConcreteForkInput, encDiscreteLogInput]
  calc ControlTime.gluePoly c d
        (F.encSchnorrConcreteForkInput ((clock, q, pkLen), (n, desc, pk))).length
      ≤ c * (10 * (n + (F.encDesc desc).length + pk.length + clock + q + pkLen + 1)) ^ d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d)
    _ = c * 10 ^ d * (n + (F.encDesc desc).length + pk.length + clock + q + pkLen + 1) ^ d := by
        rw [Nat.mul_pow, mul_assoc]

end ConcreteAdversary

section ConcreteSecurity

/-- **Schedule-uniform strict PPT certificate** for `schnorrConcreteForkingAdversary`:
whenever `width`, `clock`, `queryBound`, and `pkLen` are unary polynomial-time computable in `n`
(hence polynomially bounded in `n`), a single uniform strict PPT machine realizes
`n ↦ F.schnorrConcreteForkingAdversary machine width (clock n) (queryBound n) (pkLen n) n` across
all security parameters `n`. -/
@[program_certificate]
theorem isPPTOn_schnorrConcreteForkingAdversary (F : PrimeOrderGroupFamily) {k : ℕ}
    {Control : Type} [Finite Control] (machine : MultiTapePTM k Bool Control Bool)
    {width clock queryBound pkLen : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hclock : ComputableInPolyTime clock encUnary encUnary)
    (hq : ComputableInPolyTime queryBound encUnary encUnary)
    (hpkLen : ComputableInPolyTime pkLen encUnary encUnary) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun input =>
        F.schnorrConcreteForkingAdversary machine width
          (clock input.1) (queryBound input.1) (pkLen input.1) input.1 input.2) :=
  (F.isPPTOn_schnorrConcreteForkingAdversary_uncurried machine hwidth).preprocess
    (prepare := fun input => ((clock input.1, queryBound input.1, pkLen input.1), input))
    (by realize_ppt)

/-- **Intermediate existential-overhead (`IsPPTOn`-level) schedule-uniform finite-control step
under `#5285`** (not an explicit concrete-time bound; explicit `ControlProfile` overheads in
`(k, |Control|, clock, queryBound, pkLen)` and superpolynomial-clock `F.encDiscreteLogInput`
certificates remain open under `#5285`). Whenever `width`, `clock`, `queryBound`, and `pkLen` are
unary polynomial-time computable in `n` (hence polynomially bounded, excluding superpolynomial
schedules), unpacks `isPPTOn_schnorrConcreteForkingAdversary` via
`ControlTime.exists_withinControlProfile_of_isPPTOn` to yield an existential polynomially bounded
`ControlProfile` `B` (depending on `(machine, F, width, clock, queryBound, pkLen)` via
`IsPPTOn` / `realize_ppt` and existential polynomial-time bounds on `F` and the schedules, and
untied to any explicit concrete runtime) certifying `F.WithinDiscreteLogControl` uniformly across
all security parameters `n`. -/
theorem exists_withinDiscreteLogControl_schnorrConcreteForkingAdversary
    (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool)
    {width clock queryBound pkLen : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hclock : ComputableInPolyTime clock encUnary encUnary)
    (hq : ComputableInPolyTime queryBound encUnary encUnary)
    (hpkLen : ComputableInPolyTime pkLen encUnary encUnary) :
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, F.WithinDiscreteLogControl n B
        (fun m input =>
          F.schnorrConcreteForkingAdversary machine width
            (clock m) (queryBound m) (pkLen m) m input) :=
  ControlTime.exists_withinControlProfile_of_isPPTOn
    (F.isPPTOn_schnorrConcreteForkingAdversary machine hwidth hclock hq hpkLen)

/-- Concrete ROM EUF-CMA security error bound for Schnorr signatures with query budget `q`,
scalar-sampling parameter `n`, challenge bit-width `m`, and discrete-logarithm bound `ε_DL`:
`√((q + 1) * ε_DL) + (3 * q + 1) / 2 ^ n + (2 * q ^ 2 + q + 1) / 2 ^ m`. -/
@[expose] noncomputable def schnorrConcreteError (q n m : ℕ) (ε_DL : ℝ≥0) : ℝ≥0 :=
  NNReal.sqrt ((q + 1 : ℝ≥0) * ε_DL) +
    ((3 * q + 1 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) +
    ((2 * q ^ 2 + q + 1 : ℕ) : ℝ≥0) / (2 ^ m : ℝ≥0)

private theorem coe_schnorrConcreteError (q n m : ℕ) (ε_DL : ℝ≥0) :
    (schnorrConcreteError q n m ε_DL : ℝ) =
      √(((q + 1 : ℕ) : ℝ) * (ε_DL : ℝ)) +
        ((3 * q + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) +
        ((2 * q ^ 2 + q + 1 : ℕ) : ℝ) / (2 ^ m : ℝ) := by
  have hsq : (NNReal.sqrt ((q + 1 : ℝ≥0) * ε_DL) : ℝ) =
      √(((q + 1 : ℕ) : ℝ) * (ε_DL : ℝ)) := by
    symm
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (NNReal.coe_nonneg _), ← NNReal.coe_pow,
      NNReal.sq_sqrt]
    push_cast
    rfl
  simp only [schnorrConcreteError, NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_pow, NNReal.coe_ofNat, hsq]

/-- Monotonicity of `schnorrConcreteError` in the discrete-logarithm advantage `ε_DL`. -/
theorem schnorrConcreteError_mono (q n m : ℕ) {ε₁ ε₂ : ℝ≥0} (hε : ε₁ ≤ ε₂) :
    schnorrConcreteError q n m ε₁ ≤ schnorrConcreteError q n m ε₂ := by
  rw [← NNReal.coe_le_coe, coe_schnorrConcreteError, coe_schnorrConcreteError]
  gcongr

private theorem keyGen_length_le_of_encode_le (F : PrimeOrderGroupFamily) (n m pkLen : ℕ)
    (d : F.Desc) (hpk : ∀ u : F.Carrier d, (F.encode d u).length ≤ pkLen) :
    ∀ keys ∈ (F.schnorrNativeROMScheme n d m).keyGen.support, keys.1.length ≤ pkLen := by
  intro keys hkeys
  change keys ∈ (ProbComp.eval (F.schnorrSigKeyGen n d)).support at hkeys
  rw [F.eval_schnorrSigKeyGen] at hkeys
  obtain ⟨α, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hkeys
  exact hpk (α • F.generator d)

/-- **Concrete finite-query ROM EUF-CMA reduction for Schnorr signatures.** For any native word
forger `adv` realized on public keys of length at most `pkLen` by `machine.runOracle clock` and
making at most `q` queries, its success probability against
`F.schnorrNativeROMScheme n d (width n)` is bounded by `schnorrConcreteError q n (width n)`
applied to the discrete-logarithm advantage of
`F.schnorrConcreteForkingAdversary machine width clock q pkLen` (for arbitrary concrete
`clock : ℕ`). As a function of unary-encoded `(clock, q, pkLen)` and `(n, d, pk)`,
`isPPTOn_schnorrConcreteForkingAdversary_uncurried` and the existential-overhead finite-control
step `exists_computesInControlTimeOn_schnorrConcreteForkingAdversary` (`#5285`) realize this
solver with one fixed finite-control machine; for unary polynomial-time schedules
`(clock, q, pkLen)` across `n`, `isPPTOn_schnorrConcreteForkingAdversary` and the
existential-overhead finite-control step
`exists_withinDiscreteLogControl_schnorrConcreteForkingAdversary` (`#5285`) certify a single
uniform discrete-logarithm solver on `F.encDiscreteLogInput`. -/
theorem succProbability_wordEufCmaGame_schnorrNativeROMScheme_le (F : PrimeOrderGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (width : ℕ → ℕ) (n clock q pkLen : ℕ) (d : F.Desc) (hm : 2 ^ width n ≤ F.order d)
    (hpk : ∀ u : F.Carrier d, (F.encode d u).length ≤ pkLen)
    (adv : List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (hq : ∀ pk : List Bool, pk.length ≤ pkLen → (adv pk).IsQueryBounded q)
    (hadv : ∀ pk : List Bool, pk.length ≤ pkLen → ∀ (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> adv pk) s =
        ProbOracleComp.runWith oracle
          (machine.runOracle clock (encProd encUnary encBits (n, pk))) s) :
    Game.succProbability (wordEufCmaGame (encBitString (width n))
        (F.schnorrNativeROMScheme n d (width n)) adv) ≤
      schnorrConcreteError q n (width n) (Game.succProbability
        (F.discreteLogGame (fun _ => PMF.pure d)
          (F.schnorrConcreteForkingAdversary machine width clock q pkLen) n)) := by
  let A := concreteCoinForger machine (encBitString (width n)) pkLen clock q n
  have heq := wordEufCmaGame_eq_concreteCoinForger (encBitString (width n))
    (F.schnorrNativeROMScheme n d (width n)) machine
    (keyGen_length_le_of_encode_le F n (width n) pkLen d hpk) hq hadv
  have hcall := callBounded_concreteCoinForger machine (encBitString (width n)) pkLen clock q n
  have hdl : F.discreteLogGame (fun _ => PMF.pure d)
      (F.schnorrConcreteForkingAdversary machine width clock q pkLen) n =
      oneWayGame (schnorrKeyGen (F.generator d)) (fun α u => α • F.generator d = u)
        (FiatShamir.reduction (encProd encBits encBits) (F.schnorrWordSigma d (width n))
          (schnorrSampledSimulate n d) (F.schnorrWordExtract d) 0
          (F.schnorrDecodedForger d A) q q) :=
    discreteLogGame_eq_oneWayGame_of_map_eval (F := F) rfl fun u => by
      rw [FiatShamir.reduction]
      refine (map_eval_schnorrTwoPassAdversary (n := n) d u A rfl rfl
        (fun tape trs bank => F.schnorrConcreteForkPass machine d
          ⟨n, clock, q, pkLen, F.encode d u, tape, ⟨trs, bank⟩⟩)
        (fun tape hlen trs htrs ans =>
          F.eval_schnorrConcreteForkPass machine pkLen clock q n d u tape hlen trs htrs ans
            (Classical.arbitrary _))).trans ?_
      exact congrArg (PMF.map · _) (funext fun r => by cases r <;> rfl)
  rw [← NNReal.coe_le_coe, heq, coe_schnorrConcreteError, hdl]
  exact succProbability_le_of_closeTo_sampled_bound n d hm
    (F.closeTo_eufCmaGame_schnorrNativeROMScheme d n (width n) A hcall)
    (succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le n d hm
      (F.schnorrDecodedForger d A) (F.callBounded_schnorrDecodedForger d hcall))

/-- **Intermediate existential-overhead (`IsPPTOn`-level) finite-control reduction step from
`ComputesOracleInTime` under `#5285`** (not an explicit concrete-time bound; explicit
`(tapes, states, time)` overheads and curried `F.encDiscreteLogInput` certificates for arbitrary
clocks remain open under `#5285`). Quantifying `(k, Control, machine, tapes, states, C, D)` after
`(description, width, q, pkLen, t, adv)`, unpacks `ComputesOracleInTime` into a forger machine
`machine` and applies `exists_computesInControlTimeOn_schnorrConcreteForkingAdversary` (going
through `IsPPTOn` / `realize_ppt` and existential polynomial-time bounds on `F` and `width`) to
yield existential `(tapes, states, C, D)` raising `clock` to unknown `D` on the uncurried encoding
`F.encSchnorrConcreteForkInput`, paired with the finite-query ROM EUF-CMA inequality for every `n`
and `clock` bounding `t n` on keys up to `pkLen n`. Because the certificate is on
`F.encSchnorrConcreteForkInput` rather than `F.encDiscreteLogInput`, it does not directly discharge
`F.WithinDiscreteLogControl`; for the unary polynomial-time schedule companion on
`F.encDiscreteLogInput`, see
`exists_uniformSchnorrConcreteForkingReduction_of_computesOracleInTime`. -/
theorem exists_schnorrConcreteForkingReduction_of_computesOracleInTime
    (F : PrimeOrderGroupFamily) {description : ℕ → F.Desc} {width q pkLen : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hpk : ∀ n (u : F.Carrier (description n)), (F.encode (description n) u).length ≤ pkLen n)
    {t : ℕ → ℕ → ℕ} {adv : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hcomp : ComputesOracleInTime (encProd encBits encBits) t adv)
    (hq : ∀ n (pk : List Bool), pk.length ≤ pkLen n → (adv n pk).IsQueryBounded (q n)) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
        (machine : MultiTapePTM k Bool Control Bool) (tapes states C D : ℕ),
      ComputesInControlTimeOn F.encSchnorrConcreteForkInput encBits tapes states
        (fun ((clock, queryBound, pkLen'), (n', d', pk')) =>
          C * (n' + (F.encDesc d').length + pk'.length + clock + queryBound + pkLen' + 1) ^ D)
        (fun ((clock, queryBound, pkLen'), (n', d', pk')) =>
          F.schnorrConcreteForkingAdversary machine width clock queryBound pkLen' n' (d', pk')) ∧
      IsPPTOn F.encSchnorrConcreteForkInput encBits
        (fun ((clock, queryBound, pkLen'), (n', d', pk')) =>
          F.schnorrConcreteForkingAdversary machine width clock queryBound pkLen' n' (d', pk')) ∧
      ∀ n clock : ℕ, (∀ m ≤ pkLen n, t n m ≤ clock) →
        Game.succProbability (wordEufCmaGame (encBitString (width n))
            (F.schnorrNativeROMScheme n (description n) (width n)) (adv n)) ≤
          schnorrConcreteError (q n) n (width n) (Game.succProbability
            (F.discreteLogGame (fun _ => PMF.pure (description n))
              (F.schnorrConcreteForkingAdversary machine width clock (q n) (pkLen n)) n)) := by
  obtain ⟨_, k, Control, hfin, machine, hmach⟩ := hcomp
  obtain ⟨tapes, states, C, D, htime⟩ :=
    F.exists_computesInControlTimeOn_schnorrConcreteForkingAdversary machine hwidth
  refine ⟨k, Control, hfin, machine, tapes, states, C, D, htime,
    F.isPPTOn_schnorrConcreteForkingAdversary_uncurried machine hwidth,
    fun n clock hclock => F.succProbability_wordEufCmaGame_schnorrNativeROMScheme_le machine width
      n clock (q n) (pkLen n) (description n) (hwq n) (hpk n) (adv n) (hq n)
      fun pk hpk_len State oracle s => ?_⟩
  obtain ⟨hlaw, hhalt⟩ := hmach (n, pk) State oracle s
  rw [hlaw, ← run_interpret_runOracle_eq_of_halted machine oracle _ (hclock pk.length hpk_len) s
    hhalt]

/-- **Intermediate existential-overhead (`IsPPTOn`-level) schedule-uniform finite-control
reduction step from `ComputesOracleInTime` under `#5285`** (not an explicit concrete-time bound;
explicit overhead bounds tying `B` to `(k, |Control|, clock, q, pkLen)` and superpolynomial-clock
`F.encDiscreteLogInput` certificates remain open under `#5285`). When `clock`, `q`, and `pkLen`
are unary polynomial-time computable in `n` (hence polynomially bounded in `n`, excluding
superpolynomial clocks), quantifies `(k, Control, machine, tapes, states, C, D, B)` after
`(description, width, clock, q, pkLen, t, adv)` and unpacks `ComputesOracleInTime` together with
`exists_computesInControlTimeOn_schnorrConcreteForkingAdversary` and
`exists_withinDiscreteLogControl_schnorrConcreteForkingAdversary` (going through
`IsPPTOn` / `realize_ppt` and existential polynomial-time bounds on `F` and the schedules). This
yields existential `(tapes, states, C, D)` (raising `clock'` to unknown `D`) on
`F.encSchnorrConcreteForkInput`, an existential polynomially bounded `ControlProfile` `B`
(depending on `(machine, F, width, clock, q, pkLen)` and untied to `(tapes, states, C, D)` or to
any explicit concrete runtime), and a single discrete-logarithm adversary
`dlAdv n input := F.schnorrConcreteForkingAdversary machine width (clock n) (q n) (pkLen n) n input`
certified both `IsPPTOn` (for `F.DiscreteLog`) and `WithinDiscreteLogControl n B` across all `n`,
satisfying the finite-query `schnorrConcreteError` inequality at every `n`. -/
theorem exists_uniformSchnorrConcreteForkingReduction_of_computesOracleInTime
    (F : PrimeOrderGroupFamily) {description : ℕ → F.Desc} {width clock q pkLen : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hclock : ComputableInPolyTime clock encUnary encUnary)
    (hqPoly : ComputableInPolyTime q encUnary encUnary)
    (hpkLen : ComputableInPolyTime pkLen encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hpk : ∀ n (u : F.Carrier (description n)), (F.encode (description n) u).length ≤ pkLen n)
    {t : ℕ → ℕ → ℕ} {adv : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hcomp : ComputesOracleInTime (encProd encBits encBits) t adv)
    (ht : ∀ n m, m ≤ pkLen n → t n m ≤ clock n)
    (hq : ∀ n (pk : List Bool), pk.length ≤ pkLen n → (adv n pk).IsQueryBounded (q n)) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
        (machine : MultiTapePTM k Bool Control Bool) (tapes states C D : ℕ)
        (B : ControlTime.ControlProfile),
      let dlAdv : ℕ → F.Desc × List Bool → ProbComp (List Bool) :=
        fun n input =>
          F.schnorrConcreteForkingAdversary machine width (clock n) (q n) (pkLen n) n input
      PolynomiallyBounded B.profile ∧
      ComputesInControlTimeOn F.encSchnorrConcreteForkInput encBits tapes states
        (fun ((clock', queryBound', pkLen'), (n', d', pk')) =>
          C * (n' + (F.encDesc d').length + pk'.length + clock' + queryBound' + pkLen' + 1) ^ D)
        (fun ((clock', queryBound', pkLen'), (n', d', pk')) =>
          F.schnorrConcreteForkingAdversary machine width clock' queryBound' pkLen' n'
            (d', pk')) ∧
      IsPPTOn F.encDiscreteLogInput encBits (fun input => dlAdv input.1 input.2) ∧
      (∀ n : ℕ, F.WithinDiscreteLogControl n B dlAdv) ∧
      ∀ n : ℕ,
        Game.succProbability (wordEufCmaGame (encBitString (width n))
            (F.schnorrNativeROMScheme n (description n) (width n)) (adv n)) ≤
          schnorrConcreteError (q n) n (width n) (Game.succProbability
            (F.discreteLogGame (fun m => PMF.pure (description m)) dlAdv n)) := by
  obtain ⟨k, Control, hfin, machine, tapes, states, C, D, htime, -, hred⟩ :=
    F.exists_schnorrConcreteForkingReduction_of_computesOracleInTime hwidth hwq hpk hcomp hq
  obtain ⟨B, hBpoly, hBwithin⟩ :=
    F.exists_withinDiscreteLogControl_schnorrConcreteForkingAdversary machine hwidth hclock hqPoly
      hpkLen
  exact ⟨k, Control, hfin, machine, tapes, states, C, D, B, hBpoly, htime,
    F.isPPTOn_schnorrConcreteForkingAdversary machine hwidth hclock hqPoly hpkLen,
    hBwithin, fun n => hred n (clock n) (ht n)⟩

end ConcreteSecurity

end Cslib.Crypto.PrimeOrderGroupFamily
