/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SchnorrSignature.EncodedROM
public import CslibFrontier.Crypto.Computational.SchnorrEavesdrop
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.EncLen

/-!
# One native pass of the Schnorr forking reduction

The security proof of Schnorr signatures in the random-oracle model
(`succProbability_eufCmaGame_schnorrWordROMScheme_sampled_le`) runs the forger twice through the
existing `FiatShamir.forkingProgram`: signing calls are answered from presampled simulated
transcripts `(t, c, z)`, which also program the oracle at `(msg, t)`, and hash calls are answered
from a table or from a list of presampled answers. That program is a typed distribution-level
object with no runtime bound. This module gives one native pass of it, for a native forger given
as a guarded saved-coin replay (`savedWordReplay`), and proves that the pass is strict PPT and
computes exactly what the typed program computes.

The native state (`SchnorrForkState`) holds the oracle table, the signed messages, the number of
own hash queries and the number of handled calls; challenges and transcripts are words. One call
(`schnorrForkStep`) mirrors `ForkingReduction.handler`: every call consumes a transcript, and a new
hash point consumes the next answer. When the answers run out, a new point gets the empty reply
and changes nothing. This keeps each table tag at most the number of answers, so the state grows
by an amount bounded by the input and the request
(`IsOraclePPTOn.run_interpret_preprocess_of_bounded_growth`). The
final check (`schnorrForkFinish`) decodes the forgery with the existing total pair decoder, verifies
it with `schnorrSigVerifyBits`, and returns the code of the named index (`forkIndexCode`, mirroring
`validIndex`), the challenge and the response.

`eval_schnorrForkPass` shows that on a canonical public key, at least `B` transcripts and `B + 1`
answers, where `B = savedCoinBudget …` bounds the forger's calls, the pass returns exactly the
index, challenge and response that `forkingAlgorithm` reads from `FiatShamir.forkingProgram` for
`schnorrWordROMScheme` and the decoded saved-coin forger. Exhaustion of the banks is ruled out by
the call budget, not assumed, so the typed program's default answer is never used.

Sampling the banks, the second pass with spliced answers, extraction, and the discrete-logarithm
theorem are separate steps (#2568).

## Main definitions

* `SchnorrForkEntry`, `SchnorrForkState`, `SchnorrForkBanks`, `SchnorrForkPassInput`,
  `encSchnorrForkPassOutput`: the table entries, state, banks, input, and output encoding of a
  native pass, with `enc_structure` encodings.
* `forkHashStep`, `wordForkStep`, `forkStateHandler`, `wordForkRun`, `forkLookupChallenge`,
  `forkResolveWith`, `wordTypedRawStep`, `encForkSignInput`, `encForkSignOutput`,
  `encForkRunOutput`: generic parameterized native forking pass combinators and encodings over
  `SchnorrForkState`.
* `SchnorrTypedState`, `schnorrTypedRawStep`, `schnorrForkHandler`: typed-to-raw adapter state and
  step handlers.
* `ForkTableBounded`, `ForkInvariant`: challenge-length table bounds (general cap `M` and encoded
  banks).
* `schnorrForkStep`: one call of a native pass.
* `schnorrForkRun`: the guarded replay run against `schnorrForkStep`.
* `forkResolve`, `schnorrForkResolve`: shared table lookup, verification, and tag-validity tail.
* `schnorrForkFinish`: the final check.
* `schnorrForkPass`: one native pass.
* `schnorrForkOption`: shared `Option (List Bool)` two-pass extraction step distinguishing fork
  failure (`none`) from witness `0` (`some []`).
* `forkPositionTag`, `forkNativeEntry`, `forkNativeState`, `forkIndexCode`, `forkRunWords`: native
  table/state projections, named fork index code, and pass output words for typed runs.

## Main results

* `wordForkStep_used`, `computableInPolyTime_forkHashStep`, `computableInPolyTime_wordForkStep`,
  `computableInPolyTime_forkLookupChallenge`, `isPPTOn_wordForkRun`, `isPPTOn_wordForkPass`:
  generic strict-PPT compiler theorems for any `wordForkStep` native forking pass.
* `computableInPolyTime_schnorrForkStep`, `computableInPolyTime_schnorrForkResolve`,
  `computableInPolyTime_schnorrForkFinish`: the step, shared resolver, and final check run in
  polynomial time.
* `isPPTOn_schnorrForkRun`, `isPPTOn_schnorrForkPass`: the run and the pass are strict PPT in
  their full inputs, for every replay machine.
* `forkTableBounded_schnorrForkStep_hash`, `forkInvariant_schnorrForkStep`: hash-branch and
  step-wise invariant preservation and length growth bounds.
* `forkIndexCode_validIndex`, `forkIndexCode_validIndex_option`, `take_append_drop_forkRunWords`:
  native-tag characterization of `OracleComp.validIndex` and bank-splicing identity for
  `forkRunWords`.
* `find?_forkNativeTable`, `schnorrForkStep_hash_nativeState`, `wordTypedRawStep_false`,
  `wordTypedRawStep_true`, `run_interpret_wordTypedRawStep_savedWordReplay`,
  `wordForkStep_nativeState`, `run_forkNativeHandler_gen`, `forkResolveWith_nativeState`,
  `forkResolve_nativeState`, `eval_forkPass_gen`, `eval_forkPass_of_raw_with`,
  `eval_forkPass_of_raw`, `eval_wordForkPass_of_raw`, `eval_wordForkPass`: generic native-to-typed
  agreement theorems parameterized by step handler, signing transcript projection, check, and
  finalizer.
* `eval_schnorrForkPass`: the pass agrees exactly with the typed forking program.
* `eval_schnorrForkPass_of_raw`: generic native-to-typed agreement for any raw query-bounded
  forger program.
* `computableInPolyTime_schnorrForkOption`, `option_map_ofBits_schnorrForkOption_eq`,
  `eval_schnorrTwoPassForkOption_of_pass`: polynomial-time computability and two-pass
  native-to-typed equivalence for `schnorrForkOption`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 19.6.1. The native realization is original.
-/
public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.SigmaProtocol Protocols.ROMSignature
open scoped ENNReal NNReal

/-- An entry of the oracle table of a native forking pass. -/
structure SchnorrForkEntry where
  /-- The hash point. -/
  point : List Bool
  /-- The challenge word at the point. -/
  challenge : List Bool
  /-- `0` for a point programmed by a signing call, `i + 1` for the pass's own query number `i`. -/
  tag : ℕ

/-- The encoding of a table entry: the point and challenge words, then the tag in unary. -/
enc_structure encSchnorrForkEntry : SchnorrForkEntry where
  point : encBits, challenge : encBits, tag : encUnary

/-- The state of a native forking pass. -/
structure SchnorrForkState where
  /-- The oracle table, newest entry first. -/
  table : List SchnorrForkEntry
  /-- The signed messages, newest first. -/
  log : List (List Bool)
  /-- The number of the pass's own hash queries. -/
  count : ℕ
  /-- The number of handled calls, which is also the number of consumed transcripts. -/
  used : ℕ

/-- The encoding of a pass state, with both counters in unary. -/
enc_structure encSchnorrForkState : SchnorrForkState where
  table : (encList encSchnorrForkEntry), log : (encList encBits), count : encUnary,
  used : encUnary

/-- The presampled values of one pass. -/
structure SchnorrForkBanks where
  /-- Simulated transcripts `(t, c, z)`, one consumed per call. -/
  transcripts : List (List Bool × List Bool × List Bool)
  /-- Challenge answers, one consumed per own hash query. -/
  answers : List (List Bool)

/-- The encoding of the banks: the transcripts as a list of `encBits`-framed word triples
`(t, c, z)`, then the answers as a list of `encBits`-framed words. -/
enc_structure encSchnorrForkBanks : SchnorrForkBanks where
  transcripts : (encList (encProd encBits (encProd encBits encBits))), answers : (encList encBits)

/-- Hash-oracle branch of a native `SchnorrForkState` forking step: returns the cached challenge
on a table hit, or consumes `answers[state.count]?` and records tag `state.count + 1` on a miss
(returning `[]` without modifying the table once `answers` is exhausted). -/
@[expose] def forkHashStep (answers : List (List Bool)) (word : List Bool)
    (state : SchnorrForkState) : List Bool × SchnorrForkState :=
  match state.table.find? (fun entry => entry.point == word) with
  | some entry => (entry.challenge, { state with used := state.used + 1 })
  | none =>
    match answers[state.count]? with
    | some challenge =>
      (challenge, ⟨⟨word, challenge, state.count + 1⟩ :: state.table, state.log,
        state.count + 1, state.used + 1⟩)
    | none => ([], { state with used := state.used + 1 })

/-- Generic one-call step of a native `SchnorrForkState` forking pass: hash queries (`true`)
delegate to `forkHashStep answers`, while signing/delegation queries (`false`) read
`transcripts.getD state.used defaultTr`, invoke `signFrom request.2 tr` to obtain
`(reply, point, challenge)`, program `point` with tag `0`, and log `request.2`. -/
@[expose] def wordForkStep {Tr : Type} (answers : List (List Bool)) (transcripts : List Tr)
    (defaultTr : Tr) (signFrom : List Bool → Tr → List Bool × List Bool × List Bool)
    (request : Bool × List Bool) (state : SchnorrForkState) : List Bool × SchnorrForkState :=
  if request.1 then
    forkHashStep answers request.2 state
  else
    let (reply, point, challenge) := signFrom request.2 (transcripts.getD state.used defaultTr)
    (reply, ⟨⟨point, challenge, 0⟩ :: state.table, request.2 :: state.log,
      state.count, state.used + 1⟩)

/-- Every call of `wordForkStep` increments `state.used` by `1`. -/
theorem wordForkStep_used {Tr : Type} (answers : List (List Bool)) (transcripts : List Tr)
    (defaultTr : Tr) (signFrom : List Bool → Tr → List Bool × List Bool × List Bool)
    (req : Bool × List Bool) (st : SchnorrForkState) :
    (wordForkStep answers transcripts defaultTr signFrom req st).2.used = st.used + 1 := by
  obtain ⟨hash, word⟩ := req
  cases hash with
  | false => rfl
  | true =>
    simp only [wordForkStep, forkHashStep, ite_true]
    cases st.table.find? (fun entry => entry.point == word) <;>
      cases answers[st.count]? <;> rfl

/-- The hash-oracle branch `forkHashStep` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_forkHashStep :
    ComputableInPolyTime
      (fun (answers, word, state) => forkHashStep answers word state)
      (encProd (encList encBits) (encProd encBits encSchnorrForkState))
      (encProd encBits encSchnorrForkState) := by
  have heq : (fun (answers, word, state) => forkHashStep answers word state) =
      fun x : List (List Bool) × List Bool × SchnorrForkState =>
        (x.2.2.table.find? (fun entry => entry.point == x.2.1)).elim
          ((x.1[x.2.2.count]?).elim
            ([], ⟨x.2.2.table, x.2.2.log, x.2.2.count, x.2.2.used + 1⟩)
            fun c => (c, ⟨⟨x.2.1, c, x.2.2.count + 1⟩ :: x.2.2.table, x.2.2.log,
              x.2.2.count + 1, x.2.2.used + 1⟩))
          fun entry => (entry.challenge, ⟨x.2.2.table, x.2.2.log, x.2.2.count,
            x.2.2.used + 1⟩) := by
    funext ⟨answers, word, state⟩
    simp only [forkHashStep]
    cases state.table.find? (fun entry => entry.point == word) with
    | some entry => rfl
    | none => cases answers[state.count]? <;> rfl
  rw [heq]
  have _ : ComputableInPolyTime
      (fun x : List (List Bool) × List Bool × SchnorrForkState => x.1[x.2.2.count]?)
      (encProd (encList encBits) (encProd encBits encSchnorrForkState))
      (encOption encBits) :=
    ComputableInPolyTime.getElem? (by fun_prop) (by fun_prop)
  realize_ppt

/-- The encoding of a native signing-step input `(caller, word, tr)`: `encCaller`, an
`encBits`-framed request word, and `encTr`. -/
abbrev encForkSignInput {Caller Tr : Type} (encCaller : Caller ↪ List Bool)
    (encTr : Tr ↪ List Bool) : Caller × List Bool × Tr ↪ List Bool :=
  encProd encCaller (encProd encBits encTr)

/-- The encoding of a native signing-step output `(reply, point, challenge)`: three
`encBits`-framed words. -/
abbrev encForkSignOutput : List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Any `wordForkStep` with polynomial-time `answers`, `transcripts`, and `signFrom` is computable
in polynomial time. -/
theorem computableInPolyTime_wordForkStep {Caller Tr : Type}
    {encCaller : Caller ↪ List Bool} (encTr : Tr ↪ List Bool)
    (answers : Caller → List (List Bool)) (transcripts : Caller → List Tr)
    (defaultTr : Tr)
    (signFrom : Caller → List Bool → Tr → List Bool × List Bool × List Bool)
    (hanswers : ComputableInPolyTime answers encCaller (encList encBits))
    (htrs : ComputableInPolyTime transcripts encCaller (encList encTr))
    (hsign : ComputableInPolyTime
      (fun x : Caller × List Bool × Tr => signFrom x.1 x.2.1 x.2.2)
      (encForkSignInput encCaller encTr) encForkSignOutput) :
    ComputableInPolyTime
      (fun x : Caller × (Bool × List Bool) × SchnorrForkState =>
        wordForkStep (answers x.1) (transcripts x.1) defaultTr (signFrom x.1) x.2.1 x.2.2)
      (encProd encCaller (encProd (encProd encBool encBits) encSchnorrForkState))
      (encProd encBits encSchnorrForkState) := by
  realize_ppt [wordForkStep]

/-- One call of the native forking pass. A signing call on `msg` takes the next transcript
`(t, c, z)`, returns `(t, z)`, programs the point `(msg, t)` with `c` and logs `msg`. A hash call
returns the table's challenge for its point, or else the next unused answer, which it records as
the pass's own query. Every call consumes one transcript, as in `ForkingReduction.handler`. Once
the answers run out, a new point gets the empty reply and changes nothing, which keeps every tag
at most the number of answers. -/
@[expose] def schnorrForkStep (banks : SchnorrForkBanks) (request : Bool × List Bool)
    (state : SchnorrForkState) : List Bool × SchnorrForkState :=
  let (hash, word) := request
  if hash then
    match state.table.find? (fun entry => entry.point == word) with
    | some entry => (entry.challenge, { state with used := state.used + 1 })
    | none =>
      match banks.answers[state.count]? with
      | some challenge =>
        (challenge, ⟨⟨word, challenge, state.count + 1⟩ :: state.table, state.log,
          state.count + 1, state.used + 1⟩)
      | none => ([], { state with used := state.used + 1 })
  else
    let (t, challenge, z) := banks.transcripts.getD state.used ([], [], [])
    (encProd encBits encBits (t, z),
      ⟨⟨encProd encBits encBits (word, t), challenge, 0⟩ :: state.table, word :: state.log,
        state.count, state.used + 1⟩)

private theorem schnorrForkStep_eq_wordForkStep (banks : SchnorrForkBanks)
    (request : Bool × List Bool) (state : SchnorrForkState) :
    schnorrForkStep banks request state =
      wordForkStep banks.answers banks.transcripts ([], [], [])
        (fun word tr => (encProd encBits encBits (tr.1, tr.2.2),
          encProd encBits encBits (word, tr.1), tr.2.1))
        request state := by
  obtain ⟨false | true, word⟩ := request <;> rfl

/-- Every call of `schnorrForkStep` increments `state.used` by `1`. -/
theorem schnorrForkStep_used (banks : SchnorrForkBanks) (req : Bool × List Bool)
    (st : SchnorrForkState) :
    (schnorrForkStep banks req st).2.used = st.used + 1 := by
  rw [schnorrForkStep_eq_wordForkStep]
  exact wordForkStep_used _ _ _ _ req st

/-- The native forking step is computable in polynomial time. -/
theorem computableInPolyTime_schnorrForkStep :
    ComputableInPolyTime
      (fun (banks, request, state) => schnorrForkStep banks request state)
      (encProd encSchnorrForkBanks (encProd (encProd encBool encBits) encSchnorrForkState))
      (encProd encBits encSchnorrForkState) := by
  have heq : (fun (banks, request, state) => schnorrForkStep banks request state) =
      fun x : SchnorrForkBanks × (Bool × List Bool) × SchnorrForkState =>
        wordForkStep x.1.answers x.1.transcripts ([], [], [])
          (fun word tr => (encProd encBits encBits (tr.1, tr.2.2),
            encProd encBits encBits (word, tr.1), tr.2.1))
          x.2.1 x.2.2 := by
    funext ⟨b, r, s⟩
    exact schnorrForkStep_eq_wordForkStep b r s
  rw [heq]
  exact computableInPolyTime_wordForkStep (encProd encBits (encProd encBits encBits))
    (fun b : SchnorrForkBanks => b.answers) (fun b : SchnorrForkBanks => b.transcripts) ([], [], [])
    (fun _ word tr => (encProd encBits encBits (tr.1, tr.2.2),
      encProd encBits encBits (word, tr.1), tr.2.1))
    (by fun_prop) (by fun_prop) (by fun_prop)

/-! ### The native pass -/

/-- Lift a pure `NativeState` transition function into a `ProbComp` state handler. -/
abbrev forkStateHandler {NativeState : Type}
    (nativeStep : Bool × List Bool → NativeState → List Bool × NativeState)
    (request : Bool × List Bool) : StateT NativeState ProbComp (List Bool) :=
  fun state => pure (nativeStep request state)

/-- Lift a pure `SchnorrForkState` transition function into a `ProbComp` state handler. -/
abbrev forkNativeHandler
    (nativeStep : Bool × List Bool → SchnorrForkState → List Bool × SchnorrForkState)
    (request : Bool × List Bool) : StateT SchnorrForkState ProbComp (List Bool) :=
  forkStateHandler nativeStep request

/-- Run the guarded saved-coin replay of a native forger against a pure `SchnorrForkState` step
function from the empty state. Returns the forger's output words and the final state. -/
@[expose] noncomputable def wordForkRun {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (step : Bool × List Bool → SchnorrForkState → List Bool × SchnorrForkState)
    (replayInput : ℕ × List Bool × List Bool) :
    ProbComp ((List Bool × List Bool) × SchnorrForkState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (forkNativeHandler step))
    (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word)) c e keyC keyD
      replayInput)).run ⟨[], [], 0, 0⟩

/-- The encoding of a native forking run output `((msg, sig), state)`: two `encBits`-framed
output words followed by `encSchnorrForkState`. -/
abbrev encForkRunOutput : (List Bool × List Bool) × SchnorrForkState ↪ List Bool :=
  encProd (encProd encBits encBits) encSchnorrForkState

/-- The input of one native forking pass. -/
structure SchnorrForkPassInput where
  /-- The security parameter. -/
  secParam : ℕ
  /-- The public-key word given to the forger. -/
  publicKey : List Bool
  /-- The forger's saved coin tape. -/
  tape : List Bool
  /-- The presampled transcripts and answers. -/
  banks : SchnorrForkBanks

/-- The encoding of a pass input: the security parameter in unary, the public-key and tape words,
then the banks. -/
enc_structure encSchnorrForkPassInput : SchnorrForkPassInput where
  secParam : encUnary, publicKey : encBits, tape : encBits, banks : encSchnorrForkBanks

/-- Run the guarded saved-coin replay of a native forger against `schnorrForkStep`, from the empty
table. Returns the forger's output words and the final state. -/
@[expose] noncomputable def schnorrForkRun {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (input : SchnorrForkPassInput) : ProbComp ((List Bool × List Bool) × SchnorrForkState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (fun request state => pure (schnorrForkStep input.banks request state)))
    (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word)) c e keyC keyD
      (input.secParam, input.publicKey, input.tape))).run ⟨[], [], 0, 0⟩

/-- Every challenge in `state.table` has length at most `M`. -/
@[expose] def ForkTableBounded (M : ℕ) (state : SchnorrForkState) : Prop :=
  ∀ entry ∈ state.table, entry.challenge.length ≤ M

/-- Every challenge in the table of a reachable state is no longer than the encoded banks. -/
@[expose] def ForkInvariant (banks : SchnorrForkBanks) (state : SchnorrForkState) : Prop :=
  ForkTableBounded (encSchnorrForkBanks banks).length state

private theorem ForkTableBounded.cons {M : ℕ} {entry : SchnorrForkEntry}
    {table : List SchnorrForkEntry} {log log' : List (List Bool)} {count count' used used' : ℕ}
    (he : entry.challenge.length ≤ M) (h : ForkTableBounded M ⟨table, log, count, used⟩) :
    ForkTableBounded M ⟨entry :: table, log', count', used'⟩ := by
  intro e hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact he
  · exact h e hmem

private theorem length_enc_getD_le {Tr : Type} (encTr : Tr ↪ List Bool) (xs : List Tr)
    (i : ℕ) (d : Tr) :
    (encTr (xs.getD i d)).length ≤ (encList encTr xs).length + (encTr d).length := by
  rw [List.getD_eq_getElem?_getD]
  cases hget : xs[i]? with
  | none => simp
  | some x =>
    have := length_le_encList_of_mem encTr (List.mem_of_getElem? hget)
    simp only [Option.getD_some]
    omega

private theorem forkHashStep_state_growth (answers : List (List Bool)) (word : List Bool)
    (state : SchnorrForkState) :
    (encSchnorrForkState (forkHashStep answers word state).2).length ≤
      (encSchnorrForkState state).length +
        40 * ((encList encBits answers).length + word.length + 1) := by
  obtain ⟨table, log, count, used⟩ := state
  simp only [forkHashStep]
  cases table.find? (fun entry => entry.point == word) with
  | some _ => enc_len [encSchnorrForkState_apply]
  | none =>
    cases hget : answers[count]? with
    | none => enc_len [encSchnorrForkState_apply]
    | some ch =>
      have hch := length_le_encList_of_mem encBits (List.mem_of_getElem? hget)
      simp only [encBits_apply] at hch
      have hcount : count < answers.length := (List.getElem?_eq_some_iff.mp hget).1
      have hlen := length_le_length_encList encBits answers
      enc_len [encSchnorrForkState_apply, encSchnorrForkEntry_apply] at hch ⊢

/-- **Generic strict-PPT native forking run.** For any caller type `Caller` and transcript type
`Tr` with polynomial-time `prepare`, `answers`, `transcripts`, and `signFrom`, running a guarded
saved-coin replay against `wordForkStep` is uniformly strict PPT in `Caller`. -/
theorem isPPTOn_wordForkRun {k : ℕ} {Control Caller Tr : Type} [Finite Control]
    {encCaller : Caller ↪ List Bool} (encTr : Tr ↪ List Bool)
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (prepare : Caller → ℕ × List Bool × List Bool)
    (answers : Caller → List (List Bool))
    (transcripts : Caller → List Tr)
    (defaultTr : Tr)
    (signFrom : Caller → List Bool → Tr → List Bool × List Bool × List Bool)
    (hprep : ComputableInPolyTime prepare encCaller
      (encProd encUnary (encProd encBits encBits)))
    (hanswers : ComputableInPolyTime answers encCaller (encList encBits))
    (htrs : ComputableInPolyTime transcripts encCaller (encList encTr))
    (hsign : ComputableInPolyTime
      (fun x : Caller × List Bool × Tr => signFrom x.1 x.2.1 x.2.2)
      (encForkSignInput encCaller encTr) encForkSignOutput) :
    IsPPTOn encCaller encForkRunOutput
      (fun caller => wordForkRun machine c e keyC keyD
        (wordForkStep (answers caller) (transcripts caller) defaultTr (signFrom caller))
        (prepare caller)) := by
  obtain ⟨cS, dS, hS⟩ := hsign.polyBounded_length.exists_le
  let trB (caller : Caller) : ℕ :=
    (encList encTr (transcripts caller)).length + (encTr defaultTr).length
  let inB (caller : Caller) (word : List Bool) : ℕ :=
    4 * (encCaller caller).length + 4 * word.length + 2 * trB caller + 12
  let growth (caller : Caller) (word : List Bool) : ℕ :=
    8 * (cS * (inB caller word) ^ dS) +
      40 * ((encList encBits (answers caller)).length + word.length + 1)
  refine (isOraclePPTOn_savedWordReplay machine c e keyC
      keyD).run_interpret_preprocess_of_bounded_growth
    (input := encCaller) (operationEncoding := encBool) (stateEncoding := encSchnorrForkState)
    (handler := fun caller =>
      forkNativeHandler (wordForkStep (answers caller) (transcripts caller) defaultTr
        (signFrom caller)))
    (prepare := prepare) (initial := fun _ => (⟨[], [], 0, 0⟩ : SchnorrForkState))
    (growth := growth) hprep
    (computableInPolyTime_wordForkStep encTr answers transcripts defaultTr signFrom hanswers
      htrs hsign).isPPTOn
    (ComputableInPolyTime.const _) (fun _ _ => True) (fun _ => trivial)
    (by dsimp only [growth, inB, trB]; growth_poly)
    fun caller req state _ result hresult => ?_
  simp only [forkNativeHandler, forkStateHandler, ProbComp.eval_pure,
    PMF.mem_support_pure_iff] at hresult
  subst hresult
  refine ⟨trivial, ?_⟩
  obtain ⟨hash, word⟩ := req
  cases hash with
  | true =>
    have hhash := forkHashStep_state_growth (answers caller) word state
    simpa only [wordForkStep, ite_true] using hhash.trans (by dsimp only [growth]; omega)
  | false =>
    obtain ⟨table, log, count, used⟩ := state
    set tr := (transcripts caller).getD used defaultTr
    have htr : (encTr tr).length ≤ trB caller :=
      length_enc_getD_le encTr (transcripts caller) used defaultTr
    have hin : (encProd encCaller (encProd encBits encTr) (caller, word, tr)).length + 1 ≤
        inB caller word := by
      dsimp only [inB]
      enc_len
    have hout : (encProd encBits (encProd encBits encBits) (signFrom caller word tr)).length ≤
        cS * (inB caller word) ^ dS :=
      (hS (caller, word, tr)).trans (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left hin dS))
    simp only [wordForkStep, Bool.false_eq_true, ite_false]
    generalize signFrom caller word tr = res at hout ⊢
    obtain ⟨reply, point, challenge⟩ := res
    have hpc : point.length + challenge.length ≤ cS * (inB caller word) ^ dS := by
      have : point.length + challenge.length ≤
          (encProd encBits (encProd encBits encBits) (reply, point, challenge)).length := by enc_len
      omega
    have hstep : (encSchnorrForkState
        ⟨⟨point, challenge, 0⟩ :: table, word :: log, count, used + 1⟩).length ≤
        (encSchnorrForkState ⟨table, log, count, used⟩).length +
          8 * (point.length + challenge.length) + 4 * word.length + 24 := by
      enc_len [encSchnorrForkState_apply, encSchnorrForkEntry_apply]
    dsimp only [growth]
    omega

/-- **Generic strict-PPT native forking pass.** Composing `wordForkRun` against `wordForkStep` with
any polynomial-time finalizer `finish` yields a uniform strict-PPT pass. -/
theorem isPPTOn_wordForkPass {k : ℕ} {Control Caller Tr Out : Type} [Finite Control]
    {encCaller : Caller ↪ List Bool} (encTr : Tr ↪ List Bool) {encOut : Out ↪ List Bool}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (prepare : Caller → ℕ × List Bool × List Bool)
    (answers : Caller → List (List Bool))
    (transcripts : Caller → List Tr)
    (defaultTr : Tr)
    (signFrom : Caller → List Bool → Tr → List Bool × List Bool × List Bool)
    (finish : Caller → (List Bool × List Bool) × SchnorrForkState → Out)
    (hprep : ComputableInPolyTime prepare encCaller
      (encProd encUnary (encProd encBits encBits)))
    (hanswers : ComputableInPolyTime answers encCaller (encList encBits))
    (htrs : ComputableInPolyTime transcripts encCaller (encList encTr))
    (hsign : ComputableInPolyTime
      (fun x : Caller × List Bool × Tr => signFrom x.1 x.2.1 x.2.2)
      (encForkSignInput encCaller encTr) encForkSignOutput)
    (hfinish : ComputableInPolyTime
      (fun x : Caller × ((List Bool × List Bool) × SchnorrForkState) => finish x.1 x.2)
      (encProd encCaller encForkRunOutput) encOut) :
    IsPPTOn encCaller encOut
      (fun caller => finish caller <$>
        wordForkRun machine c e keyC keyD
          (wordForkStep (answers caller) (transcripts caller) defaultTr (signFrom caller))
          (prepare caller)) :=
  ((isPPTOn_wordForkRun encTr machine c e keyC keyD prepare answers transcripts defaultTr signFrom
    hprep hanswers htrs hsign).map_with hfinish).congr fun _ => rfl

/-- Hash-branch step invariant for `schnorrForkStep` with an arbitrary challenge-length cap `M`
bounding `(encList encBits answers).length`. -/
theorem forkTableBounded_schnorrForkStep_hash {M : ℕ}
    (transcripts : List (List Bool × List Bool × List Bool)) (answers : List (List Bool))
    (hM : (encList encBits answers).length ≤ M) (word : List Bool) (state : SchnorrForkState)
    (h : ForkTableBounded M state) :
    ForkTableBounded M (schnorrForkStep ⟨transcripts, answers⟩ (true, word) state).2 ∧
      (schnorrForkStep ⟨transcripts, answers⟩ (true, word) state).1.length ≤ 2 * M + 1 ∧
      (encSchnorrForkState (schnorrForkStep ⟨transcripts, answers⟩ (true, word) state).2).length ≤
        (encSchnorrForkState state).length + 40 * (M + word.length + 1) := by
  obtain ⟨table, log, count, used⟩ := state
  simp only [schnorrForkStep, ite_true]
  cases hfind : table.find? (fun entry => entry.point == word) with
  | some entry =>
    have hch := h _ (List.mem_of_find?_eq_some hfind)
    refine ⟨h, ?_, by enc_len [encSchnorrForkState_apply]⟩
    dsimp only at hch ⊢
    omega
  | none =>
    cases hget : answers[count]? with
    | none => exact ⟨h, by simp, by enc_len [encSchnorrForkState_apply]⟩
    | some ch =>
      have hch := length_le_encList_of_mem encBits (List.mem_of_getElem? hget)
      simp only [encBits_apply] at hch
      have hcount : count < answers.length := (List.getElem?_eq_some_iff.mp hget).1
      have hlen := length_le_length_encList encBits answers
      refine ⟨ForkTableBounded.cons ?_ h, ?_,
        by enc_len [encSchnorrForkState_apply, encSchnorrForkEntry_apply] at hch ⊢⟩
      · dsimp only
        omega
      · dsimp only
        omega

theorem forkInvariant_schnorrForkStep (banks : SchnorrForkBanks) (request : Bool × List Bool)
    (state : SchnorrForkState) (h : ForkInvariant banks state) :
    ForkInvariant banks (schnorrForkStep banks request state).2 ∧
      (schnorrForkStep banks request state).1.length ≤
        2 * (encSchnorrForkBanks banks).length + 1 ∧
      (encSchnorrForkState (schnorrForkStep banks request state).2).length ≤
        (encSchnorrForkState state).length +
          40 * ((encSchnorrForkBanks banks).length + request.2.length + 1) := by
  obtain ⟨transcripts, answers⟩ := banks
  obtain ⟨hash, word⟩ := request
  obtain ⟨table, log, count, used⟩ := state
  have hbanks : (encList (encProd encBits (encProd encBits encBits)) transcripts).length +
      (encList encBits answers).length ≤ (encSchnorrForkBanks ⟨transcripts, answers⟩).length := by
    enc_len [encSchnorrForkBanks_apply]
  cases hash with
  | false =>
    have hmem := length_enc_getD_le (encProd encBits (encProd encBits encBits)) transcripts used
      ([], [], [])
    simp only [encProd_apply, encBits_apply] at hmem
    simp only [schnorrForkStep, Bool.false_eq_true, ite_false]
    generalize transcripts.getD used ([], [], []) = tr at hmem ⊢
    obtain ⟨t, ch, z⟩ := tr
    refine ⟨ForkTableBounded.cons ?_ h, by enc_len at hmem ⊢,
      by enc_len [encSchnorrForkState_apply, encSchnorrForkEntry_apply] at hmem ⊢⟩
    dsimp only
    enc_len at hmem ⊢
  | true =>
    exact forkTableBounded_schnorrForkStep_hash transcripts answers (by omega) word
      ⟨table, log, count, used⟩ h

/-- **The native forking run is strict PPT** in its full input: the security parameter, public-key
word, saved tape and both banks, for every guarded replay machine. -/
theorem isPPTOn_schnorrForkRun {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn encSchnorrForkPassInput (encProd (encProd encBits encBits) encSchnorrForkState)
      (schnorrForkRun machine c e keyC keyD) :=
  (isPPTOn_wordForkRun (encProd encBits (encProd encBits encBits)) machine c e keyC keyD
    (fun input : SchnorrForkPassInput => (input.secParam, input.publicKey, input.tape))
    (fun input => input.banks.answers) (fun input => input.banks.transcripts) ([], [], [])
    (fun _ word tr => (encProd encBits encBits (tr.1, tr.2.2),
      encProd encBits encBits (word, tr.1), tr.2.1))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)).congr fun input => by
      have hstep : (fun req st => pure (schnorrForkStep input.banks req st) :
          Bool × List Bool → StateT SchnorrForkState ProbComp (List Bool)) =
          forkNativeHandler (wordForkStep input.banks.answers input.banks.transcripts ([], [], [])
            (fun word tr => (encProd encBits encBits (tr.1, tr.2.2),
              encProd encBits encBits (word, tr.1), tr.2.1))) := by
        funext req st
        exact congrArg pure (schnorrForkStep_eq_wordForkStep input.banks req st)
      simp only [schnorrForkRun, wordForkRun, hstep]

/-! ### The final check -/

variable (F : PrimeOrderGroupFamily)

/-- The encoding of a native forking pass output `(index, challenge, response)`: the `1`-based
query tag in unary, followed by the challenge and response words. -/
abbrev encSchnorrForkPassOutput : ℕ × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

/-- Look up `point` in `table` (falling back to `answers.getD count []` with fresh tag
`count + 1`), returning `(challenge, tag, queriesAfter)`. -/
@[expose] def forkLookupChallenge (answers : List (List Bool)) (point : List Bool)
    (table : List SchnorrForkEntry) (count : ℕ) : List Bool × ℕ × ℕ :=
  (table.find? (fun entry => entry.point == point)).elim
    (answers.getD count [], count + 1, count + 1)
    fun entry => (entry.challenge, entry.tag, count)

/-- `forkLookupChallenge` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_forkLookupChallenge :
    ComputableInPolyTime
      (fun (answers, point, table, count) => forkLookupChallenge answers point table count)
      (encProd (encList encBits) (encProd encBits (encProd (encList encSchnorrForkEntry) encUnary)))
      (encProd encBits (encProd encUnary encUnary)) := by
  realize_ppt [forkLookupChallenge]

/-- Polymorphic final-check resolution for a native `SchnorrForkState` pass with response payload
`z : Z`: looks up `point` via `forkLookupChallenge`, evaluates `accept challenge && fresh`, and
returns `(tagOrZero, challenge, z)`. -/
@[expose] def forkResolveWith {Z : Type} (answers : List (List Bool)) (point : List Bool)
    (z : Z) (accept : List Bool → Bool) (fresh : Bool) (state : SchnorrForkState) :
    ℕ × List Bool × Z :=
  let (challenge, tag, queries) := forkLookupChallenge answers point state.table state.count
  let won := accept challenge && fresh
  (if won && 0 < tag && tag ≤ answers.length && tag ≤ queries then tag else 0, challenge, z)

/-- Shared final-check resolution for a native `SchnorrForkState` pass: looks up `point` in
`state.table` (falling back to `answers.getD state.count []`), evaluates
`accept challenge && fresh`, and returns `(tagOrZero, challenge, z)`. -/
@[expose] def forkResolve (answers : List (List Bool)) (point z : List Bool)
    (accept : List Bool → Bool) (fresh : Bool) (state : SchnorrForkState) :
    ℕ × List Bool × List Bool :=
  let (challenge, tag, queries) :=
    (state.table.find? (fun entry => entry.point == point)).elim
      (answers.getD state.count [], state.count + 1, state.count + 1)
      fun entry => (entry.challenge, entry.tag, state.count)
  let won := accept challenge && fresh
  (if won && 0 < tag && tag ≤ answers.length && tag ≤ queries then tag else 0, challenge, z)

/-- Resolve the final check of a native Schnorr forking pass at hash point `point`, commitment
`t`, response `z`, and freshness flag `fresh`: look up `point` in `state.table` (falling back to
`answers.getD state.count []`), check `encodeSchnorrVerify d pk t challenge z && fresh`, and
return the winning `1`-based query tag (or `0`), the challenge word, and `z`. -/
@[expose] def schnorrForkResolve (d : F.Desc) (pk : List Bool) (answers : List (List Bool))
    (point t z : List Bool) (fresh : Bool) (state : SchnorrForkState) :
    ℕ × List Bool × List Bool :=
  let (challenge, tag, queries) :=
    (state.table.find? (fun entry => entry.point == point)).elim
      (answers.getD state.count [], state.count + 1, state.count + 1)
      fun entry => (entry.challenge, entry.tag, state.count)
  let won := F.encodeSchnorrVerify d pk t challenge z && fresh
  (if won && 0 < tag && tag ≤ answers.length && tag ≤ queries then tag else 0, challenge, z)

/-- The final check of a native pass on the forger's output `(msg, sig)`. The signature word is
decoded to `(t, z)` with the existing total pair decoder. The challenge of the point `(msg, t)` is
the table's, or else the next unused answer, which then counts as the pass's last own query. The
forgery wins when `encodeSchnorrVerify` accepts and `msg` was never signed.

The result is the named index, the challenge word and the response word. The index is `j + 1`
when the forgery wins and its point is the pass's own query number `j`, with `j` below both the
number of answers and the number of own queries; otherwise it is `0`. This mirrors `validIndex`
applied to `ForkingReduction.verdict`. -/
@[expose] def schnorrForkFinish (d : F.Desc) (pk : List Bool) (answers : List (List Bool))
    (out : (List Bool × List Bool) × SchnorrForkState) : ℕ × List Bool × List Bool :=
  let ((msg, sig), state) := out
  let (t, z) := (Decoder.bits.pair Decoder.bits).decode sig
  F.schnorrForkResolve d pk answers (encProd encBits encBits (msg, t)) t z
    (!state.log.contains msg) state

/-- The shared final resolver `schnorrForkResolve` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_schnorrForkResolve :
    ComputableInPolyTime
      (fun (d, pk, answers, point, t, z, fresh, state) =>
        F.schnorrForkResolve d pk answers point t z fresh state)
      (encProd F.encDesc (encProd encBits (encProd (encList encBits)
        (encProd encBits (encProd encBits (encProd encBits
          (encProd encBool encSchnorrForkState)))))))
      encSchnorrForkPassOutput := by
  have hverify : ComputableInPolyTime
      (fun (d, pk, t, c, z) => F.encodeSchnorrVerify d pk t c z)
      (encProd F.encDesc (encProd encBits (encProd encBits (encProd encBits encBits))))
      encBool :=
    F.computableInPolyTime_schnorrSigVerifyBits.comp
      (show ComputableInPolyTime (fun (d, pk, t, c, z) =>
        (d, pk, ([] : List Bool), (t, z), c)) _ _ by fun_prop)
  have heq : (fun (d, pk, answers, point, t, z, fresh, state) =>
      F.schnorrForkResolve d pk answers point t z fresh state) =
      fun (d, pk, answers, point, t, z, fresh, state) =>
        forkResolveWith answers point z (fun c => F.encodeSchnorrVerify d pk t c z) fresh
          state := by
    funext ⟨d, pk, answers, point, t, z, fresh, state⟩
    rfl
  rw [heq]
  realize_ppt [forkResolveWith]

/-- The final check of a native pass is computable in polynomial time. -/
theorem computableInPolyTime_schnorrForkFinish :
    ComputableInPolyTime (fun ((d, pk, answers), out) => F.schnorrForkFinish d pk answers out)
      (encProd (encProd F.encDesc (encProd encBits (encList encBits)))
        (encProd (encProd encBits encBits) encSchnorrForkState))
      encSchnorrForkPassOutput := by
  have hdecode := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  realize_ppt [schnorrForkFinish]

/-- **One native pass of the Schnorr forking reduction**: run the forger's guarded saved-coin
replay against `schnorrForkStep`, then make the final check `schnorrForkFinish`. -/
@[expose] noncomputable def schnorrForkPass {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) (d : F.Desc)
    (input : SchnorrForkPassInput) : ProbComp (ℕ × List Bool × List Bool) :=
  F.schnorrForkFinish d input.publicKey input.banks.answers <$>
    schnorrForkRun machine c e keyC keyD input

/-- **One native forking pass is strict PPT** in the full group description and pass input:
security parameter, public-key word, saved tape and both banks. -/
theorem isPPTOn_schnorrForkPass {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn (encProd F.encDesc encSchnorrForkPassInput) encSchnorrForkPassOutput
      (fun (d, input) => F.schnorrForkPass machine c e keyC keyD d input) := by
  have hrun := isPPTOn_schnorrForkRun machine c e keyC keyD
  have hfin := F.computableInPolyTime_schnorrForkFinish
  realize_ppt [schnorrForkPass]

/-! ### Agreement with the typed forking program -/

/-- The tag of a typed table position. -/
@[expose] def forkPositionTag : Option ℕ → ℕ
  | none => 0
  | some i => i + 1

/-- The native view of a typed table entry. -/
@[expose] def forkNativeEntry {m : ℕ} : List Bool × BitString m × Option ℕ → SchnorrForkEntry
  | (x, c, position) => ⟨x, List.ofFn c, forkPositionTag position⟩

/-- The native view of a typed `ForkingReduction.State` that has handled `used` calls. -/
@[expose] def forkNativeState {m : ℕ} {S : Type}
    (st : ForkingReduction.State (List Bool) (BitString m) (List Bool) S) (used : ℕ) :
    SchnorrForkState :=
  ⟨st.table.map forkNativeEntry, st.log, st.count, used⟩

/-- A native `SchnorrForkState` table lookup agrees with the typed `List.lookup`. -/
theorem find?_forkNativeTable {m : ℕ}
    (table : List (List Bool × BitString m × Option ℕ))
    (word : List Bool) :
    (table.map forkNativeEntry).find? (fun entry => entry.point == word) =
      (@List.lookup _ _ instBEqOfDecidableEq word table).map
        fun (c, position) => forkNativeEntry (word, c, position) := by
  induction table with
  | nil => rfl
  | cons entry table ih =>
    obtain ⟨x, c, position⟩ := entry
    by_cases hx : x = word
    · subst hx
      simp [forkNativeEntry]
    · have hx' : @BEq.beq _ instBEqOfDecidableEq word x = false := by
        simpa using Ne.symm hx
      simp [forkNativeEntry, List.lookup_cons, hx, hx', ih]

/-- Shared hash-branch step agreement between `schnorrForkStep ⟨transcripts, answers.map List.ofFn⟩`
and `List.ofFn <$> ForkingReduction.handler σ (Sum.inr word)` for any `ForkingReduction.Signer`. -/
theorem schnorrForkStep_hash_nativeState {m : ℕ} {Reply S : Type}
    (σ : ForkingReduction.Signer (List Bool) Reply (List Bool) (BitString m) (List Bool) S)
    (transcripts : List (List Bool × List Bool × List Bool)) (trs : List S)
    (answers : List (BitString m)) (default : BitString m)
    (st : ForkingReduction.State (List Bool) (BitString m) (List Bool) S) (used : ℕ)
    (hsamples : st.samples = trs.drop used) (hcount : st.count < answers.length)
    (word : List Bool) :
    let ((reply, nextState), queries) := OracleComp.runWithAnswers default
      ((List.ofFn <$> ForkingReduction.handler σ (Sum.inr word)).run st) (answers.drop st.count)
    schnorrForkStep ⟨transcripts, answers.map List.ofFn⟩ (true, word) (forkNativeState st used) =
      (reply, forkNativeState nextState (used + 1)) ∧
    nextState.samples = trs.drop (used + 1) ∧
    nextState.count = st.count + queries.length ∧ queries.length ≤ 1 := by
  have htail : st.samples.tail = trs.drop (used + 1) := by rw [hsamples, List.tail_drop]
  simp only [StateT.run_map, OracleComp.runWithAnswers_map]
  cases hlookup : @List.lookup _ _ instBEqOfDecidableEq word st.table with
  | some entry =>
    obtain ⟨c', position⟩ := entry
    simp only [ForkingReduction.handler, StateT.run, hlookup, OracleComp.runWithAnswers_pure,
      schnorrForkStep, ite_true, forkNativeState, find?_forkNativeTable, Option.map_some,
      forkNativeEntry, htail, List.length_nil, Nat.add_zero, Nat.zero_le, and_self]
  | none =>
    simp only [ForkingReduction.handler, StateT.run, hlookup, OracleComp.runWithAnswers_map_query,
      List.headD_eq_head?_getD, List.head?_drop, schnorrForkStep, ite_true, forkNativeState,
      find?_forkNativeTable, Option.map_none, List.getElem?_map,
      List.getElem?_eq_getElem hcount, Option.map_some, Option.getD_some, List.map_cons,
      forkNativeEntry, forkPositionTag, htail, List.length_singleton, le_refl, and_self]

/-- Generic typed-to-raw single-step adapter: routes raw `(false, word)` signing queries through
`encodeReply` and raw `(true, word)` hash queries through `encBitString m`, interpreted against
any typed `StateT` handler `typedHandler` on `ForgerSpec`. -/
@[expose] noncomputable def wordTypedRawStep {m : ℕ} {Reply TypedState : Type}
    (typedHandler : (q : List Bool ⊕ List Bool) →
      StateT TypedState (OracleComp (fun _ : List Bool => BitString m))
        (ForgerSpec (List Bool) (List Bool) Reply (BitString m) q))
    (encodeReply : Reply → List Bool) (request : Bool × List Bool) :
    StateT TypedState (OracleComp (fun _ : List Bool => BitString m)) (List Bool) :=
  OracleComp.interpret typedHandler
    (OracleComp.interpret (OracleComp.sumHandler
      (fun msg => encodeReply <$>
        OracleComp.query (spec := ForgerSpec (List Bool) (List Bool) Reply (BitString m))
          (Sum.inl msg))
      (fun word => OracleComp.query (spec := ForgerSpec (List Bool) (List Bool) Reply
          (BitString m)) (Sum.inr word)))
      (wordQuery (encBitString m) request.1 request.2))

/-- Signing-branch reduction of `wordTypedRawStep`. -/
theorem wordTypedRawStep_false {m : ℕ} {Reply TypedState : Type}
    (typedHandler : (q : List Bool ⊕ List Bool) →
      StateT TypedState (OracleComp (fun _ : List Bool => BitString m))
        (ForgerSpec (List Bool) (List Bool) Reply (BitString m) q))
    (encodeReply : Reply → List Bool) (word : List Bool) :
    wordTypedRawStep typedHandler encodeReply (false, word) =
      encodeReply <$> typedHandler (Sum.inl word) := by
  simp only [wordTypedRawStep, wordQuery, interp_norm]

/-- Hash-branch reduction of `wordTypedRawStep`. -/
theorem wordTypedRawStep_true {m : ℕ} {Reply TypedState : Type}
    (typedHandler : (q : List Bool ⊕ List Bool) →
      StateT TypedState (OracleComp (fun _ : List Bool => BitString m))
        (ForgerSpec (List Bool) (List Bool) Reply (BitString m) q))
    (encodeReply : Reply → List Bool) (word : List Bool) :
    wordTypedRawStep typedHandler encodeReply (true, word) =
      List.ofFn <$> typedHandler (Sum.inr word) := by
  simp only [wordTypedRawStep, wordQuery, interp_norm]
  rfl

/-- Lift a decoded saved-coin forger's `OracleComp.interpret` run to `wordTypedRawStep` over the
raw `savedWordReplay` program. -/
theorem run_interpret_wordTypedRawStep_savedWordReplay {m k : ℕ}
    {Control Reply Out TypedState : Type}
    (typedHandler : (q : List Bool ⊕ List Bool) →
      StateT TypedState (OracleComp (fun _ : List Bool => BitString m))
        (ForgerSpec (List Bool) (List Bool) Reply (BitString m) q))
    (encodeReply : Reply → List Bool) (decodeOut : List Bool → Out)
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (pkWord coins : List Bool) (st : TypedState) :
    (OracleComp.interpret typedHandler
      (Prod.map id decodeOut <$>
        OracleComp.interpret (OracleComp.sumHandler
          (fun msg => encodeReply <$>
            OracleComp.query (spec := ForgerSpec (List Bool) (List Bool) Reply (BitString m))
              (Sum.inl msg))
          (fun word => OracleComp.query (spec := ForgerSpec (List Bool) (List Bool) Reply
              (BitString m)) (Sum.inr word)))
          ((savedCoinForger machine (encBitString m) c e keyC keyD n).forge pkWord coins))).run
        st =
      Prod.map (Prod.map id decodeOut) id <$>
        (OracleComp.interpret (wordTypedRawStep typedHandler encodeReply)
          (savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec)
            (op, word)) c e keyC keyD (n, pkWord, coins))).run st := by
  simp only [savedCoinForger]
  rw [savedWordReplay_eq_interpret, OracleComp.interpret_interpret, OracleComp.interpret_map,
    OracleComp.interpret_interpret, StateT.run_map]
  rfl

/-- Generic one-step native-to-typed agreement for `wordForkStep` against
`wordTypedRawStep (ForkingReduction.handler σ) encodeReply`, requiring only signing agreement on
elements of `trs`. -/
theorem wordForkStep_nativeState {m : ℕ} {Reply S Tr : Type}
    (σ : ForkingReduction.Signer (List Bool) Reply (List Bool) (BitString m) (List Bool) S)
    (encodeReply : Reply → List Bool) (toWordTr : S → Tr) (defaultTr : Tr)
    (signFrom : List Bool → Tr → List Bool × List Bool × List Bool)
    (trs : List S)
    (hsign : ∀ tr ∈ trs, ∀ word : List Bool,
      ∃ (reply : Reply) (point : List Bool) (ch : BitString m),
        σ.step tr word = (reply, some (point, ch, word)) ∧
        signFrom word (toWordTr tr) = (encodeReply reply, point, List.ofFn ch))
    (answers : List (BitString m)) (default : BitString m)
    (st : ForkingReduction.State (List Bool) (BitString m) (List Bool) S) (used : ℕ)
    (hsamples : st.samples = trs.drop used) (hused : used < trs.length)
    (hcount : st.count < answers.length) (request : Bool × List Bool) :
    let ((reply, nextState), queries) := OracleComp.runWithAnswers default
      ((wordTypedRawStep (ForkingReduction.handler σ) encodeReply request).run st)
      (answers.drop st.count)
    wordForkStep (answers.map List.ofFn) (trs.map toWordTr) defaultTr signFrom request
        (forkNativeState st used) =
      (reply, forkNativeState nextState (used + 1)) ∧
    nextState.samples = trs.drop (used + 1) ∧
    nextState.count = st.count + queries.length ∧ queries.length ≤ 1 := by
  obtain ⟨false | true, word⟩ := request
  · obtain ⟨reply, point, ch, hσ, hnf⟩ := hsign trs[used] (List.getElem_mem hused) word
    have htr : trs[used]? = some trs[used] := List.getElem?_eq_getElem hused
    rw [wordTypedRawStep_false, StateT.run_map, OracleComp.runWithAnswers_map]
    simp only [ForkingReduction.handler, StateT.run, OracleComp.runWithAnswers_pure, hsamples,
      List.headD_eq_head?_getD, List.head?_drop, List.tail_drop, htr, Option.getD_some, hσ,
      ForkingReduction.State.record, wordForkStep, Bool.false_eq_true, ite_false, forkNativeState,
      List.getD_eq_getElem?_getD, List.getElem?_map, Option.map_some, hnf, List.map_cons,
      forkNativeEntry, forkPositionTag, List.length_nil, Nat.add_zero, Nat.zero_le, and_self]
  · rw [wordTypedRawStep_true]
    simpa only [schnorrForkStep_eq_wordForkStep, wordForkStep, ite_true] using
      schnorrForkStep_hash_nativeState σ [] trs answers default st used hsamples hcount word

/-- State-polymorphic `IsQueryBounded` induction lifting one-step native-to-typed agreement to an
entire raw oracle program. -/
theorem run_forkNativeHandler_gen {m : ℕ} {S TypedState NativeState α : Type}
    (toNative : TypedState → ℕ → NativeState)
    (getSamples : TypedState → List S)
    (getCount : TypedState → ℕ)
    (nativeStep : Bool × List Bool → NativeState → List Bool × NativeState)
    (typedRawStep : Bool × List Bool →
      StateT TypedState (OracleComp (fun _ : List Bool => BitString m)) (List Bool))
    (trs : List S) (answers : List (BitString m)) (default : BitString m)
    (hstep : ∀ (st : TypedState) (used : ℕ),
      getSamples st = trs.drop used → used < trs.length → getCount st < answers.length →
      ∀ request : Bool × List Bool,
        let ((reply, nextState), queries) := OracleComp.runWithAnswers default
          ((typedRawStep request).run st) (answers.drop (getCount st))
        nativeStep request (toNative st used) =
          (reply, toNative nextState (used + 1)) ∧
        getSamples nextState = trs.drop (used + 1) ∧
        getCount nextState = getCount st + queries.length ∧ queries.length ≤ 1)
    {program : OracleComp RawWordSpec α} {k : ℕ} (hk : OracleComp.IsQueryBounded program k)
    (st : TypedState) (used : ℕ)
    (hsamples : getSamples st = trs.drop used) (hused : used + k ≤ trs.length)
    (hcount : getCount st + k ≤ answers.length) :
    let ((out, finalState), queries) := OracleComp.runWithAnswers default
      ((OracleComp.interpret typedRawStep program).run st) (answers.drop (getCount st))
    ∃ used', ProbComp.eval ((OracleComp.interpret (forkStateHandler nativeStep)
        program).run (toNative st used)) =
      PMF.pure (out, toNative finalState used') ∧
    getSamples finalState = trs.drop used' ∧
    getCount finalState = getCount st + queries.length ∧ queries.length ≤ k := by
  induction hk generalizing st used with
  | pure a n =>
    exact ⟨used, by simp [ProbComp.eval_pure], hsamples, by simp, by simp⟩
  | liftBind q cont n hcont ih =>
    obtain ⟨hs, hsamples₁, hcount₁, hlen₁⟩ := hstep st used hsamples (by omega) (by omega) q
    generalize hrun₁ : OracleComp.runWithAnswers default ((typedRawStep q).run st)
      (answers.drop (getCount st)) = run₁ at hs hsamples₁ hcount₁ hlen₁
    obtain ⟨⟨reply, st₁⟩, queries₁⟩ := run₁
    dsimp only at hs hsamples₁ hcount₁ hlen₁
    obtain ⟨used', heval, hsamples', hcount', hlen'⟩ := ih reply st₁ (used + 1) hsamples₁
      (by omega) (by omega)
    refine ⟨used', ?_, ?_, ?_, ?_⟩
    · have hq : (forkStateHandler nativeStep q).run (toNative st used) =
          pure (reply, toNative st₁ (used + 1)) :=
        congrArg pure hs
      simp only [interp_norm, pmf_norm, hq]
      rw [heval]
      simp only [OracleComp.runWithAnswers_bind, hrun₁, List.drop_drop, hcount₁]
    · simpa only [interp_norm, OracleComp.runWithAnswers_bind, hrun₁, List.drop_drop, hcount₁,
        Nat.add_comm] using hsamples'
    · simp only [interp_norm, OracleComp.runWithAnswers_bind, hrun₁, List.drop_drop,
        List.length_append]
      rw [Nat.add_comm queries₁.length, ← hcount₁, hcount']
      omega
    · simp only [interp_norm, OracleComp.runWithAnswers_bind, hrun₁, List.drop_drop,
        List.length_append]
      rw [Nat.add_comm queries₁.length, ← hcount₁]
      omega

section Agreement

variable {m : ℕ}

open OracleComp

/-- The typed forking reduction's state, for `m`-bit challenges and word transcripts. -/
abbrev SchnorrTypedState (m : ℕ) :=
  ForkingReduction.State (List Bool) (BitString m) (List Bool) (List Bool × BitString m × List Bool)

/-- The typed reduction's answer to one raw call of a native forger: the call routed as in
`schnorrDecodedForger` and `wordQuery`, then answered by `ForkingReduction.handler`. -/
@[expose] noncomputable def schnorrTypedRawStep (request : Bool × List Bool) :
    StateT (SchnorrTypedState m) (OracleComp (fun _ : List Bool => BitString m)) (List Bool) :=
  interpret (ForkingReduction.handler (FiatShamir.signer (encProd encBits encBits)))
    (interpret (sumHandler
      (fun msg => encProd encBits encBits <$>
        OracleComp.query (spec := ForgerSpec (List Bool) (List Bool) (List Bool × List Bool)
          (BitString m)) (Sum.inl msg))
      (fun word => OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
          (List Bool × List Bool) (BitString m)) (Sum.inr word)))
      (wordQuery (encBitString m) request.1 request.2))

/-- The native pass's handler for the forger's raw calls. -/
abbrev schnorrForkHandler (banks : SchnorrForkBanks) (request : Bool × List Bool) :
    StateT SchnorrForkState ProbComp (List Bool) :=
  forkNativeHandler (schnorrForkStep banks) request

end Agreement

/-- The native code of a named fork index: `0` for none and `j + 1` for index `j`. -/
@[expose] def forkIndexCode {q : ℕ} : Option (Fin q) → ℕ
  | none => 0
  | some j => j.val + 1

/-- The code of a named index determines the index. -/
theorem forkIndexCode_injective {q : ℕ} : Function.Injective (forkIndexCode (q := q)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [forkIndexCode, Fin.ext_iff]

/-- The words a native pass returns for one run of the typed forking algorithm: the code of the
named index, the forgery's challenge as a word, and its response. -/
@[expose] def forkRunWords {q m : ℕ} {M T Z Query : Type} :
    Option (Fin q) × ((Option ℕ × ForkingReduction.Outcome M T (BitString m) Z) × List Query) →
      ℕ × List Bool × Z
  | (index, (_, outcome), _) => (forkIndexCode index, List.ofFn outcome.challenge, outcome.response)

/-- The second pass's answers are the two banks spliced at the index that the first pass names. -/
theorem take_append_drop_forkRunWords {q m : ℕ} {M T Z Query : Type}
    (r : Option (Fin (q + 1)) ×
      ((Option ℕ × ForkingReduction.Outcome M T (BitString m) Z) × List Query))
    (answers answers' : Fin (q + 1) → BitString m) :
    ((List.ofFn answers).map List.ofFn).take ((forkRunWords r).1 - 1) ++
        ((List.ofFn answers').map List.ofFn).drop ((forkRunWords r).1 - 1) =
      (List.ofFn (Probability.Forking.splice (r.1.getD 0) answers answers')).map List.ofFn := by
  obtain ⟨index, ⟨pos, outcome⟩, queries⟩ := r
  rw [Probability.Forking.ofFn_splice, List.map_append, List.map_take, List.map_drop]
  cases index <;> simp [forkRunWords, forkIndexCode]

/-- Native index-code characterization of `OracleComp.validIndex` for an arbitrary optional query
position `p : Option ℕ`. -/
theorem forkIndexCode_validIndex_option (q count : ℕ) (won : Bool) (p : Option ℕ) :
    forkIndexCode (OracleComp.validIndex q count (if won = true then p else none)) =
      match p with
      | none => 0
      | some j =>
        if (won && decide (0 < j + 1) && decide (j + 1 ≤ q) &&
            decide (j + 1 ≤ count)) = true then
          j + 1
        else 0 := by
  cases won <;> cases p with
  | none => simp [OracleComp.validIndex, forkIndexCode]
  | some j =>
    by_cases h : j < q ∧ j < count <;> simp [OracleComp.validIndex, forkIndexCode, h]

/-- The code of a valid named index, as the native final check computes it. -/
theorem forkIndexCode_validIndex (q count j : ℕ) (won : Bool) :
    forkIndexCode (OracleComp.validIndex q count (if won = true then some j else none)) =
      if (won && decide (0 < j + 1) && decide (j + 1 ≤ q) && decide (j + 1 ≤ count)) = true
      then j + 1 else 0 :=
  forkIndexCode_validIndex_option q count won (some j)

/-- Polymorphic final-check agreement between `forkResolveWith` and `ForkingReduction.finish` for
any `ForkingReduction.Check κ` with arbitrary response type `Z`. -/
theorem forkResolveWith_nativeState {m : ℕ} {T Z S : Type}
    (κ : ForkingReduction.Check (List Bool) T (BitString m) Z (List Bool) (List Bool))
    (answers : List (BitString m)) (default : BitString m)
    (msg : List Bool) (t : T) (z : Z) (accept : List Bool → Bool) (fresh : Bool)
    (st : ForkingReduction.State (List Bool) (BitString m) (List Bool) S) (used : ℕ)
    (hacc : ∀ c : BitString m, accept (List.ofFn c) = κ.accepts msg t c z)
    (hfresh : fresh = κ.fresh msg t st.log)
    (queries : List (List Bool)) (hcount : st.count = queries.length)
    (hlt : st.count < answers.length) :
    let ((pos, outcome), extraQueries) := OracleComp.runWithAnswers default
      (ForkingReduction.finish κ ((msg, (t, z)), st)) (answers.drop queries.length)
    forkResolveWith (answers.map List.ofFn) (κ.point msg t) z accept fresh
        (forkNativeState st used) =
      (forkIndexCode (OracleComp.validIndex answers.length (queries ++ extraQueries).length pos),
        List.ofFn outcome.challenge, outcome.response) := by
  simp only [forkResolveWith, forkLookupChallenge, forkNativeState, find?_forkNativeTable]
  cases hlookup : @List.lookup _ _ instBEqOfDecidableEq (κ.point msg t) st.table with
  | some entry =>
    obtain ⟨ch, position⟩ := entry
    simp only [Option.map_some, Option.elim_some, forkNativeEntry, ForkingReduction.finish, hlookup,
      OracleComp.runWithAnswers_pure, List.append_nil, ForkingReduction.verdict, hacc, hfresh]
    cases position with
    | none => simp [forkPositionTag, forkIndexCode, OracleComp.validIndex]
    | some j =>
      simp only [forkPositionTag, List.length_map, ← hcount, forkIndexCode_validIndex]
      rfl
  | none =>
    simp only [Option.map_none, Option.elim_none, ForkingReduction.finish, hlookup,
      OracleComp.runWithAnswers_map_query, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.headD_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem hlt, Option.map_some,
      Option.getD_some, ForkingReduction.verdict, hacc, hfresh, List.length_map, List.length_append,
      List.length_singleton, ← hcount, forkIndexCode_validIndex]

/-- Shared final-check agreement between `forkResolve` and `ForkingReduction.finish` for any
`ForkingReduction.Check κ`. -/
theorem forkResolve_nativeState {m : ℕ} {T S : Type}
    (κ : ForkingReduction.Check (List Bool) T (BitString m) (List Bool) (List Bool) (List Bool))
    (answers : List (BitString m)) (default : BitString m)
    (msg : List Bool) (t : T) (z : List Bool) (accept : List Bool → Bool) (fresh : Bool)
    (st : ForkingReduction.State (List Bool) (BitString m) (List Bool) S) (used : ℕ)
    (hacc : ∀ c : BitString m, accept (List.ofFn c) = κ.accepts msg t c z)
    (hfresh : fresh = κ.fresh msg t st.log)
    (queries : List (List Bool)) (hcount : st.count = queries.length)
    (hlt : st.count < answers.length) :
    let ((pos, outcome), extraQueries) := OracleComp.runWithAnswers default
      (ForkingReduction.finish κ ((msg, (t, z)), st)) (answers.drop queries.length)
    forkResolve (answers.map List.ofFn) (κ.point msg t) z accept fresh (forkNativeState st used) =
      (forkIndexCode (OracleComp.validIndex answers.length (queries ++ extraQueries).length pos),
        List.ofFn outcome.challenge, outcome.response) :=
  forkResolveWith_nativeState κ answers default msg t z accept fresh st used hacc hfresh queries
    hcount hlt

/-- General native-to-typed agreement for any stateful word-level forking pass, polymorphic over
the typed and native states, output decoder, finalizer, and answer bank. -/
theorem eval_forkPass_gen {m B : ℕ} {TypedOut S TypedState NativeState TypedRes Out : Type}
    (toNative : TypedState → ℕ → NativeState)
    (getSamples : TypedState → List S)
    (getCount : TypedState → ℕ)
    (trs : List S) (st₀ : TypedState) (initNative : NativeState)
    (hinitNative : initNative = toNative st₀ 0)
    (hinitSamples : getSamples st₀ = trs)
    (hinitCount : getCount st₀ = 0)
    (htrs : B ≤ trs.length)
    (typedRun : OracleComp (fun _ : List Bool => BitString m) (TypedOut × TypedState))
    (typedFinish : TypedOut × TypedState →
      OracleComp (fun _ : List Bool => BitString m) TypedRes)
    (decodeOut : List Bool × List Bool → TypedOut)
    (nativeStep : Bool × List Bool → NativeState → List Bool × NativeState)
    (typedRawStep : Bool × List Bool →
      StateT TypedState (OracleComp (fun _ : List Bool => BitString m)) (List Bool))
    (nativeFinish : (List Bool × List Bool) × NativeState → Out)
    (projectOut : TypedRes × List (List Bool) → Out)
    (answers : List (BitString m)) (hanswers : B ≤ answers.length) (default : BitString m)
    (rawProg : OracleComp RawWordSpec (List Bool × List Bool))
    (hR : OracleComp.IsQueryBounded rawProg B)
    (hstep : ∀ (st : TypedState) (used : ℕ),
      getSamples st = trs.drop used → used < trs.length →
      getCount st < answers.length → ∀ request : Bool × List Bool,
        let ((reply, nextState), queries) := OracleComp.runWithAnswers default
          ((typedRawStep request).run st) (answers.drop (getCount st))
        nativeStep request (toNative st used) =
          (reply, toNative nextState (used + 1)) ∧
        getSamples nextState = trs.drop (used + 1) ∧
        getCount nextState = getCount st + queries.length ∧ queries.length ≤ 1)
    (hforge : typedRun =
      Prod.map decodeOut id <$> (OracleComp.interpret typedRawStep rawProg).run st₀)
    (hfinish : ∀ (out : List Bool × List Bool) (st : TypedState) (used : ℕ)
      (queries : List (List Bool)), getCount st = queries.length → queries.length ≤ B →
      let fin := OracleComp.runWithAnswers default
        (typedFinish (decodeOut out, st)) (answers.drop queries.length)
      nativeFinish (out, toNative st used) = projectOut (fin.1, queries ++ fin.2)) :
    ProbComp.eval (nativeFinish <$>
        (OracleComp.interpret (forkStateHandler nativeStep) rawProg).run initNative) =
      PMF.pure (projectOut (OracleComp.runWithAnswers default (typedRun >>= typedFinish)
        answers)) := by
  obtain ⟨used, heval, -, hcount, hlen⟩ := run_forkNativeHandler_gen toNative getSamples getCount
    nativeStep typedRawStep trs answers default hstep hR st₀ 0
    (by simp [hinitSamples]) (by simpa using htrs) (by simpa [hinitCount] using hanswers)
  generalize hrun : OracleComp.runWithAnswers default
    ((OracleComp.interpret typedRawStep rawProg).run st₀)
    (answers.drop (getCount st₀)) = run at heval hcount hlen
  obtain ⟨⟨out, st⟩, queries⟩ := run
  simp only [hinitCount, List.drop_zero, Nat.zero_add] at heval hcount hlen hrun
  rw [ProbComp.eval_map, hinitNative, heval, PMF.pure_map]
  simp only [OracleComp.runWithAnswers_bind, hforge, OracleComp.runWithAnswers_map, hrun,
    Prod.map, id]
  exact congrArg PMF.pure (hfinish out st used queries hcount hlen)

/-- Response-polymorphic native-to-typed forking pass agreement for any `SchnorrForkState` pass
matching a `ForkingReduction.program`. -/
theorem eval_forkPass_of_raw_with {m B : ℕ} {Reply T Z S : Type}
    (σ : ForkingReduction.Signer (List Bool) Reply (List Bool) (BitString m) (List Bool) S)
    (κ : ForkingReduction.Check (List Bool) T (BitString m) Z (List Bool) (List Bool))
    (decodeOut : List Bool → T × Z)
    (nativeStep : Bool × List Bool → SchnorrForkState → List Bool × SchnorrForkState)
    (typedRawStep : Bool × List Bool →
      StateT (ForkingReduction.State (List Bool) (BitString m) (List Bool) S)
        (OracleComp (fun _ : List Bool => BitString m)) (List Bool))
    (nativeFinish : (List Bool × List Bool) × SchnorrForkState → ℕ × List Bool × Z)
    (trs : List S) (htrs : B ≤ trs.length)
    (answers : Fin (B + 1) → BitString m) (default : BitString m)
    (rawProg : OracleComp RawWordSpec (List Bool × List Bool))
    (hR : OracleComp.IsQueryBounded rawProg B)
    (hstep : ∀ (st : ForkingReduction.State (List Bool) (BitString m) (List Bool) S) (used : ℕ),
      st.samples = trs.drop used → used < trs.length →
      st.count < (List.ofFn answers).length → ∀ request : Bool × List Bool,
        let ((reply, nextState), queries) := OracleComp.runWithAnswers default
          ((typedRawStep request).run st) ((List.ofFn answers).drop st.count)
        nativeStep request (forkNativeState st used) =
          (reply, forkNativeState nextState (used + 1)) ∧
        nextState.samples = trs.drop (used + 1) ∧
        nextState.count = st.count + queries.length ∧ queries.length ≤ 1)
    (typedProg : OracleComp (ForgerSpec (List Bool) (List Bool) Reply (BitString m))
      (List Bool × (T × Z)))
    (hforge :
      (OracleComp.interpret (ForkingReduction.handler σ) typedProg).run ⟨[], [], 0, trs⟩ =
        Prod.map (Prod.map id decodeOut) id <$>
          (OracleComp.interpret typedRawStep rawProg).run ⟨[], [], 0, trs⟩)
    (hfinish : ∀ (msg sig : List Bool)
      (st : ForkingReduction.State (List Bool) (BitString m) (List Bool) S) (used : ℕ)
      (queries : List (List Bool)), st.count = queries.length →
      st.count < (List.ofFn answers).length →
      let ((pos, outcome), extraQueries) := OracleComp.runWithAnswers default
        (ForkingReduction.finish κ ((msg, decodeOut sig), st))
        ((List.ofFn answers).drop queries.length)
      nativeFinish ((msg, sig), forkNativeState st used) =
        (forkIndexCode (OracleComp.validIndex (B + 1) (queries ++ extraQueries).length pos),
          List.ofFn outcome.challenge, outcome.response)) :
    ProbComp.eval (nativeFinish <$>
        (OracleComp.interpret (forkNativeHandler nativeStep)
          rawProg).run ⟨[], [], 0, 0⟩) =
      PMF.pure (forkRunWords (OracleComp.forkingAlgorithm default (B + 1)
        (ForkingReduction.program σ κ typedProg) trs answers)) := by
  simpa only [OracleComp.forkingAlgorithm, ForkingReduction.program, OracleComp.forkNamedPosition,
    OracleComp.runWithAnswersOutput, forkRunWords] using
    eval_forkPass_gen forkNativeState ForkingReduction.State.samples ForkingReduction.State.count
      trs ⟨[], [], 0, trs⟩ ⟨[], [], 0, 0⟩ rfl rfl rfl htrs
      ((OracleComp.interpret (ForkingReduction.handler σ) typedProg).run ⟨[], [], 0, trs⟩)
      (ForkingReduction.finish κ) (Prod.map id decodeOut)
      nativeStep typedRawStep nativeFinish
      (fun r => forkRunWords (OracleComp.validIndex (B + 1) r.2.length r.1.1, r))
      (List.ofFn answers) (List.length_ofFn.symm ▸ Nat.le_succ B) default rawProg hR hstep hforge
      fun ⟨msg, sig⟩ st used queries hcount hlen =>
        hfinish msg sig st used queries hcount
          (List.length_ofFn.symm ▸ Nat.lt_succ_of_le (hcount ▸ hlen))

/-- Shared native-to-typed forking pass agreement for any `SchnorrForkState` native pass matching
a `ForkingReduction.program`. -/
theorem eval_forkPass_of_raw {m B : ℕ} {Reply T S : Type}
    (σ : ForkingReduction.Signer (List Bool) Reply (List Bool) (BitString m) (List Bool) S)
    (κ : ForkingReduction.Check (List Bool) T (BitString m) (List Bool) (List Bool) (List Bool))
    (decodeOut : List Bool → T × List Bool)
    (nativeStep : Bool × List Bool → SchnorrForkState → List Bool × SchnorrForkState)
    (typedRawStep : Bool × List Bool →
      StateT (ForkingReduction.State (List Bool) (BitString m) (List Bool) S)
        (OracleComp (fun _ : List Bool => BitString m)) (List Bool))
    (nativeFinish : (List Bool × List Bool) × SchnorrForkState → ℕ × List Bool × List Bool)
    (trs : List S) (htrs : B ≤ trs.length)
    (answers : Fin (B + 1) → BitString m) (default : BitString m)
    (rawProg : OracleComp RawWordSpec (List Bool × List Bool))
    (hR : OracleComp.IsQueryBounded rawProg B)
    (hstep : ∀ (st : ForkingReduction.State (List Bool) (BitString m) (List Bool) S) (used : ℕ),
      st.samples = trs.drop used → used < trs.length →
      st.count < (List.ofFn answers).length → ∀ request : Bool × List Bool,
        let ((reply, nextState), queries) := OracleComp.runWithAnswers default
          ((typedRawStep request).run st) ((List.ofFn answers).drop st.count)
        nativeStep request (forkNativeState st used) =
          (reply, forkNativeState nextState (used + 1)) ∧
        nextState.samples = trs.drop (used + 1) ∧
        nextState.count = st.count + queries.length ∧ queries.length ≤ 1)
    (typedProg : OracleComp (ForgerSpec (List Bool) (List Bool) Reply (BitString m))
      (List Bool × (T × List Bool)))
    (hforge : ∀ st : ForkingReduction.State (List Bool) (BitString m) (List Bool) S,
      (OracleComp.interpret (ForkingReduction.handler σ) typedProg).run st =
        Prod.map (Prod.map id decodeOut) id <$>
          (OracleComp.interpret typedRawStep rawProg).run st)
    (hfinish : ∀ (msg sig : List Bool)
      (st : ForkingReduction.State (List Bool) (BitString m) (List Bool) S) (used : ℕ)
      (queries : List (List Bool)), st.count = queries.length →
      st.count < (List.ofFn answers).length →
      let ((pos, outcome), extraQueries) := OracleComp.runWithAnswers default
        (ForkingReduction.finish κ ((msg, decodeOut sig), st))
        ((List.ofFn answers).drop queries.length)
      nativeFinish ((msg, sig), forkNativeState st used) =
        (forkIndexCode (OracleComp.validIndex (B + 1) (queries ++ extraQueries).length pos),
          List.ofFn outcome.challenge, outcome.response)) :
    ProbComp.eval (nativeFinish <$>
        (OracleComp.interpret (forkNativeHandler nativeStep)
          rawProg).run ⟨[], [], 0, 0⟩) =
      PMF.pure (forkRunWords (OracleComp.forkingAlgorithm default (B + 1)
        (ForkingReduction.program σ κ typedProg) trs answers)) :=
  eval_forkPass_of_raw_with σ κ decodeOut nativeStep typedRawStep nativeFinish trs htrs answers
    default rawProg hR hstep typedProg (hforge ⟨[], [], 0, trs⟩) hfinish

/-- End-to-end native-to-typed agreement for any `wordForkStep` + `forkResolveWith` pass matching
a `ForkingReduction.program` on a query-bounded raw program `rawProg`. -/
theorem eval_wordForkPass_of_raw {m B : ℕ} {Reply T Z S Tr : Type}
    (σ : ForkingReduction.Signer (List Bool) Reply (List Bool) (BitString m) (List Bool) S)
    (κ : ForkingReduction.Check (List Bool) T (BitString m) Z (List Bool) (List Bool))
    (encodeReply : Reply → List Bool) (decodeOut : List Bool → T × Z)
    (toWordTr : S → Tr) (defaultTr : Tr)
    (signFrom : List Bool → Tr → List Bool × List Bool × List Bool)
    (accept : List Bool → List Bool → List Bool → Bool)
    (fresh : List Bool → List Bool → SchnorrForkState → Bool)
    (nativeFinish : (List Bool × List Bool) × SchnorrForkState → ℕ × List Bool × Z)
    (trs : List S) (htrs : B ≤ trs.length)
    (answers : Fin (B + 1) → BitString m) (default : BitString m)
    (rawProg : OracleComp RawWordSpec (List Bool × List Bool))
    (hR : OracleComp.IsQueryBounded rawProg B)
    (hsign : ∀ tr ∈ trs, ∀ word : List Bool,
      ∃ (reply : Reply) (point : List Bool) (ch : BitString m),
        σ.step tr word = (reply, some (point, ch, word)) ∧
        signFrom word (toWordTr tr) = (encodeReply reply, point, List.ofFn ch))
    (typedProg : OracleComp (ForgerSpec (List Bool) (List Bool) Reply (BitString m))
      (List Bool × (T × Z)))
    (hforge :
      (OracleComp.interpret (ForkingReduction.handler σ) typedProg).run ⟨[], [], 0, trs⟩ =
        Prod.map (Prod.map id decodeOut) id <$>
          (OracleComp.interpret (wordTypedRawStep (ForkingReduction.handler σ) encodeReply)
            rawProg).run ⟨[], [], 0, trs⟩)
    (hfinish : ∀ (msg sig : List Bool)
      (st : ForkingReduction.State (List Bool) (BitString m) (List Bool) S) (used : ℕ),
      nativeFinish ((msg, sig), forkNativeState st used) =
        forkResolveWith ((List.ofFn answers).map List.ofFn) (κ.point msg (decodeOut sig).1)
          (decodeOut sig).2 (accept msg sig) (fresh msg sig (forkNativeState st used))
          (forkNativeState st used))
    (hacc : ∀ (msg sig : List Bool) (c : BitString m),
      accept msg sig (List.ofFn c) = κ.accepts msg (decodeOut sig).1 c (decodeOut sig).2)
    (hfresh : ∀ (msg sig : List Bool)
      (st : ForkingReduction.State (List Bool) (BitString m) (List Bool) S) (used : ℕ),
      fresh msg sig (forkNativeState st used) = κ.fresh msg (decodeOut sig).1 st.log) :
    ProbComp.eval (nativeFinish <$>
        (OracleComp.interpret
          (forkNativeHandler (wordForkStep ((List.ofFn answers).map List.ofFn)
            (trs.map toWordTr) defaultTr signFrom))
          rawProg).run ⟨[], [], 0, 0⟩) =
      PMF.pure (forkRunWords (OracleComp.forkingAlgorithm default (B + 1)
        (ForkingReduction.program σ κ typedProg) trs answers)) :=
  eval_forkPass_of_raw_with σ κ decodeOut
    (wordForkStep ((List.ofFn answers).map List.ofFn) (trs.map toWordTr) defaultTr signFrom)
    (wordTypedRawStep (ForkingReduction.handler σ) encodeReply) nativeFinish trs htrs answers
    default rawProg hR
    (wordForkStep_nativeState σ encodeReply toWordTr defaultTr signFrom trs hsign
      (List.ofFn answers) default)
    typedProg hforge fun msg sig st used queries hcount hlt => by
      rw [hfinish msg sig st used]
      have hres := forkResolveWith_nativeState κ (List.ofFn answers) default msg (decodeOut sig).1
        (decodeOut sig).2 (accept msg sig) (fresh msg sig (forkNativeState st used)) st used
        (hacc msg sig) (hfresh msg sig st used) queries hcount hlt
      rw [List.length_ofFn] at hres
      simpa only [Prod.mk.eta] using hres

/-- End-to-end native-to-typed agreement for a guarded saved-coin replay pass
`nativeFinish <$> wordForkRun machine c e keyC keyD (wordForkStep ...) (n, pkWord, coins)`
matching `OracleComp.forkingAlgorithm` on `ForkingReduction.program σ κ typedProg`. -/
theorem eval_wordForkPass {m k : ℕ} {Control Reply T Z S Tr : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (pkWord coins : List Bool)
    (σ : ForkingReduction.Signer (List Bool) Reply (List Bool) (BitString m) (List Bool) S)
    (κ : ForkingReduction.Check (List Bool) T (BitString m) Z (List Bool) (List Bool))
    (encodeReply : Reply → List Bool) (decodeOut : List Bool → T × Z)
    (toWordTr : S → Tr) (defaultTr : Tr)
    (signFrom : List Bool → Tr → List Bool × List Bool × List Bool)
    (accept : List Bool → List Bool → List Bool → Bool)
    (fresh : List Bool → List Bool → SchnorrForkState → Bool)
    (nativeFinish : (List Bool × List Bool) × SchnorrForkState → ℕ × List Bool × Z)
    (trs : List S) (htrs : savedCoinBudget c e keyC keyD n ≤ trs.length)
    (answers : Fin (savedCoinBudget c e keyC keyD n + 1) → BitString m) (default : BitString m)
    (hsign : ∀ tr ∈ trs, ∀ word : List Bool,
      ∃ (reply : Reply) (point : List Bool) (ch : BitString m),
        σ.step tr word = (reply, some (point, ch, word)) ∧
        signFrom word (toWordTr tr) = (encodeReply reply, point, List.ofFn ch))
    (typedProg : OracleComp (ForgerSpec (List Bool) (List Bool) Reply (BitString m))
      (List Bool × (T × Z)))
    (hforge :
      (OracleComp.interpret (ForkingReduction.handler σ) typedProg).run ⟨[], [], 0, trs⟩ =
        Prod.map (Prod.map id decodeOut) id <$>
          (OracleComp.interpret (wordTypedRawStep (ForkingReduction.handler σ) encodeReply)
            (savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec)
              (op, word)) c e keyC keyD (n, pkWord, coins))).run ⟨[], [], 0, trs⟩)
    (hfinish : ∀ (msg sig : List Bool)
      (st : ForkingReduction.State (List Bool) (BitString m) (List Bool) S) (used : ℕ),
      nativeFinish ((msg, sig), forkNativeState st used) =
        forkResolveWith ((List.ofFn answers).map List.ofFn) (κ.point msg (decodeOut sig).1)
          (decodeOut sig).2 (accept msg sig) (fresh msg sig (forkNativeState st used))
          (forkNativeState st used))
    (hacc : ∀ (msg sig : List Bool) (c : BitString m),
      accept msg sig (List.ofFn c) = κ.accepts msg (decodeOut sig).1 c (decodeOut sig).2)
    (hfresh : ∀ (msg sig : List Bool)
      (st : ForkingReduction.State (List Bool) (BitString m) (List Bool) S) (used : ℕ),
      fresh msg sig (forkNativeState st used) = κ.fresh msg (decodeOut sig).1 st.log) :
    ProbComp.eval (nativeFinish <$>
        wordForkRun machine c e keyC keyD
          (wordForkStep ((List.ofFn answers).map List.ofFn) (trs.map toWordTr) defaultTr signFrom)
          (n, pkWord, coins)) =
      PMF.pure (forkRunWords (OracleComp.forkingAlgorithm default
        (savedCoinBudget c e keyC keyD n + 1)
        (ForkingReduction.program σ κ typedProg) trs answers)) := by
  have hR := isQueryBounded_savedWordReplay machine
    (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
    (fun _ _ => OracleComp.IsCostBounded.query _) c e keyC keyD n pkWord coins
  simpa only [wordForkRun, interpret_sumHandler_savedWordReplay] using
    eval_wordForkPass_of_raw σ κ encodeReply decodeOut toWordTr defaultTr signFrom accept fresh
      nativeFinish trs htrs answers default _ hR hsign typedProg hforge hfinish hacc hfresh

/-- **Generic native-to-typed forking pass agreement.** For any raw query-bounded program `rawProg`
whose typed-handler execution matches `A.forge y coins` modulo the pair decoder, interpreting
`rawProg` against `schnorrForkStep` on banks with at least `B` transcripts and `B + 1` answers and
applying `schnorrForkFinish` produces `forkRunWords` of `OracleComp.forkingAlgorithm`. -/
theorem eval_schnorrForkPass_of_raw {m B : ℕ} (d : F.Desc)
    (y : F.Carrier d)
    (A : Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString m))
    (coins : A.Coins) (trs : List (List Bool × BitString m × List Bool)) (htrs : B ≤ trs.length)
    (answers : Fin (B + 1) → BitString m) (default : BitString m)
    (rawProg : OracleComp RawWordSpec (List Bool × List Bool))
    (hR : OracleComp.IsQueryBounded rawProg B)
    (hforge : ∀ st : SchnorrTypedState m,
      (OracleComp.interpret
          (ForkingReduction.handler (FiatShamir.signer (Z := List Bool) (encProd encBits encBits)))
          (A.forge y coins)).run st =
        Prod.map (Prod.map id (Decoder.bits.pair Decoder.bits).decode) id <$>
          (OracleComp.interpret schnorrTypedRawStep rawProg).run st) :
    ProbComp.eval (F.schnorrForkFinish d (F.encode d y) ((List.ofFn answers).map List.ofFn) <$>
        (OracleComp.interpret (schnorrForkHandler
            ⟨trs.map transcriptWords, (List.ofFn answers).map List.ofFn⟩)
          rawProg).run ⟨[], [], 0, 0⟩) =
      PMF.pure (forkRunWords (OracleComp.forkingAlgorithm default (B + 1)
        (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d m) A)
        (y, coins, trs) answers)) := by
  have hstep : schnorrForkHandler ⟨trs.map transcriptWords, (List.ofFn answers).map List.ofFn⟩ =
      forkNativeHandler (wordForkStep ((List.ofFn answers).map List.ofFn) (trs.map transcriptWords)
        ([], [], []) (fun word tr => (encProd encBits encBits (tr.1, tr.2.2),
          encProd encBits encBits (word, tr.1), tr.2.1))) := by
    funext req st
    exact congrArg pure (schnorrForkStep_eq_wordForkStep _ req st)
  rw [hstep]
  exact eval_wordForkPass_of_raw
    (FiatShamir.signer (Z := List Bool) (encProd encBits encBits))
    (FiatShamir.check (encProd encBits encBits) (F.schnorrWordSigma d m) y)
    (encProd encBits encBits) (Decoder.bits.pair Decoder.bits).decode
    transcriptWords ([], [], [])
    (fun word tr => (encProd encBits encBits (tr.1, tr.2.2),
      encProd encBits encBits (word, tr.1), tr.2.1))
    (fun _ sig ch =>
      let tz := (Decoder.bits.pair Decoder.bits).decode sig
      F.encodeSchnorrVerify d (F.encode d y) tz.1 ch tz.2)
    (fun msg _ st => !st.log.contains msg)
    (F.schnorrForkFinish d (F.encode d y) ((List.ofFn answers).map List.ofFn))
    trs htrs answers default rawProg hR
    (fun ⟨t, c, z⟩ _ word => ⟨(t, z), encProd encBits encBits (word, t), c, rfl, rfl⟩)
    (A.forge y coins) (hforge ⟨[], [], 0, trs⟩)
    (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl)
    (fun _ _ _ _ => Bool.eq_iff_iff.mpr (by simp [FiatShamir.check, forkNativeState]))

/-- **One native pass agrees with the typed forking program.** Let `B` be the saved-coin budget.
On a canonical public key, at least `B` transcripts and `B + 1` answers, the native pass returns
exactly `forkRunWords` of `forkingAlgorithm` for the existing `FiatShamir.forkingProgram` of the
word Schnorr scheme and the decoded saved-coin forger: the code of the named index and the
forgery's challenge and response. The default answer of `forkingAlgorithm` is never used. -/
theorem eval_schnorrForkPass {m k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (d : F.Desc) (y : F.Carrier d) (coins : List Bool)
    (trs : List (List Bool × BitString m × List Bool))
    (htrs : savedCoinBudget c e keyC keyD n ≤ trs.length)
    (answers : Fin (savedCoinBudget c e keyC keyD n + 1) → BitString m) (default : BitString m) :
    ProbComp.eval (F.schnorrForkPass machine c e keyC keyD d
        ⟨n, F.encode d y, coins, ⟨trs.map transcriptWords, (List.ofFn answers).map List.ofFn⟩⟩) =
      PMF.pure (forkRunWords (OracleComp.forkingAlgorithm default
        (savedCoinBudget c e keyC keyD n + 1)
        (FiatShamir.forkingProgram (encProd encBits encBits) (F.schnorrWordSigma d m)
          (F.schnorrDecodedForger d (savedCoinForger machine (encBitString m)
            c e keyC keyD n))) (y, coins, trs) answers)) := by
  have hR := isQueryBounded_savedWordReplay machine
    (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
    (fun _ _ => OracleComp.IsCostBounded.query _) c e keyC keyD n (F.encode d y) coins
  simpa only [schnorrForkPass, schnorrForkRun, interpret_sumHandler_savedWordReplay]
    using eval_schnorrForkPass_of_raw F d y
      (F.schnorrDecodedForger d (savedCoinForger machine (encBitString m) c e keyC keyD n))
      coins trs htrs answers default
      (savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
        c e keyC keyD (n, F.encode d y, coins)) hR
      (run_interpret_wordTypedRawStep_savedWordReplay
        (ForkingReduction.handler (FiatShamir.signer (Z := List Bool) (encProd encBits encBits)))
        (encProd encBits encBits) (Decoder.bits.pair Decoder.bits).decode machine c e keyC keyD n
        (F.encode d y) coins)

/-! ### Shared two-pass `Option` fork extraction -/

/-- Shared `Option (List Bool)` output step for two-pass Schnorr forking reductions: when the first
pass names a positive query `j`, the second pass on answers spliced at `j` names `j` too, and the
two answers at `j` differ, returns `some` of the binary `extractNat` witness; otherwise returns
`none` (distinguishing fork failure from witness `0`, encoded as `some []`). -/
@[expose] def schnorrForkOption (d : F.Desc) (answers answers' : List (List Bool))
    (first second : ℕ × List Bool × List Bool) : Option (List Bool) :=
  let (index, challenge, response) := first
  let (index', challenge', response') := second
  if index ≠ 0 ∧ index' = index ∧
      answers.getD (index - 1) [] ≠ answers'.getD (index - 1) [] then
    some (extractNat (F.order d) (ofBits challenge) (ofBits response) (ofBits challenge')
      (ofBits response')).bits
  else none

/-- The `Option (List Bool)` output step `schnorrForkOption` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_schnorrForkOption :
    ComputableInPolyTime
      (fun (d, answers, answers', first, second) =>
        F.schnorrForkOption d answers answers' first second)
      (encProd F.encDesc (encProd (encList encBits) (encProd (encList encBits)
        (encProd encSchnorrForkPassOutput encSchnorrForkPassOutput))))
      (encOption encBits) := by
  have hofBits : ComputableInPolyTime ofBits encBits encNat := ComputableInPolyTime.bitsToNat
  unfold schnorrForkOption
  realize_ppt

/-- Mapping `ofBits` into `ZMod (F.order d)` over `schnorrForkOption` on native pass indices
`forkIndexCode idx₁` and `forkIndexCode idx₂` yields `some` of `extractNat` on a matching
distinct-answer fork and `none` otherwise. -/
theorem option_map_ofBits_schnorrForkOption_eq {m B : ℕ} (d : F.Desc)
    (answers answers' : Fin (B + 1) → BitString m)
    (idx₁ idx₂ : Option (Fin (B + 1))) (ch₁ z₁ ch₂ z₂ : List Bool) :
    (F.schnorrForkOption d ((List.ofFn answers).map List.ofFn)
        ((List.ofFn answers').map List.ofFn)
        (forkIndexCode idx₁, ch₁, z₁)
        (forkIndexCode idx₂, ch₂, z₂)).map (fun guess => (ofBits guess : ZMod (F.order d))) =
      match idx₁ with
      | none => none
      | some j =>
        if idx₂ = some j ∧ answers j ≠ answers' j then
          some (extractNat (F.order d) (ofBits ch₁) (ofBits z₁) (ofBits ch₂) (ofBits z₂))
        else none := by
  simp only [schnorrForkOption]
  rcases idx₁ with _ | j
  · simp [forkIndexCode]
  · have hget (a : Fin (B + 1) → BitString m) :
        ((List.ofFn a).map List.ofFn).getD (forkIndexCode (some j) - 1) [] = List.ofFn (a j) := by
      rw [forkIndexCode, Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_ofFn]
      simp [Nat.lt_succ_iff.mp j.isLt]
    rcases idx₂ with _ | j'
    · simp [forkIndexCode]
    · rw [hget, hget]
      simp only [forkIndexCode, Nat.add_right_cancel_iff, Option.some.injEq,
        List.ofFn_injective.ne_iff]
      by_cases h : j' = j ∧ answers j ≠ answers' j
      · rcases h with ⟨rfl, hne⟩
        simp [hne, ofBits_bits]
      · have hne' : ¬(j'.val = j.val ∧ answers j ≠ answers' j) :=
          fun ⟨h1, h2⟩ => h ⟨Fin.ext h1, h2⟩
        simp [h, hne']

/-- Two-pass native-to-typed equivalence at fixed `(s, answers, answers')` returning
`Option (ZMod (F.order d))`: for any deterministic forking algorithm `alg` and any native pass
whose evaluation on `(List.ofFn ans).map List.ofFn` is `forkRunWords (alg s ans)`, splicing at the
first pass's returned index and decoding `schnorrForkOption` agrees pointwise with
`Probability.Forking.onTapes alg` followed by `extractNat`. -/
theorem eval_schnorrTwoPassForkOption_of_pass {m B : ℕ} {Coins M T Query : Type} (d : F.Desc)
    (alg : Coins → (Fin (B + 1) → BitString m) →
      Option (Fin (B + 1)) ×
        ((Option ℕ × ForkingReduction.Outcome M T (BitString m) (List Bool)) × List Query))
    (s : Coins) (answers answers' : Fin (B + 1) → BitString m)
    (pass : List (List Bool) → ProbComp (ℕ × List Bool × List Bool))
    (hpass : ∀ ans : Fin (B + 1) → BitString m,
      ProbComp.eval (pass ((List.ofFn ans).map List.ofFn)) = PMF.pure (forkRunWords (alg s ans))) :
    ((ProbComp.eval (pass ((List.ofFn answers).map List.ofFn))).bind fun first =>
      (ProbComp.eval (pass (((List.ofFn answers).map List.ofFn).take (first.1 - 1) ++
        ((List.ofFn answers').map List.ofFn).drop (first.1 - 1)))).bind fun second =>
      PMF.pure ((F.schnorrForkOption d ((List.ofFn answers).map List.ofFn)
        ((List.ofFn answers').map List.ofFn) first second).map
          fun guess => (ofBits guess : ZMod (F.order d)))) =
      PMF.pure (match Probability.Forking.onTapes alg s answers answers' with
        | none => none
        | some (_, ((_, outcome), _), ((_, outcome'), _)) =>
          some (extractNat (F.order d) (ofBits (List.ofFn outcome.challenge))
            (ofBits outcome.response) (ofBits (List.ofFn outcome'.challenge))
            (ofBits outcome'.response))) := by
  rw [hpass answers, PMF.pure_bind, take_append_drop_forkRunWords, hpass _, PMF.pure_bind]
  congr 1
  rcases h1 : alg s answers with ⟨idx₁, ⟨pos₁, out₁⟩, q₁⟩
  rcases idx₁ with _ | j
  · simp only [Probability.Forking.onTapes, h1, forkRunWords,
      F.option_map_ofBits_schnorrForkOption_eq]
  · simp only [Option.getD_some]
    rcases h2 : alg s (Probability.Forking.splice j answers answers') with ⟨idx₂, ⟨pos₂, out₂⟩, q₂⟩
    simp only [Probability.Forking.onTapes, h1, h2, forkRunWords,
      F.option_map_ofBits_schnorrForkOption_eq]
    split_ifs <;> rfl

end Cslib.Crypto.PrimeOrderGroupFamily
