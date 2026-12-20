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
by an amount bounded by the input and the request (`IsOraclePPTOn.run_interpret_preprocess`). The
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
* `SchnorrTypedState`, `schnorrTypedRawStep`, `schnorrForkHandler`: typed-to-raw adapter state and
  step handlers.
* `ForkTableBounded`, `ForkInvariant`: challenge-length table bounds (general cap `M` and encoded
  banks).
* `schnorrForkStep`: one call of a native pass.
* `schnorrForkRun`: the guarded replay run against `schnorrForkStep`.
* `forkResolve`, `schnorrForkResolve`: shared table lookup, verification, and tag-validity tail.
* `schnorrForkFinish`: the final check.
* `schnorrForkPass`: one native pass.
* `forkPositionTag`, `forkNativeEntry`, `forkNativeState`, `forkIndexCode`, `forkRunWords`: native
  table/state projections, named fork index code, and pass output words for typed runs.

## Main results

* `computableInPolyTime_schnorrForkStep`, `computableInPolyTime_schnorrForkResolve`,
  `computableInPolyTime_schnorrForkFinish`: the step, shared resolver, and final check run in
  polynomial time.
* `isPPTOn_schnorrForkRun`, `isPPTOn_schnorrForkPass`: the run and the pass are strict PPT in
  their full inputs, for every replay machine.
* `forkTableBounded_schnorrForkStep_hash`, `forkInvariant_schnorrForkStep`: hash-branch and
  step-wise invariant preservation and length growth bounds.
* `forkIndexCode_validIndex`, `take_append_drop_forkRunWords`: native-tag characterization of
  `OracleComp.validIndex` and bank-splicing identity for `forkRunWords`.
* `schnorrForkStep_hash_nativeState`, `forkResolve_nativeState`, `eval_forkPass_of_raw`: generic
  `SchnorrForkState` native-to-typed agreement lemmas parameterized by signing step, check, and
  output decoder.
* `eval_schnorrForkPass`: the pass agrees exactly with the typed forking program.
* `eval_schnorrForkPass_of_raw`: generic native-to-typed agreement for any raw query-bounded
  forger program.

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

/-- Every call of `schnorrForkStep` increments `state.used` by `1`. -/
theorem schnorrForkStep_used (banks : SchnorrForkBanks) (req : Bool × List Bool)
    (st : SchnorrForkState) :
    (schnorrForkStep banks req st).2.used = st.used + 1 := by
  obtain ⟨hash, word⟩ := req
  cases hash with
  | false => rfl
  | true =>
    simp only [schnorrForkStep, ite_true]
    cases st.table.find? (fun entry => entry.point == word) <;>
      cases banks.answers[st.count]? <;> rfl

/-- The native forking step is computable in polynomial time. -/
theorem computableInPolyTime_schnorrForkStep :
    ComputableInPolyTime
      (fun (banks, request, state) => schnorrForkStep banks request state)
      (encProd encSchnorrForkBanks (encProd (encProd encBool encBits) encSchnorrForkState))
      (encProd encBits encSchnorrForkState) := by
  have heq : (fun (banks, request, state) => schnorrForkStep banks request state) =
      fun x : SchnorrForkBanks × (Bool × List Bool) × SchnorrForkState =>
        if x.2.1.1 then
          (x.2.2.table.find? (fun entry => entry.point == x.2.1.2)).elim
            ((x.1.answers[x.2.2.count]?).elim
              ([], ⟨x.2.2.table, x.2.2.log, x.2.2.count, x.2.2.used + 1⟩)
              fun c => (c, ⟨⟨x.2.1.2, c, x.2.2.count + 1⟩ :: x.2.2.table, x.2.2.log,
                x.2.2.count + 1, x.2.2.used + 1⟩))
            fun entry => (entry.challenge, ⟨x.2.2.table, x.2.2.log, x.2.2.count, x.2.2.used + 1⟩)
        else
          let tr := x.1.transcripts.getD x.2.2.used ([], [], [])
          (encProd encBits encBits (tr.1, tr.2.2),
            ⟨⟨encProd encBits encBits (x.2.1.2, tr.1), tr.2.1, 0⟩ :: x.2.2.table,
              x.2.1.2 :: x.2.2.log, x.2.2.count, x.2.2.used + 1⟩) := by
    funext ⟨banks, ⟨hash, word⟩, state⟩
    cases hash
    · rfl
    · simp only [schnorrForkStep, ite_true]
      cases state.table.find? (fun entry => entry.point == word) with
      | some entry => rfl
      | none => cases banks.answers[state.count]? <;> rfl
  rw [heq]
  have _ : ComputableInPolyTime
      (fun x : SchnorrForkBanks × (Bool × List Bool) × SchnorrForkState =>
        x.1.answers[x.2.2.count]?)
      (encProd encSchnorrForkBanks (encProd (encProd encBool encBits) encSchnorrForkState))
      (encOption encBits) :=
    ComputableInPolyTime.getElem? (by fun_prop) (by fun_prop)
  realize_ppt

/-! ### The native pass -/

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
    have hmem : (encProd encBits (encProd encBits encBits)
        (transcripts.getD used ([], [], []))).length ≤
        (encList (encProd encBits (encProd encBits encBits)) transcripts).length + 2 := by
      cases hget : transcripts[used]?
      · simp [List.getD_eq_getElem?_getD, hget]
      · simpa [List.getD_eq_getElem?_getD, hget] using
          (length_le_encList_of_mem (encProd encBits (encProd encBits encBits))
            (List.mem_of_getElem? hget)).trans (Nat.le_add_right _ 2)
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
      (schnorrForkRun machine c e keyC keyD) := by
  have _ := computableInPolyTime_schnorrForkStep
  exact (isOraclePPTOn_savedWordReplay machine c e keyC keyD).run_interpret_preprocess
    (resources := fun caller word =>
      40 * ((encSchnorrForkPassInput caller).length + word.length + 1))
    (by fun_prop) (by realize_ppt) (ComputableInPolyTime.const _)
    (fun caller state => ForkInvariant caller.banks state) (fun _ _ => by simp) (by fun_prop)
    fun caller request state hstate result hresult => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
      subst hresult
      obtain ⟨hinv, hreply, hgrowth⟩ :=
        forkInvariant_schnorrForkStep caller.banks request state hstate
      have hbanks : (encSchnorrForkBanks caller.banks).length ≤
          (encSchnorrForkPassInput caller).length := by enc_len [encSchnorrForkPassInput_apply]
      exact ⟨hinv, by omega, by omega⟩

/-! ### The final check -/

variable (F : PrimeOrderGroupFamily)

/-- The encoding of a native forking pass output `(index, challenge, response)`: the `1`-based
query tag in unary, followed by the challenge and response words. -/
abbrev encSchnorrForkPassOutput : ℕ × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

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
  unfold schnorrForkResolve
  realize_ppt

/-- The final check of a native pass is computable in polynomial time. -/
theorem computableInPolyTime_schnorrForkFinish :
    ComputableInPolyTime (fun ((d, pk, answers), out) => F.schnorrForkFinish d pk answers out)
      (encProd (encProd F.encDesc (encProd encBits (encList encBits)))
        (encProd (encProd encBits encBits) encSchnorrForkState))
      encSchnorrForkPassOutput := by
  have hdecode := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have hres := F.computableInPolyTime_schnorrForkResolve
  unfold schnorrForkFinish
  realize_ppt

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
  unfold schnorrForkPass
  realize_ppt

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
private theorem find?_forkNativeTable {m : ℕ}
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

/-- Lift a pure `SchnorrForkState` transition function into a `ProbComp` state handler. -/
abbrev forkNativeHandler
    (nativeStep : Bool × List Bool → SchnorrForkState → List Bool × SchnorrForkState)
    (request : Bool × List Bool) : StateT SchnorrForkState ProbComp (List Bool) :=
  fun state => pure (nativeStep request state)

/-- Shared `IsQueryBounded` induction lifting one-step native-to-typed `SchnorrForkState` agreement
to an entire raw oracle program. -/
private theorem run_forkNativeHandler {m : ℕ} {S α : Type}
    (nativeStep : Bool × List Bool → SchnorrForkState → List Bool × SchnorrForkState)
    (typedRawStep : Bool × List Bool →
      StateT (ForkingReduction.State (List Bool) (BitString m) (List Bool) S)
        (OracleComp (fun _ : List Bool => BitString m)) (List Bool))
    (trs : List S) (answers : List (BitString m)) (default : BitString m)
    (hstep : ∀ (st : ForkingReduction.State (List Bool) (BitString m) (List Bool) S) (used : ℕ),
      st.samples = trs.drop used → used < trs.length → st.count < answers.length →
      ∀ request : Bool × List Bool,
        let ((reply, nextState), queries) := OracleComp.runWithAnswers default
          ((typedRawStep request).run st) (answers.drop st.count)
        nativeStep request (forkNativeState st used) =
          (reply, forkNativeState nextState (used + 1)) ∧
        nextState.samples = trs.drop (used + 1) ∧
        nextState.count = st.count + queries.length ∧ queries.length ≤ 1)
    {program : OracleComp RawWordSpec α} {k : ℕ} (hk : OracleComp.IsQueryBounded program k)
    (st : ForkingReduction.State (List Bool) (BitString m) (List Bool) S) (used : ℕ)
    (hsamples : st.samples = trs.drop used) (hused : used + k ≤ trs.length)
    (hcount : st.count + k ≤ answers.length) :
    let ((out, finalState), queries) := OracleComp.runWithAnswers default
      ((OracleComp.interpret typedRawStep program).run st) (answers.drop st.count)
    ∃ used', ProbComp.eval ((OracleComp.interpret (forkNativeHandler nativeStep)
        program).run (forkNativeState st used)) =
      PMF.pure (out, forkNativeState finalState used') ∧
    finalState.samples = trs.drop used' ∧
    finalState.count = st.count + queries.length ∧ queries.length ≤ k := by
  induction hk generalizing st used with
  | pure a n =>
    exact ⟨used, by simp [ProbComp.eval_pure], hsamples, by simp, by simp⟩
  | liftBind q cont n hcont ih =>
    obtain ⟨hs, hsamples₁, hcount₁, hlen₁⟩ := hstep st used hsamples (by omega) (by omega) q
    generalize hrun₁ : OracleComp.runWithAnswers default ((typedRawStep q).run st)
      (answers.drop st.count) = run₁ at hs hsamples₁ hcount₁ hlen₁
    obtain ⟨⟨reply, st₁⟩, queries₁⟩ := run₁
    dsimp only at hs hsamples₁ hcount₁ hlen₁
    obtain ⟨used', heval, hsamples', hcount', hlen'⟩ := ih reply st₁ (used + 1) hsamples₁
      (by omega) (by omega)
    refine ⟨used', ?_, ?_, ?_, ?_⟩
    · have hq : (forkNativeHandler nativeStep q).run (forkNativeState st used) =
          pure (reply, forkNativeState st₁ (used + 1)) :=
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

private theorem typedRawStep_false (word : List Bool) :
    schnorrTypedRawStep (m := m) (false, word) =
      encProd encBits encBits <$>
        ForkingReduction.handler (FiatShamir.signer (encProd encBits encBits)) (Sum.inl word) := by
  simp only [schnorrTypedRawStep, wordQuery, interp_norm]

private theorem typedRawStep_true (word : List Bool) :
    schnorrTypedRawStep (m := m) (true, word) =
      List.ofFn <$>
        ForkingReduction.handler (FiatShamir.signer (encProd encBits encBits)) (Sum.inr word) := by
  simp only [schnorrTypedRawStep, wordQuery, interp_norm]
  rfl

/-- **One raw call.** While a transcript and an answer remain, the native step returns the typed
reduction's reply and moves to the native view of its next state, consuming one transcript and at
most one answer. -/
private theorem schnorrForkStep_nativeState (trs : List (List Bool × BitString m × List Bool))
    (answers : List (BitString m)) (default : BitString m) (st : SchnorrTypedState m) (used : ℕ)
    (hsamples : st.samples = trs.drop used) (hused : used < trs.length)
    (hcount : st.count < answers.length) (request : Bool × List Bool) :
    let run := runWithAnswers default ((schnorrTypedRawStep request).run st) (answers.drop st.count)
    schnorrForkStep ⟨trs.map transcriptWords, answers.map List.ofFn⟩ request
        (forkNativeState st used) =
      (run.1.1, forkNativeState run.1.2 (used + 1)) ∧ run.1.2.samples = trs.drop (used + 1) ∧
      run.1.2.count = st.count + run.2.length ∧ run.2.length ≤ 1 := by
  obtain ⟨false | true, word⟩ := request
  · rw [typedRawStep_false, StateT.run_map, OracleComp.runWithAnswers_map]
    simp only [ForkingReduction.handler, StateT.run, runWithAnswers_pure, hsamples,
      List.headD_eq_head?_getD, List.head?_drop, List.tail_drop, FiatShamir.signer,
      ForkingReduction.State.record, schnorrForkStep, Bool.false_eq_true, ite_false,
      forkNativeState, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hused, Option.map_some, Option.getD_some, transcriptWords,
      List.map_cons, forkNativeEntry, forkPositionTag, List.length_nil, Nat.add_zero, Nat.zero_le,
      and_self]
  · rw [typedRawStep_true]
    exact schnorrForkStep_hash_nativeState _ (trs.map transcriptWords) trs answers default st used
      hsamples hcount word

/-- The native pass's handler for the forger's raw calls. -/
abbrev schnorrForkHandler (banks : SchnorrForkBanks) (request : Bool × List Bool) :
    StateT SchnorrForkState ProbComp (List Bool) :=
  fun state => pure (schnorrForkStep banks request state)

/-- The raw program of a guarded saved-coin replay. -/
private abbrev rawReplay {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (input : ℕ × List Bool × List Bool) : OracleComp RawWordSpec (List Bool × List Bool) :=
  savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
    c e keyC keyD input

/-- The typed reduction runs the decoded saved-coin forger through `typedRawStep`. -/
private theorem run_interpret_handler_forge {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ) (d : F.Desc)
    (y : F.Carrier d) (coins : List Bool) (st : SchnorrTypedState m) :
    (interpret (ForkingReduction.handler (FiatShamir.signer (Z := List Bool)
        (encProd encBits encBits)))
      ((F.schnorrDecodedForger d (savedCoinForger machine (encBitString m)
        c e keyC keyD n)).forge y coins)).run st =
      Prod.map (Prod.map id (Decoder.bits.pair Decoder.bits).decode) id <$>
        (interpret schnorrTypedRawStep
          (rawReplay machine c e keyC keyD (n, F.encode d y, coins))).run st := by
  simp only [schnorrDecodedForger, savedCoinForger, rawReplay]
  rw [savedWordReplay_eq_interpret, interpret_interpret, interpret_map, interpret_interpret,
    StateT.run_map]
  rfl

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

/-- The code of a valid named index, as the native final check computes it. -/
theorem forkIndexCode_validIndex (q count j : ℕ) (won : Bool) :
    forkIndexCode (OracleComp.validIndex q count (if won = true then some j else none)) =
      if (won && decide (0 < j + 1) && decide (j + 1 ≤ q) && decide (j + 1 ≤ count)) = true
      then j + 1 else 0 := by
  cases won
  · simp [OracleComp.validIndex, forkIndexCode]
  · by_cases h : j < q ∧ j < count <;>
      simp [OracleComp.validIndex, forkIndexCode, h]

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
        List.ofFn outcome.challenge, outcome.response) := by
  simp only [forkResolve, forkNativeState, find?_forkNativeTable]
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
        (ForkingReduction.program σ κ typedProg) trs answers)) := by
  let st₀ : ForkingReduction.State (List Bool) (BitString m) (List Bool) S := ⟨[], [], 0, trs⟩
  obtain ⟨used, heval, -, hcount, hlen⟩ := run_forkNativeHandler nativeStep typedRawStep trs
    (List.ofFn answers) default hstep hR st₀ 0 (by simp [st₀]) (by simpa using htrs) (by simp [st₀])
  generalize hrun : OracleComp.runWithAnswers default
    ((OracleComp.interpret typedRawStep rawProg).run st₀)
    ((List.ofFn answers).drop st₀.count) = run at heval hcount hlen
  obtain ⟨⟨⟨msg, sig⟩, st⟩, queries⟩ := run
  simp only [st₀, List.drop_zero, Nat.zero_add] at heval hcount hlen hrun
  have hlt : st.count < (List.ofFn answers).length := by
    rw [List.length_ofFn]
    omega
  rw [ProbComp.eval_map,
    show (⟨[], [], 0, 0⟩ : SchnorrForkState) = forkNativeState st₀ 0 from rfl, heval, PMF.pure_map]
  simp only [OracleComp.forkingAlgorithm, ForkingReduction.program, OracleComp.runWithAnswers_bind,
    hforge, OracleComp.runWithAnswers_map, hrun, hfinish msg sig st used queries hcount hlt,
    Prod.map, id, OracleComp.forkNamedPosition, OracleComp.runWithAnswersOutput, forkRunWords]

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
        (y, coins, trs) answers)) :=
  eval_forkPass_of_raw
    (FiatShamir.signer (Z := List Bool) (encProd encBits encBits))
    (FiatShamir.check (encProd encBits encBits) (F.schnorrWordSigma d m) y)
    (Decoder.bits.pair Decoder.bits).decode
    (schnorrForkStep ⟨trs.map transcriptWords, (List.ofFn answers).map List.ofFn⟩)
    schnorrTypedRawStep (F.schnorrForkFinish d (F.encode d y) ((List.ofFn answers).map List.ofFn))
    trs htrs answers default rawProg hR
    (schnorrForkStep_nativeState trs (List.ofFn answers) default)
    (A.forge y coins) hforge fun msg sig st used queries hcount hlt => by
      rcases htz : (Decoder.bits.pair Decoder.bits).decode sig with ⟨t, z⟩
      have hfin := forkResolve_nativeState
        (FiatShamir.check (encProd encBits encBits) (F.schnorrWordSigma d m) y)
        (List.ofFn answers) default msg t z
        (fun ch => F.encodeSchnorrVerify d (F.encode d y) t ch z)
        (!st.log.contains msg) st used (fun _ => rfl)
        (Bool.eq_iff_iff.mpr (by simp [FiatShamir.check])) queries hcount hlt
      rw [List.length_ofFn] at hfin
      simp only [schnorrForkFinish, htz, FiatShamir.check, forkNativeState] at hfin ⊢
      exact hfin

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
  simpa only [schnorrForkPass, schnorrForkRun, interpret_sumHandler_savedWordReplay] using
    eval_schnorrForkPass_of_raw F d y
      (F.schnorrDecodedForger d (savedCoinForger machine (encBitString m) c e keyC keyD n))
      coins trs htrs answers default
      (rawReplay machine c e keyC keyD (n, F.encode d y, coins)) hR
      (run_interpret_handler_forge F machine c e keyC keyD n d y coins)


end Cslib.Crypto.PrimeOrderGroupFamily
