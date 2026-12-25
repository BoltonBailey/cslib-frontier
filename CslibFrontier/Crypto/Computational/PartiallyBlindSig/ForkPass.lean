/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PartiallyBlindSig.Scheme
public import CslibFrontier.Crypto.Computational.SchnorrSignature.ForkPass
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Native forking pass for Abe–Okamoto partially blind signatures

This module realizes one native strict-PPT pass of `FiatShamir.forkingProgram` for the static-info
Abe–Okamoto scheme (`pbsWordROMScheme`) over a `PrimeOrderGroupFamily` `F`.

1. **Transcripts, banks, and sampler**: `pbsSampledTranscript` samples simulated transcripts
   `(cm, tag, challenge, signature)` in strict PPT using `F.pbsSampleSignerCoins` and
   `BitString.sampleList`, within `3 / 2 ^ n` statistical distance of `pbsWordSimulate`.
2. **Native forking pass (`pbsForkPass`)**: replays any guarded saved-coin machine
   `savedWordReplay`, programming simulated signing queries at `encPbsHashInput (cm, tag, msg)`
   and delegating random-oracle queries to `forkHashStep` via `wordForkStep` on
   `SchnorrForkState`, certified strict PPT via `isPPTOn_wordForkPass`.
3. **Agreement (`eval_pbsForkPass`)**: proves exact distributional agreement with `forkRunWords` of
   `OracleComp.forkingAlgorithm` on `FiatShamir.forkingProgram (F.pbsHashPointEmbedding d)
   (F.pbsWordSigma d hm) (F.pbsDecodedForger d A)`.

## Main definitions

* `PbsForkTranscript`, `encPbsForkTranscript`, `PbsForkBanks`, `encPbsForkBanks`,
  `PbsForkPassInput`, `encPbsForkPassInput`: transcript, bank, and pass-input records with
  `enc_structure` encodings (reusing `SchnorrForkEntry` and `SchnorrForkState` from
  `SchnorrSignature.ForkPass`).
* `pbsTranscriptWords`, `pbsSampledTranscript`, `pbsSampledSimulate`, `pbsForkStep`,
  `pbsForkRun`, `pbsForkFinish`, `pbsForkPass`: simulated-transcript sampler and single native
  strict-PPT forking pass (mirroring `SchnorrSignature.ForkPass`).

## Main results

* `isPPTOn_pbsSampledTranscript`, `closeTo_simulateConversation_pbsSampledSimulate`,
  `eval_pbsSampledTranscript`: strict-PPT and distributional correctness of transcript sampling.
* `isPPTOn_pbsForkPass`, `eval_pbsForkPass`: uniform strict-PPT certificate and exact
  distributional agreement between `pbsForkPass` and `forkRunWords`.

## References

* Masayuki Abe and Tatsuaki Okamoto, *Provably Secure Partially Blind Signatures*, CRYPTO 2000.
* Mihir Bellare and Gregory Neven, *Multi-signatures in the plain public-key model and a
  general forking lemma*, CCS 2006.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.PartiallyBlindSig
  Protocols.SigmaProtocol Protocols.ROMSignature
open scoped ENNReal NNReal

instance {G : Type*} [Nonempty G] : Nonempty (CommitPair G) :=
  ⟨⟨Classical.arbitrary G, Classical.arbitrary G⟩⟩

/-- Encoded simulated transcript `(cm, tag, challenge, signature)` for one signing call. -/
structure PbsForkTranscript where
  /-- Reconstructed commitment pair word `(a', b')`. -/
  cm : PbsCommitPairWord
  /-- Encoded public tag word `z`. -/
  tag : List Bool
  /-- Challenge bit-string word. -/
  challenge : List Bool
  /-- Encoded unblinded signature word. -/
  signature : List Bool
  deriving DecidableEq, Inhabited

/-- Framed encoding of `PbsForkTranscript`. -/
enc_structure encPbsForkTranscript : PbsForkTranscript where
  cm : encPbsCommitPairWord, tag : encBits, challenge : encBits, signature : encBits

/-- Presampled simulated transcripts and challenge answers for one pass. -/
structure PbsForkBanks where
  /-- Simulated transcripts, one consumed per oracle call. -/
  transcripts : List PbsForkTranscript
  /-- Challenge words, one consumed per fresh random-oracle query. -/
  answers : List (List Bool)

/-- Framed encoding of `PbsForkBanks`. -/
enc_structure encPbsForkBanks : PbsForkBanks where
  transcripts : (encList encPbsForkTranscript), answers : (encList encBits)

/-- Input of one native forking pass. -/
structure PbsForkPassInput where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Encoded `(pk, z)` pair word passed to the forger. -/
  publicKey : List Bool
  /-- Guarded saved coin tape of the forger. -/
  tape : List Bool
  /-- Presampled transcript and answer banks. -/
  banks : PbsForkBanks

/-- Framed encoding of `PbsForkPassInput`. -/
enc_structure encPbsForkPassInput : PbsForkPassInput where
  secParam : encUnary, publicKey : encBits, tape : encBits, banks : encPbsForkBanks

/-! ### Simulated transcripts -/

/-- Canonical word encoding of a typed `pbsWordSigma` transcript. -/
@[expose] def pbsTranscriptWords (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ} :
    ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord) →
      PbsForkTranscript
  | ((z, cm), chal, sig) =>
    ⟨F.toPbsCommitPairWord d cm, F.encode d z, List.ofFn chal, encPbsSignatureWord sig⟩

/-- Strict-PPT sampler of simulated `PbsForkTranscript` on public `(pk, z)` word pair. -/
@[expose] noncomputable def pbsSampledTranscript (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (pkz : List Bool) (w : ℕ) : ProbComp PbsForkTranscript := do
  let sc ← F.pbsSampleSignerCoins n d
  let eps ← BitString.sampleList w
  let (pk, z) := (Decoder.bits.pair Decoder.bits).decode pkz
  let q := F.order d
  let delta := ((ofBits eps + (q - ofBits sc.s % q)) % q).bits
  let sigW : PbsSignatureWord := ⟨sc.u, sc.s, sc.d, delta⟩
  return ⟨F.pbsReconCommitWord d pk z sigW, z, eps, encPbsSignatureWord sigW⟩

/-- `pbsSampledTranscript` is uniform strict PPT. -/
theorem isPPTOn_pbsSampledTranscript (F : PrimeOrderGroupFamily) :
    IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encBits encUnary))) encPbsForkTranscript
      (fun p => pbsSampledTranscript F p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have _ := F.isPPTOn_pbsSampleSignerCoins
  realize_ppt [pbsSampledTranscript]

/-- Typed simulator law induced by `pbsSampleSignerCoins`. -/
@[expose] noncomputable def pbsSampledSimulate (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {m : ℕ} (hm : 2 ^ m ≤ F.order d) (y : F.Carrier d × F.Carrier d) (eps : BitString m) :
    PMF ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) :=
  (ProbComp.eval (F.pbsSampleSignerCoins n d)).map fun scW =>
    let sc := F.decodePbsSignerCoins d scW
    let delta := F.challengeEmbedding d hm eps - sc.s
    let sig : Protocols.PartiallyBlindSig.Signature (F.order d) := ⟨sc.u, sc.s, sc.d, delta⟩
    ((y.2, reconCommit (F.generator d) y.1 y.2 sig), F.toPbsSignatureWord d sig)

/-- `pbsSampledSimulate` conversations stay within `3 / 2 ^ n` of `pbsWordSimulate`. -/
theorem closeTo_simulateConversation_pbsSampledSimulate (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) (y : F.Carrier d × F.Carrier d) :
    CloseTo (simulateConversation (F.pbsWordSimulate d hm) y)
      (simulateConversation (pbsSampledSimulate F n d hm) y) (3 / 2 ^ n : ℝ≥0) := by
  unfold simulateConversation
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine CloseTo.bind_right _ fun eps _ => CloseTo.bind_left ?_ _
  let f : PbsSignerCoinsWord → (F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord :=
    fun scW =>
      let sc := F.decodePbsSignerCoins d scW
      let delta := F.challengeEmbedding d hm eps - sc.s
      let sig : Protocols.PartiallyBlindSig.Signature (F.order d) := ⟨sc.u, sc.s, sc.d, delta⟩
      ((y.2, reconCommit (F.generator d) y.1 y.2 sig), F.toPbsSignatureWord d sig)
  have h := (F.closeTo_pbsSampleSignerCoins n d).map f
  simpa only [pbsWordSimulate, pbsSampledSimulate, f, PMF.map_comp, Function.comp_def,
    decodePbsSignerCoins_toWord] using h

private theorem toPbsSignatureWord_mem_pbsSampleSignerCoins (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) (c : BitString m)
    {scW : PbsSignerCoinsWord}
    (hsc : scW ∈ (ProbComp.eval (F.pbsSampleSignerCoins n d)).support) :
    F.toPbsSignatureWord d
      ⟨(F.decodePbsSignerCoins d scW).u, (F.decodePbsSignerCoins d scW).s,
        (F.decodePbsSignerCoins d scW).d,
        F.challengeEmbedding d hm c - (F.decodePbsSignerCoins d scW).s⟩ =
      ⟨scW.u, scW.s, scW.d,
        ((ofBits (List.ofFn c) + (F.order d - ofBits scW.s % F.order d)) %
          F.order d).bits⟩ := by
  supp_cases hsc [pbsSampleSignerCoins] with ⟨u, -, s, -, dv, -, rfl⟩
  have hsub : ((F.challengeEmbedding d hm c - (s : ZMod (F.order d))).val).bits =
      ((ofBits (List.ofFn c) + (F.order d - s % F.order d)) % F.order d).bits := by
    have hmod : (ofBits (List.ofFn c) + (F.order d - s % F.order d)) % F.order d =
        (F.challengeEmbedding d hm c - (s : ZMod (F.order d))).val := by
      rw [← ZMod.val_natCast (n := F.order d), Nat.cast_add,
        ZMod.natCast_sub_mod_eq_neg, ← sub_eq_add_neg]
      rfl
    exact congrArg Nat.bits hmod.symm
  ext <;> simp [toPbsSignatureWord, decodePbsSignerCoins, encScalar, encNat_apply,
    ZMod.val_natCast, ofBits_bits, hsub]

/-- Canonical `pbsSampledTranscript` matches `pbsTranscriptWords` of simulated conversations. -/
theorem eval_pbsSampledTranscript (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {m : ℕ}
    (hm : 2 ^ m ≤ F.order d) (y : F.Carrier d × F.Carrier d) :
    ProbComp.eval (pbsSampledTranscript F n d
        (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) m) =
      (simulateConversation (pbsSampledSimulate F n d hm) y).map (pbsTranscriptWords F d) := by
  have heps : ProbComp.eval (BitString.sampleList m) =
      (PMF.uniformOfFintype (BitString m)).map List.ofFn :=
    BitString.eval_sampleList m
  have hlhs : ProbComp.eval (pbsSampledTranscript F n d
        (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) m) =
      (ProbComp.eval (F.pbsSampleSignerCoins n d)).bind fun scW =>
        (PMF.uniformOfFintype (BitString m)).map fun c =>
          let delta := ((ofBits (List.ofFn c) + (F.order d - ofBits scW.s % F.order d)) %
            F.order d).bits
          let sigW : PbsSignatureWord := ⟨scW.u, scW.s, scW.d, delta⟩
          (⟨F.pbsReconCommitWord d (F.encode d y.1) (F.encode d y.2) sigW, F.encode d y.2,
            List.ofFn c, encPbsSignatureWord sigW⟩ : PbsForkTranscript) := by
    simp only [pbsSampledTranscript, encPbsKeyPairWord, Decoder.decode_enc, ProbComp.eval_bind,
      ProbComp.eval_pure, heps, PMF.bind_map, Function.comp_def]
    congr 1 with scW
  have hrhs : (simulateConversation (pbsSampledSimulate F n d hm) y).map
        (pbsTranscriptWords F d) =
      (ProbComp.eval (F.pbsSampleSignerCoins n d)).bind fun scW =>
        (PMF.uniformOfFintype (BitString m)).map fun c =>
          let sc := F.decodePbsSignerCoins d scW
          let delta := F.challengeEmbedding d hm c - sc.s
          let sig : Protocols.PartiallyBlindSig.Signature (F.order d) :=
            ⟨sc.u, sc.s, sc.d, delta⟩
          (⟨F.toPbsCommitPairWord d (reconCommit (F.generator d) y.1 y.2 sig), F.encode d y.2,
            List.ofFn c,
            encPbsSignatureWord (F.toPbsSignatureWord d sig)⟩ : PbsForkTranscript) := by
    unfold simulateConversation pbsSampledSimulate
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind, PMF.bind_map,
      PMF.pure_map, Function.comp_def]
    exact PMF.bind_comm _ _ _
  rw [hlhs, hrhs]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun scW hscW => ?_
  congr 1 with c
  have hsig := toPbsSignatureWord_mem_pbsSampleSignerCoins F n d hm c hscW
  dsimp only
  rw [F.pbsReconCommitWord_encode d y.1 y.2, ← hsig, F.decodePbsSignature_toWord]

/-! ### Native step and run -/

/-- One step of the native forking pass. Signing calls program
`encPbsHashInput (tr.cm, tr.tag, msg)` with `tr.challenge`, log `msg`, and return `tr.signature`.
Hash calls delegate to `forkHashStep`. Every call increments `used`. -/
@[expose] def pbsForkStep (banks : PbsForkBanks) (request : Bool × List Bool)
    (state : SchnorrForkState) : List Bool × SchnorrForkState :=
  wordForkStep banks.answers banks.transcripts default
    (fun word tr => (tr.signature, encPbsHashInput (tr.cm, tr.tag, word), tr.challenge))
    request state

/-- Computability of `pbsForkStep` in polynomial time. -/
theorem computableInPolyTime_pbsForkStep :
    ComputableInPolyTime
      (fun (banks, request, state) => pbsForkStep banks request state)
      (encProd encPbsForkBanks (encProd (encProd encBool encBits) encSchnorrForkState))
      (encProd encBits encSchnorrForkState) :=
  computableInPolyTime_wordForkStep encPbsForkTranscript (fun b : PbsForkBanks => b.answers)
    (fun b : PbsForkBanks => b.transcripts) default
    (fun _ word tr => (tr.signature, encPbsHashInput (tr.cm, tr.tag, word), tr.challenge))
    (by fun_prop) (by fun_prop) (by realize_ppt)

/-- Run the guarded saved-coin replay against `pbsForkStep` from the empty state. -/
@[expose] noncomputable def pbsForkRun {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (input : PbsForkPassInput) : ProbComp ((List Bool × List Bool) × SchnorrForkState) :=
  wordForkRun machine c e keyC keyD (pbsForkStep input.banks)
    (input.secParam, input.publicKey, input.tape)

/-- Table-challenge length invariant maintained by `pbsForkStep`. -/
@[expose] def PbsForkInvariant (banks : PbsForkBanks) (state : SchnorrForkState) : Prop :=
  ∀ entry ∈ state.table, entry.challenge.length ≤ (encPbsForkBanks banks).length

/-- Step invariant and encoded state growth bound for `pbsForkStep`. -/
theorem forkInvariant_pbsForkStep (banks : PbsForkBanks) (request : Bool × List Bool)
    (state : SchnorrForkState) (h : PbsForkInvariant banks state) :
    PbsForkInvariant banks (pbsForkStep banks request state).2 ∧
      (pbsForkStep banks request state).1.length ≤
        2 * (encPbsForkBanks banks).length + 1 ∧
      (encSchnorrForkState (pbsForkStep banks request state).2).length ≤
        (encSchnorrForkState state).length +
          60 * ((encPbsForkBanks banks).length + request.2.length + 1) := by
  obtain ⟨transcripts, answers⟩ := banks
  obtain ⟨hash, word⟩ := request
  cases hash with
  | true =>
    have hbanks : (encList encBits answers).length ≤
        (encPbsForkBanks ⟨transcripts, answers⟩).length := by
      enc_len [encPbsForkBanks_apply]
    obtain ⟨h1, h2, h3⟩ := forkTableBounded_schnorrForkStep_hash [] answers hbanks word state h
    exact ⟨h1, h2, by
      simp only [pbsForkStep, schnorrForkStep, wordForkStep, forkHashStep, ite_true] at h3 ⊢
      omega⟩
  | false =>
    obtain ⟨table, log, count, used⟩ := state
    have hbanks : (encList encPbsForkTranscript transcripts).length ≤
        (encPbsForkBanks ⟨transcripts, answers⟩).length := by
      enc_len [encPbsForkBanks_apply]
    simp only [pbsForkStep, wordForkStep, Bool.false_eq_true, ite_false,
      List.getD_eq_getElem?_getD]
    cases hget : transcripts[used]? with
    | none =>
      simp only [Option.getD_none,
        show (default : PbsForkTranscript) = ⟨⟨[], []⟩, [], [], []⟩ from rfl]
      refine ⟨fun entry hentry => ?_, by simp, ?_⟩
      · rcases List.mem_cons.mp hentry with rfl | hentry
        · simp
        · exact h entry hentry
      · enc_len [encSchnorrForkState_apply, encSchnorrForkEntry_apply, encPbsCommitPairWord_apply]
    | some tr =>
      have hmem := length_le_encList_of_mem encPbsForkTranscript (List.mem_of_getElem? hget)
      simp only [Option.getD_some]
      obtain ⟨cm, tag, ch, sig⟩ := tr
      refine ⟨fun entry hentry => ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hentry with rfl | hentry
        · enc_len [encPbsForkTranscript_apply] at hmem ⊢
        · exact h entry hentry
      · enc_len [encPbsForkTranscript_apply] at hmem ⊢
      · enc_len [encSchnorrForkState_apply, encSchnorrForkEntry_apply, encPbsForkTranscript_apply,
          encPbsCommitPairWord_apply] at hmem ⊢

/-! ### Final check and native pass -/

/-- Final check of one Abe–Okamoto native forking pass: decode the output pair, reconstruct the
commitment and hash point, look up or draw the challenge, verify the signature on a fresh message,
and return the fork index code (`0` on failure), challenge, and signature word. -/
@[expose] def pbsForkFinish (F : PrimeOrderGroupFamily) (d : F.Desc) (pkz : List Bool)
    (answers : List (List Bool)) (out : (List Bool × List Bool) × SchnorrForkState) :
    ℕ × List Bool × PbsSignatureWord :=
  let ((msg, rawSig), state) := out
  let (pk, z) := (Decoder.bits.pair Decoder.bits).decode pkz
  let sigW := decodeCanonicalPbsSignatureWord rawSig
  let cmW := F.pbsReconCommitWord d pk z sigW
  let point := encPbsHashInput (cmW, z, msg)
  let (challenge, tag, queries) :=
    (state.table.find? (fun entry => entry.point == point)).elim
      (answers.getD state.count [], state.count + 1, state.count + 1)
      fun entry => (entry.challenge, entry.tag, state.count)
  let won := F.pbsVerifyWord d sigW challenge && !state.log.contains msg
  (if won && 0 < tag && tag ≤ answers.length && tag ≤ queries then tag else 0,
    challenge, sigW)

/-- One native pass of the Abe–Okamoto forking reduction. -/
@[expose] noncomputable def pbsForkPass (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (d : F.Desc) (input : PbsForkPassInput) : ProbComp (ℕ × List Bool × PbsSignatureWord) :=
  pbsForkFinish F d input.publicKey input.banks.answers <$>
    pbsForkRun machine c e keyC keyD input

/-- `pbsForkPass` is uniform strict PPT. -/
theorem isPPTOn_pbsForkPass (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn (encProd F.encDesc encPbsForkPassInput)
      (encProd encUnary (encProd encBits encPbsSignatureWord))
      (fun (d, input) => pbsForkPass F machine c e keyC keyD d input) :=
  (isPPTOn_wordForkPass encPbsForkTranscript machine c e keyC keyD
    (fun x : F.Desc × PbsForkPassInput => (x.2.secParam, x.2.publicKey, x.2.tape))
    (fun x => x.2.banks.answers) (fun x => x.2.banks.transcripts) default
    (fun _ word tr => (tr.signature, encPbsHashInput (tr.cm, tr.tag, word), tr.challenge))
    (fun x => pbsForkFinish F x.1 x.2.publicKey x.2.banks.answers)
    (by fun_prop) (by fun_prop) (by fun_prop) (by realize_ppt)
    (by realize_ppt [pbsForkFinish])).congr fun _ => rfl

/-! ### Agreement with the typed forking program -/

/-- Every call to `pbsForkStep` advances the step counter `used` by `1`. -/
theorem pbsForkStep_used (banks : PbsForkBanks) (req : Bool × List Bool)
    (st : SchnorrForkState) :
    (pbsForkStep banks req st).2.used = st.used + 1 :=
  wordForkStep_used _ _ _ _ req st

/-- Typed forking state for `pbsWordSigma` and `pbsHashPointEmbedding`. -/
abbrev PbsTypedState (F : PrimeOrderGroupFamily) (m : ℕ) (d : F.Desc) :=
  ForkingReduction.State (List Bool) (BitString m) (List Bool)
    ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord)

/-- Adapter executing raw `RawWordSpec` channel calls against `ForkingReduction.handler`. -/
@[expose] noncomputable def pbsTypedRawStep {m : ℕ} (F : PrimeOrderGroupFamily) (d : F.Desc)
    (request : Bool × List Bool) :
    StateT (PbsTypedState F m d) (OracleComp (fun _ : List Bool => BitString m)) (List Bool) :=
  OracleComp.interpret
    (ForkingReduction.handler (FiatShamir.signer (F.pbsHashPointEmbedding d)))
    (OracleComp.interpret (OracleComp.sumHandler
      (fun msg => (fun s : (F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord =>
          encPbsSignatureWord s.2) <$>
        OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
          ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (BitString m))
          (Sum.inl msg))
      (fun word => OracleComp.query (spec := ForgerSpec (List Bool) (List Bool)
          ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (BitString m))
          (Sum.inr word)))
      (wordQuery (encBitString m) request.1 request.2))

/-- Stateful native handler wrapping `pbsForkStep` for `OracleComp.interpret`. -/
noncomputable abbrev pbsForkHandler (banks : PbsForkBanks) (request : Bool × List Bool) :
    StateT SchnorrForkState ProbComp (List Bool) :=
  forkNativeHandler (pbsForkStep banks) request

/-- Generic native-to-typed forking pass agreement for any query-bounded raw program `rawProg`
whose typed-handler execution matches `A.forge y coins` modulo the signature word decoder. -/
theorem eval_pbsForkPass_of_raw (F : PrimeOrderGroupFamily) {m B : ℕ} (d : F.Desc)
    (hm : 2 ^ m ≤ F.order d)
    (A : Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) (BitString m))
    (y : F.Carrier d × F.Carrier d) (coins : A.Coins)
    (trs : List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord))
    (htrs : B ≤ trs.length)
    (answers : Fin (B + 1) → BitString m) (default : BitString m)
    (rawProg : OracleComp RawWordSpec (List Bool × List Bool))
    (hR : OracleComp.IsQueryBounded rawProg B)
    (hforge : ∀ st : PbsTypedState F m d,
      (OracleComp.interpret
          (ForkingReduction.handler (FiatShamir.signer (F.pbsHashPointEmbedding d)))
          (A.forge y coins)).run st =
        Prod.map (Prod.map id (fun rawSig =>
          let sigW := decodeCanonicalPbsSignatureWord rawSig
          ((y.2, reconCommit (F.generator d) y.1 y.2 (F.decodePbsSignature d sigW)), sigW))) id <$>
          (OracleComp.interpret (pbsTypedRawStep F d) rawProg).run st) :
    ProbComp.eval (pbsForkFinish F d (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2))
        ((List.ofFn answers).map List.ofFn) <$>
        (OracleComp.interpret (pbsForkHandler
            ⟨trs.map (pbsTranscriptWords F d), (List.ofFn answers).map List.ofFn⟩)
          rawProg).run ⟨[], [], 0, 0⟩) =
      PMF.pure (forkRunWords (OracleComp.forkingAlgorithm default (B + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) A)
        (y, coins, trs) answers)) :=
  eval_wordForkPass_of_raw
    (FiatShamir.signer (F.pbsHashPointEmbedding d))
    (FiatShamir.check (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) y)
    (fun s : (F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord => encPbsSignatureWord s.2)
    (fun rawSig =>
      let sigW := decodeCanonicalPbsSignatureWord rawSig
      ((y.2, reconCommit (F.generator d) y.1 y.2 (F.decodePbsSignature d sigW)), sigW))
    (pbsTranscriptWords F d) Inhabited.default
    (fun word tr => (tr.signature, encPbsHashInput (tr.cm, tr.tag, word), tr.challenge))
    (fun _ rawSig ch => F.pbsVerifyWord d (decodeCanonicalPbsSignatureWord rawSig) ch)
    (fun msg _ st => !st.log.contains msg)
    (pbsForkFinish F d (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2))
      ((List.ofFn answers).map List.ofFn))
    trs htrs answers default rawProg hR
    (fun ⟨⟨z, cm⟩, ch, sigW⟩ _ word =>
      ⟨((z, cm), sigW), F.pbsHashPointEmbedding d (word, (z, cm)), ch, rfl, rfl⟩)
    (A.forge y coins) (hforge ⟨[], [], 0, trs⟩)
    (fun msg rawSig st used => by
      simp only [pbsForkFinish, forkResolveWith, forkLookupChallenge, encPbsKeyPairWord,
        Decoder.decode_enc, F.pbsReconCommitWord_encode, FiatShamir.check, pbsHashPointEmbedding]
      rfl)
    (fun msg rawSig ch => by
      have hce : F.challengeEmbedding d hm ch = (ofBits (List.ofFn ch) : ZMod (F.order d)) := rfl
      rw [Bool.eq_iff_iff, F.pbsVerifyWord_eq_true_iff]
      simp only [FiatShamir.check, pbsWordSigma, Bool.and_eq_true, decide_eq_true_eq, true_and,
        hce])
    (fun msg _ _ _ => Bool.eq_iff_iff.mpr (by simp [FiatShamir.check, forkNativeState]))

/-- One native pass of `pbsForkPass` agrees exactly with `forkRunWords` of
`OracleComp.forkingAlgorithm` on `FiatShamir.forkingProgram` for `pbsWordSigma` and
`pbsDecodedForger`. -/
theorem eval_pbsForkPass (F : PrimeOrderGroupFamily) {m k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (d : F.Desc) (hm : 2 ^ m ≤ F.order d) (y : F.Carrier d × F.Carrier d) (coins : List Bool)
    (trs : List ((F.Carrier d × CommitPair (F.Carrier d)) × BitString m × PbsSignatureWord))
    (htrs : savedCoinBudget c e keyC keyD n ≤ trs.length)
    (answers : Fin (savedCoinBudget c e keyC keyD n + 1) → BitString m) (default : BitString m) :
    ProbComp.eval (pbsForkPass F machine c e keyC keyD d
        ⟨n, encPbsKeyPairWord (F.encode d y.1, F.encode d y.2), coins,
          ⟨trs.map (pbsTranscriptWords F d), (List.ofFn answers).map List.ofFn⟩⟩) =
      PMF.pure (forkRunWords (OracleComp.forkingAlgorithm default
        (savedCoinBudget c e keyC keyD n + 1)
        (FiatShamir.forkingProgram (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm)
          (F.pbsDecodedForger d (savedCoinForger machine (encBitString m)
            c e keyC keyD n))) (y, coins, trs) answers)) := by
  let pkz := encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)
  have hR := isQueryBounded_savedWordReplay machine
    (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
    (fun _ _ => OracleComp.IsCostBounded.query _) c e keyC keyD n pkz coins
  simpa only [pbsForkPass, pbsForkRun, wordForkRun, interpret_sumHandler_savedWordReplay] using
    eval_pbsForkPass_of_raw F d hm
      (F.pbsDecodedForger d (savedCoinForger machine (encBitString m) c e keyC keyD n))
      y coins trs htrs answers default
      (savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
        c e keyC keyD (n, pkz, coins)) hR
      (run_interpret_wordTypedRawStep_savedWordReplay
        (ForkingReduction.handler (FiatShamir.signer (F.pbsHashPointEmbedding d)))
        (fun s : (F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord =>
          encPbsSignatureWord s.2)
        (fun rawSig =>
          let sigW := decodeCanonicalPbsSignatureWord rawSig
          ((y.2, reconCommit (F.generator d) y.1 y.2 (F.decodePbsSignature d sigW)), sigW))
        machine c e keyC keyD n pkz coins)

end Cslib.Crypto.PrimeOrderGroupFamily
