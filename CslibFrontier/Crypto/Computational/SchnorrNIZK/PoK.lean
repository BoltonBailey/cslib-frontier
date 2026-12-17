/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SchnorrSignature.ForkPass
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamirNIZK
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.SingleOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Crypto.Computational.SchnorrSignature.Security
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Schnorr NIZK Proof of Knowledge in the Random Oracle Model

This module certifies the plain random-oracle Fiat–Shamir NIZK extractor
`Cslib.Crypto.Protocols.SigmaProtocol.fiatShamirNIZKExtract` (`FiatShamirNIZK.lean`) at the
bit-encoded Schnorr instance over `PrimeOrderGroupFamily`, bridging to a native uniform strict-PPT
forking adversary `schnorrNIZKPokForkingAdversary`.

Because the plain proof-of-knowledge experiment (`FiatShamirNIZK.plainSigner`) makes no proving
queries, the native adversary needs no simulated transcripts and reuses the guarded saved-coin pass
`schnorrForkRun` and final resolver `schnorrForkResolve` (`SchnorrSignature.ForkPass`) together
with `schnorrForkOutput` and `eval_schnorrTwoPassFork_of_pass` (`SchnorrSignature.Security`).
Arbitrary query bitstrings `w : List Bool` from a native prover
`ℕ → List Bool → FunctionOracleComp Unit (List Bool × List Bool)` are embedded injectively into the
`List Bool × (Bool × List Bool)` query space of `FiatShamirNIZK` via `parseHashWord`.

This certification is instance-scoped to deterministic group-description families
`description : ℕ → F.Desc` and uniform oracle-PPT single-channel word provers in
`wordNIZKPokGame`; non-Schnorr protocols, probabilistic setups, and auxiliary-input extraction
remain open (`#5293`), while witness-free adaptive simulation-extractability
(`schnorrNativeNIZKSimExtGameOn`, `schnorrNativeNIZKSimExtGame`) and witness-gated real-prove
extraction (`schnorrNativeNIZKRealExtGameOn`, `schnorrNativeNIZKRealExtGame`) via
`fiatShamirNIZKSimExtract` / `fiatShamirNIZKSimExtractWith` are certified in
`CslibFrontier.Crypto.Computational.SchnorrNIZK.Security`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.parseHashWord`: injective parser routing canonical
  pair-encoded `(y, t)` words to `(y, (true, t))` and malformed words to `([], (false, w))`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNIZKWordSigma`: word-level Schnorr Sigma protocol
  for `FiatShamirNIZK` over `List Bool` statements and `(Bool × List Bool)` commitments.
* `Cslib.Crypto.PrimeOrderGroupFamily.wordNIZKHashHandler`: stateful lazy random-oracle handler
  answering raw bitstring queries with uniform `m`-bit challenges.
* `Cslib.Crypto.PrimeOrderGroupFamily.wordNIZKPokGame`: native word-level Schnorr NIZK
  proof-of-knowledge experiment using `schnorrSigKeyGen` and `encodeSchnorrVerify`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNIZKPokForkingAdversary`: uniform strict-PPT
  two-pass discrete-logarithm extractor for single-channel Schnorr NIZK provers.
* `Cslib.Crypto.PrimeOrderGroupFamily.savedNIZKProver`: saved-coin `NIZKProver` adapter of a
  single-channel `MultiTapePTM` for `fiatShamirNIZKExtract`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.parseHashWord_encProd`,
  `Cslib.Crypto.PrimeOrderGroupFamily.parseHashWord_injective`: canonical pair parsing and
  injectivity of `parseHashWord`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrNIZKWordSigma_specialSoundOn`: special soundness of
  `schnorrNIZKWordSigma` on the discrete-logarithm key distribution.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_schnorrNIZKPokForkingAdversary`: strict PPT
  certificate for `schnorrNIZKPokForkingAdversary`.
* `Cslib.Crypto.PrimeOrderGroupFamily.discreteLogGame_schnorrNIZKPokForkingAdversary`: exact
  equality between `discreteLogGame` of `schnorrNIZKPokForkingAdversary` and `oneWayGame` of
  `fiatShamirNIZKExtract`.
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_wordNIZKPokGame_bound`: single-parameter
  concrete success-probability bound for `wordNIZKPokGame`.
* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.negligible_wordNIZKPokGame`: discrete-log
  hardness implies negligible success in `wordNIZKPokGame` for every uniform oracle-PPT word
  prover.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.6.1 and 20.3.3–20.3.4.
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Lemma 1.
* [A. Fiat, A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and
  Signature Problems*][FiatShamir1986].
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.SigmaProtocol Protocols.ROMSignature
  OracleComp
open scoped ENNReal NNReal

/-! ### Injective hash word parser and word NIZK Sigma protocol -/

/-- Parse a raw random-oracle query word `w` into `(y, (true, t))` when `w` is a canonical
pair encoding of `(y, t)`, and into `([], (false, w))` otherwise. -/
@[expose] def parseHashWord (w : List Bool) : List Bool × (Bool × List Bool) :=
  let yt := (Decoder.bits.pair Decoder.bits).decode w
  if encProd encBits encBits yt == w then (yt.fst, (true, yt.snd)) else ([], (false, w))

/-- Map `(y, (true, t))` back to the canonical pair encoding and malformed tags to the payload. -/
private def unparseHashWord : List Bool × (Bool × List Bool) → List Bool
  | (y, (tag, t)) => if tag then encProd encBits encBits (y, t) else t

private theorem unparseHashWord_parseHashWord (w : List Bool) :
    unparseHashWord (parseHashWord w) = w := by
  dsimp only [parseHashWord]
  split
  · rename_i h
    simpa only [unparseHashWord, ↓reduceIte] using beq_iff_eq.mp h
  · rfl

/-- Canonical pair encodings `(y, t)` parse to `(y, (true, t))`. -/
theorem parseHashWord_encProd (y t : List Bool) :
    parseHashWord (encProd encBits encBits (y, t)) = (y, (true, t)) := by
  have hdec :
      (Decoder.bits.pair Decoder.bits).decode (encProd encBits encBits (y, t)) = (y, t) :=
    (Decoder.bits.pair Decoder.bits).decode_enc (y, t)
  simp only [parseHashWord, hdec, beq_self_eq_true, ↓reduceIte]

/-- `parseHashWord` is injective on all raw query words. -/
theorem parseHashWord_injective : Function.Injective parseHashWord := by
  intro w₁ w₂ h
  have h' := congrArg unparseHashWord h
  rwa [unparseHashWord_parseHashWord, unparseHashWord_parseHashWord] at h'

variable (F : PrimeOrderGroupFamily)

/-- Word-level Schnorr Sigma protocol whose commitments carry a canonical well-formedness tag,
matching `parseHashWord` on valid `(pk, t)` queries and rejecting malformed tags. -/
@[expose] noncomputable def schnorrNIZKWordSigma (d : F.Desc) (m : ℕ) :
    SigmaProtocol (ZMod (F.order d)) (List Bool) (Bool × List Bool) (BitString m)
      (List Bool) where
  State := (F.schnorrWordSigma d m).State
  commit x _ := ((F.schnorrWordSigma d m).commit x 0).map fun p => ((true, p.fst), p.snd)
  respond x _ st c := (F.schnorrWordSigma d m).respond x 0 st c
  verify y t c z := t.fst && F.encodeSchnorrVerify d y t.snd (List.ofFn c) z

/-- `schnorrNIZKWordSigma` satisfies special soundness on the ideal discrete-log key
distribution with the existing `schnorrWordExtract` extractor. -/
theorem schnorrNIZKWordSigma_specialSoundOn (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    (F.schnorrNIZKWordSigma d m).SpecialSoundOn
      ((PMF.uniformOfFintype (ZMod (F.order d))).map fun α =>
        (α, F.encode d (α • F.generator d)))
      (fun α y => F.encode d (α • F.generator d) = y)
      (fun _ _ c z c' z' => F.schnorrWordExtract d 0 [] c z c' z') := by
  intro key hkey t c₁ z₁ c₂ z₂ hc hv₁ hv₂
  simp only [PMF.mem_support_map_iff] at hkey
  obtain ⟨α, -, hkey_eq⟩ := hkey
  rw [← hkey_eq] at hv₁ hv₂ ⊢
  simp only [SigmaProtocol.Accepts, schnorrNIZKWordSigma, Bool.and_eq_true] at hv₁ hv₂
  obtain ⟨-, hv₁'⟩ := hv₁
  obtain ⟨-, hv₂'⟩ := hv₂
  have hsound := F.schnorrWordSigma_specialSoundness d hm (α • F.generator d) t.snd c₁ z₁ c₂ z₂
    hc hv₁' hv₂'
  have hext : F.schnorrWordExtract d (α • F.generator d) t.snd c₁ z₁ c₂ z₂ =
      F.schnorrWordExtract d 0 [] c₁ z₁ c₂ z₂ := rfl
  rw [hext] at hsound
  exact congrArg (F.encode d) hsound

/-! ### Native word NIZK proof-of-knowledge game -/

/-- Stateful lazy random-oracle handler answering raw bitstring queries with uniform `m`-bit
challenge words. -/
@[expose] noncomputable def wordNIZKHashHandler (m : ℕ) :
    Unit × List Bool → StateT (List (List Bool × BitString m)) PMF (List Bool) :=
  fun q st => (ROMSignature.oracle (BitString m) q.snd st).map (Prod.map List.ofFn id)

/-- Native word-level Schnorr NIZK proof-of-knowledge game at security parameter `n`, group
description `d`, and challenge width `m`: draw a key pair from `schnorrSigKeyGen n d`, run the
word prover against `wordNIZKHashHandler m`, and verify at `encProd encBits encBits (pk, t)`. -/
@[expose] noncomputable def wordNIZKPokGame (n : ℕ) (d : F.Desc) (m : ℕ)
    (prover : List Bool → FunctionOracleComp Unit (List Bool × List Bool)) : Game := do
  let (pk, _) ← ProbComp.eval (F.schnorrSigKeyGen n d)
  let ((commit, resp), cache) ← ProbOracleComp.runWith (wordNIZKHashHandler m) (prover pk) []
  let (vc, _) ←
    (ROMSignature.oracle (BitString m) (encProd encBits encBits (pk, commit))).run cache
  return F.encodeSchnorrVerify d pk commit (List.ofFn vc) resp

/-! ### Native NIZK pass and two-pass forking adversary -/

/-- One native pass of the Schnorr NIZK forking extractor: run the guarded saved-coin replay via
`schnorrForkRun`, then resolve `(pk, t)` via `schnorrForkResolve`. -/
private noncomputable def schnorrNIZKPokPass {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ) (d : F.Desc)
    (input : SchnorrForkPassInput) : ProbComp (ℕ × List Bool × List Bool) :=
  (fun ((t, z), state) =>
      F.schnorrForkResolve d input.publicKey input.banks.answers
        (encProd encBits encBits (input.publicKey, t)) t z true state) <$>
    schnorrForkRun (machine.singleOracle true) c e keyC keyD input

private theorem isPPTOn_schnorrNIZKPokPass {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ) :
    IsPPTOn (encProd F.encDesc encSchnorrForkPassInput) (encProd encUnary (encProd encBits encBits))
      (fun (d, input) => F.schnorrNIZKPokPass machine c e keyC keyD d input) := by
  have hrun := isPPTOn_schnorrForkRun (machine.singleOracle true) c e keyC keyD
  have hres := F.computableInPolyTime_schnorrForkResolve
  unfold schnorrNIZKPokPass
  realize_ppt

/-- **The native two-pass NIZK forking adversary** for discrete logarithms: sample the saved coin
tape and two banks of `B + 1` uniform `width n`-bit challenges (with empty simulated transcript
banks), run `schnorrNIZKPokPass` twice with spliced answers after the first pass's named query,
and apply `schnorrForkOutput`. -/
noncomputable def schnorrNIZKPokForkingAdversary {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let (d, pk) := input
  let budget := savedCoinBudget c e keyC keyD n
  let tape ← BitString.sampleList budget
  let answers ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let answers' ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let first ← F.schnorrNIZKPokPass machine c e keyC keyD d ⟨n, pk, tape, ⟨[], answers⟩⟩
  let second ← F.schnorrNIZKPokPass machine c e keyC keyD d
    ⟨n, pk, tape, ⟨[], answers.take (first.fst - 1) ++ answers'.drop (first.fst - 1)⟩⟩
  return F.schnorrForkOutput d answers answers' first second

/-- **`schnorrNIZKPokForkingAdversary` is uniform strict PPT** whenever `width` is computable in
polynomial time. -/
theorem isPPTOn_schnorrNIZKPokForkingAdversary {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.schnorrNIZKPokForkingAdversary machine c e keyC keyD width
        input.fst input.snd) := by
  have hpass := F.isPPTOn_schnorrNIZKPokPass machine c e keyC keyD
  have hout := F.computableInPolyTime_schnorrForkOutput
  unfold schnorrNIZKPokForkingAdversary
  realize_ppt

/-! ### Saved-coin NIZK prover adapter -/

/-- Saved-coin explicit-coins `NIZKProver` built from a single-channel `MultiTapePTM` via
`savedWordReplay (machine.singleOracle true)`, translating each raw word query `w` via
`parseHashWord` into `NIZKHashSpec` and returning `((true, t), z)`. -/
@[expose] noncomputable def savedNIZKProver {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit)
    (c e keyC keyD m n : ℕ) :
    NIZKProver (List Bool) (Bool × List Bool) (BitString m) (List Bool) where
  Coins := List Bool
  coins := BitString.uniformList (savedCoinBudget c e keyC keyD n)
  prove y tape :=
    (fun prf : List Bool × List Bool => ((true, prf.fst), prf.snd)) <$>
      savedWordReplay (machine.singleOracle true)
        (fun _ w => List.ofFn <$>
          OracleComp.query (spec := NIZKHashSpec (List Bool) (Bool × List Bool) (BitString m))
            (parseHashWord w))
        c e keyC keyD (n, y, tape)

private theorem isQueryBounded_savedNIZKProver {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit)
    (c e keyC keyD m n : ℕ) (y : List Bool) (coins : List Bool) :
    IsQueryBounded ((savedNIZKProver machine c e keyC keyD m n).prove y coins)
      (savedCoinBudget c e keyC keyD n) := by
  dsimp only [savedNIZKProver]
  refine (isCostBounded_map_iff _ _ _).mpr ?_
  exact isQueryBounded_savedWordReplay (machine.singleOracle true)
    (fun _ w => List.ofFn <$>
      OracleComp.query (spec := NIZKHashSpec (List Bool) (Bool × List Bool) (BitString m))
        (parseHashWord w))
    (fun _ _ => (isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _)) c e keyC keyD n y coins

/-! ### Agreement of one native pass with `FiatShamirNIZK.plainForkingProg` -/

section Agreement

open OracleComp FiatShamirNIZK

private abbrev TypedNIZKState (m : ℕ) :=
  ForkingReduction.State (List Bool × (Bool × List Bool)) (BitString m)
    (List Bool × (Bool × List Bool)) Unit

private def nizkPositionTag : Option ℕ → ℕ
  | none => 0
  | some i => i + 1

private def nizkNativeEntry {m : ℕ} :
    (List Bool × (Bool × List Bool)) × BitString m × Option ℕ → SchnorrForkEntry
  | (yt, c, position) => ⟨unparseHashWord yt, List.ofFn c, nizkPositionTag position⟩

private def nizkNativeState {m : ℕ} (st : TypedNIZKState m) (used : ℕ) : SchnorrForkState :=
  ⟨st.table.map nizkNativeEntry, [], st.count, used⟩

private def CanonicalNIZKTable {m : ℕ}
    (table : List ((List Bool × (Bool × List Bool)) × BitString m × Option ℕ)) : Prop :=
  ∀ e ∈ table, ∃ w, parseHashWord w = e.fst

private abbrev SingleRawSpec : OracleSpec (List Bool) := fun _ => List Bool

private noncomputable def rawNIZKReplay {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ)
    (input : ℕ × List Bool × List Bool) : OracleComp SingleRawSpec (List Bool × List Bool) :=
  savedWordReplay (machine.singleOracle true)
    (fun _ word => OracleComp.query (spec := SingleRawSpec) word) c e keyC keyD input

private theorem savedWordReplay_singleOracle_eq_interpret {k : ℕ} {Control Query : Type}
    {spec : OracleSpec Query} (machine : _root_.Turing.MultiTapePTM k Bool Control Unit)
    (query : Bool → List Bool → OracleComp spec (List Bool)) (c e keyC keyD : ℕ)
    (input : ℕ × List Bool × List Bool) :
    savedWordReplay (machine.singleOracle true) query c e keyC keyD input =
      OracleComp.interpret (fun word : List Bool => query true word)
        (rawNIZKReplay machine c e keyC keyD input) := by
  rcases input with ⟨n, pk, tape⟩
  simp only [rawNIZKReplay, savedWordReplay, savedRawWordReplay]
  split <;> simp [_root_.Turing.MultiTapePTM.runCoins_singleOracle,
    OracleComp.interpret_map, _root_.Turing.MultiTapePTM.interpret_runCoins,
    OracleComp.interpret_query]

private noncomputable def typedNIZKRawStep {m : ℕ} (word : List Bool) :
    StateT (TypedNIZKState m)
      (OracleComp (NIZKHashSpec (List Bool) (Bool × List Bool) (BitString m))) (List Bool) :=
  List.ofFn <$>
    ForkingReduction.handler (FiatShamirNIZK.plainSigner (Z := List Bool))
      (Sum.inr (parseHashWord word))

private theorem find?_nizkNativeTable {m : ℕ}
    (table : List ((List Bool × (Bool × List Bool)) × BitString m × Option ℕ))
    (hc : CanonicalNIZKTable table) (w : List Bool) :
    (table.map nizkNativeEntry).find? (fun entry => entry.point == w) =
      (@List.lookup _ _ instBEqOfDecidableEq (parseHashWord w) table).map
        fun (c, position) => nizkNativeEntry (parseHashWord w, c, position) := by
  induction table with
  | nil => rfl
  | cons entry table ih =>
    obtain ⟨yt, c, position⟩ := entry
    obtain ⟨w₀, rfl⟩ := hc _ List.mem_cons_self
    have hc' : CanonicalNIZKTable table := fun e he => hc e (List.mem_cons_of_mem _ he)
    by_cases hw : w₀ = w
    · subst hw
      simp [nizkNativeEntry, unparseHashWord_parseHashWord]
    · have hne : @BEq.beq _ instBEqOfDecidableEq (parseHashWord w) (parseHashWord w₀) = false := by
        simpa only [beq_eq_false_iff_ne] using fun h => hw (parseHashWord_injective h).symm
      simp [nizkNativeEntry, unparseHashWord_parseHashWord, List.lookup_cons, hw, hne, ih hc']

private theorem schnorrForkStep_nizkNativeState {m : ℕ} (answers : List (BitString m))
    (default : BitString m) (st : TypedNIZKState m) (used : ℕ)
    (hc : CanonicalNIZKTable st.table) (hsamples : st.samples = [])
    (hcount : st.count < answers.length) (word : List Bool) :
    let run := runWithAnswers default ((typedNIZKRawStep word).run st) (answers.drop st.count)
    schnorrForkStep ⟨[], answers.map List.ofFn⟩ (true, word) (nizkNativeState st used) =
      (run.1.1, nizkNativeState run.1.2 (used + 1)) ∧
      CanonicalNIZKTable run.1.2.table ∧ run.1.2.samples = [] ∧
      run.1.2.count = st.count + run.2.length ∧ run.2.length ≤ 1 := by
  obtain ⟨answer, hanswer⟩ : ∃ answer, answers[st.count]? = some answer :=
    ⟨answers[st.count], List.getElem?_eq_getElem hcount⟩
  have hnext : (answers.drop st.count).headD default = answer := by
    rw [List.headD_eq_head?_getD, List.head?_drop, hanswer, Option.getD_some]
  simp only [typedNIZKRawStep, StateT.run_map, runWithAnswers_map]
  have hfind := find?_nizkNativeTable st.table hc word
  cases hlookup : @List.lookup _ _ instBEqOfDecidableEq (parseHashWord word) st.table with
  | some entry =>
    obtain ⟨c', position⟩ := entry
    have hrun : (ForkingReduction.handler (FiatShamirNIZK.plainSigner (Z := List Bool))
        (Sum.inr (parseHashWord word))).run st =
        pure (c', { st with samples := st.samples.tail }) := by
      simp only [ForkingReduction.handler, StateT.run, hlookup]
    rw [hrun, runWithAnswers_pure]
    refine ⟨?_, hc, by simp [hsamples], by simp, by simp⟩
    rw [hlookup] at hfind
    simp only [schnorrForkStep, ite_true, nizkNativeState, hfind, Option.map_some, nizkNativeEntry]
  | none =>
    have hrun : (ForkingReduction.handler (FiatShamirNIZK.plainSigner (Z := List Bool))
        (Sum.inr (parseHashWord word))).run st =
        (fun c => (c, ⟨(parseHashWord word, c, some st.count) :: st.table, st.log,
          st.count + 1, st.samples.tail⟩)) <$> OracleComp.query (parseHashWord word) := by
      simp only [ForkingReduction.handler, StateT.run, hlookup]
    rw [hrun, runWithAnswers_map_query, hnext]
    refine ⟨?_, ?_, by simp [hsamples], by simp, by simp⟩
    · rw [hlookup] at hfind
      have hget : (answers.map List.ofFn)[st.count]? = some (List.ofFn answer) := by
        rw [List.getElem?_map, hanswer]
        rfl
      simp only [schnorrForkStep, ite_true, nizkNativeState, hfind, Option.map_none, hget,
        List.map_cons, nizkNativeEntry, nizkPositionTag, unparseHashWord_parseHashWord]
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨word, rfl⟩
      · exact hc e he

private abbrev nizkNativeHandler (answers : List (List Bool)) (word : List Bool) :
    StateT SchnorrForkState ProbComp (List Bool) :=
  fun state => pure (schnorrForkStep ⟨[], answers⟩ (true, word) state)

private theorem run_nizkNativeHandler {m : ℕ} (answers : List (BitString m))
    (default : BitString m) {α : Type} {program : OracleComp SingleRawSpec α} {k : ℕ}
    (hk : IsQueryBounded program k) (st : TypedNIZKState m) (used : ℕ)
    (hc : CanonicalNIZKTable st.table) (hsamples : st.samples = [])
    (hcount : st.count + k ≤ answers.length) :
    let run := runWithAnswers default ((interpret typedNIZKRawStep program).run st)
      (answers.drop st.count)
    ∃ used', ProbComp.eval ((interpret (nizkNativeHandler (answers.map List.ofFn)) program).run
        (nizkNativeState st used)) = PMF.pure (run.1.1, nizkNativeState run.1.2 used') ∧
      CanonicalNIZKTable run.1.2.table ∧ run.1.2.samples = [] ∧
      run.1.2.count = st.count + run.2.length ∧ run.2.length ≤ k := by
  induction hk generalizing st used with
  | pure a n =>
    refine ⟨used, ?_, hc, hsamples, by simp, by simp⟩
    simp [ProbComp.eval_pure]
  | liftBind q cont n hcont ih =>
    obtain ⟨hstep, hc₁, hsamples₁, hcount₁, hlen₁⟩ :=
      schnorrForkStep_nizkNativeState answers default st used hc hsamples (by omega) q
    generalize hrun₁ : runWithAnswers default ((typedNIZKRawStep q).run st)
      (answers.drop st.count) = run₁ at hstep hc₁ hsamples₁ hcount₁ hlen₁
    obtain ⟨⟨reply, st₁⟩, queries₁⟩ := run₁
    dsimp only at hstep hc₁ hsamples₁ hcount₁ hlen₁
    obtain ⟨used', heval, hc', hsamples', hcount', hlen'⟩ :=
      ih reply st₁ (used + 1) hc₁ hsamples₁ (by omega)
    refine ⟨used', ?_, ?_, ?_, ?_, ?_⟩
    · have hq : (nizkNativeHandler (answers.map List.ofFn) q).run
          (nizkNativeState st used) = pure (reply, nizkNativeState st₁ (used + 1)) := by
        rw [← hstep]; rfl
      simp only [interp_norm, pmf_norm, hq, heval, runWithAnswers_bind, hrun₁, List.drop_drop,
        hcount₁]
    · simpa only [interp_norm, runWithAnswers_bind, hrun₁, List.drop_drop, hcount₁] using hc'
    · simpa only [interp_norm, runWithAnswers_bind, hrun₁, List.drop_drop, hcount₁] using hsamples'
    · simp only [interp_norm, runWithAnswers_bind, hrun₁, List.drop_drop, List.length_append]
      rw [Nat.add_comm queries₁.length, ← hcount₁, hcount']; omega
    · simp only [interp_norm, runWithAnswers_bind, hrun₁, List.drop_drop, List.length_append]
      rw [Nat.add_comm queries₁.length, ← hcount₁]; omega

private theorem run_interpret_handler_nizkProver {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD m n : ℕ)
    (pk coins : List Bool) (st : TypedNIZKState m) :
    (interpret (ForkingReduction.handler (FiatShamirNIZK.plainSigner (Z := List Bool)))
      (liftPlainProve pk ((savedNIZKProver machine c e keyC keyD m n).prove pk coins))).run st =
      Prod.map (fun prf : List Bool × List Bool => (pk, ((true, prf.fst), prf.snd))) id <$>
        (interpret typedNIZKRawStep (rawNIZKReplay machine c e keyC keyD (n, pk, coins))).run
          st := by
  simp only [savedNIZKProver, liftPlainProve]
  rw [savedWordReplay_singleOracle_eq_interpret machine _ c e keyC keyD (n, pk, coins),
    OracleComp.interpret_map, OracleComp.interpret_map]
  simp only [OracleComp.interpret_interpret, OracleComp.interpret_map,
    OracleComp.interpret_query, StateT.run_map, Functor.map_map]
  rfl

private theorem schnorrForkResolve_nizkNativeState (d : F.Desc) {m : ℕ}
    (pk : List Bool) (answers : List (BitString m))
    (default : BitString m) (t z : List Bool) (st : TypedNIZKState m) (used : ℕ)
    (queries : List (List Bool × (Bool × List Bool))) (hc : CanonicalNIZKTable st.table)
    (hlog : st.log = []) (hcount : st.count = queries.length) (hlt : st.count < answers.length) :
    let chk := FiatShamirNIZK.check (F.schnorrNIZKWordSigma d m) (fun y' => decide (y' = pk))
    let fin := runWithAnswers default
      (ForkingReduction.finish chk ((pk, ((true, t), z)), st)) (answers.drop queries.length)
    F.schnorrForkResolve d pk (answers.map List.ofFn) (encProd encBits encBits (pk, t)) t z true
        (nizkNativeState st used) =
      (forkIndexCode (validIndex answers.length (queries ++ fin.2).length fin.1.1),
        List.ofFn fin.1.2.challenge, fin.1.2.response) := by
  have hpoint : parseHashWord (encProd encBits encBits (pk, t)) = (pk, (true, t)) :=
    parseHashWord_encProd pk t
  have hfind := find?_nizkNativeTable st.table hc (encProd encBits encBits (pk, t))
  rw [hpoint] at hfind
  simp only [schnorrForkResolve, nizkNativeState, Bool.and_true]
  cases hlookup : @List.lookup _ _ instBEqOfDecidableEq (pk, (true, t)) st.table with
  | some entry =>
    obtain ⟨ch, position⟩ := entry
    rw [hlookup] at hfind
    have hrun : ForkingReduction.finish (FiatShamirNIZK.check (F.schnorrNIZKWordSigma d m)
        (fun y' => decide (y' = pk))) ((pk, (true, t), z), st) =
        pure (ForkingReduction.verdict (FiatShamirNIZK.check (F.schnorrNIZKWordSigma d m)
          (fun y' => decide (y' = pk))) ((pk, (true, t), z), st) ch position) := by
      simp only [ForkingReduction.finish, FiatShamirNIZK.check, hlookup]
    simp only [hfind, Option.map_some, Option.elim_some, nizkNativeEntry, hrun,
      runWithAnswers_pure, List.append_nil]
    simp only [ForkingReduction.verdict, FiatShamirNIZK.check, schnorrNIZKWordSigma, hlog,
      decide_true, Bool.true_and, List.contains_nil, Bool.not_false, Bool.and_true]
    cases position with
    | none => simp [nizkPositionTag, forkIndexCode, validIndex]
    | some j =>
      simp only [nizkPositionTag, List.length_map, ← hcount, forkIndexCode_validIndex]
      congr 4
  | none =>
    rw [hlookup] at hfind
    obtain ⟨answer, hanswer⟩ : ∃ answer, answers[st.count]? = some answer :=
      ⟨answers[st.count], List.getElem?_eq_getElem hlt⟩
    have hnext : (answers.drop queries.length).headD default = answer := by
      rw [← hcount, List.headD_eq_head?_getD, List.head?_drop, hanswer, Option.getD_some]
    have hget : (answers.map List.ofFn).getD st.count [] = List.ofFn answer := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hanswer]; rfl
    have hrun : ForkingReduction.finish (FiatShamirNIZK.check (F.schnorrNIZKWordSigma d m)
        (fun y' => decide (y' = pk))) ((pk, (true, t), z), st) =
        (fun c => ForkingReduction.verdict (FiatShamirNIZK.check (F.schnorrNIZKWordSigma d m)
          (fun y' => decide (y' = pk))) ((pk, (true, t), z), st) c (some st.count)) <$>
          OracleComp.query (pk, (true, t)) := by
      simp only [ForkingReduction.finish, FiatShamirNIZK.check, hlookup]
    simp only [hfind, Option.map_none, Option.elim_none]
    rw [hrun, runWithAnswers_map_query, hnext, hget]
    simp only [ForkingReduction.verdict, FiatShamirNIZK.check, schnorrNIZKWordSigma, hlog,
      decide_true, Bool.true_and, List.contains_nil, Bool.not_false, Bool.and_true,
      List.length_map, List.length_append, List.length_singleton, ← hcount,
      forkIndexCode_validIndex]

private theorem log_runWithAnswers_typedNIZKRawStep {m : ℕ} (answers : List (BitString m))
    (default : BitString m) (program : OracleComp SingleRawSpec (List Bool × List Bool))
    (st₀ : TypedNIZKState m) (h₀ : st₀.log = []) :
    (runWithAnswers default ((interpret typedNIZKRawStep program).run st₀) answers).1.2.log =
      [] := by
  refine runWithAnswers_run_interpret_invariant default (typedNIZKRawStep (m := m)) answers
    (fun s _ => s.log = []) (fun q s _ hlog' => ?_) program st₀ [] h₀
  simp only [typedNIZKRawStep, StateT.run_map, runWithAnswers_map]
  cases hlookup : @List.lookup _ _ instBEqOfDecidableEq (parseHashWord q) s.table with
  | some entry =>
    have hrun₁ : (ForkingReduction.handler (FiatShamirNIZK.plainSigner (Z := List Bool))
        (Sum.inr (parseHashWord q))).run s =
        pure (entry.fst, { s with samples := s.samples.tail }) := by
      simp only [ForkingReduction.handler, StateT.run, hlookup]
    simp [hrun₁, runWithAnswers_pure, hlog']
  | none =>
    have hrun₁ : (ForkingReduction.handler (FiatShamirNIZK.plainSigner (Z := List Bool))
        (Sum.inr (parseHashWord q))).run s =
        (fun c => (c, ⟨(parseHashWord q, c, some s.count) :: s.table, s.log,
          s.count + 1, s.samples.tail⟩)) <$> OracleComp.query (parseHashWord q) := by
      simp only [ForkingReduction.handler, StateT.run, hlookup]
    simp [hrun₁, runWithAnswers_map_query, hlog']

private theorem eval_schnorrNIZKPokPass {m k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD n : ℕ)
    (d : F.Desc) (pk coins : List Bool)
    (answers : Fin (savedCoinBudget c e keyC keyD n + 1) → BitString m) (default : BitString m) :
    ProbComp.eval (F.schnorrNIZKPokPass machine c e keyC keyD d
        ⟨n, pk, coins, ⟨[], (List.ofFn answers).map List.ofFn⟩⟩) =
      PMF.pure (forkRunWords (forkingAlgorithm default (savedCoinBudget c e keyC keyD n + 1)
        (plainForkingProg (F.schnorrNIZKWordSigma d m)
          (savedNIZKProver machine c e keyC keyD m n) pk) coins answers)) := by
  have hR : (rawNIZKReplay machine c e keyC keyD (n, pk, coins)).IsQueryBounded
      (savedCoinBudget c e keyC keyD n) :=
    isQueryBounded_savedWordReplay (machine.singleOracle true)
      (fun _ word => OracleComp.query (spec := SingleRawSpec) word)
      (fun _ _ => IsCostBounded.query _) c e keyC keyD n pk coins
  let st₀ : TypedNIZKState m := ⟨[], [], 0, []⟩
  obtain ⟨used, heval, hc, -, hcount, hlen⟩ := run_nizkNativeHandler (List.ofFn answers) default
    hR st₀ 0 (fun _ h => by simp [st₀] at h) rfl (by simp [st₀])
  generalize hrun : runWithAnswers default
    ((interpret typedNIZKRawStep (rawNIZKReplay machine c e keyC keyD (n, pk, coins))).run st₀)
    ((List.ofFn answers).drop st₀.count) = run at heval hc hcount hlen
  obtain ⟨⟨⟨t, z⟩, st⟩, queries⟩ := run
  dsimp only at hc hcount hlen
  have hlog : st.log = [] := by
    have hlogeq := log_runWithAnswers_typedNIZKRawStep ((List.ofFn answers).drop st₀.count) default
      (rawNIZKReplay machine c e keyC keyD (n, pk, coins)) st₀ rfl
    rwa [hrun] at hlogeq
  have hnative : ProbComp.eval (F.schnorrNIZKPokPass machine c e keyC keyD d
      ⟨n, pk, coins, ⟨[], (List.ofFn answers).map List.ofFn⟩⟩) =
      PMF.pure (F.schnorrForkResolve d pk ((List.ofFn answers).map List.ofFn)
        (encProd encBits encBits (pk, t)) t z true (nizkNativeState st used)) := by
    simp only [schnorrNIZKPokPass, ProbComp.eval_map, schnorrForkRun]
    rw [savedWordReplay_singleOracle_eq_interpret machine _ c e keyC keyD (n, pk, coins),
      OracleComp.interpret_interpret]
    simp only [ProbOracleComp.interpret_query]
    change PMF.map _
      (ProbComp.eval ((interpret (nizkNativeHandler ((List.ofFn answers).map List.ofFn))
        (rawNIZKReplay machine c e keyC keyD (n, pk, coins))).run (nizkNativeState st₀ 0))) = _
    rw [heval, PMF.pure_map]
  rw [hnative]
  simp only [forkingAlgorithm, plainForkingProg, ForkingReduction.program, runWithAnswers_bind,
    run_interpret_handler_nizkProver machine c e keyC keyD m n pk coins ⟨[], [], 0, []⟩,
    runWithAnswers_map]
  simp only [st₀, List.drop_zero] at hrun
  rw [hrun]
  simp only [st₀, Nat.zero_add] at hcount
  have hfinish := schnorrForkResolve_nizkNativeState F d pk (List.ofFn answers) default t z st
    used queries hc hlog hcount (by rw [List.length_ofFn]; omega)
  rw [List.length_ofFn] at hfinish
  rw [hfinish]
  simp only [Prod.map, id, forkNamedPosition, runWithAnswersOutput, forkRunWords]

end Agreement

/-! ### Exact bridge to `fiatShamirNIZKExtract` and `wordNIZKPokGame` security -/

section Law

open OracleComp FiatShamirNIZK

private theorem map_eval_schnorrNIZKPokForkingAdversary {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (d : F.Desc) (pk : List Bool) :
    (ProbComp.eval (F.schnorrNIZKPokForkingAdversary machine c e keyC keyD width n (d, pk))).map
        (fun guess => (ofBits guess : ZMod (F.order d))) =
      (fiatShamirNIZKExtract (F.schnorrNIZKWordSigma d (width n))
        (fun _ _ c z c' z' => F.schnorrWordExtract d 0 [] c z c' z')
        (savedNIZKProver machine c e keyC keyD (width n) n)
        (savedCoinBudget c e keyC keyD n) pk).map (fun w => w.getD 0) := by
  have hcoins : (savedNIZKProver machine c e keyC keyD (width n) n).coins =
      BitString.uniformList (savedCoinBudget c e keyC keyD n) := rfl
  simp only [schnorrNIZKPokForkingAdversary, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, ProbComp.eval_replicate_sampleList, PMF.bind_map]
  simp only [fiatShamirNIZKExtract, Probability.Forking.fork, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map, Function.comp_def]
  rw [hcoins]
  refine congrArg _ (funext fun tape => congrArg _ (funext fun answers =>
    congrArg _ (funext fun answers' => ?_)))
  rw [eval_schnorrTwoPassFork_of_pass d
    (forkingAlgorithm (Classical.arbitrary (BitString (width n)))
      (savedCoinBudget c e keyC keyD n + 1)
      (plainForkingProg (F.schnorrNIZKWordSigma d (width n))
        (savedNIZKProver machine c e keyC keyD (width n) n) pk))
    tape answers answers'
    (fun bank : List (List Bool) => F.schnorrNIZKPokPass machine c e keyC keyD d
      ⟨n, pk, tape, ⟨[], bank⟩⟩)
    (fun ans => eval_schnorrNIZKPokPass F machine c e keyC keyD n d pk tape ans
      (Classical.arbitrary _))]
  cases Probability.Forking.onTapes
      (forkingAlgorithm (Classical.arbitrary (BitString (width n)))
        (savedCoinBudget c e keyC keyD n + 1)
        (plainForkingProg (F.schnorrNIZKWordSigma d (width n))
          (savedNIZKProver machine c e keyC keyD (width n) n) pk))
      tape answers answers' <;>
    rfl

/-- **The discrete-log game of `schnorrNIZKPokForkingAdversary` equals the one-way game of
`FiatShamirNIZK.fiatShamirNIZKExtract`** at every deterministic group description and challenge
width. -/
theorem discreteLogGame_schnorrNIZKPokForkingAdversary {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (description : ℕ → F.Desc) (n : ℕ) :
    F.discreteLogGame (fun n => PMF.pure (description n))
        (F.schnorrNIZKPokForkingAdversary machine c e keyC keyD width) n =
      oneWayGame
        ((PMF.uniformOfFintype (ZMod (F.order (description n)))).map fun α =>
          (α, F.encode (description n) (α • F.generator (description n))))
        (fun α y => F.encode (description n) (α • F.generator (description n)) = y)
        (fun y =>
          (fiatShamirNIZKExtract (F.schnorrNIZKWordSigma (description n) (width n))
            (fun _ _ c z c' z' => F.schnorrWordExtract (description n) 0 [] c z c' z')
            (savedNIZKProver machine c e keyC keyD (width n) n)
            (savedCoinBudget c e keyC keyD n) y).map
              (fun w => w.getD 0)) := by
  simp only [discreteLogGame, oneWayGame, PMF.pure_bind,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [PMF.bind_map]
  refine congrArg _ (funext fun α => ?_)
  dsimp only [Function.comp_def]
  rw [← map_eval_schnorrNIZKPokForkingAdversary F machine c e keyC keyD width n (description n)
    (F.encode (description n) (α • F.generator (description n))), PMF.bind_map]
  dsimp only [Function.comp_def]
  refine congrArg _ (funext fun guess => congrArg PMF.pure ?_)
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨fun h => by rw [h], fun h =>
    F.smul_generator_injective (description n) (F.encode_injective (description n) h)⟩

/-! ### Security of `wordNIZKPokGame` under discrete log -/

private theorem lookup_map_parseHashWord {Digest : Type}
    (cache : List (List Bool × Digest)) (w : List Bool) :
    @List.lookup _ _ instBEqOfDecidableEq (parseHashWord w)
        (cache.map (Prod.map parseHashWord id)) =
      @List.lookup _ _ instBEqOfDecidableEq w cache := by
  induction cache with
  | nil => rfl
  | cons entry cache ih =>
    obtain ⟨w₀, d₀⟩ := entry
    by_cases hw : w₀ = w
    · subst hw
      simp
    · have hne : @BEq.beq _ instBEqOfDecidableEq (parseHashWord w) (parseHashWord w₀) = false := by
        simpa only [beq_eq_false_iff_ne] using fun h => hw (parseHashWord_injective h).symm
      have hne' : @BEq.beq _ instBEqOfDecidableEq w w₀ = false := by
        simpa only [beq_eq_false_iff_ne] using fun h => hw h.symm
      simp only [List.map_cons, Prod.map_apply, id_eq, List.lookup_cons, hne, hne', ih]

private theorem oracle_parseHashWord_map {m : ℕ} (w : List Bool)
    (cache : List (List Bool × BitString m)) :
    (ROMSignature.oracle (BitString m) (parseHashWord w)).run
        (cache.map (Prod.map parseHashWord id)) =
      ((ROMSignature.oracle (BitString m) w).run cache).map
        (Prod.map id (List.map (Prod.map parseHashWord id))) := by
  cases hl : @List.lookup _ _ instBEqOfDecidableEq w cache with
  | none =>
    have hl' : @List.lookup _ _ instBEqOfDecidableEq (parseHashWord w)
        (cache.map (Prod.map parseHashWord id)) = none := by
      rw [lookup_map_parseHashWord]; exact hl
    rw [run_oracle_of_lookup_eq_none (q := w) hl,
      run_oracle_of_lookup_eq_none (q := parseHashWord w) hl', PMF.map_bind]
    simp only [PMF.pure_map, Prod.map_apply, id_eq, List.map_cons]
  | some c =>
    have hl' : @List.lookup _ _ instBEqOfDecidableEq (parseHashWord w)
        (cache.map (Prod.map parseHashWord id)) = some c := by
      rw [lookup_map_parseHashWord]; exact hl
    rw [run_oracle_of_lookup_eq_some (q := w) hl,
      run_oracle_of_lookup_eq_some (q := parseHashWord w) hl']
    simp only [PMF.pure_map, Prod.map_apply, id_eq]

private theorem runWith_wordNIZKHashHandler_runCoins {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit)
    (m : ℕ) (coins input : List Bool) :
    (ProbOracleComp.runWith (wordNIZKHashHandler m)
        (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins input) []).map
        (Prod.map (Decoder.bits.pair Decoder.bits).decode id) =
      (interpret (ROMSignature.oracle (BitString m))
        ((Decoder.bits.pair Decoder.bits).decode <$>
          machine.runCoins (fun _ word =>
            List.ofFn <$> OracleComp.query (spec := fun _ : List Bool => BitString m) word)
            coins input)).run [] := by
  let W := machine.runCoins
    (fun _ word => OracleComp.query (spec := fun _ : List Bool => List Bool) word) coins input
  have h₁ : machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins input =
      OracleComp.interpret
        (fun word => ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), word)) W := by
    simp only [W, _root_.Turing.MultiTapePTM.interpret_runCoins, OracleComp.interpret_query]
  have h₂ : machine.runCoins (fun _ word =>
        List.ofFn <$> OracleComp.query (spec := fun _ : List Bool => BitString m) word)
        coins input =
      OracleComp.interpret (fun word =>
        List.ofFn <$> OracleComp.query (spec := fun _ : List Bool => BitString m) word) W := by
    simp only [W, _root_.Turing.MultiTapePTM.interpret_runCoins, OracleComp.interpret_query]
  have hfun : (fun word : List Bool => wordNIZKHashHandler m ((), word)) =
      (fun word => List.ofFn <$> ROMSignature.oracle (BitString m) word) := by
    funext word st
    simp only [wordNIZKHashHandler, Functor.map, StateT.map, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, ← PMF.bind_pure_comp, Function.comp_def]
    congr 1
  rw [h₁, h₂, ProbOracleComp.runWith_eq_run_interpret,
    OracleComp.interpret_map, OracleComp.interpret_interpret, OracleComp.interpret_interpret,
    StateT.run_map]
  simp only [ProbOracleComp.interpret_query, OracleComp.interpret_map, OracleComp.interpret_query,
    PMF.monad_map_eq_map]
  rw [hfun]
  exact congrArg (fun fn => PMF.map fn _) (funext fun _ => rfl)

private theorem interpret_parseHashWord_runCoins {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit)
    (m : ℕ) (coins inp : List Bool) :
    (interpret (fun w : List Bool => ROMSignature.oracle (BitString m) (parseHashWord w))
        ((Decoder.bits.pair Decoder.bits).decode <$>
          machine.runCoins (fun _ word =>
            List.ofFn <$> OracleComp.query (spec := fun _ : List Bool => BitString m) word)
            coins inp)).run [] =
      (interpret (ROMSignature.oracle (BitString m))
        ((Decoder.bits.pair Decoder.bits).decode <$>
          machine.runCoins (fun _ word =>
            List.ofFn <$> OracleComp.query (spec := NIZKHashSpec (List Bool) (Bool × List Bool)
              (BitString m)) (parseHashWord word))
            coins inp)).run [] := by
  let W := machine.runCoins
    (fun _ word => OracleComp.query (spec := fun _ : List Bool => List Bool) word) coins inp
  have hlhs : machine.runCoins (fun _ word =>
        List.ofFn <$> OracleComp.query (spec := fun _ : List Bool => BitString m) word)
        coins inp =
      OracleComp.interpret (fun word =>
        List.ofFn <$> OracleComp.query (spec := fun _ : List Bool => BitString m) word) W := by
    simp only [W, _root_.Turing.MultiTapePTM.interpret_runCoins, OracleComp.interpret_query]
  have hrhs : machine.runCoins (fun _ word =>
        List.ofFn <$> OracleComp.query (spec := NIZKHashSpec (List Bool) (Bool × List Bool)
          (BitString m)) (parseHashWord word)) coins inp =
      OracleComp.interpret (fun word =>
        List.ofFn <$> OracleComp.query (spec := NIZKHashSpec (List Bool) (Bool × List Bool)
          (BitString m)) (parseHashWord word)) W := by
    simp only [W, _root_.Turing.MultiTapePTM.interpret_runCoins, OracleComp.interpret_query]
  change (OracleComp.interpret (fun w : List Bool =>
      ROMSignature.oracle (BitString m) (parseHashWord w))
      ((Decoder.bits.pair Decoder.bits).decode <$> _)).run [] = _
  rw [hlhs, hrhs]
  simp only [OracleComp.interpret_map, OracleComp.interpret_interpret,
    OracleComp.interpret_query, StateT.run_map]

private theorem wordNIZKPokGame_on_coins_eq_fiatShamir {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e : ℕ)
    (n : ℕ) (d : F.Desc) (m : ℕ) (pk coins : List Bool) :
    ((ProbOracleComp.runWith (wordNIZKHashHandler m)
        (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
          (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
          (encProd encUnary encBits (n, pk))) []).map
        (Prod.map (Decoder.bits.pair Decoder.bits).decode id)).bind (fun res =>
          (ROMSignature.oracle (BitString m) (encProd encBits encBits (pk, res.fst.fst))).run
            res.snd |>.map fun vc =>
              F.encodeSchnorrVerify d pk res.fst.fst (List.ofFn vc.fst) res.fst.snd) =
      ((interpret (ROMSignature.oracle (BitString m))
        ((Decoder.bits.pair Decoder.bits).decode <$>
          machine.runCoins (fun _ word =>
            List.ofFn <$> OracleComp.query (spec := NIZKHashSpec (List Bool) (Bool × List Bool)
              (BitString m)) (parseHashWord word))
            (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
            (encProd encUnary encBits (n, pk)))).run []).bind fun (prf, cache) =>
        ((interpret (ROMSignature.oracle (BitString m))
          (fiatShamirNIZKVerify (F.schnorrNIZKWordSigma d m) pk
            ((true, prf.fst), prf.snd))).run cache).map Prod.fst := by
  rw [runWith_wordNIZKHashHandler_runCoins]
  have hsim := OracleComp.run_interpret_map_state
    (ROMSignature.oracle (BitString m))
    (fun w : List Bool => ROMSignature.oracle (BitString m) (parseHashWord w))
    (List.map (Prod.map parseHashWord id))
    (fun w cache => by
      change PMF.map _ ((ROMSignature.oracle (BitString m) w).run cache) =
        (ROMSignature.oracle (BitString m) (parseHashWord w)).run _
      rw [oracle_parseHashWord_map]
      exact congrArg (fun f => PMF.map f _) (funext fun ⟨_, _⟩ => rfl))
    ((Decoder.bits.pair Decoder.bits).decode <$>
      machine.runCoins (fun _ word =>
        List.ofFn <$> OracleComp.query (spec := fun _ : List Bool => BitString m) word)
        (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
        (encProd encUnary encBits (n, pk))) []
  rw [List.map_nil] at hsim
  rw [← interpret_parseHashWord_runCoins, ← hsim, PMF.bind_map]
  refine congrArg _ (funext fun ⟨prf, cache⟩ => ?_)
  have hvo := oracle_parseHashWord_map (encProd encBits encBits (pk, prf.fst)) cache
  rw [parseHashWord_encProd] at hvo
  simp only [fiatShamirNIZKVerify, schnorrNIZKWordSigma, OracleComp.interpret_map,
    OracleComp.interpret_query, StateT.run_map, PMF.monad_map_eq_map, hvo, PMF.map_comp,
    Function.comp_def, Bool.true_and]
  exact congrArg (fun f => PMF.map f _) (funext fun _ => rfl)

private theorem wordNIZKPokGame_on_key_eq_fiatShamir {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ)
    (n : ℕ) (d : F.Desc) (m : ℕ)
    (prover : List Bool → FunctionOracleComp Unit (List Bool × List Bool))
    {pk : List Bool} (hpk : pk.length ≤ keyC * (n + 1) ^ keyD)
    (hsaved : ∀ (Store : Type)
      (oracle : Unit × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (encProd encBits encBits <$> prover pk) s =
        (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
              (encProd encUnary encBits (n, pk))) s) :
    (do
        let ((commit, resp), cache) ←
          ProbOracleComp.runWith (wordNIZKHashHandler m) (prover pk) []
        let (vc, _) ←
          (ROMSignature.oracle (BitString m) (encProd encBits encBits (pk, commit))).run cache
        return F.encodeSchnorrVerify d pk commit (List.ofFn vc) resp) =
      fiatShamirNIZKPokGame (F.schnorrNIZKWordSigma d m)
        (savedNIZKProver machine c e keyC keyD m n) pk := by
  have hdo :
      (do
          let ((commit, resp), cache) ←
            ProbOracleComp.runWith (wordNIZKHashHandler m) (prover pk) []
          let (vc, _) ←
            (ROMSignature.oracle (BitString m) (encProd encBits encBits (pk, commit))).run cache
          return F.encodeSchnorrVerify d pk commit (List.ofFn vc) resp) =
        (ProbOracleComp.runWith (wordNIZKHashHandler m) (prover pk) []).bind fun res =>
          ((ROMSignature.oracle (BitString m)
            (encProd encBits encBits (pk, res.fst.fst))).run res.snd).bind fun vc =>
              PMF.pure (F.encodeSchnorrVerify d pk res.fst.fst (List.ofFn vc.fst) res.fst.snd) :=
    congrArg (PMF.bind _) (funext fun ⟨⟨_, _⟩, _⟩ =>
      congrArg (PMF.bind _) (funext fun ⟨_, _⟩ => rfl))
  have hdec : ProbOracleComp.runWith (wordNIZKHashHandler m) (prover pk) [] =
      (ProbOracleComp.runWith (wordNIZKHashHandler m)
        (encProd encBits encBits <$> prover pk) []).map
          (Prod.map (Decoder.bits.pair Decoder.bits).decode id) := by
    rw [ProbOracleComp.runWith_map, PMF.map_comp]
    simp only [Function.comp_def, Prod.map_map, Decoder.decode_enc]
    change ProbOracleComp.runWith (wordNIZKHashHandler m) (prover pk) [] =
      (ProbOracleComp.runWith (wordNIZKHashHandler m) (prover pk) []).map id
    exact (PMF.map_id _).symm
  rw [hdo, hdec, hsaved _ (wordNIZKHashHandler m) [], PMF.map_bind]
  simp only [fiatShamirNIZKPokGame, savedNIZKProver, OracleComp.interpret_map,
    StateT.run_map, pmf_norm]
  simp only [savedWordReplay, savedRawWordReplay, hpk, ite_true,
    _root_.Turing.MultiTapePTM.runCoins_singleOracle]
  refine congrArg _ (funext fun coins => ?_)
  have hcoins := wordNIZKPokGame_on_coins_eq_fiatShamir F machine c e n d m pk coins
  simp only [PMF.bind_map, Function.comp_def] at hcoins
  exact hcoins

/-- Quantitative single-parameter concrete bound for `wordNIZKPokGame`: for any saved-coin
machine realization `(machine, c, e, keyC, keyD)` matching `prover` on `pk` words of length at
most `keyC * (n + 1) ^ keyD` (covering all `pk` in the support of `schnorrSigKeyGen n
(description n)`), the prover's winning probability in `wordNIZKPokGame` at parameter `n` is
bounded explicitly in terms of `savedCoinBudget c e keyC keyD n`, `width n`, `n`, and the
discrete-logarithm winning probability of `schnorrNIZKPokForkingAdversary`. -/
theorem succProbability_wordNIZKPokGame_bound {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Unit) (c e keyC keyD : ℕ)
    (description : ℕ → F.Desc) (width : ℕ → ℕ)
    (prover : List Bool → FunctionOracleComp Unit (List Bool × List Bool)) (n : ℕ)
    (hwq : 2 ^ width n ≤ F.order (description n))
    (hpk : ∀ pksk ∈ (ProbComp.eval (F.schnorrSigKeyGen n (description n))).support,
      pksk.fst.length ≤ keyC * (n + 1) ^ keyD)
    (hsaved : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : Unit × List Bool → StateT Store PMF (List Bool)) s,
        ProbOracleComp.runWith oracle (encProd encBits encBits <$> prover pk) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                (coins.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ e))
                (encProd encUnary encBits (n, pk))) s) :
    (Game.succProbability
      (F.wordNIZKPokGame n (description n) (width n) prover) : ℝ) ≤
      (savedCoinBudget c e keyC keyD n + 1) / 2 ^ width n +
        √((savedCoinBudget c e keyC keyD n + 1) *
          Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
            (F.schnorrNIZKPokForkingAdversary machine c e keyC keyD width) n)) +
        1 / 2 ^ n := by
  have hgame_eq : F.wordNIZKPokGame n (description n) (width n) prover =
      (ProbComp.eval (F.schnorrSigKeyGen n (description n))).bind fun pksk =>
        fiatShamirNIZKPokGame (F.schnorrNIZKWordSigma (description n) (width n))
          (savedNIZKProver machine c e keyC keyD (width n) n) pksk.fst := by
    refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hmem => ?_
    exact wordNIZKPokGame_on_key_eq_fiatShamir F machine c e keyC keyD n (description n) (width n)
      prover (hpk (pk, sk) hmem) (hsaved pk (hpk (pk, sk) hmem))
  have hkey_rhs :
      (F.schnorrIdealKeyGen (description n)).bind (fun pksk =>
        fiatShamirNIZKPokGame (F.schnorrNIZKWordSigma (description n) (width n))
          (savedNIZKProver machine c e keyC keyD (width n) n) pksk.fst) =
      (((PMF.uniformOfFintype (ZMod (F.order (description n)))).map fun α =>
        (α, F.encode (description n) (α • F.generator (description n)))).bind fun key =>
        fiatShamirNIZKPokGame (F.schnorrNIZKWordSigma (description n) (width n))
          (savedNIZKProver machine c e keyC keyD (width n) n) key.snd) := by
    simp only [schnorrIdealKeyGen, PMF.bind_map]
    rfl
  have hkey_close : CloseTo
      (F.wordNIZKPokGame n (description n) (width n) prover)
      (((PMF.uniformOfFintype (ZMod (F.order (description n)))).map fun α =>
          (α, F.encode (description n) (α • F.generator (description n)))).bind fun key =>
        fiatShamirNIZKPokGame (F.schnorrNIZKWordSigma (description n) (width n))
          (savedNIZKProver machine c e keyC keyD (width n) n) key.snd)
      (1 / 2 ^ n : ℝ≥0) := by
    rw [hgame_eq, ← hkey_rhs]
    exact (F.closeTo_schnorrSigKeyGen n (description n)).symm.bind_left _
  have hworld := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hkey_close))
  have hpok := succProbability_fiatShamirNIZKPokKeyGen_le
    (F.schnorrNIZKWordSigma_specialSoundOn (description n) hwq)
    0 (savedNIZKProver machine c e keyC keyD (width n) n)
    (isQueryBounded_savedNIZKProver machine c e keyC keyD (width n) n)
  rw [← F.discreteLogGame_schnorrNIZKPokForkingAdversary machine c e keyC keyD width description n,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hpok
  cast_linarith

variable {F} in
/-- **Schnorr NIZK proof-of-knowledge security under discrete log**: for any deterministic family
of group descriptions of polynomial encoded length and computable challenge width `width n` with
`2 ^ width n ≤ F.order (description n)` and negligible `1 / 2 ^ width n`, if `F.DiscreteLog`
holds on `fun n => PMF.pure (description n)`, every uniform oracle-PPT word prover succeeds in
`wordNIZKPokGame` with negligible probability. -/
theorem DiscreteLog.negligible_wordNIZKPokGame {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    (prover : ℕ → List Bool → FunctionOracleComp Unit (List Bool × List Bool))
    (hprover : IsOraclePPT (encProd encBits encBits) prover) :
    Negligible fun n =>
      Game.succProbability (F.wordNIZKPokGame n (description n) (width n) (prover n)) := by
  obtain ⟨genC, genD, hgenLength⟩ := F.isPPTOn_schnorrSigKeyGen.length_le
  obtain ⟨keyC, keyD, hinputBound⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n =>
        genC * (2 * (n + (F.encDesc (description n)).length + 2)) ^ genD by fun_prop)
  obtain ⟨k, Control, _, machine, c, e, _, _, hsaved⟩ :=
    hprover.exists_savedCoins_of_length_le keyC keyD
  have hadversary := F.isPPTOn_schnorrNIZKPokForkingAdversary machine c e keyC keyD hwidth
  have hbreak := hDL _ hadversary
  have hbudget := polynomiallyBounded_savedCoinBudget c e keyC keyD
  have hpk : ∀ n pksk, pksk ∈ (ProbComp.eval (F.schnorrSigKeyGen n (description n))).support →
      pksk.fst.length ≤ keyC * (n + 1) ^ keyD := fun n pksk hmem => by
    refine (length_le_encProd_left encBits encBits pksk).trans
      ((hgenLength (n, description n) pksk hmem).trans ?_)
    have hlen : (encProd encUnary F.encDesc (n, description n)).length + 1 ≤
        2 * (n + (F.encDesc (description n)).length + 2) := by enc_len
    exact (Nat.mul_le_mul_left genC (Nat.pow_le_pow_left hlen genD)).trans (hinputBound n)
  have hbound : ∀ n, (Game.succProbability
      (F.wordNIZKPokGame n (description n) (width n) (prover n)) : ℝ) ≤
      (savedCoinBudget c e keyC keyD n + 1) / 2 ^ width n +
        √((savedCoinBudget c e keyC keyD n + 1) *
          Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
            (F.schnorrNIZKPokForkingAdversary machine c e keyC keyD width) n)) +
        1 / 2 ^ n := fun n =>
    F.succProbability_wordNIZKPokGame_bound machine c e keyC keyD description width (prover n) n
      (hwq n) (hpk n) (hsaved n)
  negligible using hbound

end Law

end Cslib.Crypto.PrimeOrderGroupFamily
