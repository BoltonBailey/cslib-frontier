/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Crypto.Protocols.OT.BaseOTFromKEM
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Families
import CslibFrontier.Computability.Probabilistic.BoundedUniform
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Game.HybridInterval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict-PPT Asymptotic Security of Oblivious-KEM Base-OT

Lifts the concrete per-instance 2-message Base-OT construction in
`CslibFrontier/Crypto/Protocols/OT/BaseOTFromKEM.lean` to a uniform asymptotic family
`ObliviousKEMFamily` over word-encoded keys/ciphertexts (`List Bool`) and growing bit-string seeds
and messages (`BitString (seedLen n)`, `BitString (msgLen n)`), with growing batch size
`d n = (γ n).length`.

Because seeds and messages are bit strings sampled by fair-coin `BitString.sampleList` and the
hybrid slot index is drawn by bounded rejection sampling
`ProbComp.sampleUniformInterval (γ n).length n` (valid for every batch size `d n`, without any
power-of-two restriction on `d n`, carrying the explicit `2⁻ⁿ` truncation error via
`Game.advantage_hybrid_interval_le`), every reduction and simulator in this module is certified
uniformly in the unary security parameter `n : ℕ` against infinite word carriers:

* **Reductions (`senderRandHybridDist`, `recvRandHybridDist`):** both randomized-index hybrid
  reductions invoke `ObliviousKEM.senderHybridDist` / `ObliviousKEM.recvHybridDist` at the
  bounded-rejection-sampled slot and are proved distributionally equal to private `List.mapM`-based
  word realizations, yielding uniform strict-PPT certificates `isPPT_senderRandHybridDist` and
  `isPPTOn_recvRandHybridDist`.
* **Simulators (`wordSimOTSender`, `wordSimOTReceiver`):** uniform strict-PPT word realizations
  proved distributionally equal to `simOTSender` and `simOTReceiver` under their view encodings
  (`eval_wordSimOTSender_eq`, `eval_wordSimOTReceiver_eq`, `isPPTOn_wordSimOTSender`,
  `isPPTOn_wordSimOTReceiver`), certifying simulator efficiency alongside the security headlines.
* **Asymptotic headlines (`negligible_corruptSenderAdvantage_of_obliviousPkInd`,
  `negligible_corruptReceiverAdvantage_of_obliviousEncapsInd`):** deduce `Negligible` corrupted
  OT-Sender and declared-state corrupted OT-Receiver advantages from the named primitive
  assumptions `ObliviousPkInd` (`obliviousPkRealGame` vs. `obliviousPkRandGame`) and
  `ObliviousEncapsInd` (`obliviousEncapsRealGame` vs. `obliviousEncapsRandGame`), plus
  `Negligible F.failProb`.

## Scope and model boundaries

* **Bit-string seed and message spaces & silent normalization:** Uniform sampling uses
  `BitString.sampleList` (exact uniformity on `2^(seedLen n)` and `2^(msgLen n)`), avoiding
  non-dyadic exact-sampling obstructions. `ObliviousKEMFamily.at` and `typedMessages` normalize
  arbitrary `List Bool` values into `BitString (msgLen n)` via `BitString.ofList` (zero-padding
  short lists and truncating longer lists), and out-of-range message indices default to `0` via
  `List.getD`; `obliviousEncapsRealGame` passes raw `F.encaps` keys, so families whose encapsulated
  keys differ in length from `msgLen n` with non-negligible probability fail `ObliviousEncapsInd`.
* **Declared-state semi-honest views & primitive assumptions:** The asymptotic theorems quantify
  over deterministic polynomial-time input schedules `(m, γ)` (`ComputableInPolyTime`) and uniform
  strict-PPT distinguishers `D` reading the framed word views (`WordBaseOTSenderView`,
  `WordBaseOTReceiverView`). Omitted `sendFlight2` coins/reply and `keyGen` internal coins match
  `BaseOT.lean` and `BaseOTFromKEM.lean` (declared-state semi-honest receiver security, strictly
  weaker than coin-revealing security; honest-party PPT certificates for `recvFlight1`,
  `sendFlight2`, `recvFinalize`, polytime `F.decaps`, and any coin-revealing `MPC.Protocol`
  adapter are deferred under #13167 / #5293). `ObliviousPkInd` and `ObliviousEncapsInd` are
  primitive-specific assumptions novel to this library (registered in
  `manual/programs-crypto-and-probability/assumptions.md`). `ObliviousEncapsInd` is not implied by
  real-key IND-CPA plus `ObliviousPkInd` (because the distinguisher receives the oblivious sampling
  seed `s`), nor does it alone imply either property (as witnessed by `witnessRecvFamily` below);
  together, the two notions imply real-key IND-CPA for efficient families (strict-PPT `F.encaps`,
  polytime `F.obliviousPk`, and unary-polytime `F.msgLen`; not proved here).

## Main definitions

* `Cslib.Crypto.Protocols.OT.WordMsgPair`, `Cslib.Crypto.Protocols.OT.WordPKPair`,
  `Cslib.Crypto.Protocols.OT.WordOTMsg2Slot`,
  `Cslib.Crypto.Protocols.OT.WordKemOTReceiverState`,
  `Cslib.Crypto.Protocols.OT.WordBaseOTSenderView`,
  `Cslib.Crypto.Protocols.OT.WordBaseOTReceiverView`: named word-level OT record structures.
* `Cslib.Crypto.Protocols.OT.encWordMsgPair`, `Cslib.Crypto.Protocols.OT.encWordPKPair`,
  `Cslib.Crypto.Protocols.OT.encWordOTMsg2Slot`,
  `Cslib.Crypto.Protocols.OT.encWordKemOTReceiverState`,
  `Cslib.Crypto.Protocols.OT.encObliviousEncapsChallenge`,
  `Cslib.Crypto.Protocols.OT.encTwoMsgBaseOTReceiverTranscript`,
  `Cslib.Crypto.Protocols.OT.encWordBaseOTSenderView`,
  `Cslib.Crypto.Protocols.OT.encWordBaseOTReceiverView`: framed structure encodings and named
  compound encoding abbreviations (`encWordObliviousEncapsChallenge`, `encWordObliviousEncapsInput`,
  `encWordBaseOTSenderViewInput`, `encWordBaseOTRecvTranscript`, `encWordBaseOTReceiverViewInput`,
  `encWordBaseOTRecvSimInput`).
* `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.at`: word-level family of oblivious-key KEMs
  indexed by `n : ℕ` with its per-parameter `ObliviousKEM` specialization.
* `Cslib.Crypto.Protocols.OT.encodeWordPKPair`,
  `Cslib.Crypto.Protocols.OT.encodeWordOTMsg2Slot`,
  `Cslib.Crypto.Protocols.OT.encodeWordKemOTReceiverState`,
  `Cslib.Crypto.Protocols.OT.encodeWordRecvTranscript`,
  `Cslib.Crypto.Protocols.OT.encodeWordSenderView`,
  `Cslib.Crypto.Protocols.OT.encodeWordReceiverView`,
  `Cslib.Crypto.Protocols.OT.typedChoices`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.typedMessages`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.typedSenderDist`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.typedRecvDist`: typed-to-word view encoders and
  schedule/distinguisher bridges defining what word distinguishers observe.
* `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.obliviousPkRealGame`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.obliviousPkRandGame`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.obliviousEncapsRealGame`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.obliviousEncapsRandGame`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.ObliviousPkInd`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.ObliviousEncapsInd`: asymptotic key and
  seed-revealing encapsulation games and their named primitive-specific security assumptions.
* `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.senderRandHybridDist`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.recvRandHybridDist`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.wordSimOTSender`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.wordSimOTReceiver`: uniform randomized-index hybrid
  reductions and word-level simulator implementations.

## Main results

* `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.isPPT_senderRandHybridDist`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.isPPTOn_recvRandHybridDist`: uniform strict-PPT
  certificates for both randomized-index hybrid reductions.
* `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.isPPTOn_wordSimOTSender`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.isPPTOn_wordSimOTReceiver`: uniform strict-PPT
  certificates for both corrupted-party simulators (with distributional equalities
  `eval_wordSimOTSender_eq`, `eval_wordSimOTReceiver_eq`).
* `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.corruptSenderAdvantage_interval_le`,
  `Cslib.Crypto.Protocols.OT.ObliviousKEMFamily.corruptReceiverAdvantage_interval_le`: concrete
  randomized-index hybrid bounds carrying the `(2 ^ n)⁻¹` sampler failure term.
* `ObliviousKEMFamily.negligible_corruptSenderAdvantage_of_obliviousPkInd`,
  `ObliviousKEMFamily.negligible_corruptReceiverAdvantage_of_obliviousEncapsInd`: uniform
  asymptotic semi-honest corrupted OT-Sender and declared-state corrupted OT-Receiver security
  under `ObliviousPkInd` and `ObliviousEncapsInd`.
-/

public section

namespace Cslib.Crypto.Protocols.OT

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ## 1. Word-Level OT Structures and Framed Encodings -/

/-- Word-encoded OT-Sender message pair `(m0, m1)` for one slot. -/
@[ext] structure WordMsgPair where
  /-- Message for choice bit `false`. -/
  m0 : List Bool
  /-- Message for choice bit `true`. -/
  m1 : List Bool
  deriving DecidableEq

/-- Word-encoded first-flight public-key pair `(pk0, pk1)` for one OT slot. -/
@[ext] structure WordPKPair where
  /-- Public key for branch `false`. -/
  pk0 : List Bool
  /-- Public key for branch `true`. -/
  pk1 : List Bool
  deriving DecidableEq

/-- Word-encoded second-flight ciphertext and masked-message pair for one OT slot. -/
@[ext] structure WordOTMsg2Slot where
  /-- Ciphertext for branch `false`. -/
  ct0 : List Bool
  /-- Masked message for branch `false`. -/
  pad0 : List Bool
  /-- Ciphertext for branch `true`. -/
  ct1 : List Bool
  /-- Masked message for branch `true`. -/
  pad1 : List Bool
  deriving DecidableEq

/-- Word-encoded declared OT-Receiver state across all slots. -/
@[ext] structure WordKemOTReceiverState where
  /-- Receiver's choice bits `γ`. -/
  choices : List Bool
  /-- Real KEM secret keys on the chosen branch of each slot. -/
  sks : List (List Bool)
  /-- Oblivious sampling seeds on the unchosen branch of each slot. -/
  fakeSeeds : List (List Bool)
  deriving DecidableEq

/-- Word-encoded corrupted OT-Sender view paired with the receiver's output messages. -/
@[ext] structure WordBaseOTSenderView where
  /-- Incoming first-flight public-key pairs across all slots. -/
  msg1 : List WordPKPair
  /-- Receiver's chosen output messages across all slots. -/
  chosen : List (List Bool)
  deriving DecidableEq

/-- Word-encoded corrupted OT-Receiver view: chosen messages paired with the receiver's declared
2-message transcript. -/
@[ext] structure WordBaseOTReceiverView where
  /-- Receiver's chosen output messages across all slots. -/
  chosen : List (List Bool)
  /-- Declared 2-message OT-Receiver transcript `(state, msg1, msg2)`. -/
  transcript : TwoMsgBaseOTReceiverTranscript (List WordPKPair) WordKemOTReceiverState
    (List WordOTMsg2Slot)
  deriving DecidableEq

private structure WordKemOTRecvSlot where
  sk : List Bool
  fakeSeed : List Bool
  msg1Slot : WordPKPair
  msg2Slot : WordOTMsg2Slot
  deriving DecidableEq

section Encodings

variable {Seed CT Msg Msg1 StR Msg2 : Type}

/-- Framed encoding of `WordMsgPair` in field order `m0, m1`: `m0` is length-framed via `encProd`
with `encBits`, and `m1` is the trailing `encBits` field. -/
enc_structure encWordMsgPair : WordMsgPair where
  m0 : encBits, m1 : encBits

/-- Framed encoding of `WordPKPair` in field order `pk0, pk1`: `pk0` is length-framed via `encProd`
with `encBits`, and `pk1` is the trailing `encBits` field. -/
enc_structure encWordPKPair : WordPKPair where
  pk0 : encBits, pk1 : encBits

/-- Framed encoding of `WordOTMsg2Slot` in field order `ct0, pad0, ct1, pad1`: the first three
`encBits` fields are length-framed via `encProd`, and `pad1` is the trailing `encBits` field. -/
enc_structure encWordOTMsg2Slot : WordOTMsg2Slot where
  ct0 : encBits, pad0 : encBits, ct1 : encBits, pad1 : encBits

/-- Framed encoding of `WordKemOTReceiverState` in field order `choices, sks, fakeSeeds`: `choices`
(`encBits`) and `sks` (`encList encBits`) are length-framed via `encProd`, and `fakeSeeds`
(`encList encBits`) is the trailing field. -/
enc_structure encWordKemOTReceiverState : WordKemOTReceiverState where
  choices : encBits, sks : (encList encBits), fakeSeeds : (encList encBits)

/-- Framed encoding of `ObliviousEncapsChallenge Seed CT Msg` in field order `seed, ct, key`:
`seed` (`eSeed`) and `ct` (`eCT`) are length-framed via `encProd`, and `key` (`eMsg`) is the
trailing field. -/
enc_structure encObliviousEncapsChallenge (eSeed : Seed ↪ List Bool)
    (eCT : CT ↪ List Bool) (eMsg : Msg ↪ List Bool) : ObliviousEncapsChallenge Seed CT Msg where
  seed : eSeed, ct : eCT, key : eMsg

/-- Framed encoding of `TwoMsgBaseOTReceiverTranscript Msg1 StR Msg2` in declaration field order
`state, msg1, msg2` (matching parameter order `eStR, eMsg1, eMsg2`): `state` (`eStR`) and `msg1`
(`eMsg1`) are length-framed via `encProd`, and `msg2` (`eMsg2`) is the trailing field. -/
enc_structure encTwoMsgBaseOTReceiverTranscript (eStR : StR ↪ List Bool)
    (eMsg1 : Msg1 ↪ List Bool) (eMsg2 : Msg2 ↪ List Bool) :
    TwoMsgBaseOTReceiverTranscript Msg1 StR Msg2 where
  state : eStR, msg1 : eMsg1, msg2 : eMsg2

/-- Framed encoding of `WordBaseOTSenderView` in field order `msg1, chosen`: `msg1`
(`encList encWordPKPair`) is length-framed via `encProd`, and `chosen` (`encList encBits`) is the
trailing field. -/
enc_structure encWordBaseOTSenderView : WordBaseOTSenderView where
  msg1 : (encList encWordPKPair), chosen : (encList encBits)

/-- Named encoding of a word-level 2-message OT-Receiver transcript
(`state, msg1, msg2` framed via `encTwoMsgBaseOTReceiverTranscript`). -/
abbrev encWordBaseOTRecvTranscript :
    TwoMsgBaseOTReceiverTranscript (List WordPKPair) WordKemOTReceiverState (List WordOTMsg2Slot) ↪
      List Bool :=
  encTwoMsgBaseOTReceiverTranscript encWordKemOTReceiverState (encList encWordPKPair)
    (encList encWordOTMsg2Slot)

/-- Framed encoding of `WordBaseOTReceiverView` in field order `chosen, transcript`: `chosen`
(`encList encBits`) is length-framed via `encProd`, and `transcript`
(`encWordBaseOTRecvTranscript`) is the trailing field. -/
enc_structure encWordBaseOTReceiverView : WordBaseOTReceiverView where
  chosen : (encList encBits), transcript : encWordBaseOTRecvTranscript

/-- Named encoding of word-level `ObliviousEncapsChallenge`: `seed` and `ct` (`encBits`) are
length-framed via `encObliviousEncapsChallenge`, and `key` (`encBits`) is the trailing field. -/
abbrev encWordObliviousEncapsChallenge :
    ObliviousEncapsChallenge (List Bool) (List Bool) (List Bool) ↪ List Bool :=
  encObliviousEncapsChallenge encBits encBits encBits

/-- Named encoding of `(1ⁿ, chal)` for word-level oblivious-encapsulation distinguishers: `n`
(`encUnary`) is length-framed via `encProd`, and `chal` (`encWordObliviousEncapsChallenge`) is
trailing. -/
abbrev encWordObliviousEncapsInput :
    ℕ × ObliviousEncapsChallenge (List Bool) (List Bool) (List Bool) ↪ List Bool :=
  encProd encUnary encWordObliviousEncapsChallenge

/-- Named encoding of `(1ⁿ, view)` for word-level corrupted OT-Sender distinguishers: `n`
(`encUnary`) is length-framed via `encProd`, and `view` (`encWordBaseOTSenderView`) is
trailing. -/
abbrev encWordBaseOTSenderViewInput : ℕ × WordBaseOTSenderView ↪ List Bool :=
  encProd encUnary encWordBaseOTSenderView

/-- Named encoding of `(1ⁿ, view)` for word-level corrupted OT-Receiver distinguishers: `n`
(`encUnary`) is length-framed via `encProd`, and `view` (`encWordBaseOTReceiverView`) is
trailing. -/
abbrev encWordBaseOTReceiverViewInput : ℕ × WordBaseOTReceiverView ↪ List Bool :=
  encProd encUnary encWordBaseOTReceiverView

/-- Named encoding of `(1ⁿ, γ, chosen)` for the word-level corrupted OT-Receiver simulator: `n`
(`encUnary`) and `γ` (`encBits`) are length-framed via nested `encProd`, and `chosen`
(`encList encBits`) is trailing. -/
abbrev encWordBaseOTRecvSimInput : ℕ × List Bool × List (List Bool) ↪ List Bool :=
  encProd encUnary (encProd encBits (encList encBits))

end Encodings

/-! ## 2. Uniform Oblivious-KEM Family and Typed/Word Bridges -/

/-- A word-level family of plain-model oblivious-key KEMs indexed by unary security parameter
`n : ℕ`, with seed bit-length `seedLen n` and key/message bit-length `msgLen n`. -/
structure ObliviousKEMFamily where
  /-- Bit-length of an oblivious-key sampling seed at security parameter `n`. -/
  seedLen : ℕ → ℕ
  /-- Target bit-length of normalized `BitString (msgLen n)` keys and OT messages at security
  parameter `n`. Raw `encaps`/`decaps` outputs are not length-constrained in the structure;
  `ObliviousKEMFamily.at` normalizes them via `BitString.ofList` (zero-padding short bit lists and
  truncating longer ones). -/
  msgLen : ℕ → ℕ
  /-- Probabilistic key generation `(pk, sk) ← keyGen n`. -/
  keyGen : ℕ → ProbComp (List Bool × List Bool)
  /-- Probabilistic encapsulation `(ct, key) ← encaps n pk`. -/
  encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)
  /-- Deterministic decapsulation `decaps n sk ct`. -/
  decaps : ℕ → List Bool → List Bool → Option (List Bool)
  /-- Deterministic oblivious public-key map `obliviousPk n seed`. -/
  obliviousPk : ℕ → List Bool → List Bool
  /-- Decapsulation failure probability upper bound at security parameter `n`. -/
  failProb : ℕ → ℝ≥0 := fun _ => 0
  /-- Decapsulation fails on honest `(keyGen, encaps)` with probability at most `failProb n`. -/
  decapsCorrect : ∀ n,
    (ProbComp.eval do
      let (pk, sk) ← keyGen n
      let (ct, key) ← encaps n pk
      return (decaps n sk ct, some key)).toOuterMeasure {p | p.1 ≠ p.2} ≤ (failProb n : ℝ≥0∞)

/-- Specialize an `ObliviousKEMFamily` at security parameter `n` to a concrete `ObliviousKEM` over
`BitString (F.seedLen n)` seeds and `BitString (F.msgLen n)` keys/messages. Raw key words returned
by `F.encaps n` and `F.decaps n` are normalized via `BitString.ofList (F.msgLen n)` (zero-padding
short words and truncating longer ones). -/
@[expose] def ObliviousKEMFamily.at (F : ObliviousKEMFamily) (n : ℕ) :
    ObliviousKEM (List Bool) (List Bool) (BitString (F.seedLen n)) (List Bool)
      (BitString (F.msgLen n)) where
  keyGen := F.keyGen n
  encaps pk := do
    let (ct, key) ← F.encaps n pk
    return (ct, BitString.ofList (F.msgLen n) key)
  decaps sk ct := (F.decaps n sk ct).map (BitString.ofList (F.msgLen n))
  obliviousPk s := F.obliviousPk n (List.ofFn s)
  failProb := F.failProb n
  decapsCorrect := by
    have hMap :
        (ProbComp.eval do
          let (pk, sk) ← F.keyGen n
          let (ct, key) ← (do
            let (ct, key) ← F.encaps n pk
            return (ct, BitString.ofList (F.msgLen n) key))
          return ((F.decaps n sk ct).map (BitString.ofList (F.msgLen n)), some key)) =
        (ProbComp.eval do
          let (pk, sk) ← F.keyGen n
          let (ct, key) ← F.encaps n pk
          return (F.decaps n sk ct, some key)).map
            (fun p => (p.1.map (BitString.ofList (F.msgLen n)),
              p.2.map (BitString.ofList (F.msgLen n)))) := by
      simp only [pmf_norm, Option.map_some]
    rw [hMap, PMF.toOuterMeasure_map_apply]
    have hSub :
        (fun p : Option (List Bool) × Option (List Bool) =>
          (p.1.map (BitString.ofList (F.msgLen n)),
            p.2.map (BitString.ofList (F.msgLen n)))) ⁻¹' {p | p.1 ≠ p.2} ⊆
        {p | p.1 ≠ p.2} := by
      intro p hp heq
      exact hp (by simp [heq])
    exact ((ProbComp.eval _).toOuterMeasure.mono hSub).trans (F.decapsCorrect n)

/-- Encode a two-branch public-key function `Bool → List Bool` as a `WordPKPair`. -/
@[expose] def encodeWordPKPair (f : Bool → List Bool) : WordPKPair := ⟨f false, f true⟩

/-- Encode a two-branch second-flight ciphertext/message slot as a `WordOTMsg2Slot`. -/
@[expose] def encodeWordOTMsg2Slot {k : ℕ} (f : Bool → List Bool × BitString k) :
    WordOTMsg2Slot :=
  ⟨(f false).1, List.ofFn (f false).2, (f true).1, List.ofFn (f true).2⟩

/-- Encode a typed `KemOTReceiverState` over `BitString` seeds as `WordKemOTReceiverState`. -/
@[expose] def encodeWordKemOTReceiverState {d sLen : ℕ}
    (st : KemOTReceiverState d (List Bool) (BitString sLen)) : WordKemOTReceiverState :=
  ⟨List.ofFn st.choices, List.ofFn st.sks, List.ofFn fun i => List.ofFn (st.fakeSeeds i)⟩

/-- Encode a typed 2-message OT-Receiver transcript into word lists. -/
@[expose] def encodeWordRecvTranscript {d sLen mLen : ℕ}
    (tr : TwoMsgBaseOTReceiverTranscript (Fin d → Bool → List Bool)
      (KemOTReceiverState d (List Bool) (BitString sLen))
      (Fin d → Bool → List Bool × BitString mLen)) :
    TwoMsgBaseOTReceiverTranscript (List WordPKPair) WordKemOTReceiverState
      (List WordOTMsg2Slot) :=
  ⟨encodeWordKemOTReceiverState tr.state,
    List.ofFn fun i => encodeWordPKPair (tr.msg1 i),
    List.ofFn fun i => encodeWordOTMsg2Slot (tr.msg2 i)⟩

/-- Encode a typed corrupted OT-Sender view `(msg1, chosen)` as `WordBaseOTSenderView`. -/
@[expose] def encodeWordSenderView {d mLen : ℕ}
    (v : (Fin d → Bool → List Bool) × (Fin d → BitString mLen)) : WordBaseOTSenderView :=
  ⟨List.ofFn fun i => encodeWordPKPair (v.1 i), List.ofFn fun i => List.ofFn (v.2 i)⟩

/-- Encode a typed corrupted OT-Receiver view `(chosen, tr)` as `WordBaseOTReceiverView`. -/
@[expose] def encodeWordReceiverView {d sLen mLen : ℕ}
    (v : (Fin d → BitString mLen) × TwoMsgBaseOTReceiverTranscript (Fin d → Bool → List Bool)
      (KemOTReceiverState d (List Bool) (BitString sLen))
      (Fin d → Bool → List Bool × BitString mLen)) : WordBaseOTReceiverView :=
  ⟨List.ofFn fun i => List.ofFn (v.1 i), encodeWordRecvTranscript v.2⟩

/-- Interpret a choice-bit list `γ n` as `Fin (γ n).length → Bool`. -/
@[expose] def typedChoices (γ : ℕ → List Bool) (n : ℕ) : Fin (γ n).length → Bool :=
  fun i => (γ n)[i]

/-- Interpret a word message-pair list `m n` as typed `BitString (F.msgLen n)` message pairs for
each slot of `γ n`. Slots beyond `(m n).length` default to `⟨[], []⟩` (all-zero bit strings), and
individual message words are normalized to `F.msgLen n` bits via `BitString.ofList` (zero-padding
short words and truncating longer ones). -/
@[expose] def ObliviousKEMFamily.typedMessages (F : ObliviousKEMFamily)
    (m : ℕ → List WordMsgPair) (γ : ℕ → List Bool) (n : ℕ) :
    Fin (γ n).length → Bool → BitString (F.msgLen n) :=
  fun i b =>
    let pair := (m n).getD i.val ⟨[], []⟩
    BitString.ofList (F.msgLen n) (if b then pair.m1 else pair.m0)

/-- Pull a word-level corrupted OT-Sender distinguisher `D` back along `encodeWordSenderView`. -/
@[expose] def ObliviousKEMFamily.typedSenderDist (F : ObliviousKEMFamily) (γ : ℕ → List Bool)
    (D : ℕ → WordBaseOTSenderView → ProbComp Bool) (n : ℕ) :
    (Fin (γ n).length → Bool → List Bool) × (Fin (γ n).length → BitString (F.msgLen n)) →
      ProbComp Bool :=
  fun v => D n (encodeWordSenderView v)

/-- Pull a word-level corrupted OT-Receiver distinguisher `D` back along
`encodeWordReceiverView`. -/
@[expose] def ObliviousKEMFamily.typedRecvDist (F : ObliviousKEMFamily) (γ : ℕ → List Bool)
    (D : ℕ → WordBaseOTReceiverView → ProbComp Bool) (n : ℕ) :
    (Fin (γ n).length → BitString (F.msgLen n)) ×
      TwoMsgBaseOTReceiverTranscript (Fin (γ n).length → Bool → List Bool)
        (KemOTReceiverState (γ n).length (List Bool) (BitString (F.seedLen n)))
        (Fin (γ n).length → Bool → List Bool × BitString (F.msgLen n)) →
      ProbComp Bool :=
  fun v => D n (encodeWordReceiverView v)

/-! ## 3. Asymptotic Public-Key and Oblivious-Encapsulation Games -/

/-- Real KEM public-key distinguishing game at parameter `n`: draws `(pk, _) ← F.keyGen n` and
feeds `pk` to `D n`. Paired with `obliviousPkRandGame` in `ObliviousPkInd`. -/
@[expose] noncomputable def ObliviousKEMFamily.obliviousPkRealGame (F : ObliviousKEMFamily)
    (D : ℕ → List Bool → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let (pk, _) ← F.keyGen n
    D n pk

/-- Oblivious KEM public-key distinguishing game at parameter `n`: draws
`s ← BitString.sampleList (F.seedLen n)` and feeds `F.obliviousPk n s` to `D n`. Paired with
`obliviousPkRealGame` in `ObliviousPkInd`. -/
@[expose] noncomputable def ObliviousKEMFamily.obliviousPkRandGame (F : ObliviousKEMFamily)
    (D : ℕ → List Bool → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let s ← BitString.sampleList (F.seedLen n)
    D n (F.obliviousPk n s)

/-- Oblivious public-key indistinguishability for an `ObliviousKEMFamily`: honestly generated keys
from `F.keyGen n` are computationally indistinguishable from obliviously sampled keys
`F.obliviousPk n s` (`s ←$ BitString (F.seedLen n)`) against uniform strict-PPT distinguishers.

This assumption is novel to this library (no cited source states this uniform bit-string-seed form
over arbitrary `ObliviousKEMFamily` components). It is independent of real-key KEM IND-CPA: a
family whose `obliviousPk` matches its honest public-key distribution while `encaps` returns `pk`
as the key satisfies `ObliviousPkInd` yet breaks real-key IND-CPA, whereas an IND-CPA KEM whose
`obliviousPk` is constant breaks `ObliviousPkInd`. Together with `ObliviousEncapsInd`, it implies
real-key IND-CPA for efficient families (strict-PPT `F.encaps`, polytime `F.obliviousPk`, and
unary-polytime `F.msgLen`; not proved here). It is plausible for KEMs whose honest public keys are
uniform or pseudorandom in a space samplable from bit strings (such as DDH/ElGamal-style KEMs in
prime-order groups with uniform public keys, or LWE/MLWE KEMs whose public keys `(A, A s + e)` are
indistinguishable from uniform `(A, u)` under LWE/MLWE). -/
@[expose] def ObliviousKEMFamily.ObliviousPkInd (F : ObliviousKEMFamily) : Prop :=
  Game.Indistinguishable F.obliviousPkRealGame F.obliviousPkRandGame (IsPPT encBool)

/-- Real seed-revealing oblivious-key encapsulation game at parameter `n`: draws
`s ← BitString.sampleList (F.seedLen n)`, encapsulates `(ct, key) ← F.encaps n (F.obliviousPk n s)`
(passing the raw word `key` without truncation/padding), and feeds `⟨s, ct, key⟩` to `D n`.
Paired with `obliviousEncapsRandGame` in `ObliviousEncapsInd`. -/
@[expose] noncomputable def ObliviousKEMFamily.obliviousEncapsRealGame (F : ObliviousKEMFamily)
    (D : ℕ → ObliviousEncapsChallenge (List Bool) (List Bool) (List Bool) → ProbComp Bool)
    (n : ℕ) : Game :=
  ProbComp.eval do
    let s ← BitString.sampleList (F.seedLen n)
    let (ct, key) ← F.encaps n (F.obliviousPk n s)
    D n ⟨s, ct, key⟩

/-- Random-key seed-revealing oblivious-key encapsulation game at parameter `n`: replaces the
encapsulated key with a fresh uniform `msgLen n`-bit string `u ← BitString.sampleList (F.msgLen n)`
while still exposing the oblivious sampling seed `s`. Families whose real `F.encaps` returns keys
of length `≠ msgLen n` with non-negligible probability are distinguishable from this game by
length. -/
@[expose] noncomputable def ObliviousKEMFamily.obliviousEncapsRandGame (F : ObliviousKEMFamily)
    (D : ℕ → ObliviousEncapsChallenge (List Bool) (List Bool) (List Bool) → ProbComp Bool)
    (n : ℕ) : Game :=
  ProbComp.eval do
    let s ← BitString.sampleList (F.seedLen n)
    let (ct, _) ← F.encaps n (F.obliviousPk n s)
    let u ← BitString.sampleList (F.msgLen n)
    D n ⟨s, ct, u⟩

/-- Seed-revealing oblivious-encapsulation pseudorandomness for an `ObliviousKEMFamily`: given
both the oblivious sampling seed `s ←$ BitString (F.seedLen n)` and the ciphertext `ct` produced
under `F.obliviousPk n s`, the raw encapsulated key is computationally indistinguishable from a
fresh uniform `F.msgLen n`-bit string against uniform strict-PPT distinguishers.

This assumption is novel to this library (no cited source states this seed-revealing uniform
word-level form). It is not implied by real-key IND-CPA plus `ObliviousPkInd` (given an IND-CPA KEM
whose `keyGen` consumes `seedLen n` random bits, setting `obliviousPk` to output the public key
generated from coins `s` satisfies both yet leaks the secret key through `s`), and alone it implies
neither `ObliviousPkInd` nor real-key IND-CPA (an `ObliviousKEMFamily` whose `encaps` outputs a
uniform `msgLen n`-bit key on every oblivious key while `keyGen` returns a distinguishable key and
`encaps` leaks on real keys satisfies `ObliviousEncapsInd` while violating both). Together with
`ObliviousPkInd`, it implies real-key IND-CPA for efficient families (strict-PPT `F.encaps`,
polytime `F.obliviousPk`, and unary-polytime `F.msgLen`; not proved here). It is plausible when
`F.obliviousPk` maps a uniform seed `s` to a public key without revealing a decryption trapdoor
(for instance, hashing `s` onto a group element without a known discrete logarithm under
CDH/hashed-DH, or interpreting `s` as an unstructured LWE public key `(A, u)` without a short
secret under LWE/Dual-LWE). -/
@[expose] def ObliviousKEMFamily.ObliviousEncapsInd (F : ObliviousKEMFamily) : Prop :=
  Game.Indistinguishable F.obliviousEncapsRealGame F.obliviousEncapsRandGame
    (fun A => IsPPTOn encWordObliviousEncapsInput encBool fun p => A p.1 p.2)

/-! ## 4. Uniform Randomized-Index Reductions and Word-Level Realizations -/

/-- Uniform randomized-index corrupted OT-Sender hybrid reduction: draws `j? ← sampleUniformInterval
(γ n).length n` and runs `(F.at n).senderHybridDist` at slot `j` (outputting `false` on sampler
exhaustion). -/
noncomputable def ObliviousKEMFamily.senderRandHybridDist (F : ObliviousKEMFamily)
    (m : ℕ → List WordMsgPair) (γ : ℕ → List Bool)
    (D : ℕ → WordBaseOTSenderView → ProbComp Bool) (n : ℕ) (pk : List Bool) : ProbComp Bool := do
  let j? ← ProbComp.sampleUniformInterval (γ n).length n
  match j? with
  | none => pure false
  | some j =>
    if hj : j < (γ n).length then
      (F.at n).senderHybridDist (F.typedMessages m γ n) (typedChoices γ n)
        (F.typedSenderDist γ D n) ⟨j, hj⟩ pk
    else
      pure false

/-- Uniform randomized-index corrupted OT-Receiver hybrid reduction: draws
`j? ← sampleUniformInterval (γ n).length n` and runs `(F.at n).recvHybridDist` at slot `j`
(outputting `false` on sampler exhaustion). -/
noncomputable def ObliviousKEMFamily.recvRandHybridDist (F : ObliviousKEMFamily)
    (m : ℕ → List WordMsgPair) (γ : ℕ → List Bool)
    (D : ℕ → WordBaseOTReceiverView → ProbComp Bool) (n : ℕ)
    (chal : ObliviousEncapsChallenge (List Bool) (List Bool) (List Bool)) : ProbComp Bool := do
  let j? ← ProbComp.sampleUniformInterval (γ n).length n
  match j? with
  | none => pure false
  | some j =>
    if hj : j < (γ n).length then
      (F.at n).recvHybridDist (F.typedMessages m γ n) (typedChoices γ n)
        (F.typedRecvDist γ D n) ⟨j, hj⟩
        ⟨BitString.ofList (F.seedLen n) chal.seed, chal.ct,
          BitString.ofList (F.msgLen n) chal.key⟩
    else
      pure false

private noncomputable def wordSenderSlotReal (F : ObliviousKEMFamily) (n : ℕ) (b : Bool) :
    ProbComp WordPKPair := do
  let (pk, _) ← F.keyGen n
  let sFake ← BitString.sampleList (F.seedLen n)
  let fakePk := F.obliviousPk n sFake
  return if b then ⟨fakePk, pk⟩ else ⟨pk, fakePk⟩

private noncomputable def wordSenderSlotSim (F : ObliviousKEMFamily) (n : ℕ) :
    ProbComp WordPKPair := do
  let s0 ← BitString.sampleList (F.seedLen n)
  let s1 ← BitString.sampleList (F.seedLen n)
  return ⟨F.obliviousPk n s0, F.obliviousPk n s1⟩

private noncomputable def wordSenderSlotChallenge (F : ObliviousKEMFamily) (n : ℕ) (b : Bool)
    (pk : List Bool) : ProbComp WordPKPair := do
  let sFake ← BitString.sampleList (F.seedLen n)
  let fakePk := F.obliviousPk n sFake
  return if b then ⟨fakePk, pk⟩ else ⟨pk, fakePk⟩

private noncomputable def wordRecvSlotReal (F : ObliviousKEMFamily) (n : ℕ) (pair : WordMsgPair)
    (b : Bool) : ProbComp WordKemOTRecvSlot := do
  let (pk, sk) ← F.keyGen n
  let (realCT, realKey) ← F.encaps n pk
  let sFake ← BitString.sampleList (F.seedLen n)
  let fakePk := F.obliviousPk n sFake
  let (fakeCT, fakeKey) ← F.encaps n fakePk
  let mChosen := if b then pair.m1 else pair.m0
  let mUnchosen := if b then pair.m0 else pair.m1
  let realPad := BitString.listXor (F.msgLen n) [mChosen, realKey]
  let fakePad := BitString.listXor (F.msgLen n) [mUnchosen, fakeKey]
  let msg1 : WordPKPair := if b then ⟨fakePk, pk⟩ else ⟨pk, fakePk⟩
  let msg2 : WordOTMsg2Slot :=
    if b then ⟨fakeCT, fakePad, realCT, realPad⟩ else ⟨realCT, realPad, fakeCT, fakePad⟩
  return ⟨sk, sFake, msg1, msg2⟩

private noncomputable def wordRecvSlotSim (F : ObliviousKEMFamily) (n : ℕ) (b : Bool)
    (chosen : List Bool) : ProbComp WordKemOTRecvSlot := do
  let (pk, sk) ← F.keyGen n
  let (realCT, realKey) ← F.encaps n pk
  let sFake ← BitString.sampleList (F.seedLen n)
  let fakePk := F.obliviousPk n sFake
  let (fakeCT, _) ← F.encaps n fakePk
  let u ← BitString.sampleList (F.msgLen n)
  let realPad := BitString.listXor (F.msgLen n) [chosen, realKey]
  let msg1 : WordPKPair := if b then ⟨fakePk, pk⟩ else ⟨pk, fakePk⟩
  let msg2 : WordOTMsg2Slot :=
    if b then ⟨fakeCT, u, realCT, realPad⟩ else ⟨realCT, realPad, fakeCT, u⟩
  return ⟨sk, sFake, msg1, msg2⟩

private noncomputable def wordRecvSlotChallenge (F : ObliviousKEMFamily) (n : ℕ)
    (pair : WordMsgPair) (b : Bool)
    (chal : ObliviousEncapsChallenge (List Bool) (List Bool) (List Bool)) :
    ProbComp WordKemOTRecvSlot := do
  let (pk, sk) ← F.keyGen n
  let (realCT, realKey) ← F.encaps n pk
  let seedNorm := BitString.listXor (F.seedLen n) [chal.seed]
  let fakePk := F.obliviousPk n seedNorm
  let mChosen := if b then pair.m1 else pair.m0
  let mUnchosen := if b then pair.m0 else pair.m1
  let realPad := BitString.listXor (F.msgLen n) [mChosen, realKey]
  let fakePad := BitString.listXor (F.msgLen n) [mUnchosen, chal.key]
  let msg1 : WordPKPair := if b then ⟨fakePk, pk⟩ else ⟨pk, fakePk⟩
  let msg2 : WordOTMsg2Slot :=
    if b then ⟨chal.ct, fakePad, realCT, realPad⟩ else ⟨realCT, realPad, chal.ct, fakePad⟩
  return ⟨sk, seedNorm, msg1, msg2⟩

private noncomputable def wordRecvHybridSlot (F : ObliviousKEMFamily)
    (m : List WordMsgPair) (γ : List Bool) (n j i : ℕ)
    (chal : ObliviousEncapsChallenge (List Bool) (List Bool) (List Bool)) :
    ProbComp WordKemOTRecvSlot :=
  let pair := m.getD i ⟨[], []⟩
  let bi := γ.getD i false
  if i < j then
    wordRecvSlotSim F n bi (if bi then pair.m1 else pair.m0)
  else if i = j then
    wordRecvSlotChallenge F n pair bi chal
  else
    wordRecvSlotReal F n pair bi

private def packWordRecvTranscript (γ : List Bool) (slots : List WordKemOTRecvSlot) :
    TwoMsgBaseOTReceiverTranscript (List WordPKPair) WordKemOTReceiverState
      (List WordOTMsg2Slot) :=
  ⟨⟨γ, slots.map (·.sk), slots.map (·.fakeSeed)⟩,
    slots.map (·.msg1Slot), slots.map (·.msg2Slot)⟩

private noncomputable def senderWordReduction (F : ObliviousKEMFamily)
    (m : ℕ → List WordMsgPair) (γ : ℕ → List Bool)
    (D : ℕ → WordBaseOTSenderView → ProbComp Bool) (n : ℕ) (pk : List Bool) : ProbComp Bool := do
  let d := (γ n).length
  let j? ← ProbComp.sampleUniformInterval d n
  match j? with
  | none => pure false
  | some j =>
    if j < d then
      let slots ← (List.range d).mapM fun i =>
        if i < j then
          wordSenderSlotSim F n
        else if i = j then
          wordSenderSlotChallenge F n ((γ n).getD i false) pk
        else
          wordSenderSlotReal F n ((γ n).getD i false)
      let chosen := (List.range d).map fun i =>
        let pair := (m n).getD i ⟨[], []⟩
        BitString.listXor (F.msgLen n) [if (γ n).getD i false then pair.m1 else pair.m0]
      D n ⟨slots, chosen⟩
    else
      pure false

private noncomputable def recvWordReduction (F : ObliviousKEMFamily)
    (m : ℕ → List WordMsgPair) (γ : ℕ → List Bool)
    (D : ℕ → WordBaseOTReceiverView → ProbComp Bool) (n : ℕ)
    (chal : ObliviousEncapsChallenge (List Bool) (List Bool) (List Bool)) : ProbComp Bool := do
  let d := (γ n).length
  let j? ← ProbComp.sampleUniformInterval d n
  match j? with
  | none => pure false
  | some j =>
    if j < d then
      let slots ← (List.range d).mapM fun i => wordRecvHybridSlot F (m n) (γ n) n j i chal
      let chosen := (List.range d).map fun i =>
        let pair := (m n).getD i ⟨[], []⟩
        BitString.listXor (F.msgLen n) [if (γ n).getD i false then pair.m1 else pair.m0]
      D n ⟨chosen, packWordRecvTranscript (γ n) slots⟩
    else
      pure false

/-- Word-level `List.mapM` implementation of the corrupted OT-Sender simulator `simOTSender`. -/
noncomputable def ObliviousKEMFamily.wordSimOTSender (F : ObliviousKEMFamily)
    (n d : ℕ) : ProbComp (List WordPKPair) :=
  (List.range d).mapM fun _ => wordSenderSlotSim F n

/-- Word-level `List.mapM` implementation of the corrupted OT-Receiver simulator `simOTReceiver`.
Out-of-range `chosen` entries default to `[]`, which `BitString.listXor (F.msgLen n)` zero-pads to
`F.msgLen n` bits. -/
noncomputable def ObliviousKEMFamily.wordSimOTReceiver (F : ObliviousKEMFamily)
    (n : ℕ) (γ : List Bool) (chosen : List (List Bool)) :
    ProbComp (TwoMsgBaseOTReceiverTranscript (List WordPKPair) WordKemOTReceiverState
      (List WordOTMsg2Slot)) := do
  let slots ← (List.range γ.length).mapM fun i =>
    wordRecvSlotSim F n (γ.getD i false) (chosen.getD i [])
  return packWordRecvTranscript γ slots

/-! ## 5. Distributional Equivalence Between Word and Typed Programs -/

private theorem listXor_singleton_eq_ofFn (k : ℕ) (w : List Bool) :
    BitString.listXor k [w] = List.ofFn (BitString.ofList k w) := by
  have h := BitString.listXor_eq_ofFn_sum k ![w]
  simpa [List.ofFn_succ, Fin.sum_univ_one] using h

private theorem eval_mapM_range_eq_pi_map {d : ℕ} {α β : Type}
    (w : ℕ → ProbComp β) (t : Fin d → ProbComp α) (enc : α → β)
    (hslot : ∀ i : Fin d, ProbComp.eval (w i.val) = (ProbComp.eval (t i)).map enc) :
    ProbComp.eval ((List.range d).mapM w) =
      (ProbComp.eval (OracleComp.pi t)).map fun f => List.ofFn fun i => enc (f i) := by
  rw [ProbComp.eval_mapM_range, ProbComp.eval_pi_eq_piFin]
  have hpi : (PMF.piFin fun i : Fin d => ProbComp.eval (w i.val)) =
      (PMF.piFin fun i : Fin d => ProbComp.eval (t i)).map fun f i => enc (f i) := by
    rw [← PMF.piFin_map]
    exact congrArg PMF.piFin (funext hslot)
  rw [hpi, PMF.map_comp]
  rfl

private theorem eval_mapM_range_hybrid_eq_pi_update {d j : ℕ} (hj : j < d) {α β : Type}
    (wSim wChal wReal : ℕ → ProbComp β)
    (tReal tSim : Fin d → ProbComp α) (tChal : ProbComp α) (enc : α → β)
    (hSim : ∀ i : Fin d, ProbComp.eval (wSim i.val) = (ProbComp.eval (tSim i)).map enc)
    (hChal : ProbComp.eval (wChal j) = (ProbComp.eval tChal).map enc)
    (hReal : ∀ i : Fin d, ProbComp.eval (wReal i.val) = (ProbComp.eval (tReal i)).map enc) :
    ProbComp.eval ((List.range d).mapM fun i =>
        if i < j then wSim i else if i = j then wChal i else wReal i) =
      (ProbComp.eval (OracleComp.pi
        (Function.update (Game.hybridFamily tReal tSim j) ⟨j, hj⟩ tChal))).map
          fun f => List.ofFn fun i => enc (f i) := by
  refine eval_mapM_range_eq_pi_map _ _ enc fun i => ?_
  by_cases hlt : i.val < j
  · have hne : i ≠ ⟨j, hj⟩ := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
    simp [hlt, hne, Game.hybridFamily, hSim i]
  · by_cases heq : i.val = j
    · have hi : i = ⟨j, hj⟩ := Fin.ext heq
      subst hi
      simp [hChal]
    · have hne : i ≠ ⟨j, hj⟩ := fun h => heq (congrArg Fin.val h)
      rw [Function.update_of_ne hne]
      simp [hlt, heq, Game.hybridFamily, hReal i]

private theorem eval_wordSenderSlotReal_eq (F : ObliviousKEMFamily) (n : ℕ) (b : Bool) :
    ProbComp.eval (wordSenderSlotReal F n b) =
      (ProbComp.eval ((F.at n).senderSlotReal b)).map encodeWordPKPair := by
  simp only [wordSenderSlotReal, ObliviousKEM.senderSlotReal, ObliviousKEMFamily.at,
    encodeWordPKPair, pmf_norm, BitString.eval_sampleList, BitString.uniformList,
    ProbComp.eval_uniform]
  cases b <;> simp

private theorem eval_wordSenderSlotSim_eq (F : ObliviousKEMFamily) (n : ℕ) :
    ProbComp.eval (wordSenderSlotSim F n) =
      (ProbComp.eval (F.at n).senderSlotSim).map encodeWordPKPair := by
  simp only [wordSenderSlotSim, ObliviousKEM.senderSlotSim, ObliviousKEMFamily.at,
    encodeWordPKPair, pmf_norm, BitString.eval_sampleList, BitString.uniformList,
    ProbComp.eval_uniform, Bool.false_eq_true, ↓reduceIte]

private theorem eval_wordSenderSlotChallenge_eq (F : ObliviousKEMFamily) (n : ℕ) (b : Bool)
    (pk : List Bool) :
    ProbComp.eval (wordSenderSlotChallenge F n b pk) =
      (ProbComp.eval do
        let sFake ← ProbComp.uniform (BitString (F.seedLen n))
        return fun b' =>
          if b' = b then pk else (F.at n).obliviousPk sFake).map encodeWordPKPair := by
  simp only [wordSenderSlotChallenge, ObliviousKEMFamily.at, encodeWordPKPair, pmf_norm,
    BitString.eval_sampleList, BitString.uniformList, ProbComp.eval_uniform]
  cases b <;> simp

private def encodeRecvSlot {sLen mLen : ℕ}
    (s : KemOTRecvSlot (List Bool) (List Bool) (BitString sLen) (List Bool) (BitString mLen)) :
    WordKemOTRecvSlot :=
  ⟨s.sk, List.ofFn s.fakeSeed, encodeWordPKPair s.msg1Slot, encodeWordOTMsg2Slot s.msg2Slot⟩

private theorem packWordRecvTranscript_ofFn {sLen mLen : ℕ} (γ : List Bool)
    (slots : Fin γ.length →
      KemOTRecvSlot (List Bool) (List Bool) (BitString sLen) (List Bool) (BitString mLen)) :
    packWordRecvTranscript γ (List.ofFn fun i => encodeRecvSlot (slots i)) =
      encodeWordRecvTranscript
        (ObliviousKEM.packRecvView (fun i : Fin γ.length => γ[i]) slots) := by
  simp only [packWordRecvTranscript, encodeWordRecvTranscript, encodeWordKemOTReceiverState,
    ObliviousKEM.packRecvView, encodeRecvSlot, List.map_ofFn, Function.comp_def]
  congr 2
  exact List.ofFn_getElem.symm

private theorem eval_wordRecvSlotReal_eq (F : ObliviousKEMFamily) (n : ℕ) (pair : WordMsgPair)
    (b : Bool) :
    ProbComp.eval (wordRecvSlotReal F n pair b) =
      (ProbComp.eval ((F.at n).recvSlotReal
        (fun b' => BitString.ofList (F.msgLen n) (if b' then pair.m1 else pair.m0)) b)).map
        encodeRecvSlot := by
  simp only [wordRecvSlotReal, ObliviousKEM.recvSlotReal, ObliviousKEMFamily.at, encodeRecvSlot,
    encodeWordPKPair, encodeWordOTMsg2Slot, pmf_norm, BitString.eval_sampleList,
    BitString.uniformList, ProbComp.eval_uniform, BitString.listXor_pair]
  cases b <;> simp

private theorem eval_wordRecvSlotSim_eq (F : ObliviousKEMFamily) (n : ℕ) (b : Bool)
    (chosen : List Bool) :
    ProbComp.eval (wordRecvSlotSim F n b chosen) =
      (ProbComp.eval ((F.at n).recvSlotSim b (BitString.ofList (F.msgLen n) chosen))).map
        encodeRecvSlot := by
  simp only [wordRecvSlotSim, ObliviousKEM.recvSlotSim, ObliviousKEMFamily.at, encodeRecvSlot,
    encodeWordPKPair, encodeWordOTMsg2Slot, pmf_norm, BitString.eval_sampleList,
    BitString.uniformList, ProbComp.eval_uniform, BitString.listXor_pair]
  cases b <;> simp

private theorem eval_wordRecvSlotChallenge_eq (F : ObliviousKEMFamily) (n : ℕ)
    (pair : WordMsgPair) (b : Bool)
    (chal : ObliviousEncapsChallenge (List Bool) (List Bool) (List Bool)) :
    ProbComp.eval (wordRecvSlotChallenge F n pair b chal) =
      (ProbComp.eval do
        let (pkJ, skJ) ← (F.at n).keyGen
        let (realCTJ, realKeyJ) ← (F.at n).encaps pkJ
        let c : ObliviousEncapsChallenge (BitString (F.seedLen n)) (List Bool)
            (BitString (F.msgLen n)) :=
          ⟨BitString.ofList (F.seedLen n) chal.seed, chal.ct,
            BitString.ofList (F.msgLen n) chal.key⟩
        let mSlot : Bool → BitString (F.msgLen n) :=
          fun b' => BitString.ofList (F.msgLen n) (if b' then pair.m1 else pair.m0)
        return (⟨skJ, c.seed,
          fun b' => if b' = b then pkJ else (F.at n).obliviousPk c.seed,
          fun b' => if b' = b then (realCTJ, mSlot b + realKeyJ)
            else (c.ct, mSlot (!b) + c.key)⟩ :
          KemOTRecvSlot (List Bool) (List Bool) (BitString (F.seedLen n)) (List Bool)
            (BitString (F.msgLen n)))).map encodeRecvSlot := by
  simp only [wordRecvSlotChallenge, ObliviousKEMFamily.at, encodeRecvSlot, encodeWordPKPair,
    encodeWordOTMsg2Slot, pmf_norm, listXor_singleton_eq_ofFn, BitString.listXor_pair]
  cases b <;> simp

private theorem map_chosen_eq_ofFn (F : ObliviousKEMFamily)
    (m : ℕ → List WordMsgPair) (γ : ℕ → List Bool) (n : ℕ) :
    (List.range (γ n).length).map (fun i =>
      let pair := (m n).getD i ⟨[], []⟩
      BitString.listXor (F.msgLen n) [if (γ n).getD i false then pair.m1 else pair.m0]) =
    List.ofFn fun i : Fin (γ n).length =>
      List.ofFn (F.typedMessages m γ n i (typedChoices γ n i)) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_map, List.length_range] at hi
  simp [typedChoices, ObliviousKEMFamily.typedMessages, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, listXor_singleton_eq_ofFn]

private theorem eval_senderWordReduction_eq (F : ObliviousKEMFamily)
    (m : ℕ → List WordMsgPair) (γ : ℕ → List Bool)
    (D : ℕ → WordBaseOTSenderView → ProbComp Bool) (n : ℕ) (pk : List Bool) :
    ProbComp.eval (senderWordReduction F m γ D n pk) =
      ProbComp.eval (F.senderRandHybridDist m γ D n pk) := by
  unfold senderWordReduction ObliviousKEMFamily.senderRandHybridDist
  simp only [ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun j? => ?_)
  cases j? with
  | none => rfl
  | some j =>
    by_cases hj : j < (γ n).length
    · simp only [hj, ↓reduceDIte, ↓reduceIte, ProbComp.eval_bind]
      rw [(F.at n).eval_senderHybridDist_eq_update, ProbComp.eval_bind]
      have hget : ∀ i : Fin (γ n).length, (γ n).getD i.val false = typedChoices γ n i := fun i => by
        simp [typedChoices, List.getD_eq_getElem?_getD, i.isLt]
      rw [eval_mapM_range_hybrid_eq_pi_update hj
        (hSim := fun _ => eval_wordSenderSlotSim_eq F n)
        (hChal := by rw [hget ⟨j, hj⟩]; exact eval_wordSenderSlotChallenge_eq F n _ pk)
        (hReal := fun i => by rw [hget i]; exact eval_wordSenderSlotReal_eq F n _)]
      rw [PMF.bind_map, map_chosen_eq_ofFn]
      rfl
    · simp [hj]

private theorem eval_recvWordReduction_eq (F : ObliviousKEMFamily)
    (m : ℕ → List WordMsgPair) (γ : ℕ → List Bool)
    (D : ℕ → WordBaseOTReceiverView → ProbComp Bool) (n : ℕ)
    (chal : ObliviousEncapsChallenge (List Bool) (List Bool) (List Bool)) :
    ProbComp.eval (recvWordReduction F m γ D n chal) =
      ProbComp.eval (F.recvRandHybridDist m γ D n chal) := by
  unfold recvWordReduction ObliviousKEMFamily.recvRandHybridDist
  simp only [ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun j? => ?_)
  cases j? with
  | none => rfl
  | some j =>
    by_cases hj : j < (γ n).length
    · simp only [hj, ↓reduceDIte, ↓reduceIte, ProbComp.eval_bind]
      let cT : ObliviousEncapsChallenge (BitString (F.seedLen n)) (List Bool)
          (BitString (F.msgLen n)) :=
        ⟨BitString.ofList (F.seedLen n) chal.seed, chal.ct,
          BitString.ofList (F.msgLen n) chal.key⟩
      rw [(F.at n).eval_recvHybridDist_eq_update _ _ _ ⟨j, hj⟩ cT, ProbComp.eval_bind]
      have hget : ∀ i : Fin (γ n).length, (γ n).getD i.val false = typedChoices γ n i := fun i => by
        simp [typedChoices, List.getD_eq_getElem?_getD, i.isLt]
      dsimp only [wordRecvHybridSlot]
      rw [eval_mapM_range_hybrid_eq_pi_update hj
        (hSim := fun i => by
          rw [hget i]
          simpa [ObliviousKEMFamily.typedMessages] using
            eval_wordRecvSlotSim_eq F n (typedChoices γ n i)
              (if typedChoices γ n i then ((m n).getD i.val ⟨[], []⟩).m1
                else ((m n).getD i.val ⟨[], []⟩).m0))
        (hChal := by rw [hget ⟨j, hj⟩, eval_wordRecvSlotChallenge_eq])
        (hReal := fun i => by
          rw [hget i]
          exact eval_wordRecvSlotReal_eq F n ((m n).getD i.val ⟨[], []⟩) (typedChoices γ n i))]
      rw [PMF.bind_map, map_chosen_eq_ofFn]
      refine congrArg (PMF.bind _) (funext fun slots => ?_)
      simp only [Function.comp_def, ObliviousKEMFamily.typedRecvDist, encodeWordReceiverView,
        typedChoices, packWordRecvTranscript_ofFn (γ n) slots]
      rfl
    · simp [hj]

/-- `wordSimOTSender` equals `(F.at n).simOTSender d` pushed forward to word pairs. -/
theorem ObliviousKEMFamily.eval_wordSimOTSender_eq (F : ObliviousKEMFamily) (n d : ℕ) :
    ProbComp.eval (F.wordSimOTSender n d) =
      (ProbComp.eval ((F.at n).simOTSender d)).map
        (fun msg1 => List.ofFn fun i => encodeWordPKPair (msg1 i)) :=
  eval_mapM_range_eq_pi_map _ _ encodeWordPKPair fun _ => eval_wordSenderSlotSim_eq F n

/-- `wordSimOTReceiver` equals `(F.at n).simOTReceiver γ.length` pushed forward along
`encodeWordRecvTranscript`. -/
theorem ObliviousKEMFamily.eval_wordSimOTReceiver_eq (F : ObliviousKEMFamily) (n : ℕ)
    (γ : List Bool) (chosen : List (List Bool)) :
    ProbComp.eval (F.wordSimOTReceiver n γ chosen) =
      (ProbComp.eval ((F.at n).simOTReceiver γ.length (fun i => γ[i])
          (fun i => BitString.ofList (F.msgLen n) (chosen.getD i.val [])))).map
        encodeWordRecvTranscript := by
  rw [ObliviousKEMFamily.wordSimOTReceiver, ProbComp.eval_bind]
  rw [eval_mapM_range_eq_pi_map (enc := encodeRecvSlot)
    (t := fun i : Fin γ.length =>
      (F.at n).recvSlotSim γ[i] (BitString.ofList (F.msgLen n) (chosen.getD i.val [])))]
  · simp only [ObliviousKEM.simOTReceiver, pmf_norm, packWordRecvTranscript_ofFn γ]
  · intro i
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
    exact eval_wordRecvSlotSim_eq F n γ[i] (chosen.getD i.val [])

/-! ## 6. Uniform Strict-PPT Efficiency Certificates -/

noncomputable section EfficiencyCertificates

private enc_structure encWordKemOTRecvSlot : WordKemOTRecvSlot where
  sk : encBits, fakeSeed : encBits, msg1Slot : encWordPKPair, msg2Slot : encWordOTMsg2Slot

private theorem isPPTOn_wordSenderSlotReal {α : Type} {encIn : α ↪ List Bool}
    {F : ObliviousKEMFamily}
    (hseedLen : ComputableInPolyTime F.seedLen encUnary encUnary)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) F.keyGen)
    (hobliviousPk : ComputableInPolyTime (fun p : ℕ × List Bool => F.obliviousPk p.1 p.2)
      (encProd encUnary encBits) encBits)
    {param : α → ℕ} {bit : α → Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hbit : ComputableInPolyTime bit encIn encBool) :
    IsPPTOn encIn encWordPKPair (fun a => wordSenderSlotReal F (param a) (bit a)) := by
  realize_ppt [wordSenderSlotReal]

private theorem isPPTOn_wordSenderSlotSim {α : Type} {encIn : α ↪ List Bool}
    {F : ObliviousKEMFamily}
    (hseedLen : ComputableInPolyTime F.seedLen encUnary encUnary)
    (hobliviousPk : ComputableInPolyTime (fun p : ℕ × List Bool => F.obliviousPk p.1 p.2)
      (encProd encUnary encBits) encBits)
    {param : α → ℕ} (hparam : ComputableInPolyTime param encIn encUnary) :
    IsPPTOn encIn encWordPKPair (fun a => wordSenderSlotSim F (param a)) := by
  realize_ppt [wordSenderSlotSim]

private theorem isPPTOn_wordSenderSlotChallenge {α : Type} {encIn : α ↪ List Bool}
    {F : ObliviousKEMFamily}
    (hseedLen : ComputableInPolyTime F.seedLen encUnary encUnary)
    (hobliviousPk : ComputableInPolyTime (fun p : ℕ × List Bool => F.obliviousPk p.1 p.2)
      (encProd encUnary encBits) encBits)
    {param : α → ℕ} {bit : α → Bool} {pk : α → List Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hbit : ComputableInPolyTime bit encIn encBool)
    (hpk : ComputableInPolyTime pk encIn encBits) :
    IsPPTOn encIn encWordPKPair (fun a => wordSenderSlotChallenge F (param a) (bit a) (pk a)) := by
  realize_ppt [wordSenderSlotChallenge]

private theorem isPPTOn_wordRecvSlotReal {α : Type} {encIn : α ↪ List Bool}
    {F : ObliviousKEMFamily}
    (hseedLen : ComputableInPolyTime F.seedLen encUnary encUnary)
    (hmsgLen : ComputableInPolyTime F.msgLen encUnary encUnary)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) F.keyGen)
    (hencaps : IsPPT (encProd encBits encBits) F.encaps)
    (hobliviousPk : ComputableInPolyTime (fun p : ℕ × List Bool => F.obliviousPk p.1 p.2)
      (encProd encUnary encBits) encBits)
    {param : α → ℕ} {pair : α → WordMsgPair} {bit : α → Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hpair : ComputableInPolyTime pair encIn encWordMsgPair)
    (hbit : ComputableInPolyTime bit encIn encBool) :
    IsPPTOn encIn encWordKemOTRecvSlot
      (fun a => wordRecvSlotReal F (param a) (pair a) (bit a)) := by
  have _ := hencaps.on
  realize_ppt [wordRecvSlotReal]

private theorem isPPTOn_wordRecvSlotSim {α : Type} {encIn : α ↪ List Bool}
    {F : ObliviousKEMFamily}
    (hseedLen : ComputableInPolyTime F.seedLen encUnary encUnary)
    (hmsgLen : ComputableInPolyTime F.msgLen encUnary encUnary)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) F.keyGen)
    (hencaps : IsPPT (encProd encBits encBits) F.encaps)
    (hobliviousPk : ComputableInPolyTime (fun p : ℕ × List Bool => F.obliviousPk p.1 p.2)
      (encProd encUnary encBits) encBits)
    {param : α → ℕ} {bit : α → Bool} {chosen : α → List Bool}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hbit : ComputableInPolyTime bit encIn encBool)
    (hchosen : ComputableInPolyTime chosen encIn encBits) :
    IsPPTOn encIn encWordKemOTRecvSlot
      (fun a => wordRecvSlotSim F (param a) (bit a) (chosen a)) := by
  have _ := hencaps.on
  realize_ppt [wordRecvSlotSim]

private theorem isPPTOn_wordRecvSlotChallenge {α : Type} {encIn : α ↪ List Bool}
    {F : ObliviousKEMFamily}
    (hseedLen : ComputableInPolyTime F.seedLen encUnary encUnary)
    (hmsgLen : ComputableInPolyTime F.msgLen encUnary encUnary)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) F.keyGen)
    (hencaps : IsPPT (encProd encBits encBits) F.encaps)
    (hobliviousPk : ComputableInPolyTime (fun p : ℕ × List Bool => F.obliviousPk p.1 p.2)
      (encProd encUnary encBits) encBits)
    {param : α → ℕ} {pair : α → WordMsgPair} {bit : α → Bool}
    {chal : α → ObliviousEncapsChallenge (List Bool) (List Bool) (List Bool)}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hpair : ComputableInPolyTime pair encIn encWordMsgPair)
    (hbit : ComputableInPolyTime bit encIn encBool)
    (hchal : ComputableInPolyTime chal encIn encWordObliviousEncapsChallenge) :
    IsPPTOn encIn encWordKemOTRecvSlot
      (fun a => wordRecvSlotChallenge F (param a) (pair a) (bit a) (chal a)) := by
  have _ := hencaps.on
  realize_ppt [wordRecvSlotChallenge]

private theorem poly_packWordRecvTranscript {α : Type} {encIn : α ↪ List Bool}
    {γ : α → List Bool} {slots : α → List WordKemOTRecvSlot}
    (hγ : ComputableInPolyTime γ encIn encBits)
    (hslots : ComputableInPolyTime slots encIn (encList encWordKemOTRecvSlot)) :
    ComputableInPolyTime (fun a => packWordRecvTranscript (γ a) (slots a))
      encIn encWordBaseOTRecvTranscript := by
  realize_ppt [packWordRecvTranscript]

private theorem isPPT_senderWordReduction {F : ObliviousKEMFamily}
    (hseedLen : ComputableInPolyTime F.seedLen encUnary encUnary)
    (hmsgLen : ComputableInPolyTime F.msgLen encUnary encUnary)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) F.keyGen)
    (hobliviousPk : ComputableInPolyTime (fun p : ℕ × List Bool => F.obliviousPk p.1 p.2)
      (encProd encUnary encBits) encBits)
    {m : ℕ → List WordMsgPair} {γ : ℕ → List Bool}
    {D : ℕ → WordBaseOTSenderView → ProbComp Bool}
    (hm : ComputableInPolyTime m encUnary (encList encWordMsgPair))
    (hγ : ComputableInPolyTime γ encUnary encBits)
    (hD : IsPPTOn encWordBaseOTSenderViewInput encBool fun p => D p.1 p.2) :
    IsPPT encBool (senderWordReduction F m γ D) := by
  have _ : IsPPTOn (encProd (encProd encUnary encBits) encUnary) (encList encWordPKPair)
      fun q =>
        (List.range (γ q.1.1).length).mapM fun i =>
          if i < q.2 then wordSenderSlotSim F q.1.1
          else if i = q.2 then
            wordSenderSlotChallenge F q.1.1 ((γ q.1.1).getD i false) q.1.2
          else wordSenderSlotReal F q.1.1 ((γ q.1.1).getD i false) := by
    let eLoop := encProd (encProd (encProd encUnary encBits) encUnary) encUnary
    have hstep : IsPPTOn eLoop encWordPKPair fun p =>
        if p.2 < p.1.2 then wordSenderSlotSim F p.1.1.1
        else if p.2 = p.1.2 then
          wordSenderSlotChallenge F p.1.1.1 ((γ p.1.1.1).getD p.2 false) p.1.1.2
        else wordSenderSlotReal F p.1.1.1 ((γ p.1.1.1).getD p.2 false) := by
      have hparam : ComputableInPolyTime (fun p : ((ℕ × List Bool) × ℕ) × ℕ => p.1.1.1)
          eLoop encUnary := by polytime
      have hbit : ComputableInPolyTime
          (fun p : ((ℕ × List Bool) × ℕ) × ℕ => (γ p.1.1.1).getD p.2 false)
          eLoop encBool := by polytime
      have hpkIn : ComputableInPolyTime (fun p : ((ℕ × List Bool) × ℕ) × ℕ => p.1.1.2)
          eLoop encBits := by polytime
      have _ := isPPTOn_wordSenderSlotSim hseedLen hobliviousPk hparam
      have _ := isPPTOn_wordSenderSlotChallenge hseedLen hobliviousPk hparam hbit hpkIn
      have _ := isPPTOn_wordSenderSlotReal hseedLen hkeyGen hobliviousPk hparam hbit
      realize_ppt
    exact hstep.mapMWith (by polytime)
  realize_ppt [senderWordReduction]

/-- Uniform strict-PPT certificate for `senderRandHybridDist` (uniform in `n`, `pk`, and growing
batch size `(γ n).length`). -/
theorem ObliviousKEMFamily.isPPT_senderRandHybridDist {F : ObliviousKEMFamily}
    (hseedLen : ComputableInPolyTime F.seedLen encUnary encUnary)
    (hmsgLen : ComputableInPolyTime F.msgLen encUnary encUnary)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) F.keyGen)
    (hobliviousPk : ComputableInPolyTime (fun p : ℕ × List Bool => F.obliviousPk p.1 p.2)
      (encProd encUnary encBits) encBits)
    {m : ℕ → List WordMsgPair} {γ : ℕ → List Bool}
    {D : ℕ → WordBaseOTSenderView → ProbComp Bool}
    (hm : ComputableInPolyTime m encUnary (encList encWordMsgPair))
    (hγ : ComputableInPolyTime γ encUnary encBits)
    (hD : IsPPTOn encWordBaseOTSenderViewInput encBool fun p => D p.1 p.2) :
    IsPPT encBool (F.senderRandHybridDist m γ D) :=
  (isPPT_senderWordReduction hseedLen hmsgLen hkeyGen hobliviousPk hm hγ hD).congr
    (eval_senderWordReduction_eq F m γ D)

private theorem isPPTOn_recvWordReduction {F : ObliviousKEMFamily}
    (hseedLen : ComputableInPolyTime F.seedLen encUnary encUnary)
    (hmsgLen : ComputableInPolyTime F.msgLen encUnary encUnary)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) F.keyGen)
    (hencaps : IsPPT (encProd encBits encBits) F.encaps)
    (hobliviousPk : ComputableInPolyTime (fun p : ℕ × List Bool => F.obliviousPk p.1 p.2)
      (encProd encUnary encBits) encBits)
    {m : ℕ → List WordMsgPair} {γ : ℕ → List Bool}
    {D : ℕ → WordBaseOTReceiverView → ProbComp Bool}
    (hm : ComputableInPolyTime m encUnary (encList encWordMsgPair))
    (hγ : ComputableInPolyTime γ encUnary encBits)
    (hD : IsPPTOn encWordBaseOTReceiverViewInput encBool fun p => D p.1 p.2) :
    IsPPTOn encWordObliviousEncapsInput encBool fun p =>
      recvWordReduction F m γ D p.1 p.2 := by
  have _ := hencaps.on
  have _ : IsPPTOn (encProd encWordObliviousEncapsInput encUnary) (encList encWordKemOTRecvSlot)
      fun q =>
        (List.range (γ q.1.1).length).mapM fun i =>
          wordRecvHybridSlot F (m q.1.1) (γ q.1.1) q.1.1 q.2 i q.1.2 := by
    let eLoop := encProd (encProd encWordObliviousEncapsInput encUnary) encUnary
    have hstep : IsPPTOn eLoop encWordKemOTRecvSlot fun p =>
        wordRecvHybridSlot F (m p.1.1.1) (γ p.1.1.1) p.1.1.1 p.1.2 p.2 p.1.1.2 := by
      have hparam : ComputableInPolyTime
          (fun p : ((ℕ × ObliviousEncapsChallenge (List Bool) (List Bool) (List Bool)) × ℕ) × ℕ =>
            p.1.1.1) eLoop encUnary := by polytime
      have hbit : ComputableInPolyTime
          (fun p : ((ℕ × ObliviousEncapsChallenge (List Bool) (List Bool) (List Bool)) × ℕ) × ℕ =>
            (γ p.1.1.1).getD p.2 false) eLoop encBool := by polytime
      have hpair : ComputableInPolyTime
          (fun p : ((ℕ × ObliviousEncapsChallenge (List Bool) (List Bool) (List Bool)) × ℕ) × ℕ =>
            (m p.1.1.1).getD p.2 ⟨[], []⟩) eLoop encWordMsgPair := by polytime
      have hchosen : ComputableInPolyTime
          (fun p : ((ℕ × ObliviousEncapsChallenge (List Bool) (List Bool) (List Bool)) × ℕ) × ℕ =>
            if (γ p.1.1.1).getD p.2 false then ((m p.1.1.1).getD p.2 ⟨[], []⟩).m1
            else ((m p.1.1.1).getD p.2 ⟨[], []⟩).m0) eLoop encBits := by polytime
      have hchalIn : ComputableInPolyTime
          (fun p : ((ℕ × ObliviousEncapsChallenge (List Bool) (List Bool) (List Bool)) × ℕ) × ℕ =>
            p.1.1.2) eLoop encWordObliviousEncapsChallenge := by polytime
      have _ := isPPTOn_wordRecvSlotSim hseedLen hmsgLen hkeyGen hencaps hobliviousPk
        hparam hbit hchosen
      have _ := isPPTOn_wordRecvSlotChallenge hseedLen hmsgLen hkeyGen hencaps hobliviousPk
        hparam hpair hbit hchalIn
      have _ := isPPTOn_wordRecvSlotReal hseedLen hmsgLen hkeyGen hencaps hobliviousPk
        hparam hpair hbit
      realize_ppt [wordRecvHybridSlot]
    exact hstep.mapMWith (by polytime)
  have _ : ComputableInPolyTime
      (fun p : (ℕ × List WordKemOTRecvSlot) => packWordRecvTranscript (γ p.1) p.2)
      (encProd encUnary (encList encWordKemOTRecvSlot)) encWordBaseOTRecvTranscript :=
    poly_packWordRecvTranscript (by polytime) (by polytime)
  realize_ppt [recvWordReduction]

/-- Uniform strict-PPT certificate for `recvRandHybridDist` (uniform in `n`, `chal`, and growing
batch size `(γ n).length`). -/
theorem ObliviousKEMFamily.isPPTOn_recvRandHybridDist {F : ObliviousKEMFamily}
    (hseedLen : ComputableInPolyTime F.seedLen encUnary encUnary)
    (hmsgLen : ComputableInPolyTime F.msgLen encUnary encUnary)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) F.keyGen)
    (hencaps : IsPPT (encProd encBits encBits) F.encaps)
    (hobliviousPk : ComputableInPolyTime (fun p : ℕ × List Bool => F.obliviousPk p.1 p.2)
      (encProd encUnary encBits) encBits)
    {m : ℕ → List WordMsgPair} {γ : ℕ → List Bool}
    {D : ℕ → WordBaseOTReceiverView → ProbComp Bool}
    (hm : ComputableInPolyTime m encUnary (encList encWordMsgPair))
    (hγ : ComputableInPolyTime γ encUnary encBits)
    (hD : IsPPTOn encWordBaseOTReceiverViewInput encBool fun p => D p.1 p.2) :
    IsPPTOn encWordObliviousEncapsInput encBool fun p =>
      F.recvRandHybridDist m γ D p.1 p.2 :=
  (isPPTOn_recvWordReduction hseedLen hmsgLen hkeyGen hencaps hobliviousPk hm hγ hD).congr
    fun p => eval_recvWordReduction_eq F m γ D p.1 p.2

/-- Uniform strict-PPT certificate for the corrupted OT-Sender simulator `wordSimOTSender`. -/
theorem ObliviousKEMFamily.isPPTOn_wordSimOTSender {F : ObliviousKEMFamily}
    (hseedLen : ComputableInPolyTime F.seedLen encUnary encUnary)
    (hobliviousPk : ComputableInPolyTime (fun p : ℕ × List Bool => F.obliviousPk p.1 p.2)
      (encProd encUnary encBits) encBits) :
    IsPPTOn (encProd encUnary encUnary) (encList encWordPKPair) fun (n, d) =>
      F.wordSimOTSender n d := by
  have _ := isPPTOn_wordSenderSlotSim hseedLen hobliviousPk
    (by polytime : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1)
      (encProd (encProd encUnary encUnary) encUnary) encUnary)
  realize_ppt [ObliviousKEMFamily.wordSimOTSender]

/-- Uniform strict-PPT certificate for the corrupted OT-Receiver simulator `wordSimOTReceiver`. -/
theorem ObliviousKEMFamily.isPPTOn_wordSimOTReceiver {F : ObliviousKEMFamily}
    (hseedLen : ComputableInPolyTime F.seedLen encUnary encUnary)
    (hmsgLen : ComputableInPolyTime F.msgLen encUnary encUnary)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) F.keyGen)
    (hencaps : IsPPT (encProd encBits encBits) F.encaps)
    (hobliviousPk : ComputableInPolyTime (fun p : ℕ × List Bool => F.obliviousPk p.1 p.2)
      (encProd encUnary encBits) encBits) :
    IsPPTOn encWordBaseOTRecvSimInput encWordBaseOTRecvTranscript fun (n, γ, chosen) =>
      F.wordSimOTReceiver n γ chosen := by
  let eLoop := encProd encWordBaseOTRecvSimInput encUnary
  have hstep : IsPPTOn eLoop encWordKemOTRecvSlot fun p =>
      wordRecvSlotSim F p.1.1 (p.1.2.1.getD p.2 false) (p.1.2.2.getD p.2 []) :=
    isPPTOn_wordRecvSlotSim hseedLen hmsgLen hkeyGen hencaps hobliviousPk
      (by polytime : ComputableInPolyTime
        (fun p : (ℕ × List Bool × List (List Bool)) × ℕ => p.1.1) eLoop encUnary)
      (by polytime : ComputableInPolyTime
        (fun p : (ℕ × List Bool × List (List Bool)) × ℕ => p.1.2.1.getD p.2 false) eLoop encBool)
      (by polytime : ComputableInPolyTime
        (fun p : (ℕ × List Bool × List (List Bool)) × ℕ => p.1.2.2.getD p.2 []) eLoop encBits)
  have _ : IsPPTOn encWordBaseOTRecvSimInput (encList encWordKemOTRecvSlot) fun p =>
      (List.range p.2.1.length).mapM fun i =>
        wordRecvSlotSim F p.1 (p.2.1.getD i false) (p.2.2.getD i []) :=
    hstep.mapMWith (by polytime)
  have _ : ComputableInPolyTime
      (fun p : (ℕ × List Bool × List (List Bool)) × List WordKemOTRecvSlot =>
        packWordRecvTranscript p.1.2.1 p.2)
      (encProd encWordBaseOTRecvSimInput (encList encWordKemOTRecvSlot))
      encWordBaseOTRecvTranscript :=
    poly_packWordRecvTranscript (by polytime) (by polytime)
  realize_ppt [ObliviousKEMFamily.wordSimOTReceiver]

end EfficiencyCertificates

/-! ## 7. Randomized-Index Concrete Bounds and Asymptotic Security Headlines -/

private theorem eval_bind_sampleUniformInterval_elim {α : Type} {d : ℕ} (n : ℕ)
    (p : PMF α) (f : Fin d → α → ProbComp Bool) (g : ℕ → Game)
    (hf : ∀ j : Fin d, p.bind (fun a => ProbComp.eval (f j a)) = g j.val) :
    p.bind (fun a => ProbComp.eval (do
      let j? ← ProbComp.sampleUniformInterval d n
      match j? with
      | none => pure false
      | some j => if hj : j < d then f ⟨j, hj⟩ a else pure false)) =
    (ProbComp.eval (ProbComp.sampleUniformInterval d n)).bind fun j? =>
      j?.elim (PMF.pure false) g := by
  simp only [ProbComp.eval_bind]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun j? hj? => ?_
  cases j? with
  | none => simp [PMF.bind_const]
  | some j =>
    have hj := ProbComp.lt_of_mem_support_sampleUniformInterval hj?
    simpa only [hj, ↓reduceDIte, Option.elim_some] using hf ⟨j, hj⟩

/-- **Randomized-index corrupted OT-Sender hybrid bound for `ObliviousKEMFamily`:** bounds
`corruptSenderAdvantage` at parameter `n` by
`(γ n).length * F.failProb n + (γ n).length * adv(senderRandHybridDist) + (2 ^ n)⁻¹`. -/
theorem ObliviousKEMFamily.corruptSenderAdvantage_interval_le (F : ObliviousKEMFamily)
    (m : ℕ → List WordMsgPair) (γ : ℕ → List Bool)
    (D : ℕ → WordBaseOTSenderView → ProbComp Bool) (n : ℕ) :
    ((F.at n).toTwoMsgBaseOTScheme (γ n).length).toBaseOTScheme.corruptSenderAdvantage
        (fun _ => (F.at n).simOTSender (γ n).length)
        (F.typedMessages m γ n) (typedChoices γ n) (F.typedSenderDist γ D n) ≤
      ((γ n).length : ℝ≥0) * F.failProb n +
        ((γ n).length : ℝ≥0) * Game.advantage
          (F.obliviousPkRealGame (F.senderRandHybridDist m γ D) n)
          (F.obliviousPkRandGame (F.senderRandHybridDist m γ D) n) +
        ((2 : ℝ≥0) ^ n)⁻¹ := by
  let realS := fun i => (F.at n).senderSlotReal (typedChoices γ n i)
  let idealS := fun _ : Fin (γ n).length => (F.at n).senderSlotSim
  let D' : (Fin (γ n).length → Bool → List Bool) → Experiment := fun msg1 =>
    F.typedSenderDist γ D n (msg1, fun i => F.typedMessages m γ n i (typedChoices γ n i))
  let games : ℕ → Game := fun k =>
    ProbComp.eval (OracleComp.pi (Game.hybridFamily realS idealS k) >>= D')
  have hReal :
      F.obliviousPkRealGame (F.senderRandHybridDist m γ D) n =
        (ProbComp.eval (ProbComp.sampleUniformInterval (γ n).length n)).bind fun j? =>
          j?.elim (PMF.pure false) games := by
    have h := eval_bind_sampleUniformInterval_elim n (ProbComp.eval (F.at n).keyGen)
      (fun j kp => (F.at n).senderHybridDist (F.typedMessages m γ n) (typedChoices γ n)
        (F.typedSenderDist γ D n) j kp.1)
      games fun j => by
        simpa only [games, realS, idealS, D', ProbComp.eval_bind] using
          (F.at n).eval_senderHybridDist_real (F.typedMessages m γ n) (typedChoices γ n)
            (F.typedSenderDist γ D n) j
    simpa only [ObliviousKEMFamily.obliviousPkRealGame, ObliviousKEMFamily.senderRandHybridDist,
      ObliviousKEMFamily.at, pmf_norm] using h
  have hIdeal :
      F.obliviousPkRandGame (F.senderRandHybridDist m γ D) n =
        (ProbComp.eval (ProbComp.sampleUniformInterval (γ n).length n)).bind fun j? =>
          j?.elim (PMF.pure false) fun j => games (j + 1) := by
    have h := eval_bind_sampleUniformInterval_elim n
      (ProbComp.eval (ProbComp.uniform (BitString (F.seedLen n))))
      (fun j s => (F.at n).senderHybridDist (F.typedMessages m γ n) (typedChoices γ n)
        (F.typedSenderDist γ D n) j ((F.at n).obliviousPk s))
      (fun j => games (j + 1)) fun j => by
        simpa only [games, realS, idealS, D', ProbComp.eval_bind] using
          (F.at n).eval_senderHybridDist_ideal (F.typedMessages m γ n) (typedChoices γ n)
            (F.typedSenderDist γ D n) j
    simpa only [ObliviousKEMFamily.obliviousPkRandGame, ObliviousKEMFamily.senderRandHybridDist,
      ObliviousKEMFamily.at, BitString.eval_sampleList, BitString.uniformList,
      ProbComp.eval_uniform, pmf_norm] using h
  have hHyb : Game.advantage (games 0) (games (γ n).length) ≤
      ((γ n).length : ℝ≥0) * Game.advantage
        (F.obliviousPkRealGame (F.senderRandHybridDist m γ D) n)
        (F.obliviousPkRandGame (F.senderRandHybridDist m γ D) n) +
      ((2 : ℝ≥0) ^ n)⁻¹ :=
    hReal ▸ hIdeal ▸ Game.advantage_hybrid_interval_le (γ n).length n games
  rw [add_assoc]
  refine (BaseOTScheme.corruptSenderAdvantage_le_failProb_add _
      (fun _ => (F.at n).simOTSender (γ n).length)
      (F.typedMessages m γ n) (typedChoices γ n) (F.typedSenderDist γ D n) _
      ((F.at n).eval_sender_real_view (F.typedMessages m γ n) (typedChoices γ n))).trans
    (add_le_add le_rfl ?_)
  simpa only [games, Game.hybridFamily_zero, Game.hybridFamily_self, realS, idealS, D',
    ObliviousKEM.simOTSender, pmf_norm] using hHyb

/-- **Randomized-index corrupted OT-Receiver hybrid bound for `ObliviousKEMFamily`:** bounds
`corruptReceiverAdvantage` at parameter `n` by
`(γ n).length * F.failProb n + (γ n).length * adv(recvRandHybridDist) + (2 ^ n)⁻¹`. -/
theorem ObliviousKEMFamily.corruptReceiverAdvantage_interval_le (F : ObliviousKEMFamily)
    (m : ℕ → List WordMsgPair) (γ : ℕ → List Bool)
    (D : ℕ → WordBaseOTReceiverView → ProbComp Bool) (n : ℕ) :
    ((F.at n).toTwoMsgBaseOTScheme (γ n).length).toBaseOTScheme.corruptReceiverAdvantage
        ((F.at n).simOTReceiver (γ n).length)
        (F.typedMessages m γ n) (typedChoices γ n) (F.typedRecvDist γ D n) ≤
      ((γ n).length : ℝ≥0) * F.failProb n +
        ((γ n).length : ℝ≥0) * Game.advantage
          (F.obliviousEncapsRealGame (F.recvRandHybridDist m γ D) n)
          (F.obliviousEncapsRandGame (F.recvRandHybridDist m γ D) n) +
        ((2 : ℝ≥0) ^ n)⁻¹ := by
  let mT := F.typedMessages m γ n
  let γT := typedChoices γ n
  let dR := F.typedRecvDist γ D n
  let realS := fun i => (F.at n).recvSlotReal (mT i) (γT i)
  let idealS := fun i => (F.at n).recvSlotSim (γT i) (mT i (γT i))
  let D' := fun slots => dR (fun i => mT i (γT i), ObliviousKEM.packRecvView γT slots)
  let games : ℕ → Game := fun k =>
    ProbComp.eval (OracleComp.pi (Game.hybridFamily realS idealS k) >>= D')
  let fSlot := fun j (c : ObliviousEncapsChallenge (BitString (F.seedLen n)) (List Bool)
      (BitString (F.msgLen n))) => (F.at n).recvHybridDist mT γT dR j c
  have hReal :
      F.obliviousEncapsRealGame (F.recvRandHybridDist m γ D) n =
        (ProbComp.eval (ProbComp.sampleUniformInterval (γ n).length n)).bind fun j? =>
          j?.elim (PMF.pure false) games := by
    have h := eval_bind_sampleUniformInterval_elim n
      (ProbComp.eval do
        let s ← ProbComp.uniform (BitString (F.seedLen n))
        let (ct, key) ← (F.at n).encaps ((F.at n).obliviousPk s)
        return ObliviousEncapsChallenge.mk s ct key)
      fSlot games fun j => by
        simpa only [fSlot, games, realS, idealS, D', pmf_norm] using
          (F.at n).eval_recvHybridDist_real mT γT dR j
    simpa only [ObliviousKEMFamily.obliviousEncapsRealGame, ObliviousKEMFamily.recvRandHybridDist,
      ObliviousKEMFamily.at, fSlot, mT, γT, dR, BitString.eval_sampleList, BitString.uniformList,
      BitString.ofList_ofFn, ProbComp.eval_uniform, pmf_norm] using h
  have hIdeal :
      F.obliviousEncapsRandGame (F.recvRandHybridDist m γ D) n =
        (ProbComp.eval (ProbComp.sampleUniformInterval (γ n).length n)).bind fun j? =>
          j?.elim (PMF.pure false) fun j => games (j + 1) := by
    have h := eval_bind_sampleUniformInterval_elim n
      (ProbComp.eval do
        let s ← ProbComp.uniform (BitString (F.seedLen n))
        let (ct, _) ← (F.at n).encaps ((F.at n).obliviousPk s)
        let u ← ProbComp.uniform (BitString (F.msgLen n))
        return ObliviousEncapsChallenge.mk s ct u)
      fSlot (fun j => games (j + 1)) fun j => by
        simpa only [fSlot, games, realS, idealS, D', pmf_norm] using
          (F.at n).eval_recvHybridDist_ideal mT γT dR j
    simpa only [ObliviousKEMFamily.obliviousEncapsRandGame, ObliviousKEMFamily.recvRandHybridDist,
      ObliviousKEMFamily.at, fSlot, mT, γT, dR, BitString.eval_sampleList, BitString.uniformList,
      BitString.ofList_ofFn, ProbComp.eval_uniform, pmf_norm] using h
  have hHyb : Game.advantage (games 0) (games (γ n).length) ≤
      ((γ n).length : ℝ≥0) * Game.advantage
        (F.obliviousEncapsRealGame (F.recvRandHybridDist m γ D) n)
        (F.obliviousEncapsRandGame (F.recvRandHybridDist m γ D) n) +
      ((2 : ℝ≥0) ^ n)⁻¹ :=
    hReal ▸ hIdeal ▸ Game.advantage_hybrid_interval_le (γ n).length n games
  rw [add_assoc]
  refine (BaseOTScheme.corruptReceiverAdvantage_le_failProb_add _
      ((F.at n).simOTReceiver (γ n).length) mT γT dR _
      ((F.at n).eval_recv_real_view mT γT)).trans
    (add_le_add le_rfl ?_)
  simpa only [games, Game.hybridFamily_zero, Game.hybridFamily_self, realS, idealS, D',
    ObliviousKEM.simOTReceiver, pmf_norm] using hHyb

/-- Under `F.ObliviousPkInd` and `Negligible F.failProb`, every uniform strict-PPT distinguisher `D`
has `Negligible` corrupted OT-Sender advantage (against incoming `msg1`, omitting `sendFlight2`
coins and reply `msg2`) along every deterministic polynomial-time input schedule `(m, γ)`. The
matching uniform strict-PPT simulator realization is certified by `wordSimOTSender` /
`eval_wordSimOTSender_eq` / `isPPTOn_wordSimOTSender`. -/
theorem ObliviousKEMFamily.negligible_corruptSenderAdvantage_of_obliviousPkInd
    {F : ObliviousKEMFamily}
    (hseedLen : ComputableInPolyTime F.seedLen encUnary encUnary)
    (hmsgLen : ComputableInPolyTime F.msgLen encUnary encUnary)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) F.keyGen)
    (hobliviousPk : ComputableInPolyTime (fun p : ℕ × List Bool => F.obliviousPk p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hfail : Negligible F.failProb)
    (hpk : F.ObliviousPkInd)
    {m : ℕ → List WordMsgPair} {γ : ℕ → List Bool}
    {D : ℕ → WordBaseOTSenderView → ProbComp Bool}
    (hm : ComputableInPolyTime m encUnary (encList encWordMsgPair))
    (hγ : ComputableInPolyTime γ encUnary encBits)
    (hD : IsPPTOn encWordBaseOTSenderViewInput encBool fun p => D p.1 p.2) :
    Negligible fun n =>
      ((F.at n).toTwoMsgBaseOTScheme (γ n).length).toBaseOTScheme.corruptSenderAdvantage
        (fun _ => (F.at n).simOTSender (γ n).length)
        (F.typedMessages m γ n) (typedChoices γ n) (F.typedSenderDist γ D n) := by
  have _ : PolynomiallyBounded fun n => (γ n).length := hγ.polynomiallyBounded_length_unary
  have _ := hpk (F.senderRandHybridDist m γ D)
    (F.isPPT_senderRandHybridDist hseedLen hmsgLen hkeyGen hobliviousPk hm hγ hD)
  have _ := negligible_inv_two_pow
  negligible using F.corruptSenderAdvantage_interval_le m γ D

/-- Under `F.ObliviousEncapsInd` and `Negligible F.failProb`, every uniform strict-PPT
distinguisher `D` has `Negligible` declared-state corrupted OT-Receiver advantage (retaining
`KemOTReceiverState` and omitting internal `keyGen` coins; see `BaseOT.lean`) along every
deterministic polynomial-time input schedule `(m, γ)`. The matching uniform strict-PPT simulator
realization is certified by `wordSimOTReceiver` / `eval_wordSimOTReceiver_eq` /
`isPPTOn_wordSimOTReceiver`. -/
theorem ObliviousKEMFamily.negligible_corruptReceiverAdvantage_of_obliviousEncapsInd
    {F : ObliviousKEMFamily}
    (hseedLen : ComputableInPolyTime F.seedLen encUnary encUnary)
    (hmsgLen : ComputableInPolyTime F.msgLen encUnary encUnary)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) F.keyGen)
    (hencaps : IsPPT (encProd encBits encBits) F.encaps)
    (hobliviousPk : ComputableInPolyTime (fun p : ℕ × List Bool => F.obliviousPk p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hfail : Negligible F.failProb)
    (henc : F.ObliviousEncapsInd)
    {m : ℕ → List WordMsgPair} {γ : ℕ → List Bool}
    {D : ℕ → WordBaseOTReceiverView → ProbComp Bool}
    (hm : ComputableInPolyTime m encUnary (encList encWordMsgPair))
    (hγ : ComputableInPolyTime γ encUnary encBits)
    (hD : IsPPTOn encWordBaseOTReceiverViewInput encBool fun p => D p.1 p.2) :
    Negligible fun n =>
      ((F.at n).toTwoMsgBaseOTScheme (γ n).length).toBaseOTScheme.corruptReceiverAdvantage
        ((F.at n).simOTReceiver (γ n).length)
        (F.typedMessages m γ n) (typedChoices γ n) (F.typedRecvDist γ D n) := by
  have _ : PolynomiallyBounded fun n => (γ n).length := hγ.polynomiallyBounded_length_unary
  have _ := henc (F.recvRandHybridDist m γ D)
    (F.isPPTOn_recvRandHybridDist hseedLen hmsgLen hkeyGen hencaps hobliviousPk hm hγ hD)
  have _ := negligible_inv_two_pow
  negligible using F.corruptReceiverAdvantage_interval_le m γ D

/-! ## 8. Non-Vacuity Witnesses Over Growing Security Parameter `n` -/

section Witness

private noncomputable def witnessSenderFamily : ObliviousKEMFamily where
  seedLen n := n
  msgLen n := n
  keyGen n := do
    let s ← BitString.sampleList n
    return (s, [])
  encaps _ _ := pure ([true], [true])
  decaps _ _ ct := some ct
  obliviousPk _ s := s
  failProb _ := 0
  decapsCorrect n := by
    simp only [ENNReal.coe_zero, nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff,
      Set.disjoint_left, Set.mem_ofPred_eq, not_not]
    intro p hp
    simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hp
    obtain ⟨_, _, rfl⟩ := hp
    rfl

private noncomputable def witnessRecvFamily : ObliviousKEMFamily where
  seedLen n := n
  msgLen n := n
  keyGen _ := pure ([true], [])
  encaps n pk := do
    let k ← BitString.sampleList n
    return (if pk = [true] then k else [], k)
  decaps _ _ ct := some ct
  obliviousPk _ _ := [false]
  failProb _ := 0
  decapsCorrect n := by
    simp only [ENNReal.coe_zero, nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff,
      Set.disjoint_left, Set.mem_ofPred_eq, not_not]
    intro p hp
    simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hp
    obtain ⟨_, _, rfl⟩ := hp
    rfl

/-- Boundary witness pinning `typedMessages`'s silent normalization convention: out-of-range
indices default to `0` (`List.getD`), short words are zero-padded, and long words are truncated. -/
private example :
    let mShort : ℕ → List WordMsgPair := fun _ => [⟨[true], [true, true, true]⟩]
    let γTwo : ℕ → List Bool := fun _ => [false, true]
    List.ofFn (witnessSenderFamily.typedMessages mShort γTwo 2 ⟨0, by decide⟩ false) =
        [true, false] ∧
      List.ofFn (witnessSenderFamily.typedMessages mShort γTwo 2 ⟨0, by decide⟩ true) =
        [true, true] ∧
      List.ofFn (witnessSenderFamily.typedMessages mShort γTwo 2 ⟨1, by decide⟩ true) =
        [false, false] := by
  decide

/-- Concrete asymptotic witnesses on growing batch size `d n = n + 1` and growing seed/message
length `n`, exercising `isPPTOn_wordSimOTSender`, `isPPTOn_wordSimOTReceiver`,
`negligible_corruptSenderAdvantage_of_obliviousPkInd` (via `witnessSenderFamily`),
`negligible_corruptReceiverAdvantage_of_obliviousEncapsInd` (via `witnessRecvFamily`), and
concrete input-reading strict-PPT distinguishers over `WordBaseOTSenderView` and
`WordBaseOTReceiverView`. `witnessSenderFamily` and `witnessRecvFamily` are intentionally separate
unconditional witnesses (named nonvacuity refutations of `ObliviousPkInd` and `ObliviousEncapsInd`
are registered in the assumptions inventory), since joint satisfaction with negligible decapsulation
failure requires computational hardness. -/
private example :
    let mW : ℕ → List WordMsgPair :=
      fun k => List.replicate (k + 1) ⟨List.replicate k false, List.replicate k true⟩
    let γW : ℕ → List Bool := fun k => List.replicate (k + 1) false
    let dSender : ℕ → WordBaseOTSenderView → ProbComp Bool :=
      fun _ v => pure ((v.msg1.getD 0 ⟨[], []⟩).pk0.getD 0 false)
    let dRecv : ℕ → WordBaseOTReceiverView → ProbComp Bool :=
      fun _ v => pure (v.transcript.state.choices.getD 0 false)
    IsPPTOn encWordBaseOTSenderViewInput encBool (fun p => dSender p.1 p.2) ∧
      IsPPTOn encWordBaseOTReceiverViewInput encBool (fun p => dRecv p.1 p.2) ∧
      IsPPTOn (encProd encUnary encUnary) (encList encWordPKPair)
        (fun (n, d) => witnessSenderFamily.wordSimOTSender n d) ∧
      IsPPTOn encWordBaseOTRecvSimInput encWordBaseOTRecvTranscript
        (fun (n, γ, chosen) => witnessRecvFamily.wordSimOTReceiver n γ chosen) ∧
      (∀ (D : ℕ → WordBaseOTSenderView → ProbComp Bool),
        IsPPTOn encWordBaseOTSenderViewInput encBool (fun p => D p.1 p.2) →
        Negligible fun n =>
          ((witnessSenderFamily.at n).toTwoMsgBaseOTScheme
              (γW n).length).toBaseOTScheme.corruptSenderAdvantage
            (fun _ => (witnessSenderFamily.at n).simOTSender (γW n).length)
            (witnessSenderFamily.typedMessages mW γW n) (typedChoices γW n)
            (witnessSenderFamily.typedSenderDist γW D n)) ∧
      (∀ (D : ℕ → WordBaseOTReceiverView → ProbComp Bool),
        IsPPTOn encWordBaseOTReceiverViewInput encBool (fun p => D p.1 p.2) →
        Negligible fun n =>
          ((witnessRecvFamily.at n).toTwoMsgBaseOTScheme
              (γW n).length).toBaseOTScheme.corruptReceiverAdvantage
            ((witnessRecvFamily.at n).simOTReceiver (γW n).length)
            (witnessRecvFamily.typedMessages mW γW n) (typedChoices γW n)
            (witnessRecvFamily.typedRecvDist γW D n)) := by
  intro mW γW dSender dRecv
  have hSlen : ComputableInPolyTime witnessSenderFamily.seedLen encUnary encUnary := by
    dsimp only [witnessSenderFamily]
    polytime
  have hSkey : IsPPTOn encUnary (encProd encBits encBits) witnessSenderFamily.keyGen := by
    dsimp only [witnessSenderFamily]
    realize_ppt
  have hSobl : ComputableInPolyTime
      (fun p : ℕ × List Bool => witnessSenderFamily.obliviousPk p.1 p.2)
      (encProd encUnary encBits) encBits := by
    dsimp only [witnessSenderFamily]
    polytime
  have hRlen : ComputableInPolyTime witnessRecvFamily.seedLen encUnary encUnary := by
    dsimp only [witnessRecvFamily]
    polytime
  have hRkey : IsPPTOn encUnary (encProd encBits encBits) witnessRecvFamily.keyGen := by
    dsimp only [witnessRecvFamily]
    realize_ppt
  have hRenc : IsPPT (encProd encBits encBits) witnessRecvFamily.encaps := by
    dsimp only [witnessRecvFamily]
    realize_ppt
  have hRobl : ComputableInPolyTime
      (fun p : ℕ × List Bool => witnessRecvFamily.obliviousPk p.1 p.2)
      (encProd encUnary encBits) encBits := by
    dsimp only [witnessRecvFamily]
    polytime
  have hm : ComputableInPolyTime mW encUnary (encList encWordMsgPair) := by
    dsimp only [mW]
    polytime
  have hγ : ComputableInPolyTime γW encUnary encBits := by
    dsimp only [γW]
    polytime
  have hdS : IsPPTOn encWordBaseOTSenderViewInput encBool (fun p => dSender p.1 p.2) := by
    dsimp only [dSender]
    realize_ppt
  have hdR : IsPPTOn encWordBaseOTReceiverViewInput encBool (fun p => dRecv p.1 p.2) := by
    dsimp only [dRecv]
    realize_ppt
  have hpk : witnessSenderFamily.ObliviousPkInd := by
    unfold ObliviousKEMFamily.ObliviousPkInd
    convert Game.Indistinguishable.refl witnessSenderFamily.obliviousPkRealGame (IsPPT encBool)
    funext D n
    simp [ObliviousKEMFamily.obliviousPkRealGame, ObliviousKEMFamily.obliviousPkRandGame,
      witnessSenderFamily, pmf_norm]
  have henc : witnessRecvFamily.ObliviousEncapsInd := by
    unfold ObliviousKEMFamily.ObliviousEncapsInd
    convert Game.Indistinguishable.refl witnessRecvFamily.obliviousEncapsRealGame _
    funext A n
    simp [ObliviousKEMFamily.obliviousEncapsRealGame,
      ObliviousKEMFamily.obliviousEncapsRandGame, witnessRecvFamily, pmf_norm, PMF.bind_const]
  exact ⟨hdS, hdR, witnessSenderFamily.isPPTOn_wordSimOTSender hSlen hSobl,
    witnessRecvFamily.isPPTOn_wordSimOTReceiver hRlen hRlen hRkey hRenc hRobl,
    fun D hD => witnessSenderFamily.negligible_corruptSenderAdvantage_of_obliviousPkInd hSlen hSlen
      hSkey hSobl negligible_zero hpk hm hγ hD,
    fun D hD => witnessRecvFamily.negligible_corruptReceiverAdvantage_of_obliviousEncapsInd
      hRlen hRlen hRkey hRenc hRobl negligible_zero henc hm hγ hD⟩

end Witness

end Cslib.Crypto.Protocols.OT
