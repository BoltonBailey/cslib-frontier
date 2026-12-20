/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.OT.BaseOT.Uniform
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# PPT-Sampled-Input Semi-Honest Security for Growing-Batch Base-OT Families

Defines uniform strict-PPT sampled-input security games and assumptions for a growing-batch
`BaseOTFamily` (`CslibFrontier/Crypto/Protocols/OT/BaseOT/Uniform.lean`). Instead of fixing a
single deterministic input schedule `(m, γ)` per security parameter `n`, a uniform strict-PPT
sampler `sample : ℕ → ProbComp WordSampledOTInput` draws `(aux, m, choices)` jointly at parameter
`n`; the real game executes `(F.ot n).exec` on the normalized `(m, γ)` while the ideal game runs
`F.simOTS n m` or `F.simOTR n γ (fun i => m i (γ i))` and pairs the simulated transcript with the
ideal chosen messages.

Downstream multi-layer protocols (such as randomized-input Base-VOLE and Silent-VOLE hybrids)
consume `BaseOTFamily.SampledOTSenderInd` and `BaseOTFamily.SampledOTRecvInd` without introducing
bespoke per-protocol OT assumptions. Both notions are discharged from
`ObliviousKEMFamily.ObliviousPkInd` and `ObliviousKEMFamily.ObliviousEncapsInd` in
`CslibFrontier/Crypto/Protocols/OT/BaseOTFromKEM/Sampled.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.OT.WordSampledOTInput`,
  `Cslib.Crypto.Protocols.OT.WordSampledOTSenderChal`,
  `Cslib.Crypto.Protocols.OT.WordSampledOTRecvChal`: named word-level records for PPT-sampled
  Base-OT inputs and corrupted OT-Sender / OT-Receiver distinguishing challenges.
* `Cslib.Crypto.Protocols.OT.encWordSampledOTInput`,
  `Cslib.Crypto.Protocols.OT.encWordSampledOTSenderChal`,
  `Cslib.Crypto.Protocols.OT.encWordSampledOTRecvChal`,
  `Cslib.Crypto.Protocols.OT.encSampledOTSenderChalInput`,
  `Cslib.Crypto.Protocols.OT.encSampledOTRecvChalInput`: framed structure encodings and named
  compound input encodings.
* `Cslib.Crypto.Protocols.OT.BaseOTFamily.sampledOTSenderRealGame`,
  `Cslib.Crypto.Protocols.OT.BaseOTFamily.sampledOTSenderIdealGame`,
  `Cslib.Crypto.Protocols.OT.BaseOTFamily.sampledOTRecvRealGame`,
  `Cslib.Crypto.Protocols.OT.BaseOTFamily.sampledOTRecvIdealGame`: real and simulated
  PPT-sampled-input Base-OT distinguishing games.
* `Cslib.Crypto.Protocols.OT.BaseOTFamily.SampledOTSenderInd`,
  `Cslib.Crypto.Protocols.OT.BaseOTFamily.SampledOTRecvInd`: uniform strict-PPT sampled-input
  declared-transcript / declared-state semi-honest Base-OT security assumptions.

## Main results

* `Cslib.Crypto.Protocols.OT.BaseOTFamily.sampledOTSenderInd_of_ideal`,
  `Cslib.Crypto.Protocols.OT.BaseOTFamily.sampledOTRecvInd_of_ideal`: an ideal zero-failure
  `BaseOTFamily` backed by `idealBaseOTScheme` unconditionally satisfies both sampled-input
  security notions.
-/

public section

namespace Cslib.Crypto.Protocols.OT

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ## 1. Sampled-Input Word Records and Framed Encodings -/

section WordSampledRecords

/-- Word-encoded input triple `(aux, m, choices)` produced by a PPT Base-OT input sampler. -/
@[ext] structure WordSampledOTInput where
  /-- Auxiliary state passed alongside the OT inputs and outputs to the distinguisher. -/
  aux : List Bool
  /-- Word-encoded OT-Sender message pairs `(m0, m1)`. -/
  m : List WordMsgPair
  /-- OT-Receiver choice-bit list. -/
  choices : List Bool
  deriving DecidableEq

/-- Word-encoded corrupted OT-Sender distinguishing challenge `(aux, m, choices, trS, chosen)`. -/
@[ext] structure WordSampledOTSenderChal where
  /-- Auxiliary state produced by the input sampler. -/
  aux : List Bool
  /-- Canonical word-encoded OT-Sender message pairs. -/
  m : List WordMsgPair
  /-- Canonical OT-Receiver choice bits of length `F.d n`. -/
  choices : List Bool
  /-- Real or simulated OT-Sender transcript. -/
  trS : List Bool
  /-- Real or ideal OT-Receiver chosen messages across all slots. -/
  chosen : List (List Bool)
  deriving DecidableEq

/-- Word-encoded corrupted OT-Receiver distinguishing challenge `(aux, m, choices, chosen, trR)`. -/
@[ext] structure WordSampledOTRecvChal where
  /-- Auxiliary state produced by the input sampler. -/
  aux : List Bool
  /-- Canonical word-encoded OT-Sender message pairs. -/
  m : List WordMsgPair
  /-- Canonical OT-Receiver choice bits of length `F.d n`. -/
  choices : List Bool
  /-- Real or ideal OT-Receiver chosen messages across all slots. -/
  chosen : List (List Bool)
  /-- Real or simulated OT-Receiver transcript. -/
  trR : List Bool
  deriving DecidableEq

/-- Framed encoding of `WordSampledOTInput` in field order `aux, m, choices`: `aux` (`encBits`) and
`m` (`encList encWordMsgPair`) are length-framed via `encProd`, and `choices` (`encBits`) is
trailing. -/
enc_structure encWordSampledOTInput : WordSampledOTInput where
  aux : encBits, m : (encList encWordMsgPair), choices : encBits

/-- Framed encoding of `WordSampledOTSenderChal` in field order `aux, m, choices, trS, chosen`:
the first four fields are length-framed via `encProd`, and `chosen` (`encList encBits`) is
trailing. -/
enc_structure encWordSampledOTSenderChal : WordSampledOTSenderChal where
  aux : encBits, m : (encList encWordMsgPair), choices : encBits, trS : encBits,
  chosen : (encList encBits)

/-- Framed encoding of `WordSampledOTRecvChal` in field order `aux, m, choices, chosen, trR`: the
first four fields are length-framed via `encProd`, and `trR` (`encBits`) is trailing. -/
enc_structure encWordSampledOTRecvChal : WordSampledOTRecvChal where
  aux : encBits, m : (encList encWordMsgPair), choices : encBits, chosen : (encList encBits),
  trR : encBits

/-- Named encoding of `(1ⁿ, chal)` for sampled-input corrupted OT-Sender distinguishers: `n`
(`encUnary`) is length-framed via `encProd`, and `chal` (`encWordSampledOTSenderChal`) is
trailing. -/
abbrev encSampledOTSenderChalInput : ℕ × WordSampledOTSenderChal ↪ List Bool :=
  encProd encUnary encWordSampledOTSenderChal

/-- Named encoding of `(1ⁿ, chal)` for sampled-input corrupted OT-Receiver distinguishers: `n`
(`encUnary`) is length-framed via `encProd`, and `chal` (`encWordSampledOTRecvChal`) is
trailing. -/
abbrev encSampledOTRecvChalInput : ℕ × WordSampledOTRecvChal ↪ List Bool :=
  encProd encUnary encWordSampledOTRecvChal

end WordSampledRecords

/-! ## 2. Sampled-Input Games, Security Assumptions, and Ideal Satisfaction -/

namespace BaseOTFamily

variable {Msg : ℕ → Type} {msgLen : ℕ → ℕ}
  {msgEquiv : ∀ n, Msg n ≃ BitString (msgLen n)}

/-- Real corrupted OT-Sender game with PPT-sampled inputs: draws `inp ← sample n`, normalizes
`(inp.m, inp.choices)` to `F.d n` slots of `msgLen n` bits via `F.decodePairs` and
`BitString.ofList`, executes `(F.ot n).exec m γ`, and hands `D n` the canonical challenge
`(inp.aux, F.encodePairs n m, List.ofFn γ, res.senderTranscript, chosen)`. -/
@[expose] noncomputable def sampledOTSenderRealGame (F : BaseOTFamily Msg msgLen msgEquiv)
    (sample : ℕ → ProbComp WordSampledOTInput)
    (D : ℕ → WordSampledOTSenderChal → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let inp ← sample n
    let m := F.decodePairs n inp.m
    let γ := BitString.ofList (F.d n) inp.choices
    let res ← (F.ot n).exec m γ
    D n ⟨inp.aux, F.encodePairs n m, List.ofFn γ, res.senderTranscript,
      List.ofFn fun i => List.ofFn (msgEquiv n (res.chosen i))⟩

/-- Ideal corrupted OT-Sender game with PPT-sampled inputs: draws `inp ← sample n`, normalizes
`(inp.m, inp.choices)` to `F.d n` slots of `msgLen n` bits, simulates `trS ← F.simOTS n m` without
access to `γ`, and hands `D n` the canonical challenge paired with the ideal chosen messages
`fun i => m i (γ i)`. -/
@[expose] noncomputable def sampledOTSenderIdealGame (F : BaseOTFamily Msg msgLen msgEquiv)
    (sample : ℕ → ProbComp WordSampledOTInput)
    (D : ℕ → WordSampledOTSenderChal → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let inp ← sample n
    let m := F.decodePairs n inp.m
    let γ := BitString.ofList (F.d n) inp.choices
    let trS ← F.simOTS n m
    D n ⟨inp.aux, F.encodePairs n m, List.ofFn γ, trS,
      List.ofFn fun i => List.ofFn (msgEquiv n (m i (γ i)))⟩

/-- Real corrupted OT-Receiver game with PPT-sampled inputs: draws `inp ← sample n`, normalizes
`(inp.m, inp.choices)` to `F.d n` slots of `msgLen n` bits via `F.decodePairs` and
`BitString.ofList`, executes `(F.ot n).exec m γ`, and hands `D n` the canonical challenge
`(inp.aux, F.encodePairs n m, List.ofFn γ, chosen, res.receiverTranscript)`. -/
@[expose] noncomputable def sampledOTRecvRealGame (F : BaseOTFamily Msg msgLen msgEquiv)
    (sample : ℕ → ProbComp WordSampledOTInput)
    (D : ℕ → WordSampledOTRecvChal → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let inp ← sample n
    let m := F.decodePairs n inp.m
    let γ := BitString.ofList (F.d n) inp.choices
    let res ← (F.ot n).exec m γ
    D n ⟨inp.aux, F.encodePairs n m, List.ofFn γ,
      List.ofFn fun i => List.ofFn (msgEquiv n (res.chosen i)), res.receiverTranscript⟩

/-- Ideal corrupted OT-Receiver game with PPT-sampled inputs: draws `inp ← sample n`, normalizes
`(inp.m, inp.choices)` to `F.d n` slots of `msgLen n` bits, simulates
`trR ← F.simOTR n γ (fun i => m i (γ i))` without access to the unchosen messages, and hands `D n`
the canonical challenge paired with the ideal chosen messages `fun i => m i (γ i)`. -/
@[expose] noncomputable def sampledOTRecvIdealGame (F : BaseOTFamily Msg msgLen msgEquiv)
    (sample : ℕ → ProbComp WordSampledOTInput)
    (D : ℕ → WordSampledOTRecvChal → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval do
    let inp ← sample n
    let m := F.decodePairs n inp.m
    let γ := BitString.ofList (F.d n) inp.choices
    let trR ← F.simOTR n γ (fun i => m i (γ i))
    D n ⟨inp.aux, F.encodePairs n m, List.ofFn γ,
      List.ofFn fun i => List.ofFn (msgEquiv n (m i (γ i))), trR⟩

/-- Corrupted OT-Sender indistinguishability under arbitrary uniform strict-PPT input samplers
`sample : ℕ → ProbComp WordSampledOTInput`: for every uniform strict-PPT input sampler drawing
`(aux, m, choices)` and every uniform strict-PPT distinguisher observing
`(aux, m, choices, trS, chosen)`, the real execution `(F.ot n).exec m γ` is indistinguishable from
the simulator `F.simOTS n m` paired with ideal chosen messages `fun i => m i (γ i)`.

This assumption is novel to this library: textbook semi-honest 1-out-of-2 OT security against a
corrupted sender is usually stated for worst-case nonuniform inputs `(m, γ)` (or fixed schedules)
over coin-revealing views, whereas this uniform strict-PPT formulation quantifies over PPT input
samplers producing `(aux, m, choices)` (silently normalized to `F.d n` slots of `msgLen n` bits,
with short lists zero-padded and longer lists truncated) and compares the declared sender
transcript `trS` bundled into `BaseOTFamily` (matching `BaseOTScheme.corruptSenderAdvantage` in
`CslibFrontier/Crypto/Protocols/OT/BaseOT.lean`, which may omit internal sender coins). `F.d n` and
`msgLen n` are unconstrained in `BaseOTFamily`; polynomial bounds are supplied separately by
callers or `BaseOTFamily.IsEfficient`. It is strictly stronger than fixed-schedule corrupted
OT-Sender security (not proved here) and is discharged from `ObliviousKEMFamily.ObliviousPkInd` and
`Negligible F.failProb` in `CslibFrontier/Crypto/Protocols/OT/BaseOTFromKEM/Sampled.lean`. -/
@[expose] def SampledOTSenderInd (F : BaseOTFamily Msg msgLen msgEquiv) : Prop :=
  ∀ sample : ℕ → ProbComp WordSampledOTInput,
    IsPPTOn encUnary encWordSampledOTInput sample →
    Game.Indistinguishable (F.sampledOTSenderRealGame sample)
      (F.sampledOTSenderIdealGame sample)
      (fun D => IsPPTOn encSampledOTSenderChalInput encBool fun p => D p.1 p.2)

/-- Corrupted OT-Receiver indistinguishability under arbitrary uniform strict-PPT input samplers
`sample : ℕ → ProbComp WordSampledOTInput`: for every uniform strict-PPT input sampler drawing
`(aux, m, choices)` and every uniform strict-PPT distinguisher observing
`(aux, m, choices, chosen, trR)`, the real execution `(F.ot n).exec m γ` is indistinguishable from
the simulator `F.simOTR n γ (fun i => m i (γ i))` paired with ideal chosen messages
`fun i => m i (γ i)`.

This assumption is novel to this library: textbook semi-honest 1-out-of-2 OT security against a
corrupted receiver is usually stated for worst-case nonuniform inputs `(m, γ)` over coin-revealing
views, whereas this uniform strict-PPT formulation quantifies over PPT input samplers producing
`(aux, m, choices)` (silently normalized to `F.d n` slots of `msgLen n` bits, with short lists
zero-padded and longer lists truncated) and compares the declared receiver transcript `trR` bundled
into `BaseOTFamily` (matching `BaseOTScheme.corruptReceiverAdvantage` in
`CslibFrontier/Crypto/Protocols/OT/BaseOT.lean`, which may omit internal receiver coins). `F.d n`
and `msgLen n` are unconstrained in `BaseOTFamily`; polynomial bounds are supplied separately by
callers or `BaseOTFamily.IsEfficient`. It is strictly stronger than fixed-schedule corrupted
OT-Receiver security (not proved here) and is discharged from
`ObliviousKEMFamily.ObliviousEncapsInd` and `Negligible F.failProb` in
`CslibFrontier/Crypto/Protocols/OT/BaseOTFromKEM/Sampled.lean`. -/
@[expose] def SampledOTRecvInd (F : BaseOTFamily Msg msgLen msgEquiv) : Prop :=
  ∀ sample : ℕ → ProbComp WordSampledOTInput,
    IsPPTOn encUnary encWordSampledOTInput sample →
    Game.Indistinguishable (F.sampledOTRecvRealGame sample)
      (F.sampledOTRecvIdealGame sample)
      (fun D => IsPPTOn encSampledOTRecvChalInput encBool fun p => D p.1 p.2)

/-- Any `BaseOTFamily` backed by `idealBaseOTScheme` with matching constant-transcript `simOTS`
unconditionally satisfies `SampledOTSenderInd`. -/
theorem sampledOTSenderInd_of_ideal (F : BaseOTFamily Msg msgLen msgEquiv)
    (trS trR : ℕ → List Bool)
    (hot : ∀ n, F.ot n = idealBaseOTScheme (F.d n) (trS n) (trR n))
    (hsim : ∀ n m, ProbComp.eval (F.simOTS n m) = PMF.pure (trS n)) :
    F.SampledOTSenderInd := fun sample _ => by
  have heq : F.sampledOTSenderRealGame sample = F.sampledOTSenderIdealGame sample := by
    funext D n
    simp only [sampledOTSenderRealGame, sampledOTSenderIdealGame, hot, idealBaseOTScheme,
      pmf_norm, hsim]
  exact heq ▸ Game.Indistinguishable.refl _ _

/-- Any `BaseOTFamily` backed by `idealBaseOTScheme` with matching constant-transcript `simOTR`
unconditionally satisfies `SampledOTRecvInd`. -/
theorem sampledOTRecvInd_of_ideal (F : BaseOTFamily Msg msgLen msgEquiv)
    (trS trR : ℕ → List Bool)
    (hot : ∀ n, F.ot n = idealBaseOTScheme (F.d n) (trS n) (trR n))
    (hsim : ∀ n γ chosen, ProbComp.eval (F.simOTR n γ chosen) = PMF.pure (trR n)) :
    F.SampledOTRecvInd := fun sample _ => by
  have heq : F.sampledOTRecvRealGame sample = F.sampledOTRecvIdealGame sample := by
    funext D n
    simp only [sampledOTRecvRealGame, sampledOTRecvIdealGame, hot, idealBaseOTScheme,
      pmf_norm, hsim]
  exact heq ▸ Game.Indistinguishable.refl _ _

end BaseOTFamily

/-! ## 3. Non-Vacuity Witness Over Growing Batch Size `n + 1` -/

section Witness

private noncomputable def idealSampledBaseOT :
    BaseOTFamily (fun n => BitString (n + 1)) (fun n => n + 1) (fun _ => Equiv.refl _) where
  d n := n + 1
  ot n := idealBaseOTScheme (n + 1) [] []
  simOTS _ _ := pure []
  simOTR _ _ _ := pure []
  wordSimOTS _ _ := pure []
  wordSimOTR _ _ _ := pure []
  eval_wordSimOTS_eq _ _ := rfl
  eval_wordSimOTR_eq _ _ _ := rfl

/-- Growing-parameter non-vacuity witness exercising `SampledOTSenderInd`, `SampledOTRecvInd`,
and concrete strict-PPT samplers and distinguishers over `WordSampledOTInput`,
`WordSampledOTSenderChal`, and `WordSampledOTRecvChal`. -/
private example :
    let sample : ℕ → ProbComp WordSampledOTInput := fun n => do
      let aux ← BitString.sampleList (n + 1)
      let choices ← BitString.sampleList (n + 1)
      return ⟨aux, List.replicate (n + 1) ⟨aux, choices⟩, choices⟩
    let dS : ℕ → WordSampledOTSenderChal → ProbComp Bool :=
      fun _ c => pure (c.choices.getD 0 false)
    let dR : ℕ → WordSampledOTRecvChal → ProbComp Bool :=
      fun _ c => pure ((c.chosen.getD 0 []).getD 0 false)
    IsPPTOn encUnary encWordSampledOTInput sample ∧
      IsPPTOn encSampledOTSenderChalInput encBool (fun p => dS p.1 p.2) ∧
      IsPPTOn encSampledOTRecvChalInput encBool (fun p => dR p.1 p.2) ∧
      idealSampledBaseOT.SampledOTSenderInd ∧
      idealSampledBaseOT.SampledOTRecvInd := by
  refine ⟨by realize_ppt, by realize_ppt, by realize_ppt, ?_, ?_⟩
  · exact idealSampledBaseOT.sampledOTSenderInd_of_ideal (fun _ => []) (fun _ => [])
      (fun _ => rfl) (fun _ _ => rfl)
  · exact idealSampledBaseOT.sampledOTRecvInd_of_ideal (fun _ => []) (fun _ => [])
      (fun _ => rfl) (fun _ _ _ => rfl)

end Witness

end Cslib.Crypto.Protocols.OT
