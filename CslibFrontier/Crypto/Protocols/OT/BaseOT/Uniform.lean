/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Crypto.Protocols.OT.BaseOT
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Crypto.Game.PiHybrid
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Word-Level Base-OT Records and Growing-Batch Base-OT Families

Provides uniform-complexity Base-OT record structures, framed multi-tape encodings, growing-batch
`BaseOTFamily` / `ExecBaseOTFamily` abstractions, and randomized-seed Base-OT security games.
`CslibFrontier/Crypto/Protocols/OT/BaseOTFromKEM/Uniform.lean` shares `WordMsgPair`,
`encWordMsgPair`, and `encWordBaseOTRecvSimInput`,
`CslibFrontier/Crypto/Protocols/VOLE/GilboaBaseVOLE/UniformBase.lean` instantiates
`ExecBaseOTFamily` in its growing-parameter witness, and
`CslibFrontier/Crypto/Protocols/VOLE/GilboaBaseVOLE/UniformForward.lean` consumes `BaseOTFamily`
and the randomized-seed OT assumptions (`RandSeedOTSenderInd`, `RandSeedOTRecvInd`).

## Main definitions

* `Cslib.Crypto.Protocols.OT.WordMsgPair`,
  `Cslib.Crypto.Protocols.OT.WordBaseOTExecResult`,
  `Cslib.Crypto.Protocols.OT.WordOTSenderChal`,
  `Cslib.Crypto.Protocols.OT.WordOTRecvChal`: named word-level Base-OT message-pair, execution, and
  randomized-input challenge records.
* `Cslib.Crypto.Protocols.OT.encWordMsgPair`,
  `Cslib.Crypto.Protocols.OT.encWordBaseOTExecResult`,
  `Cslib.Crypto.Protocols.OT.encWordOTSenderChal`,
  `Cslib.Crypto.Protocols.OT.encWordOTRecvChal`: framed structure encodings, together with the
  compound input encodings `Cslib.Crypto.Protocols.OT.encWordBaseOTRecvSimInput`,
  `Cslib.Crypto.Protocols.OT.encWordBaseOTSenderSimInput`,
  `Cslib.Crypto.Protocols.OT.encWordBaseOTExecInput`,
  `Cslib.Crypto.Protocols.OT.encOTSenderChalInput`, and
  `Cslib.Crypto.Protocols.OT.encOTRecvChalInput`.
* `Cslib.Crypto.Protocols.OT.BaseOTFamily`,
  `Cslib.Crypto.Protocols.OT.BaseOTFamily.IsEfficient`,
  `Cslib.Crypto.Protocols.OT.BaseOTFamily.encodePairs`,
  `Cslib.Crypto.Protocols.OT.BaseOTFamily.decodePairs`,
  `Cslib.Crypto.Protocols.OT.BaseOTFamily.decodeMsgs`,
  `Cslib.Crypto.Protocols.OT.BaseOTFamily.wordCanonPairs`,
  `Cslib.Crypto.Protocols.OT.BaseOTFamily.wordCanonMsgs`,
  `Cslib.Crypto.Protocols.OT.BaseOTFamily.otSenderRealGame`,
  `Cslib.Crypto.Protocols.OT.BaseOTFamily.otSenderIdealGame`,
  `Cslib.Crypto.Protocols.OT.BaseOTFamily.otRecvRealGame`,
  `Cslib.Crypto.Protocols.OT.BaseOTFamily.otRecvIdealGame`,
  `Cslib.Crypto.Protocols.OT.BaseOTFamily.RandSeedOTSenderInd`,
  `Cslib.Crypto.Protocols.OT.BaseOTFamily.RandSeedOTRecvInd`: growing-batch Base-OT family
  parameterized over a bit-string-equivalent message family `(Msg, msgLen, msgEquiv)`, carrying
  word-level realizations of `simOTS` and `simOTR`, plus explicit randomized-seed Base-OT security
  games and novel semi-honest assumptions.
* `Cslib.Crypto.Protocols.OT.ExecBaseOTFamily`,
  `Cslib.Crypto.Protocols.OT.ExecBaseOTFamily.IsEfficient`: extension of `BaseOTFamily` adding a
  word-level execution program `wordExec` matching `(ot n).exec` (for protocols whose reductions
  execute the underlying Base-OT directly).

## Main results

* `Cslib.Crypto.Protocols.OT.BaseOTFamily.decodePairs_encodePairs`,
  `Cslib.Crypto.Protocols.OT.BaseOTFamily.decodeMsgs_ofFn`,
  `Cslib.Crypto.Protocols.OT.BaseOTFamily.wordCanonPairs_eq`,
  `Cslib.Crypto.Protocols.OT.BaseOTFamily.wordCanonMsgs_eq`: round-trip and canonicalization laws
  for word-encoded Base-OT message pairs and chosen messages.
* `Cslib.Crypto.Protocols.OT.BaseOTFamily.eval_sampleMsgs_eq_uniform`,
  `Cslib.Crypto.Protocols.OT.BaseOTFamily.eval_samplePairs_eq_uniform`: fair-coin word sampling
  equals uniform typed message / message-pair sampling under `msgEquiv`.
* `Cslib.Crypto.Protocols.OT.BaseOTFamily.poly_wordCanonPairs`,
  `Cslib.Crypto.Protocols.OT.BaseOTFamily.poly_wordCanonMsgs`: polynomial-time certificates for
  message-pair and message-list canonicalization.
* `Cslib.Crypto.Protocols.OT.BaseOTFamily.randSeedOTSenderInd_of_ideal`,
  `Cslib.Crypto.Protocols.OT.BaseOTFamily.randSeedOTRecvInd_of_ideal`: constant-transcript ideal
  Base-OT families satisfy `RandSeedOTSenderInd` and `RandSeedOTRecvInd` along every choice
  schedule.
-/

public section

namespace Cslib.Crypto.Protocols.OT

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ## 1. Word-Level Base-OT Structures and Framed Encodings -/

section WordRecords

/-- Word-encoded OT-Sender message pair `(m0, m1)` for one slot. -/
@[ext] structure WordMsgPair where
  /-- Message for choice bit `false`. -/
  m0 : List Bool
  /-- Message for choice bit `true`. -/
  m1 : List Bool
  deriving DecidableEq

/-- Word-encoded execution output `(trS, chosen, trR)` of a batched Base-OT. -/
@[ext] structure WordBaseOTExecResult where
  /-- OT-Sender transcript. -/
  trS : List Bool
  /-- Receiver's chosen messages across all slots. -/
  chosen : List (List Bool)
  /-- OT-Receiver transcript. -/
  trR : List Bool
  deriving DecidableEq

/-- Word-encoded randomized-input OT-Sender challenge `(m, trS, chosen)`. -/
@[ext] structure WordOTSenderChal where
  /-- OT-Sender message pairs `m`. -/
  m : List WordMsgPair
  /-- OT-Sender transcript `trS`. -/
  trS : List Bool
  /-- Receiver's chosen messages. -/
  chosen : List (List Bool)
  deriving DecidableEq

/-- Word-encoded randomized-input OT-Receiver challenge `(m, chosen, trR)`. -/
@[ext] structure WordOTRecvChal where
  /-- OT-Sender message pairs `m`. -/
  m : List WordMsgPair
  /-- Receiver's chosen messages. -/
  chosen : List (List Bool)
  /-- OT-Receiver transcript `trR`. -/
  trR : List Bool
  deriving DecidableEq

/-- Framed encoding of `WordMsgPair` in field order `m0, m1`: `m0` is length-framed via `encProd`
with `encBits`, and `m1` is the trailing `encBits` field. -/
enc_structure encWordMsgPair : WordMsgPair where
  m0 : encBits, m1 : encBits

/-- Framed encoding of `WordBaseOTExecResult` in field order `trS, chosen, trR`: `trS` (`encBits`)
and `chosen` (`encList encBits`) are length-framed via `encProd`, and `trR` (`encBits`) is
trailing. -/
enc_structure encWordBaseOTExecResult : WordBaseOTExecResult where
  trS : encBits, chosen : (encList encBits), trR : encBits

/-- Framed encoding of `WordOTSenderChal` in field order `m, trS, chosen`: `m`
(`encList encWordMsgPair`) and `trS` (`encBits`) are length-framed via `encProd`, and `chosen`
(`encList encBits`) is trailing. -/
enc_structure encWordOTSenderChal : WordOTSenderChal where
  m : (encList encWordMsgPair), trS : encBits, chosen : (encList encBits)

/-- Framed encoding of `WordOTRecvChal` in field order `m, chosen, trR`: `m`
(`encList encWordMsgPair`) and `chosen` (`encList encBits`) are length-framed via `encProd`, and
`trR` (`encBits`) is trailing. -/
enc_structure encWordOTRecvChal : WordOTRecvChal where
  m : (encList encWordMsgPair), chosen : (encList encBits), trR : encBits

/-- Named encoding of `(1ⁿ, γ, chosen)` for a word-level corrupted OT-Receiver simulator: `n`
(`encUnary`) and `γ` (`encBits`) are length-framed via nested `encProd`, and `chosen`
(`encList encBits`) is trailing. -/
abbrev encWordBaseOTRecvSimInput : ℕ × List Bool × List (List Bool) ↪ List Bool :=
  encProd encUnary (encProd encBits (encList encBits))

/-- Named encoding of `(1ⁿ, m)` for a word-level corrupted OT-Sender simulator: `n` (`encUnary`) is
length-framed via `encProd`, and `m` (`encList encWordMsgPair`) is trailing. -/
abbrev encWordBaseOTSenderSimInput : ℕ × List WordMsgPair ↪ List Bool :=
  encProd encUnary (encList encWordMsgPair)

/-- Named encoding of `(1ⁿ, m, γ)` for word-level Base-OT execution: `n` (`encUnary`) and `m`
(`encList encWordMsgPair`) are length-framed via nested `encProd`, and `γ` (`encBits`) is
trailing. -/
abbrev encWordBaseOTExecInput : ℕ × List WordMsgPair × List Bool ↪ List Bool :=
  encProd encUnary (encProd (encList encWordMsgPair) encBits)

/-- Named encoding of `(1ⁿ, chal)` for word-level randomized-input OT-Sender challenges: `n`
(`encUnary`) is length-framed via `encProd`, and `chal` (`encWordOTSenderChal`) is trailing. -/
abbrev encOTSenderChalInput : ℕ × WordOTSenderChal ↪ List Bool :=
  encProd encUnary encWordOTSenderChal

/-- Named encoding of `(1ⁿ, chal)` for word-level randomized-input OT-Receiver challenges: `n`
(`encUnary`) is length-framed via `encProd`, and `chal` (`encWordOTRecvChal`) is trailing. -/
abbrev encOTRecvChalInput : ℕ × WordOTRecvChal ↪ List Bool :=
  encProd encUnary encWordOTRecvChal

end WordRecords

/-! ## 2. Growing-Batch Base-OT Families -/

section BaseOTFam

/-- Growing-batch Base-OT family parameterized over a bit-string-equivalent message family
`Msg n ≃ BitString (msgLen n)` and word-encoded transcripts `(List Bool, List Bool)`, paired with
word-level realizations of `simOTS` and `simOTR`. -/
structure BaseOTFamily (Msg : ℕ → Type) (msgLen : ℕ → ℕ)
    (msgEquiv : ∀ n, Msg n ≃ BitString (msgLen n)) where
  /-- Batch size at parameter `n`. -/
  d : ℕ → ℕ
  /-- Per-parameter batched Base-OT scheme. -/
  ot : ∀ n, BaseOTScheme (d n) (Msg n) (List Bool) (List Bool)
  /-- Corrupted OT-Sender simulator. -/
  simOTS : ∀ n, (Fin (d n) → Bool → Msg n) → ProbComp (List Bool)
  /-- Corrupted OT-Receiver simulator. -/
  simOTR : ∀ n, (Fin (d n) → Bool) → (Fin (d n) → Msg n) → ProbComp (List Bool)
  /-- Word-level OT-Sender simulator. -/
  wordSimOTS : ℕ → List WordMsgPair → ProbComp (List Bool)
  /-- Word-level OT-Receiver simulator. -/
  wordSimOTR : ℕ → List Bool → List (List Bool) → ProbComp (List Bool)
  /-- Distributional agreement of `wordSimOTS` with `simOTS n`. -/
  eval_wordSimOTS_eq : ∀ n (m : Fin (d n) → Bool → Msg n),
    ProbComp.eval (wordSimOTS n
      (List.ofFn fun i =>
        ⟨List.ofFn (msgEquiv n (m i false)), List.ofFn (msgEquiv n (m i true))⟩)) =
    ProbComp.eval (simOTS n m)
  /-- Distributional agreement of `wordSimOTR` with `simOTR n`. -/
  eval_wordSimOTR_eq : ∀ n (γ : Fin (d n) → Bool) (chosen : Fin (d n) → Msg n),
    ProbComp.eval (wordSimOTR n (List.ofFn γ)
      (List.ofFn fun i => List.ofFn (msgEquiv n (chosen i)))) =
    ProbComp.eval (simOTR n γ chosen)

/-- Extension of `BaseOTFamily` adding a word-level Base-OT execution program `wordExec` matching
`(ot n).exec`, for reductions that directly execute the underlying Base-OT scheme. -/
structure ExecBaseOTFamily (Msg : ℕ → Type) (msgLen : ℕ → ℕ)
    (msgEquiv : ∀ n, Msg n ≃ BitString (msgLen n)) extends
    BaseOTFamily Msg msgLen msgEquiv where
  /-- Word-level Base-OT execution. -/
  wordExec : ℕ → List WordMsgPair → List Bool → ProbComp WordBaseOTExecResult
  /-- Distributional agreement of `wordExec` with `(ot n).exec`. -/
  eval_wordExec_eq : ∀ n (m : Fin (d n) → Bool → Msg n) (γ : Fin (d n) → Bool),
    ProbComp.eval (wordExec n
      (List.ofFn fun i => ⟨List.ofFn (msgEquiv n (m i false)), List.ofFn (msgEquiv n (m i true))⟩)
      (List.ofFn γ)) =
    (ProbComp.eval ((ot n).exec m γ)).map fun r =>
      ⟨r.senderTranscript, List.ofFn fun i => List.ofFn (msgEquiv n (r.chosen i)),
        r.receiverTranscript⟩

namespace BaseOTFamily

variable {Msg : ℕ → Type} {msgLen : ℕ → ℕ}
  {msgEquiv : ∀ n, Msg n ≃ BitString (msgLen n)}

/-- Uniform strict-PPT efficiency bundle for a `BaseOTFamily` (batch size, message bit-length, and
both corrupted-party simulators). -/
structure IsEfficient (F : BaseOTFamily Msg msgLen msgEquiv) : Prop where
  /-- `d` is unary-polytime computable. -/
  d : ComputableInPolyTime F.d encUnary encUnary
  /-- `msgLen` is unary-polytime computable. -/
  msgLen : ComputableInPolyTime msgLen encUnary encUnary
  /-- `wordSimOTS` is uniform strict-PPT. -/
  wordSimOTS : IsPPTOn encWordBaseOTSenderSimInput encBits fun p => F.wordSimOTS p.1 p.2
  /-- `wordSimOTR` is uniform strict-PPT. -/
  wordSimOTR : IsPPTOn encWordBaseOTRecvSimInput encBits fun p => F.wordSimOTR p.1 p.2.1 p.2.2

/-- Encode typed OT message pairs `m` into `List WordMsgPair`. -/
@[expose] def encodePairs (F : BaseOTFamily Msg msgLen msgEquiv) (n : ℕ)
    (m : Fin (F.d n) → Bool → Msg n) : List WordMsgPair :=
  List.ofFn fun i =>
    ⟨List.ofFn (msgEquiv n (m i false)), List.ofFn (msgEquiv n (m i true))⟩

/-- Decode `List WordMsgPair` into typed OT message pairs `Fin (F.d n) → Bool → Msg n`. -/
@[expose] def decodePairs (F : BaseOTFamily Msg msgLen msgEquiv) (n : ℕ)
    (ws : List WordMsgPair) : Fin (F.d n) → Bool → Msg n :=
  fun i b =>
    let pair := ws.getD i.val ⟨[], []⟩
    (msgEquiv n).symm (BitString.ofList (msgLen n) (if b then pair.m1 else pair.m0))

/-- Decode a list of words into `Fin (F.d n) → Msg n`. -/
@[expose] def decodeMsgs (F : BaseOTFamily Msg msgLen msgEquiv) (n : ℕ)
    (ws : List (List Bool)) : Fin (F.d n) → Msg n :=
  fun i => (msgEquiv n).symm (BitString.ofList (msgLen n) (ws.getD i.val []))

/-- Canonicalize `List WordMsgPair` to `F.d n` pairs of length `msgLen n`. -/
@[expose] def wordCanonPairs (F : BaseOTFamily Msg msgLen msgEquiv) (n : ℕ)
    (ws : List WordMsgPair) : List WordMsgPair :=
  (List.range (F.d n)).map fun i =>
    let pair := ws.getD i ⟨[], []⟩
    WordMsgPair.mk (BitString.listRow (msgLen n) 0 pair.m0)
      (BitString.listRow (msgLen n) 0 pair.m1)

/-- Canonicalize `List (List Bool)` to `F.d n` message words of length `msgLen n`. -/
@[expose] def wordCanonMsgs (F : BaseOTFamily Msg msgLen msgEquiv) (n : ℕ)
    (ws : List (List Bool)) : List (List Bool) :=
  (List.range (F.d n)).map fun i => BitString.listRow (msgLen n) 0 (ws.getD i [])

/-- Decoding `F.encodePairs n m` recovers `m`. -/
theorem decodePairs_encodePairs (F : BaseOTFamily Msg msgLen msgEquiv) (n : ℕ)
    (m : Fin (F.d n) → Bool → Msg n) :
    F.decodePairs n (F.encodePairs n m) = m := by
  funext i b
  cases b <;>
    simp [decodePairs, encodePairs, List.getD_eq_getElem?_getD, i.isLt, BitString.ofList_ofFn]

/-- Decoding the canonical word encoding of `v : Fin (F.d n) → Msg n` recovers `v`. -/
theorem decodeMsgs_ofFn (F : BaseOTFamily Msg msgLen msgEquiv) (n : ℕ) (v : Fin (F.d n) → Msg n) :
    F.decodeMsgs n (List.ofFn fun i => List.ofFn (msgEquiv n (v i))) = v := by
  funext i
  simp [decodeMsgs, List.getD_eq_getElem?_getD, i.isLt, BitString.ofList_ofFn]

/-- `F.wordCanonPairs n ws` equals the canonical encoding of `F.decodePairs n ws`. -/
theorem wordCanonPairs_eq (F : BaseOTFamily Msg msgLen msgEquiv) (n : ℕ) (ws : List WordMsgPair) :
    F.wordCanonPairs n ws = F.encodePairs n (F.decodePairs n ws) := by
  apply List.ext_getElem (by simp [wordCanonPairs, encodePairs])
  intro i hi _
  simp only [wordCanonPairs, List.length_map, List.length_range] at hi
  simp [wordCanonPairs, encodePairs, decodePairs, BitString.listRow_zero]

/-- `F.wordCanonMsgs n ws` equals the canonical encoding of `F.decodeMsgs n ws`. -/
theorem wordCanonMsgs_eq (F : BaseOTFamily Msg msgLen msgEquiv) (n : ℕ) (ws : List (List Bool)) :
    F.wordCanonMsgs n ws =
      List.ofFn fun i => List.ofFn (msgEquiv n (F.decodeMsgs n ws i)) := by
  apply List.ext_getElem (by simp [wordCanonMsgs])
  intro i hi _
  simp only [wordCanonMsgs, List.length_map, List.length_range] at hi
  simp [wordCanonMsgs, decodeMsgs, BitString.listRow_zero]

/-- Sampling `F.d n` fair-coin words of length `msgLen n` equals the canonical word encoding of a
uniform message vector `Fin (F.d n) → Msg n`. -/
theorem eval_sampleMsgs_eq_uniform (F : BaseOTFamily Msg msgLen msgEquiv) (n : ℕ)
    [Fintype (Msg n)] :
    letI : Nonempty (Msg n) := ⟨(msgEquiv n).symm fun _ => false⟩
    ProbComp.eval ((List.range (F.d n)).mapM fun _ => BitString.sampleList (msgLen n)) =
      (ProbComp.eval (ProbComp.uniform (Fin (F.d n) → Msg n))).map
        fun f => List.ofFn fun i => List.ofFn (msgEquiv n (f i)) := by
  let : Nonempty (Msg n) := ⟨(msgEquiv n).symm fun _ => false⟩
  rw [Game.eval_mapM_range_eq_pi_map _ (fun _ : Fin (F.d n) => ProbComp.uniform (Msg n))
    (fun s => List.ofFn (msgEquiv n s)) fun _ => by
      rw [BitString.eval_sampleList, BitString.uniformList, ProbComp.eval_uniform]
      relabel_uniform (msgEquiv n) with s]
  simp [ProbComp.eval_pi, ProbComp.eval_uniform, PMF.pi_uniformOfFintype]

/-- Sampling `F.d n` fair-coin `WordMsgPair`s of length `msgLen n` equals `F.encodePairs n` of a
uniform message-pair matrix `Fin (F.d n) → Bool → Msg n`. -/
theorem eval_samplePairs_eq_uniform (F : BaseOTFamily Msg msgLen msgEquiv) (n : ℕ)
    [Fintype (Msg n)] :
    letI : Nonempty (Msg n) := ⟨(msgEquiv n).symm fun _ => false⟩
    ProbComp.eval ((List.range (F.d n)).mapM fun _ => do
        let s0 ← BitString.sampleList (msgLen n)
        let s1 ← BitString.sampleList (msgLen n)
        return WordMsgPair.mk s0 s1) =
      (ProbComp.eval (ProbComp.uniform (Fin (F.d n) → Bool → Msg n))).map
        (F.encodePairs n) := by
  let : Nonempty (Msg n) := ⟨(msgEquiv n).symm fun _ => false⟩
  rw [Game.eval_mapM_range_eq_pi_map _ (fun _ : Fin (F.d n) => ProbComp.uniform (Bool → Msg n))
    (fun p => WordMsgPair.mk (List.ofFn (msgEquiv n (p false)))
      (List.ofFn (msgEquiv n (p true)))) fun _ => by
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
        BitString.uniformList, ProbComp.eval_uniform, PMF.bind_map, Function.comp_def,
        show ∀ s0 : BitString (msgLen n),
          (PMF.uniformOfFintype (BitString (msgLen n))).bind
            (fun s1 => PMF.pure (WordMsgPair.mk (List.ofFn s0) (List.ofFn s1))) =
          (PMF.uniformOfFintype (BitString (msgLen n))).map
            (fun s1 => WordMsgPair.mk (List.ofFn s0) (List.ofFn s1)) from
          fun _ => PMF.bind_pure_comp _ _]
      let e : (Bool → Msg n) ≃ BitString (msgLen n) × BitString (msgLen n) :=
        { toFun := fun p => (msgEquiv n (p false), msgEquiv n (p true))
          invFun := fun q b => (msgEquiv n).symm (if b then q.2 else q.1)
          left_inv := fun p => by funext b; cases b <;> simp
          right_inv := fun ⟨_, _⟩ => by simp }
      rw [PMF.uniformOfFintype_bind_map]
      relabel_uniform e.symm with q
      simp [e]]
  simp only [ProbComp.eval_pi, ProbComp.eval_uniform, PMF.pi_uniformOfFintype]
  rfl

/-- `F.wordCanonPairs` is polynomial-time computable when `F` is efficient. -/
theorem poly_wordCanonPairs {F : BaseOTFamily Msg msgLen msgEquiv} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ} {ws : α → List WordMsgPair}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hws : ComputableInPolyTime ws encIn (encList encWordMsgPair)) :
    ComputableInPolyTime (fun a => F.wordCanonPairs (param a) (ws a))
      encIn (encList encWordMsgPair) := by
  have _ := hF.d; have _ := hF.msgLen
  have hstep : ComputableInPolyTime (fun p : α × ℕ =>
      let pair := (ws p.1).getD p.2 ⟨[], []⟩
      WordMsgPair.mk (BitString.listRow (msgLen (param p.1)) 0 pair.m0)
        (BitString.listRow (msgLen (param p.1)) 0 pair.m1))
      (encProd encIn encUnary) encWordMsgPair := by polytime
  exact ComputableInPolyTime.mapWithInput (by polytime) hstep

/-- `F.wordCanonMsgs` is polynomial-time computable when `F` is efficient. -/
theorem poly_wordCanonMsgs {F : BaseOTFamily Msg msgLen msgEquiv} (hF : F.IsEfficient) {α : Type}
    {encIn : α ↪ List Bool} {param : α → ℕ} {ws : α → List (List Bool)}
    (hparam : ComputableInPolyTime param encIn encUnary)
    (hws : ComputableInPolyTime ws encIn (encList encBits)) :
    ComputableInPolyTime (fun a => F.wordCanonMsgs (param a) (ws a))
      encIn (encList encBits) := by
  have _ := hF.d; have _ := hF.msgLen
  have hstep : ComputableInPolyTime (fun p : α × ℕ =>
      BitString.listRow (msgLen (param p.1)) 0 ((ws p.1).getD p.2 []))
      (encProd encIn encUnary) encBits := by polytime
  exact ComputableInPolyTime.mapWithInput (by polytime) hstep

/-- Real randomized-seed OT-Sender game for `BaseOTFamily` against word distinguisher `A`. -/
@[expose] noncomputable def otSenderRealGame (F : BaseOTFamily Msg msgLen msgEquiv)
    (δ : ℕ → List Bool) (A : ℕ → WordOTSenderChal → ProbComp Bool) (n : ℕ) [Fintype (Msg n)] :
    Game :=
  letI : Nonempty (Msg n) := ⟨(msgEquiv n).symm fun _ => false⟩
  ProbComp.eval do
    let k ← ProbComp.uniform (Fin (F.d n) → Bool → Msg n)
    let out ← (F.ot n).exec k (BitString.ofList (F.d n) (δ n))
    A n ⟨F.encodePairs n k, out.senderTranscript,
      List.ofFn fun i => List.ofFn (msgEquiv n (out.chosen i))⟩

/-- Ideal randomized-seed OT-Sender game for `BaseOTFamily` against word distinguisher `A`. -/
@[expose] noncomputable def otSenderIdealGame (F : BaseOTFamily Msg msgLen msgEquiv)
    (δ : ℕ → List Bool) (A : ℕ → WordOTSenderChal → ProbComp Bool) (n : ℕ) [Fintype (Msg n)] :
    Game :=
  letI : Nonempty (Msg n) := ⟨(msgEquiv n).symm fun _ => false⟩
  ProbComp.eval do
    let k ← ProbComp.uniform (Fin (F.d n) → Bool → Msg n)
    let trS ← F.simOTS n k
    A n ⟨F.encodePairs n k, trS,
      List.ofFn fun i => List.ofFn (msgEquiv n (k i (BitString.ofList (F.d n) (δ n) i)))⟩

/-- Real randomized-seed OT-Receiver game for `BaseOTFamily` against word distinguisher `A`. -/
@[expose] noncomputable def otRecvRealGame (F : BaseOTFamily Msg msgLen msgEquiv)
    (δ : ℕ → List Bool) (A : ℕ → WordOTRecvChal → ProbComp Bool) (n : ℕ) [Fintype (Msg n)] :
    Game :=
  letI : Nonempty (Msg n) := ⟨(msgEquiv n).symm fun _ => false⟩
  ProbComp.eval do
    let k ← ProbComp.uniform (Fin (F.d n) → Bool → Msg n)
    let out ← (F.ot n).exec k (BitString.ofList (F.d n) (δ n))
    A n ⟨F.encodePairs n k,
      List.ofFn fun i => List.ofFn (msgEquiv n (out.chosen i)), out.receiverTranscript⟩

/-- Ideal randomized-seed OT-Receiver game for `BaseOTFamily` against word distinguisher `A`. -/
@[expose] noncomputable def otRecvIdealGame (F : BaseOTFamily Msg msgLen msgEquiv)
    (δ : ℕ → List Bool) (A : ℕ → WordOTRecvChal → ProbComp Bool) (n : ℕ) [Fintype (Msg n)] :
    Game :=
  letI : Nonempty (Msg n) := ⟨(msgEquiv n).symm fun _ => false⟩
  ProbComp.eval do
    let k ← ProbComp.uniform (Fin (F.d n) → Bool → Msg n)
    let trR ← F.simOTR n (BitString.ofList (F.d n) (δ n))
      (fun i => k i (BitString.ofList (F.d n) (δ n) i))
    A n ⟨F.encodePairs n k,
      List.ofFn fun i => List.ofFn (msgEquiv n (k i (BitString.ofList (F.d n) (δ n) i))), trR⟩

/-- Randomized-seed semi-honest Base-OT sender security for `BaseOTFamily`, novel to this library:
along a choice-bit schedule `δ`, every uniform strict-PPT distinguisher reading `(1ⁿ, chal)` via
`encOTSenderChalInput` has negligible advantage distinguishing `F.otSenderRealGame δ` from
`F.otSenderIdealGame δ` (inheriting `BaseOTScheme`'s declared-transcript / declared-state
semantics). Because the distinguisher receives the sampled message pairs `k`, this notion follows
from textbook non-uniform all-inputs semi-honest OT security (for a scheme whose declared
transcripts are the parties' views, via averaging over `k` and fixing a worst-case `k` as advice),
which makes it plausible for any standard semi-honest batch OT scheme. It is not known to follow
from the library's uniform fixed-schedule theorem
`ObliviousKEMFamily.negligible_corruptSenderAdvantage_of_obliviousPkInd` because a uniform
reduction cannot fix a worst-case `k` ahead of time; bridging KEM-OT to randomized-input OT is
tracked under #13167. -/
@[expose] def RandSeedOTSenderInd (F : BaseOTFamily Msg msgLen msgEquiv) [∀ n, Fintype (Msg n)]
    (δ : ℕ → List Bool) : Prop :=
  Game.Indistinguishable (fun A n => F.otSenderRealGame δ A n)
    (fun A n => F.otSenderIdealGame δ A n)
    (fun A => IsPPTOn encOTSenderChalInput encBool fun p => A p.1 p.2)

/-- Randomized-seed semi-honest Base-OT receiver security for `BaseOTFamily`, novel to this library:
along a choice-bit schedule `δ`, every uniform strict-PPT distinguisher reading `(1ⁿ, chal)` via
`encOTRecvChalInput` has negligible advantage distinguishing `F.otRecvRealGame δ` from
`F.otRecvIdealGame δ` (inheriting `BaseOTScheme`'s declared-transcript / declared-state semantics).
Because the distinguisher receives the sampled message pairs `k`, this notion follows from textbook
non-uniform all-inputs semi-honest OT security (for a scheme whose declared transcripts are the
parties' views, via averaging over `k` and fixing a worst-case `k` as advice), which makes it
plausible for any standard semi-honest batch OT scheme. It is not known to follow from the
library's uniform fixed-schedule theorem
`ObliviousKEMFamily.negligible_corruptReceiverAdvantage_of_obliviousEncapsInd` because a uniform
reduction cannot fix a worst-case `k` ahead of time; bridging KEM-OT to randomized-input OT is
tracked under #13167. -/
@[expose] def RandSeedOTRecvInd (F : BaseOTFamily Msg msgLen msgEquiv) [∀ n, Fintype (Msg n)]
    (δ : ℕ → List Bool) : Prop :=
  Game.Indistinguishable (fun A n => F.otRecvRealGame δ A n) (fun A n => F.otRecvIdealGame δ A n)
    (fun A => IsPPTOn encOTRecvChalInput encBool fun p => A p.1 p.2)

/-- Any `BaseOTFamily` backed by `idealBaseOTScheme` with matching constant `simOTS` satisfies
`RandSeedOTSenderInd` along every choice schedule `δ`. -/
theorem randSeedOTSenderInd_of_ideal {F : BaseOTFamily Msg msgLen msgEquiv} [∀ n, Fintype (Msg n)]
    {trS trR : ℕ → List Bool}
    (hot : ∀ n, F.ot n = idealBaseOTScheme (F.d n) (trS n) (trR n))
    (hsim : ∀ n m, F.simOTS n m = pure (trS n)) (δ : ℕ → List Bool) :
    F.RandSeedOTSenderInd δ := fun A _ => by
  have heq : ∀ n, F.otSenderRealGame δ A n = F.otSenderIdealGame δ A n := fun n => by
    simp [otSenderRealGame, otSenderIdealGame, hot n, hsim n, idealBaseOTScheme]
  simp [heq]

/-- Any `BaseOTFamily` backed by `idealBaseOTScheme` with matching constant `simOTR` satisfies
`RandSeedOTRecvInd` along every choice schedule `δ`. -/
theorem randSeedOTRecvInd_of_ideal {F : BaseOTFamily Msg msgLen msgEquiv} [∀ n, Fintype (Msg n)]
    {trS trR : ℕ → List Bool}
    (hot : ∀ n, F.ot n = idealBaseOTScheme (F.d n) (trS n) (trR n))
    (hsim : ∀ n γ ch, F.simOTR n γ ch = pure (trR n)) (δ : ℕ → List Bool) :
    F.RandSeedOTRecvInd δ := fun A _ => by
  have heq : ∀ n, F.otRecvRealGame δ A n = F.otRecvIdealGame δ A n := fun n => by
    simp [otRecvRealGame, otRecvIdealGame, hot n, hsim n, idealBaseOTScheme]
  simp [heq]

end BaseOTFamily

namespace ExecBaseOTFamily

variable {Msg : ℕ → Type} {msgLen : ℕ → ℕ}
  {msgEquiv : ∀ n, Msg n ≃ BitString (msgLen n)}

/-- Uniform strict-PPT efficiency bundle for an `ExecBaseOTFamily`, extending
`BaseOTFamily.IsEfficient` with strict-PPT `wordExec`. -/
structure IsEfficient (F : ExecBaseOTFamily Msg msgLen msgEquiv) : Prop where
  /-- Efficiency of the underlying `BaseOTFamily` (batch size, message bit-length, simulators). -/
  toBase : F.toBaseOTFamily.IsEfficient
  /-- `wordExec` is uniform strict-PPT. -/
  wordExec : IsPPTOn encWordBaseOTExecInput encWordBaseOTExecResult fun p =>
    F.wordExec p.1 p.2.1 p.2.2

end ExecBaseOTFamily

end BaseOTFam

end Cslib.Crypto.Protocols.OT
