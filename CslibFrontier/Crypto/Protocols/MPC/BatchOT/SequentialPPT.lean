/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT.Sequential
public import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridPPT.System

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridPPT.WordMachinery
import CslibFrontier.Crypto.Protocols.MPC.EmptyCoalition
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Subsingleton
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT encodings and certificates for sequential batched OT

`CslibFrontier/Crypto/Protocols/MPC/BatchOT/Sequential.lean` realizes `batchOTFunctionality k M`
from `k` sequential invocations of `otFunctionality M` (`seqBatchOT k M`, `seqBatchOTSim`).

This module establishes the machine encodings and component uniform strict-PPT certificates for
`seqBatchOT` over any two-party single-transfer protocol family `sub`, preparing the standalone and
composed asymptotic security reductions proved in
`CslibFrontier/Crypto/Protocols/MPC/BatchOT/SequentialSecurityPPT.lean`:

* Word-level machine encodings (`SeqBatchOTMsgEncoding`, `otInEncoding`, `otOutEncoding`,
  `otSubEncoding`, `batchQueryEncoding`, `batchAnswerEncoding`, `batchCoinsEncoding`,
  `batchReceivedEncoding`, `batchSubEncoding`) for `k : ℕ → ℕ` single-OT transfers over arbitrary
  `(n, d)`-dependent message types `M n d`.
* Uniform strict PPT of the ideal batched functionality (`isPPTOn_batchOTFunctionality`), the real
  composed joint execution (`isPPTOn_seqBatchOTComposed_realJoint`), and the composed simulator
  (`seqBatchOTComposedSimFamily`, `isPPT_seqBatchOTComposedSimFamily`) via `IsPPTOn.mapMWith` over
  word-level single-transfer step runners (`runSingleSubRealWord`, `runSingleSubSimWord`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.SeqBatchOTMsgEncoding`, `Cslib.Crypto.Protocols.MPC.otSubEncoding`,
  `Cslib.Crypto.Protocols.MPC.batchSubEncoding`, `Cslib.Crypto.Protocols.MPC.SeqBatchOTSubRealPPT`
* `Cslib.Crypto.Protocols.MPC.seqBatchOTSingleFamily`,
  `Cslib.Crypto.Protocols.MPC.seqBatchOTComposedFamily`
* `Cslib.Crypto.Protocols.MPC.seqBatchOTComposedSimFamily`
* `Cslib.Crypto.Protocols.MPC.TransferStepResult`, `Cslib.Crypto.Protocols.MPC.SimStepResult`,
  `Cslib.Crypto.Protocols.MPC.runSingleSubRealWord`,
  `Cslib.Crypto.Protocols.MPC.runSingleSubSimWord`

## Main results

* `Cslib.Crypto.Protocols.MPC.isPPTOn_batchOTFunctionality`,
  `Cslib.Crypto.Protocols.MPC.isPPTOn_seqBatchOTComposed_realJoint`,
  `Cslib.Crypto.Protocols.MPC.isPPT_seqBatchOTComposedSimFamily`
* `Cslib.Crypto.Protocols.MPC.isPPTOn_runSingleSubRealWord`,
  `Cslib.Crypto.Protocols.MPC.eval_runSingleSubRealWord`
* `Cslib.Crypto.Protocols.MPC.isPPTOn_runSingleSubSimWord`,
  `Cslib.Crypto.Protocols.MPC.eval_runSingleSubSimWord`,
  `Cslib.Crypto.Protocols.MPC.eval_mapM_seqOTSim`
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto
open _root_.Cslib.Crypto.Protocols.MPC.Composition Turing.MultiTapeTM
open scoped NNReal

/-! ### Value, single-OT, and batched-OT machine encodings -/

/-- Value encoding for an `(n, d)`-dependent OT message type `M n d`, together with a
polynomial-time canonical default message used to populate the dummy single-OT query when a
sampled hybrid index falls outside `0 .. k n - 1`. -/
structure SeqBatchOTMsgEncoding (Desc : Type) (encDesc : Desc ↪ List Bool)
    (M : ℕ → Desc → Type) where
  /-- Representation type for message values. -/
  Rep : Type
  /-- Bit-string encoding of message representations. -/
  enc : Rep ↪ List Bool
  /-- Injective embedding of `(n, d)` message values into `Rep`. -/
  rep : (n : ℕ) → (d : Desc) → M n d ↪ Rep
  /-- Canonical default message at `(n, d)`. -/
  default : (n : ℕ) → (d : Desc) → M n d
  /-- The encoded default message is computable in polynomial time from `(1ⁿ, d)`. -/
  default_polyTime : ComputableInPolyTime
    (fun p : ℕ × Desc => enc (rep p.1 p.2 (default p.1 p.2))) (encProd encUnary encDesc) encBits

/-- Two-party single-OT `ProtocolFamily` wrapping `sub`. -/
@[expose, reducible] def seqBatchOTSingleFamily {Desc : Type} (M : ℕ → Desc → Type)
    (spec₂ : ℕ → Desc → MultiOracleSpec)
    (sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d))
    (Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type)
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))) :
    ProtocolFamily 2 where
  Desc := Desc
  spec := spec₂
  sc := sc₂
  In n d := OTIn (M n d)
  Coins := Coins₂
  Out n d := OTOut (M n d)
  protocol := sub

/-- Two-party batched-OT `ProtocolFamily` executing `seqBatchOT (k n) (M n d)` over `sub`. -/
@[expose, reducible] noncomputable def seqBatchOTComposedFamily {Desc : Type} (k : ℕ → ℕ)
    (M : ℕ → Desc → Type) (spec₂ : ℕ → Desc → MultiOracleSpec)
    (sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d))
    (Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type)
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))) :
    ProtocolFamily 2 where
  Desc := Desc
  spec := spec₂
  sc n d := Schedule.compose (fun _ => sc₂ n d) (seqBatchOTSchedule (k n) (M n d))
  In n d := (batchOTSpec (k n) (M n d)).Query ()
  Coins n d := Schedule.ComposedCoins (fun _ => Coins₂ n d) (fun _ => Unit)
    (seqBatchOTSchedule (k n) (M n d))
  Out n d := (batchOTSpec (k n) (M n d)).Answer ()
  protocol n d := (seqBatchOT (k n) (M n d)).compose fun _ => sub n d

/-- Single-OT query encoding (`OTIn`) induced by `mEnc`. -/
@[expose] def otInEncoding {Desc : Type} {encDesc : Desc ↪ List Bool} {M : ℕ → Desc → Type}
    (mEnc : SeqBatchOTMsgEncoding Desc encDesc M) :
    PartyEncoding Desc 2 (fun n d => OTIn (M n d)) where
  Rep := Fin.cases (mEnc.Rep × mEnc.Rep) (fun _ => Bool)
  enc := Fin.cases (encProd mEnc.enc mEnc.enc) (fun _ => encBool)
  rep n d := Fin.cases
    ⟨fun p => (mEnc.rep n d p.1, mEnc.rep n d p.2), fun _ _ h =>
      Prod.ext ((mEnc.rep n d).injective (congrArg Prod.fst h))
        ((mEnc.rep n d).injective (congrArg Prod.snd h))⟩
    fun _ => Function.Embedding.refl _

/-- Single-OT output encoding (`OTOut`) induced by `mEnc`. -/
@[expose] def otOutEncoding {Desc : Type} {encDesc : Desc ↪ List Bool} {M : ℕ → Desc → Type}
    (mEnc : SeqBatchOTMsgEncoding Desc encDesc M) :
    PartyEncoding Desc 2 (fun n d => OTOut (M n d)) where
  Rep := Fin.cases Unit (fun _ => mEnc.Rep)
  enc := Fin.cases encUnit (fun _ => mEnc.enc)
  rep n d := Fin.cases (Function.Embedding.refl _) fun _ => mEnc.rep n d

/-- `SubProtocolEncoding` for a single-OT protocol family `seqBatchOTSingleFamily`. -/
@[expose] noncomputable def otSubEncoding {Desc : Type} {encDesc : Desc ↪ List Bool}
    {M : ℕ → Desc → Type} {spec₂ : ℕ → Desc → MultiOracleSpec}
    {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}
    {sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))}
    (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 (fun n d s => (sc₂ n d).Received s)) :
    SubProtocolEncoding (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) where
  desc := encDesc
  input := otInEncoding mEnc
  output := otOutEncoding mEnc
  coins := coins₂
  received := received₂

/-- Batched-OT query encoding (`(batchOTSpec (k n) (M n d)).Query ()`) induced by `mEnc`. -/
@[expose] noncomputable def batchQueryEncoding {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M) :
    PartyEncoding Desc 2 (fun n d => (batchOTSpec (k n) (M n d)).Query ()) where
  Rep := Fin.cases (List (mEnc.Rep × mEnc.Rep)) (fun _ => List Bool)
  enc := Fin.cases (encList (encProd mEnc.enc mEnc.enc)) (fun _ => encBits)
  rep n d := Fin.cases
    ⟨fun x => List.ofFn fun t => (mEnc.rep n d (x t false), mEnc.rep n d (x t true)),
      fun _ _ h => by
        have hfn := List.ofFn_injective h
        funext t bit
        have ht := congrFun hfn t
        cases bit
        · exact (mEnc.rep n d).injective (congrArg Prod.fst ht)
        · exact (mEnc.rep n d).injective (congrArg Prod.snd ht)⟩
    fun _ => ⟨fun x => List.ofFn x, fun _ _ h => List.ofFn_injective h⟩

/-- Batched-OT answer encoding (`(batchOTSpec (k n) (M n d)).Answer ()`) induced by `mEnc`. -/
@[expose] noncomputable def batchAnswerEncoding {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M) :
    PartyEncoding Desc 2 (fun n d => (batchOTSpec (k n) (M n d)).Answer ()) where
  Rep := Fin.cases Unit (fun _ => List mEnc.Rep)
  enc := Fin.cases encUnit (fun _ => encList mEnc.enc)
  rep n d := Fin.cases (Function.Embedding.refl _) fun _ =>
    ⟨fun y => List.ofFn fun t => mEnc.rep n d (y t), fun _ _ h => by
      have hfn := List.ofFn_injective h
      funext t
      exact (mEnc.rep n d).injective (congrFun hfn t)⟩

/-- Flatten party `i`'s sequential single-OT subprotocol coins into a list of single-OT coin
representations. -/
@[expose] def seqBatchOTCoinsRep {Desc : Type} {M : ℕ → Desc → Type}
    {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}
    (coins₂ : PartyEncoding Desc 2 Coins₂) (n : ℕ) (d : Desc) (i : Fin 2) :
    (k : ℕ) → Schedule.SubCoins (fun _ => Coins₂ n d) (seqBatchOTSchedule k (M n d)) i →
      List (coins₂.Rep i)
  | 0, _ => []
  | k + 1, (cHead, cTail) =>
    coins₂.rep n d i (cHead i rfl) :: seqBatchOTCoinsRep coins₂ n d i k cTail

/-- Injectivity of `seqBatchOTCoinsRep`. -/
theorem seqBatchOTCoinsRep_injective {Desc : Type} {M : ℕ → Desc → Type}
    {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}
    (coins₂ : PartyEncoding Desc 2 Coins₂) (n : ℕ) (d : Desc) (i : Fin 2) (k : ℕ) :
    Function.Injective (seqBatchOTCoinsRep (M := M) coins₂ n d i k) := by
  induction k with
  | zero =>
    intro _ _ _
    rfl
  | succ k ih =>
    intro ⟨h₁, t₁⟩ ⟨h₂, t₂⟩ heq
    rcases List.cons.inj heq with ⟨hh, ht⟩
    refine Prod.ext (funext fun s => funext fun hs => ?_) (ih ht)
    subst hs
    exact (coins₂.rep n d s).injective hh

/-- Sequential batched-OT coin encoding for `Schedule.ComposedCoins` along `seqBatchOTSchedule`. -/
@[expose] noncomputable def batchCoinsEncoding {Desc : Type} (k : ℕ → ℕ) (M : ℕ → Desc → Type)
    {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}
    (coins₂ : PartyEncoding Desc 2 Coins₂) :
    PartyEncoding Desc 2 (fun n d => Schedule.ComposedCoins (fun _ => Coins₂ n d)
      (fun _ => Unit) (seqBatchOTSchedule (k n) (M n d))) where
  Rep i := List (coins₂.Rep i)
  enc i := encList (coins₂.enc i)
  rep n d i :=
    { toFun := fun (_, subCoins) => seqBatchOTCoinsRep (M := M) coins₂ n d i (k n) subCoins
      inj' := fun ⟨(), _s₁⟩ ⟨(), _s₂⟩ h =>
        Prod.ext rfl (seqBatchOTCoinsRep_injective coins₂ n d i (k n) h) }

/-- Flatten party `i`'s sequential single-OT received transcripts along `seqBatchOTSchedule` into a
list of single-OT transcript representations. -/
@[expose] def seqBatchOTReceivedRep {Desc : Type} {M : ℕ → Desc → Type}
    {spec₂ : ℕ → Desc → MultiOracleSpec}
    (sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d))
    (received₂ : PartyEncoding Desc 2 (fun n d s => (sc₂ n d).Received s))
    (n : ℕ) (d : Desc) (i : Fin 2) :
    (k : ℕ) →
    (Schedule.compose (fun _ => sc₂ n d) (seqBatchOTSchedule k (M n d))).Received i →
      List (received₂.Rep i)
  | 0, _ => []
  | k + 1, r =>
    let split := r.split (sc₁ := (sc₂ n d).map (Round.embed (Function.Embedding.refl (Fin 2))))
    received₂.rep n d i (pullScheduleReceived (Function.Embedding.refl (Fin 2)) (sc₂ n d) rfl
      split.1) :: seqBatchOTReceivedRep sc₂ received₂ n d i k split.2

/-- Injectivity of `seqBatchOTReceivedRep`. -/
theorem seqBatchOTReceivedRep_injective {Desc : Type} {M : ℕ → Desc → Type}
    {spec₂ : ℕ → Desc → MultiOracleSpec}
    (sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d))
    (received₂ : PartyEncoding Desc 2 (fun n d s => (sc₂ n d).Received s))
    (n : ℕ) (d : Desc) (i : Fin 2) (k : ℕ) :
    Function.Injective (seqBatchOTReceivedRep (M := M) sc₂ received₂ n d i k) := by
  induction k with
  | zero =>
    intro _ _ _
    rfl
  | succ k ih =>
    intro r₁ r₂ heq
    rcases List.cons.inj heq with ⟨hh, ht⟩
    have h₁ := Detail.pullScheduleReceived_injective (Function.Embedding.refl (Fin 2)) rfl
      (sc₂ n d) ((received₂.rep n d i).injective hh)
    have h₂ := ih ht
    rw [← Schedule.Received.append_split
        (sc₁ := (sc₂ n d).map (Round.embed (Function.Embedding.refl (Fin 2)))) r₁,
      ← Schedule.Received.append_split
        (sc₁ := (sc₂ n d).map (Round.embed (Function.Embedding.refl (Fin 2)))) r₂,
      h₁, h₂]

/-- Unfolding `seqBatchOTReceivedRep` on an appended single-transfer coalition transcript
`recv₀`. -/
theorem seqBatchOTReceivedRep_cons {Desc : Type} {M : ℕ → Desc → Type}
    {spec₂ : ℕ → Desc → MultiOracleSpec}
    {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) {I : Finset (Fin 2)}
    (n : ℕ) (d : Desc) (k' : ℕ)
    (recv₀ : (s : ↥(subCoalition (Function.Embedding.refl (Fin 2)) I)) →
      (sc₂ n d).Received s.val)
    (r : (i : I) → (Schedule.compose (fun _ => sc₂ n d)
      (seqBatchOTSchedule k' (M n d))).Received i.val) (i : I) :
    received₂.enc i.val (received₂.rep n d i.val
        (recv₀ ⟨i.val, mem_subCoalition.mpr i.property⟩)) ::
      (seqBatchOTReceivedRep (M := M) sc₂ received₂ n d i.val k' (r i)).map
        (received₂.enc i.val) =
      (seqBatchOTReceivedRep (M := M) sc₂ received₂ n d i.val (k' + 1)
        (Schedule.Received.append (pushScheduleReceivedRestrict
          (Function.Embedding.refl (Fin 2)) I (sc₂ n d) recv₀ i) (r i))).map
        (received₂.enc i.val) := by
  dsimp only [seqBatchOTReceivedRep]
  rw [Schedule.Received.split_append]
  exact congrArg (· :: _) (congrArg (fun x => received₂.enc i.val (received₂.rep n d i.val x))
    (pullScheduleReceived_pushScheduleReceivedRestrict
      (Function.Embedding.refl (Fin 2)) I (sc₂ n d) recv₀ i.property).symm)

/-- Sequential batched-OT transcript encoding along `seqBatchOTSchedule`. -/
@[expose] noncomputable def batchReceivedEncoding {Desc : Type} (k : ℕ → ℕ) (M : ℕ → Desc → Type)
    {spec₂ : ℕ → Desc → MultiOracleSpec}
    (sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d))
    (received₂ : PartyEncoding Desc 2 (fun n d s => (sc₂ n d).Received s)) :
    PartyEncoding Desc 2 (fun n d s =>
      (Schedule.compose (fun _ => sc₂ n d) (seqBatchOTSchedule (k n) (M n d))).Received s) where
  Rep i := List (received₂.Rep i)
  enc i := encList (received₂.enc i)
  rep n d i :=
    { toFun := seqBatchOTReceivedRep (M := M) sc₂ received₂ n d i (k n)
      inj' := seqBatchOTReceivedRep_injective sc₂ received₂ n d i (k n) }

/-- `SubProtocolEncoding` for `seqBatchOTComposedFamily`. -/
@[expose] noncomputable def batchSubEncoding {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec}
    {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}
    {sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d))}
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 (fun n d s => (sc₂ n d).Received s)) :
    SubProtocolEncoding (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) where
  desc := encDesc
  input := batchQueryEncoding k mEnc
  output := batchAnswerEncoding k mEnc
  coins := batchCoinsEncoding k M coins₂
  received := batchReceivedEncoding k M sc₂ received₂

/-! ### Word-level helpers and standalone `seqBatchOT` certification -/

/-- Real-joint output of a single transfer restricted to coalition `J` (`coinsJ`, `recvJ`, and
party `1`'s output word `out1`). -/
structure TransferStepResult (J : Finset (Fin 2)) where
  /-- Encoded random coins for coalition `J`. -/
  coinsJ : J → List Bool
  /-- Encoded received messages for coalition `J`. -/
  recvJ : J → List Bool
  /-- Encoded party-`1` OT output word. -/
  out1 : List Bool

noncomputable section

/-- Structural bitstring encoding of `TransferStepResult J` (`coinsJ` and `recvJ` delimited in
`encProd` pairs; trailing `out1` uses unframed `encBits`). -/
enc_structure encTransferStepResult (J : Finset (Fin 2)) : TransferStepResult J where
  coinsJ : (encPi (Index := J) encBits),
  recvJ : (encPi (Index := J) encBits),
  out1 : encBits

/-- Sim-step output of a single transfer for coalition `J`. -/
structure SimStepResult (J : Finset (Fin 2)) where
  /-- Simulated encoded random coins for coalition `J`. -/
  coinsJ : J → List Bool
  /-- Simulated encoded received messages for coalition `J`. -/
  recvJ : J → List Bool

/-- Structural bitstring encoding of `SimStepResult J` via `encProd (encPi encBits)
(encPi encBits)`. -/
enc_structure encSimStepResult (J : Finset (Fin 2)) : SimStepResult J where
  coinsJ : (encPi (Index := J) encBits),
  recvJ : (encPi (Index := J) encBits)

end

private theorem decode_batchQueryWord_zero {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    (n : ℕ) (d : Desc) (x₀ : (batchOTSpec (k n) (M n d)).Query () 0) :
    (Decoder.list (Decoder.pair Decoder.bits Decoder.bits)).decode
        ((batchQueryEncoding k mEnc).enc 0 ((batchQueryEncoding k mEnc).rep n d 0 x₀)) =
      List.ofFn (fun t =>
        (mEnc.enc (mEnc.rep n d (x₀ t false)), mEnc.enc (mEnc.rep n d (x₀ t true)))) := by
  have heq : (batchQueryEncoding k mEnc).enc 0 ((batchQueryEncoding k mEnc).rep n d 0 x₀) =
      encList (encProd encBits encBits) (List.ofFn fun t =>
        (mEnc.enc (mEnc.rep n d (x₀ t false)), mEnc.enc (mEnc.rep n d (x₀ t true)))) := by
    change encList (encProd mEnc.enc mEnc.enc)
        (List.ofFn fun t => (mEnc.rep n d (x₀ t false), mEnc.rep n d (x₀ t true))) = _
    conv_lhs => rw [encList_eq_encList_bits_map (encProd mEnc.enc mEnc.enc), List.map_ofFn]
    conv_rhs => rw [encList_eq_encList_bits_map (encProd encBits encBits), List.map_ofFn]
    congr 2
  rw [heq]
  exact (Decoder.list (Decoder.pair Decoder.bits Decoder.bits)).decode_enc _

/-- Decode both parties' encoded batch-OT query words from `(batchQueryEncoding k mEnc).encAll`. -/
theorem decode_batchQueryWords {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    (n : ℕ) (d : Desc) (x : (s : Fin 2) → (batchOTSpec (k n) (M n d)).Query () s) :
    (Decoder.list (Decoder.pair Decoder.bits Decoder.bits)).decode
        (((Decoder.pi (Index := Fin 2) Decoder.bits).decode
          ((batchQueryEncoding k mEnc).encAll n d x)) 0) =
      List.ofFn (fun t =>
        (mEnc.enc (mEnc.rep n d (x 0 t false)), mEnc.enc (mEnc.rep n d (x 0 t true)))) ∧
    ((Decoder.pi (Index := Fin 2) Decoder.bits).decode
        ((batchQueryEncoding k mEnc).encAll n d x)) 1 = List.ofFn (x 1) := by
  simp only [Detail.decodePi_bits_encAll]
  exact ⟨decode_batchQueryWord_zero k mEnc n d (x 0), rfl⟩

private theorem decode_batchAnswerWord_one {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    (n : ℕ) (d : Desc) (y₁ : (batchOTSpec (k n) (M n d)).Answer () 1) :
    (Decoder.list Decoder.bits).decode
        ((batchAnswerEncoding k mEnc).enc 1 ((batchAnswerEncoding k mEnc).rep n d 1 y₁)) =
      List.ofFn (fun t => mEnc.enc (mEnc.rep n d (y₁ t))) := by
  have heq : (batchAnswerEncoding k mEnc).enc 1 ((batchAnswerEncoding k mEnc).rep n d 1 y₁) =
      encList encBits (List.ofFn fun t => mEnc.enc (mEnc.rep n d (y₁ t))) := by
    change encList mEnc.enc (List.ofFn fun t => mEnc.rep n d (y₁ t)) = _
    rw [encList_eq_encList_bits_map mEnc.enc, List.map_ofFn]
    rfl
  rw [heq]
  exact (Decoder.list Decoder.bits).decode_enc _

private noncomputable def decodeBatchQueryItems (w : List Bool) :
    List ((List Bool × List Bool) × Bool) :=
  let decQ := (Decoder.pi (Index := Fin 2) Decoder.bits).decode w
  ((Decoder.list (Decoder.pair Decoder.bits Decoder.bits)).decode (decQ 0)).zip (decQ 1)

private theorem decodeBatchQueryItems_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {w : γ → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => decodeBatchQueryItems (w x)) enc
      (encList (encProd (encProd encBits encBits) encBool)) := by
  have hq := (Decoder.pi (Index := Fin 2) Decoder.bits).computableInPolyTime.comp hw
  have h0 := (Decoder.list (Decoder.pair Decoder.bits Decoder.bits)).computableInPolyTime.comp
    ((ComputableInPolyTime.pi_apply (Index := Fin 2) encBits 0).comp hq)
  have h1 := (bits_encList_polyTime encBool).1.comp
    ((ComputableInPolyTime.pi_apply (Index := Fin 2) encBits 1).comp hq)
  exact (ComputableInPolyTime.zip (encProd encBits encBits) encBool).comp (h0.prod h1)

private theorem decodeBatchQueryItems_eq {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    (n : ℕ) (d : Desc) (x : (s : Fin 2) → (batchOTSpec (k n) (M n d)).Query () s) :
    decodeBatchQueryItems ((batchQueryEncoding k mEnc).encAll n d x) =
      List.ofFn fun t : Fin (k n) =>
        ((mEnc.enc (mEnc.rep n d (x 0 t false)), mEnc.enc (mEnc.rep n d (x 0 t true))), x 1 t) := by
  obtain ⟨hx0, hx1⟩ := decode_batchQueryWords k mEnc n d x
  dsimp only [decodeBatchQueryItems]
  rw [hx0, hx1, show List.ofFn (x 1) = List.ofFn (fun t : Fin (k n) => x 1 t) from rfl]
  exact Cslib.ForMathlib.List.zip_ofFn _ _

private theorem decodeSubViewPi_field_polyTime {J K : Finset (Fin 2)} {γ : Type}
    {encγ : γ ↪ List Bool} {w : γ → List Bool} (hw : ComputableInPolyTime w encγ encBits)
    (ι : K → J) {fld : SubViewWords → List Bool}
    (hfld : ∀ {δ : Type} {eδ : δ ↪ List Bool} {h : δ → SubViewWords},
      ComputableInPolyTime h eδ encSubViewWords →
        ComputableInPolyTime (fun a => fld (h a)) eδ encBits) :
    ComputableInPolyTime
      (fun a (k : K) => fld (((Decoder.pi (Index := J) Detail.decSubViewWords).decode (w a)) (ι k)))
      encγ (encPi (Index := K) encBits) :=
  ComputableInPolyTime.pi fun k =>
    hfld ((ComputableInPolyTime.pi_apply (Index := J) encSubViewWords (ι k)).comp
      ((Decoder.pi (Index := J) Detail.decSubViewWords).computableInPolyTime.comp hw))

private theorem mapStepField_polyTime {α γ : Type} {encα : α ↪ List Bool} {encγ : γ ↪ List Bool}
    {J : Finset (Fin 2)} {g : γ → List α} (hg : ComputableInPolyTime g encγ (encList encα))
    {f : α → J → List Bool} (hf : ComputableInPolyTime f encα (encPi (Index := J) encBits))
    (i : J) :
    ComputableInPolyTime (fun q => encList encBits ((g q).map fun r => f r i)) encγ encBits :=
  ((ComputableInPolyTime.map ((ComputableInPolyTime.pi_apply (Index := J) encBits i).comp hf)).comp
    hg).encoding_comp

/-- `batchOTFunctionality` is uniform strict PPT for `(batchQueryEncoding, batchAnswerEncoding)`. -/
theorem isPPTOn_batchOTFunctionality {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M) :
    IsPPTOn
      (encParamValue encDesc (fun n d => (batchQueryEncoding k mEnc).encAll n d))
      encBits
      (fun p => (fun ans => (batchAnswerEncoding k mEnc).encAll p.secParam p.desc ans) <$>
        batchOTFunctionality (k p.secParam) (M p.secParam p.desc) p.val) := by
  have hval := encParamValue_val_polyTime encDesc
    (fun n d => (batchQueryEncoding k mEnc).encAll n d) ComputableInPolyTime.id'
  have hmap : ComputableInPolyTime
      (fun l : List ((List Bool × List Bool) × Bool) =>
        l.map fun item => if item.2 then item.1.2 else item.1.1)
      (encList (encProd (encProd encBits encBits) encBool)) (encList encBits) := by polytime
  have hlist : ComputableInPolyTime
      (fun p : ParamValue Desc (fun n d => (s : Fin 2) → (batchOTSpec (k n) (M n d)).Query () s) =>
        encList encBits ((decodeBatchQueryItems
          ((batchQueryEncoding k mEnc).encAll p.secParam p.desc p.val)).map
            fun item => if item.2 then item.1.2 else item.1.1))
      (encParamValue encDesc (fun n d => (batchQueryEncoding k mEnc).encAll n d)) encBits :=
    (hmap.comp (decodeBatchQueryItems_polyTime hval)).encoding_comp
  have hout : ComputableInPolyTime
      (fun p : ParamValue Desc (fun n d => (s : Fin 2) → (batchOTSpec (k n) (M n d)).Query () s) =>
        encPi (Index := Fin 2) encBits (Fin.cases (encUnit ()) fun _ =>
          encList encBits ((decodeBatchQueryItems
            ((batchQueryEncoding k mEnc).encAll p.secParam p.desc p.val)).map
              fun item => if item.2 then item.1.2 else item.1.1)))
      (encParamValue encDesc (fun n d => (batchQueryEncoding k mEnc).encAll n d)) encBits :=
    (ComputableInPolyTime.pi fun i => by
      induction i using Fin.cases with
      | zero => exact ComputableInPolyTime.const (encUnit ())
      | succ _ => exact hlist).encoding_comp
  refine hout.isPPTOn.congr fun ⟨n, d, x⟩ => ?_
  simp only [batchOTFunctionality, Functionality.ofDeterministic, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.pure_map]
  refine congrArg PMF.pure ?_
  rw [Detail.encAll_eq_encPi (batchAnswerEncoding k mEnc)]
  refine congrArg (encPi (Index := Fin 2) encBits) (funext fun i => ?_)
  induction i using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | succ k => exact k.elim0
    | zero =>
      dsimp only [Fin.cases_succ]
      change encList encBits _ =
        encList mEnc.enc (List.ofFn fun t => mEnc.rep n d (x 0 t (x 1 t)))
      rw [encList_eq_encList_bits_map mEnc.enc, List.map_ofFn, decodeBatchQueryItems_eq,
        List.map_ofFn]
      refine congrArg (encList encBits) (congrArg List.ofFn (funext fun t => ?_))
      cases hxt : (x 1 : Fin (k n) → Bool) t
      · simp only [Function.comp_def, hxt, Bool.false_eq_true, ↓reduceIte]
      · simp only [Function.comp_def, hxt, ↓reduceIte]

/-- Single-transfer word runner from `(n, d, ((m₀W, m₁W), σ))` into `TransferStepResult J`. -/
noncomputable def runSingleSubRealWord {Desc : Type} (encDesc : Desc ↪ List Bool)
    (J : Finset (Fin 2)) (subRealExt : List Bool → ProbComp (List Bool)) :
    ℕ × Desc × ((List Bool × List Bool) × Bool) → ProbComp (TransferStepResult J)
  | (n, d, ((m₀W, m₁W), σ)) => do
    let qWord := encPi (Index := Fin 2) encBits
      (Fin.cases (encProd encBits encBits (m₀W, m₁W)) fun _ => encBool σ)
    let raw ← subRealExt (encProd encUnary (encProd encDesc encBits) (n, d, qWord))
    let (vUnivW, ansAllW) := (Decoder.pair Decoder.bits Decoder.bits).decode raw
    let vUniv :=
      (Decoder.pi (Index := (Finset.univ : Finset (Fin 2))) Detail.decSubViewWords).decode vUnivW
    let ansAll := (Decoder.pi (Index := Fin 2) Decoder.bits).decode ansAllW
    return ⟨fun j => (vUniv ⟨j.val, Finset.mem_univ _⟩).coins,
      fun j => (vUniv ⟨j.val, Finset.mem_univ _⟩).received, ansAll 1⟩

/-- Uniform strict PPT of `runSingleSubRealWord` relative to `subRealExt`. -/
theorem isPPTOn_runSingleSubRealWord {Desc : Type} {encDesc : Desc ↪ List Bool}
    (J : Finset (Fin 2)) {subRealExt : List Bool → ProbComp (List Bool)}
    (hExt : IsPPTOn encBits encBits subRealExt) :
    IsPPTOn (encProd encUnary (encProd encDesc (encProd (encProd encBits encBits) encBool)))
      (encTransferStepResult J) (runSingleSubRealWord encDesc J subRealExt) := by
  let encIn := encProd encUnary (encProd encDesc (encProd (encProd encBits encBits) encBool))
  have hpi : ComputableInPolyTime
      (fun (item : (List Bool × List Bool) × Bool) =>
        encPi (Index := Fin 2) encBits
          (Fin.cases (encProd encBits encBits item.1) fun _ => encBool item.2))
      (encProd (encProd encBits encBits) encBool) encBits :=
    (ComputableInPolyTime.pi fun i => by
      induction i using Fin.cases with
      | zero => exact (ComputableInPolyTime.fst (encProd encBits encBits) encBool).encoding_comp
      | succ _ =>
        exact (ComputableInPolyTime.snd (encProd encBits encBits) encBool).encoding_comp
      ).encoding_comp
  have hp2 := ComputableInPolyTime.snd encUnary
    (encProd encDesc (encProd (encProd encBits encBits) encBool))
  have harg : ComputableInPolyTime
      (fun p : ℕ × Desc × ((List Bool × List Bool) × Bool) =>
        encProd encUnary (encProd encDesc encBits)
          (p.1, p.2.1, encPi (Index := Fin 2) encBits
            (Fin.cases (encProd encBits encBits p.2.2.1) fun _ => encBool p.2.2.2)))
      encIn encBits :=
    ((ComputableInPolyTime.fst encUnary _).prod
      (((ComputableInPolyTime.fst encDesc _).comp hp2).prod
        (hpi.comp ((ComputableInPolyTime.snd encDesc _).comp hp2)))).encoding_comp
  have hpair := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  have hvW := ComputableInPolyTime.fst' hpair
  have hcJ := decodeSubViewPi_field_polyTime hvW (fun j : J => ⟨j.val, Finset.mem_univ _⟩)
    (fun h => encSubViewWords_coins_polyTime h)
  have hrJ := decodeSubViewPi_field_polyTime hvW (fun j : J => ⟨j.val, Finset.mem_univ _⟩)
    (fun h => encSubViewWords_received_polyTime h)
  have ha1 := (ComputableInPolyTime.pi_apply (Index := Fin 2) encBits 1).comp
    ((Decoder.pi (Index := Fin 2) Decoder.bits).computableInPolyTime.comp
      (ComputableInPolyTime.snd' hpair))
  have hpost := encTransferStepResult_mk_polyTime J hcJ hrJ ha1
  exact ((hExt.preprocess harg).map hpost).congr fun ⟨n, d, ((m₀W, m₁W), σ)⟩ => by
    simp only [runSingleSubRealWord, ProbComp.eval_map, ProbComp.eval_bind]
    rfl

/-- Uniform strict-PPT joint-real-execution certificate for a single-OT protocol family `sub`,
with coalition `Finset.univ` views encoded under `otSubEncoding` and outputs under
`otOutEncoding`. -/
@[expose] def SeqBatchOTSubRealPPT {Desc : Type} (encDesc : Desc ↪ List Bool)
    {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : ℕ → Desc → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 fun n d s => (sc₂ n d).Received s) : Prop :=
  IsPPTOn (encParamValue encDesc fun n d => (otInEncoding mEnc).encAll n d)
    (encProd encBits encBits) fun p =>
    (fun r => (((otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding.view.encCoalition
        p.secParam p.desc Finset.univ) r.1,
        ((otOutEncoding mEnc).encAll p.secParam p.desc) r.2)) <$>
      (sub p.secParam p.desc).realJointProg (W₂ p.secParam p.desc) Finset.univ p.val

/-- Distributional identity for `runSingleSubRealWord` given an extension `subRealExt` matching
`(sub n d).realJoint` on `otInEncoding` codewords. -/
theorem eval_runSingleSubRealWord {Desc : Type} {encDesc : Desc ↪ List Bool}
    {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec}
    {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 (fun n d s => (sc₂ n d).Received s))
    (subRealExt : List Bool → ProbComp (List Bool)) (n : ℕ) (d : Desc)
    (hExt : ∀ q : (s : Fin 2) → OTIn (M n d) s,
      ProbComp.eval (subRealExt
          (encParamValue encDesc (fun n d => (otInEncoding mEnc).encAll n d) ⟨n, d, q⟩)) =
        ((sub n d).realJoint (W₂ n d) Finset.univ q).map fun r =>
          encProd encBits encBits
            ((otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding.view.encCoalition
                n d Finset.univ r.1,
              (otOutEncoding mEnc).encAll n d r.2))
    (J : Finset (Fin 2)) (q : (s : Fin 2) → OTIn (M n d) s) :
    ProbComp.eval (runSingleSubRealWord encDesc J subRealExt
        (n, d, ((mEnc.enc (mEnc.rep n d (q 0).1), mEnc.enc (mEnc.rep n d (q 0).2)), q 1))) =
      ((sub n d).realJoint (W₂ n d) Finset.univ q).map fun r =>
        TransferStepResult.mk
          (fun j : J => coins₂.enc j.val (coins₂.rep n d j.val
            (r.1 ⟨j.val, Finset.mem_univ _⟩).coins))
          (fun j : J => received₂.enc j.val (received₂.rep n d j.val
            (r.1 ⟨j.val, Finset.mem_univ _⟩).received))
          (mEnc.enc (mEnc.rep n d (r.2 1))) := by
  let E := otSubEncoding (sub := sub) mEnc coins₂ received₂
  have hparam : encProd encUnary (encProd encDesc encBits)
      (n, d, encPi (Index := Fin 2) encBits (Fin.cases
        (encProd encBits encBits (mEnc.enc (mEnc.rep n d (q 0).1),
          mEnc.enc (mEnc.rep n d (q 0).2)))
        fun _ => encBool (q 1))) =
      encParamValue encDesc (fun n d => (otInEncoding mEnc).encAll n d) ⟨n, d, q⟩ := by
    simp only [encParamValue_apply, Detail.encAll_eq_encPi]
    refine congrArg (encProd encUnary (encProd encDesc encBits))
      (Prod.ext rfl (Prod.ext rfl (congrArg (encPi (Index := Fin 2) encBits)
        (funext fun s => by fin_cases s <;> rfl))))
  have hret (r : ((i : ↥(Finset.univ : Finset (Fin 2))) →
        PartyView (OTIn (M n d)) (Coins₂ n d) (sc₂ n d) i.val) ×
      ((i : Fin 2) → OTOut (M n d) i)) :
      TransferStepResult.mk
        (fun j : J => ((Decoder.pi (Index := (Finset.univ : Finset (Fin 2)))
          Detail.decSubViewWords).decode ((Decoder.pair Decoder.bits Decoder.bits).decode
            (encProd encBits encBits (E.toEncoding.view.encCoalition n d Finset.univ r.1,
              (otOutEncoding mEnc).encAll n d r.2))).1 ⟨j.val, Finset.mem_univ _⟩).coins)
        (fun j : J => ((Decoder.pi (Index := (Finset.univ : Finset (Fin 2)))
          Detail.decSubViewWords).decode ((Decoder.pair Decoder.bits Decoder.bits).decode
            (encProd encBits encBits (E.toEncoding.view.encCoalition n d Finset.univ r.1,
              (otOutEncoding mEnc).encAll n d r.2))).1 ⟨j.val, Finset.mem_univ _⟩).received)
        ((Decoder.pi (Index := Fin 2) Decoder.bits).decode ((Decoder.pair Decoder.bits
          Decoder.bits).decode (encProd encBits encBits
            (E.toEncoding.view.encCoalition n d Finset.univ r.1,
              (otOutEncoding mEnc).encAll n d r.2))).2 1) =
      TransferStepResult.mk
        (fun j : J => coins₂.enc j.val (coins₂.rep n d j.val
          (r.1 ⟨j.val, Finset.mem_univ _⟩).coins))
        (fun j : J => received₂.enc j.val
          (received₂.rep n d j.val (r.1 ⟨j.val, Finset.mem_univ _⟩).received))
        (mEnc.enc (mEnc.rep n d (r.2 1))) := by
    rw [(Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    simp only [Detail.decodePi_decSubViewWords_encCoalition E, Detail.decodePi_bits_encAll]
    rfl
  dsimp only [runSingleSubRealWord]
  rw [ProbComp.eval_bind, hparam, hExt q, PMF.bind_map]
  refine (PMF.bind_pure_comp _ _).trans (congrArg (PMF.map · _) (funext fun r => ?_))
  exact hret r

private theorem kernelRun_seqOTSteps_eq {M : Type} {spec₂ : MultiOracleSpec}
    {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type}
    (μ : Unit → (J : Finset (Fin 2)) → ((s : Fin 2) → OTIn M s) →
      PMF (((s : J) → PartyView (OTIn M) Coins₂ sc₂ s) × ((s : Fin 2) → OTOut M s)))
    (I : Finset (Fin 2)) (k : ℕ) {State Out : Fin 2 → Type}
    (query : Fin k → (s : Fin 2) → State s → OTIn M s)
    (output : (s : Fin 2) → State s → (Fin k → OTOut M s) → Out s)
    (st : (i : Fin 2) → State i) :
    kernelRun (spec₁ := otSpec M) (Coins₂ := fun _ => Coins₂) (sc₂ := fun _ => sc₂) μ I
        (seqOTSteps k query output) st =
      (kernelRun (spec₁ := otSpec M) (Coins₂ := fun _ => Coins₂) (sc₂ := fun _ => sc₂) μ I
        (seqOTSteps k query fun _ _ ans => ans) st).map fun res =>
          (res.1, fun s => output s (st s) (res.2 s)) := by
  induction k generalizing State Out with
  | zero => simp only [seqOTSteps, kernelRun, PMF.pure_map]
  | succ k ih =>
    simp only [seqOTSteps, kernelRun]
    rw [PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    conv_lhs => rw [ih]
    conv_rhs => rw [ih]
    simp only [PMF.map_comp]
    rfl

private theorem eval_mapM_seqOTReal {Desc : Type} (encDesc : Desc ↪ List Bool)
    {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec}
    {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 (fun n d s => (sc₂ n d).Received s))
    (subRealExt : List Bool → ProbComp (List Bool))
    (n : ℕ) (d : Desc)
    (hstep : ∀ (q₀ : M n d × M n d) (q₁ : Bool),
      ProbComp.eval (runSingleSubRealWord encDesc Finset.univ subRealExt
          (n, d, ((mEnc.enc (mEnc.rep n d q₀.1), mEnc.enc (mEnc.rep n d q₀.2)), q₁))) =
        ((sub n d).realJoint (W₂ n d) Finset.univ (Fin.cases q₀ fun _ => q₁)).map fun r =>
          TransferStepResult.mk
            (fun j : Finset.univ => coins₂.enc j.val (coins₂.rep n d j.val
              (r.1 ⟨j.val, Finset.mem_univ _⟩).coins))
            (fun j : Finset.univ => received₂.enc j.val (received₂.rep n d j.val
              (r.1 ⟨j.val, Finset.mem_univ _⟩).received))
            (mEnc.enc (mEnc.rep n d (r.2 1))))
    (k : ℕ) {State : Fin 2 → Type}
    (q0 : Fin k → M n d × M n d) (q1 : Fin k → Bool)
    (st : (i : Fin 2) → State i)
    (qStep : Fin k → (s : Fin 2) → State s → OTIn (M n d) s)
    (hq : ∀ t s, qStep t s (st s) = Fin.cases (q0 t) (fun _ => q1 t) s)
    {α : Type}
    (f : (Fin 2 → List (List Bool)) → (Fin 2 → List (List Bool)) → List (List Bool) → α) :
    (ProbComp.eval ((List.ofFn fun t : Fin k =>
        ((mEnc.enc (mEnc.rep n d (q0 t).1), mEnc.enc (mEnc.rep n d (q0 t).2)), q1 t)).mapM
          fun item => runSingleSubRealWord encDesc Finset.univ subRealExt (n, d, item))).map
      (fun rs => f
        (fun i => rs.map fun r => r.coinsJ ⟨i, Finset.mem_univ _⟩)
        (fun i => rs.map fun r => r.recvJ ⟨i, Finset.mem_univ _⟩)
        (rs.map fun r => r.out1)) =
    (kernelRun (spec₁ := otSpec (M n d)) (Coins₂ := fun _ => Coins₂ n d)
        (sc₂ := fun _ => sc₂ n d)
        (fun _ J q' => (sub n d).realJoint (W₂ n d) J q') Finset.univ
        (seqOTSteps k qStep fun _ _ ans => ans) st).map
      (fun res => f
        (fun i => (seqBatchOTCoinsRep (M := M) coins₂ n d i k
          (res.1 ⟨i, Finset.mem_univ _⟩).1).map (coins₂.enc i))
        (fun i => (seqBatchOTReceivedRep (M := M) sc₂ received₂ n d i k
          (res.1 ⟨i, Finset.mem_univ _⟩).2).map (received₂.enc i))
        (List.ofFn fun t => mEnc.enc (mEnc.rep n d (res.2 1 t)))) := by
  induction k generalizing State α with
  | zero =>
    rw [List.ofFn_zero, ProbComp.eval_mapM]
    simp only [List.mapM_nil, seqOTSteps, kernelRun, seqBatchOTCoinsRep, seqBatchOTReceivedRep,
      List.map_nil, List.ofFn_zero]
    rw [show (pure [] : PMF _) = PMF.pure [] from rfl, PMF.pure_map, PMF.pure_map]
    simp only [List.map_nil]
  | succ k ih =>
    rw [List.ofFn_succ, ProbComp.eval_mapM]
    dsimp only [Function.comp_def]
    rw [List.mapM_cons]
    simp only [pmf_norm]
    rw [hstep (q0 0) (q1 0), PMF.bind_map]
    conv_rhs =>
      rw [seqOTSteps, kernelRun,
        show (fun s => qStep 0 s (st ((Function.Embedding.refl (Fin 2)) s))) =
          Fin.cases (q0 0) (fun _ => q1 0) from funext fun s => hq 0 s,
        ← Detail.realJoint_univ_map_restrict (sub n d) (W₂ n d)
          (subCoalition (Function.Embedding.refl (Fin 2)) Finset.univ)
          (Fin.cases (q0 0) (fun _ => q1 0))]
      simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun r₀ => ?_)
    rw [kernelRun_seqOTSteps_eq]
    simp only [PMF.map_comp, Function.comp_def]
    let State' : Fin 2 → Type := fun s => State s ×
      (Round.oracle (m := 2) (spec := otSpec (M n d)) ()
        (Function.Embedding.refl (Fin 2))).Received s
    let nextSt : (i : Fin 2) → State' i := fun i => (st i,
      Round.deliverOracle (spec := otSpec (M n d)) (Function.Embedding.refl (Fin 2)) r₀.2 i)
    have hih := ih (State := State') (fun t => q0 t.succ) (fun t => q1 t.succ) nextSt
      (fun j s st' => qStep j.succ s st'.1) (fun t s => hq t.succ s)
      (fun cs rs os => f
        (fun i => coins₂.enc i (coins₂.rep n d i (r₀.1 ⟨i, Finset.mem_univ _⟩).coins) :: cs i)
        (fun i => received₂.enc i
          (received₂.rep n d i (r₀.1 ⟨i, Finset.mem_univ _⟩).received) :: rs i)
        (mEnc.enc (mEnc.rep n d (r₀.2 1)) :: os))
    rw [ProbComp.eval_mapM] at hih
    refine hih.trans (congrArg (fun g => PMF.map g _) (funext fun res => ?_))
    have hrecv (i : Fin 2) := seqBatchOTReceivedRep_cons (M := M) received₂ n d k
      (fun s => (r₀.1 ⟨s.val, Finset.mem_univ _⟩).received) (fun j => (res.1 j).2)
      ⟨i, Finset.mem_univ _⟩
    have hout : mEnc.enc (mEnc.rep n d (r₀.2 1)) ::
          List.ofFn (fun t : Fin k => mEnc.enc (mEnc.rep n d (res.2 1 t))) =
        List.ofFn fun t : Fin (k + 1) => mEnc.enc (mEnc.rep n d (Fin.cons
          (α := fun _ => OTOut (M n d) 1)
          (Round.deliverOracle (spec := otSpec (M n d)) (op := ())
            (Function.Embedding.refl (Fin 2)) r₀.2 1 1 rfl) (res.2 1) t)) := by
      rw [List.ofFn_succ]
      rfl
    exact congr (congr (congrArg f (funext fun _ => rfl)) (funext hrecv)) hout

private noncomputable def assembleBatchRealViews {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    (p : ParamValue Desc fun n d => (s : Fin 2) → (batchOTSpec (k n) (M n d)).Query () s)
    (rs : List (TransferStepResult Finset.univ)) : List Bool × List Bool :=
  (encPi (Index := (Finset.univ : Finset (Fin 2))) encSubViewWords fun i =>
    ⟨((Decoder.pi (Index := Fin 2) Decoder.bits).decode
        ((batchQueryEncoding k mEnc).encAll p.secParam p.desc p.val)) i.val,
      encList encBits (rs.map fun r => r.coinsJ i),
      encList encBits (rs.map fun r => r.recvJ i)⟩,
   encPi (Index := Fin 2) encBits (Fin.cases (encUnit ()) fun _ =>
     encList encBits (rs.map fun r => r.out1)))

private theorem assembleBatchRealViews_polyTime {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M) :
    ComputableInPolyTime (fun q => assembleBatchRealViews k mEnc q.1 q.2)
      (encProd (encParamValue encDesc (fun n d => (batchQueryEncoding k mEnc).encAll n d))
        (encList (encTransferStepResult Finset.univ)))
      (encProd encBits encBits) := by
  let inEnc := encParamValue encDesc (fun n d => (batchQueryEncoding k mEnc).encAll n d)
  let encRS := encList (encTransferStepResult Finset.univ)
  have hval := encParamValue_val_polyTime encDesc
    (fun n d => (batchQueryEncoding k mEnc).encAll n d) ComputableInPolyTime.id'
  have hfst := ComputableInPolyTime.fst inEnc encRS
  have hsnd := ComputableInPolyTime.snd inEnc encRS
  have hviews := (ComputableInPolyTime.pi fun i => encSubViewWords_mk_polyTime
    (((ComputableInPolyTime.pi_apply (Index := Fin 2) encBits i.val).comp
      ((Decoder.pi (Index := Fin 2) Decoder.bits).computableInPolyTime.comp hval)).comp hfst)
    (mapStepField_polyTime hsnd (encTransferStepResult_coinsJ_polyTime Finset.univ
      ComputableInPolyTime.id') i)
    (mapStepField_polyTime hsnd (encTransferStepResult_recvJ_polyTime Finset.univ
      ComputableInPolyTime.id') i)).encoding_comp
  have ho1 := ((ComputableInPolyTime.map (encTransferStepResult_out1_polyTime Finset.univ
    ComputableInPolyTime.id')).comp hsnd).encoding_comp
  exact hviews.prod (ComputableInPolyTime.pi fun i => by
    fin_cases i
    · exact ComputableInPolyTime.const (encUnit ())
    · exact ho1).encoding_comp

private theorem batchSubView_encCoalition_eq {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec}
    {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 (fun n d s => (sc₂ n d).Received s))
    (n : ℕ) (d : Desc)
    (x : (s : Fin 2) → (batchOTSpec (k n) (M n d)).Query () s)
    (c : (i : (Finset.univ : Finset (Fin 2))) →
      Schedule.SubCoins (fun _ => Coins₂ n d) (seqBatchOTSchedule (k n) (M n d)) i.val)
    (r : (i : (Finset.univ : Finset (Fin 2))) →
      (Schedule.compose (fun _ => sc₂ n d) (seqBatchOTSchedule (k n) (M n d))).Received i.val) :
    encPi (Index := (Finset.univ : Finset (Fin 2))) encSubViewWords (fun i =>
      ⟨(Decoder.pi (Index := Fin 2) Decoder.bits).decode
          ((batchQueryEncoding k mEnc).encAll n d x) i.val,
        encList encBits ((seqBatchOTCoinsRep (M := M) coins₂ n d i.val (k n)
          (c i)).map (coins₂.enc i.val)),
        encList encBits ((seqBatchOTReceivedRep (M := M) sc₂ received₂ n d i.val (k n)
          (r i)).map (received₂.enc i.val))⟩) =
      (batchSubEncoding (sub := sub) k mEnc coins₂ received₂).toEncoding.view.encCoalition
        n d Finset.univ (fun i => ⟨x i.val, ((), c i), r i⟩) := by
  simp only [encPi_apply, Detail.encCoalition_eq_encPi,
    encList_eq_encList_bits_map encSubViewWords, List.map_ofFn, Function.comp_def]
  refine congrArg (encList encBits) (congrArg List.ofFn (funext fun idx =>
    congrArg encSubViewWords (congr (congr (congrArg SubViewWords.mk ?_)
      (encList_eq_encList_bits_map _ _).symm) (encList_eq_encList_bits_map _ _).symm)))
  exact Detail.decodePi_bits_encAll (batchQueryEncoding k mEnc) n d x _

private theorem batchAnswer_encAll_eq {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    (n : ℕ) (d : Desc)
    (out : (s : Fin 2) → (batchOTSpec (k n) (M n d)).Answer () s) :
    encPi (Index := Fin 2) encBits (Fin.cases (encUnit ()) fun _ =>
        encList encBits (List.ofFn fun t => mEnc.enc (mEnc.rep n d (out 1 t)))) =
      (batchAnswerEncoding k mEnc).encAll n d out := by
  rw [Detail.encAll_eq_encPi (batchAnswerEncoding k mEnc) n d]
  refine congrArg (encPi (Index := Fin 2) encBits) (funext fun i => by
    fin_cases i
    · rfl
    · change encList encBits _ = encList mEnc.enc (List.ofFn fun t => mEnc.rep n d (out 1 t))
      rw [encList_eq_encList_bits_map mEnc.enc, List.map_ofFn]
      rfl)

private theorem eval_seqBatchOTComposed_realJoint_eq {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec}
    {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 (fun n d s => (sc₂ n d).Received s))
    (hSubReal : SeqBatchOTSubRealPPT encDesc mEnc sub W₂ coins₂ received₂)
    (n : ℕ) (d : Desc) (x : (s : Fin 2) → (batchOTSpec (k n) (M n d)).Query () s) :
    ProbComp.eval (((decodeBatchQueryItems
        ((batchQueryEncoding k mEnc).encAll n d x)).mapM fun item =>
          runSingleSubRealWord encDesc Finset.univ
            (Detail.pptWordExt (hSubReal.map ComputableInPolyTime.id'.encoding_comp))
            (n, d, item)).map (assembleBatchRealViews k mEnc ⟨n, d, x⟩)) =
      ProbComp.eval ((fun r =>
          ((batchSubEncoding (sub := sub) k mEnc coins₂ received₂).toEncoding.view.encCoalition
            n d Finset.univ r.1,
          (batchAnswerEncoding k mEnc).encAll n d r.2)) <$>
        ((seqBatchOT (k n) (M n d)).compose fun _ =>
          sub n d).realJointProg (W₂ n d) Finset.univ x) := by
  change ProbComp.eval (assembleBatchRealViews k mEnc ⟨n, d, x⟩ <$> _) = _
  dsimp only [assembleBatchRealViews]
  simp only [ProbComp.eval_map, Protocol.eval_realJointProg,
    Protocol.realJoint_compose_eq_kernelRun, seqBatchOT, eval_pi_pure, PMF.pure_bind,
    PMF.map_comp, Function.comp_def]
  rw [kernelRun_seqOTSteps_eq, decodeBatchQueryItems_eq k mEnc n d x, PMF.map_comp,
    Function.comp_def]
  have heval := eval_mapM_seqOTReal encDesc mEnc sub W₂ coins₂ received₂ _ n d
    (fun q₀ q₁ => by
      have hstep := eval_runSingleSubRealWord mEnc sub W₂ coins₂ received₂ _ n d
        (fun q => by simpa only [ProbComp.eval_map, Protocol.eval_realJointProg, PMF.map_comp,
                        Function.comp_def] using Detail.eval_pptWordExt
                        (hSubReal.map ComputableInPolyTime.id'.encoding_comp) ⟨n, d, q⟩)
        Finset.univ (Fin.cases q₀ fun _ => q₁)
      have h0 : Fin.cases (motive := OTIn (M n d)) q₀ (fun _ => q₁) 0 = q₀ := rfl
      have h1 : Fin.cases (motive := OTIn (M n d)) q₀ (fun _ => q₁) 1 = q₁ := rfl
      rw [h0, h1] at hstep
      exact hstep)
    (k n) (fun t => (x 0 t false, x 0 t true)) (fun t => x 1 t) (fun i => (x i, ()))
    (fun t s st => batchOTQueryAt t s st.1) (fun _ s => by fin_cases s <;> rfl)
    (fun cs rs os => (encPi (Index := (Finset.univ : Finset (Fin 2))) encSubViewWords fun i =>
        ⟨((Decoder.pi (Index := Fin 2) Decoder.bits).decode
            ((batchQueryEncoding k mEnc).encAll n d x)) i.val,
          encList encBits (cs i.val), encList encBits (rs i.val)⟩,
       encPi (Index := Fin 2) encBits (Fin.cases (encUnit ()) fun _ => encList encBits os)))
  refine heval.trans (congrArg (fun fn => PMF.map fn _) (funext fun res => Prod.ext ?_ ?_))
  · exact batchSubView_encCoalition_eq k mEnc sub coins₂ received₂ n d x
      (fun i => (res.1 i).1) (fun i => (res.1 i).2)
  · exact batchAnswer_encAll_eq k mEnc n d (fun s => batchOTAnswerOfRounds s (res.2 s))

/-- Executing `(seqBatchOT (k n) (M n d)).compose (fun _ => sub n d)` on full coalition
`Finset.univ` is uniform strict PPT whenever `sub` is uniform strict PPT. -/
theorem isPPTOn_seqBatchOTComposed_realJoint {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec}
    {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 (fun n d s => (sc₂ n d).Received s))
    (hSubReal : SeqBatchOTSubRealPPT encDesc mEnc sub W₂ coins₂ received₂) :
    IsPPTOn
      (encParamValue encDesc (fun n d => (batchQueryEncoding k mEnc).encAll n d))
      (encProd encBits encBits)
      (fun p => (fun r =>
          ((batchSubEncoding (sub := sub) k mEnc coins₂ received₂).toEncoding.view.encCoalition
            p.secParam p.desc Finset.univ r.1,
          (batchAnswerEncoding k mEnc).encAll p.secParam p.desc r.2)) <$>
        ((seqBatchOT (k p.secParam) (M p.secParam p.desc)).compose fun _ =>
          sub p.secParam p.desc).realJointProg (W₂ p.secParam p.desc) Finset.univ p.val) := by
  let inEnc := encParamValue encDesc (fun n d => (batchQueryEncoding k mEnc).encAll n d)
  let PVal := ParamValue Desc fun n d => (s : Fin 2) → (batchOTSpec (k n) (M n d)).Query () s
  have hval := encParamValue_val_polyTime encDesc
    (fun n d => (batchQueryEncoding k mEnc).encAll n d) ComputableInPolyTime.id'
  let stepExt := Detail.pptWordExt (hSubReal.map ComputableInPolyTime.id'.encoding_comp)
  let stepFn (p : PVal) (q : (List Bool × List Bool) × Bool) :=
    runSingleSubRealWord encDesc Finset.univ stepExt (p.secParam, p.desc, q)
  have hStep : IsPPTOn (encProd inEnc (encProd (encProd encBits encBits) encBool))
      (encTransferStepResult Finset.univ) (fun q => stepFn q.1 q.2) :=
    (isPPTOn_runSingleSubRealWord Finset.univ (Detail.isPPTOn_pptWordExt _)).preprocess
      ((encParamValue_secParam_polyTime encDesc _ (ComputableInPolyTime.fst inEnc _)).prod
        ((encParamValue_desc_polyTime encDesc _ (ComputableInPolyTime.fst inEnc _)).prod
          (ComputableInPolyTime.snd inEnc _)))
  exact ((hStep.mapMWith (decodeBatchQueryItems_polyTime hval)).map_with
      (assembleBatchRealViews_polyTime k mEnc)).congr fun ⟨n, d, x⟩ =>
    eval_seqBatchOTComposed_realJoint_eq k mEnc sub W₂ coins₂ received₂ hSubReal n d x

/-- Canonical default single-OT input tuple at `(n, d)`. -/
@[expose] noncomputable def defaultOTIn {Desc : Type} {encDesc : Desc ↪ List Bool}
    {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M) (n : ℕ) (d : Desc) :
    (i : Fin 2) → OTIn (M n d) i :=
  Fin.cases (mEnc.default n d, mEnc.default n d) fun _ => false

/-- Subprotocol coin and received types are unconditionally inhabited from `realJoint.support`. -/
theorem exists_subCoins_and_received {Desc : Type} {encDesc : Desc ↪ List Bool}
    {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec}
    {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    (n : ℕ) (d : Desc) (j : Fin 2) :
    Nonempty (Coins₂ n d j × (sc₂ n d).Received j) := by
  obtain ⟨r, _⟩ := PMF.support_nonempty
    ((sub n d).realJoint (W₂ n d) Finset.univ (defaultOTIn mEnc n d))
  exact ⟨⟨(r.1 ⟨j, Finset.mem_univ _⟩).coins, (r.1 ⟨j, Finset.mem_univ _⟩).received⟩⟩

/-- Extend a coalition-`J` single-OT simulator `S₂` to all `J' : Finset (Fin 2)` (defaulting on
`J' ≠ J`). -/
@[expose] noncomputable def liftSingleOTSim {Desc : Type} {encDesc : Desc ↪ List Bool}
    {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec}
    {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    {J : Finset (Fin 2)}
    (S₂ : SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) J) :
    (J' : Finset (Fin 2)) → (n : ℕ) → (d : Desc) →
      CoalitionSimulator (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)) J' :=
  open Classical in
  fun J' n d q a =>
    if h : J' = J then h ▸ S₂ n d (h.symm ▸ q) (h.symm ▸ a)
    else pure fun j =>
      ⟨q j,
        (Classical.choice (exists_subCoins_and_received mEnc sub W₂ n d j.val)).1,
        (Classical.choice (exists_subCoins_and_received mEnc sub W₂ n d j.val)).2⟩

/-- Composed simulator family for `seqBatchOTComposedFamily` obtained from `seqBatchOTSim` and
a single-OT simulator family `S₂`. -/
@[expose] noncomputable def seqBatchOTComposedSimFamily {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec}
    {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    {J : Finset (Fin 2)}
    (S₂ : SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) J) :
    SimulatorFamily (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) J :=
  fun n d =>
    composeSim (seqBatchOT (k n) (M n d)) (seqBatchOTSim (k n) (M n d) J)
      (fun _ J' => liftSingleOTSim mEnc sub W₂ S₂ J' n d)

/-- Single-transfer simulation word runner from `(n, d, ((m₀W, m₁W), σ, out1W))` into
`SimStepResult J`. Only coordinates present in `J` are read. -/
noncomputable def runSingleSubSimWord {Desc : Type} (encDesc : Desc ↪ List Bool)
    (J : Finset (Fin 2)) (simExt : List Bool → ProbComp (List Bool)) :
    ℕ × Desc × ((List Bool × List Bool) × Bool × List Bool) → ProbComp (SimStepResult J)
  | (n, d, ((m₀W, m₁W), σ, out1W)) => do
    let qJWord := encPi (Index := J) encBits fun j =>
      Fin.cases (encProd encBits encBits (m₀W, m₁W)) (fun _ => encBool σ) j.val
    let aJWord := encPi (Index := J) encBits fun j =>
      Fin.cases (encUnit ()) (fun _ => out1W) j.val
    let raw ← simExt (encProd encUnary (encProd encDesc (encProd encBits encBits))
      (n, d, qJWord, aJWord))
    let vJ := (Decoder.pi (Index := J) Detail.decSubViewWords).decode raw
    return ⟨fun j => (vJ j).coins, fun j => (vJ j).received⟩

/-- Uniform strict PPT of `runSingleSubSimWord` relative to `simExt`. -/
theorem isPPTOn_runSingleSubSimWord {Desc : Type} {encDesc : Desc ↪ List Bool}
    (J : Finset (Fin 2)) {simExt : List Bool → ProbComp (List Bool)}
    (hExt : IsPPTOn encBits encBits simExt) :
    IsPPTOn
      (encProd encUnary (encProd encDesc
        (encProd (encProd encBits encBits) (encProd encBool encBits))))
      (encSimStepResult J) (runSingleSubSimWord encDesc J simExt) := by
  let encIn := encProd encUnary
    (encProd encDesc (encProd (encProd encBits encBits) (encProd encBool encBits)))
  have htail := ComputableInPolyTime.snd encUnary
    (encProd encDesc (encProd (encProd encBits encBits) (encProd encBool encBits)))
  have hitem := (ComputableInPolyTime.snd encDesc _).comp htail
  have hm01 :=
    (ComputableInPolyTime.fst (encProd encBits encBits) (encProd encBool encBits)).comp hitem
  have hso :=
    (ComputableInPolyTime.snd (encProd encBits encBits) (encProd encBool encBits)).comp hitem
  have hqJ : ComputableInPolyTime
      (fun p : ℕ × Desc × ((List Bool × List Bool) × Bool × List Bool) =>
        encPi (Index := J) encBits fun j =>
          Fin.cases (encProd encBits encBits p.2.2.1) (fun _ => encBool p.2.2.2.1) j.val)
      encIn encBits :=
    (ComputableInPolyTime.pi fun ⟨jval, _⟩ => by
      fin_cases jval
      · exact hm01.encoding_comp
      · exact ((ComputableInPolyTime.fst encBool encBits).comp hso).encoding_comp).encoding_comp
  have haJ : ComputableInPolyTime
      (fun p : ℕ × Desc × ((List Bool × List Bool) × Bool × List Bool) =>
        encPi (Index := J) encBits fun j => Fin.cases (encUnit ()) (fun _ => p.2.2.2.2) j.val)
      encIn encBits :=
    (ComputableInPolyTime.pi fun ⟨jval, _⟩ => by
      fin_cases jval
      · exact ComputableInPolyTime.const (encUnit ())
      · exact (ComputableInPolyTime.snd encBool encBits).comp hso).encoding_comp
  have harg := ((ComputableInPolyTime.fst encUnary _).prod
    (((ComputableInPolyTime.fst encDesc _).comp htail).prod (hqJ.prod haJ))).encoding_comp
  have hcJ := decodeSubViewPi_field_polyTime (J := J) (K := J) ComputableInPolyTime.id' id
    (fun h => encSubViewWords_coins_polyTime h)
  have hrJ := decodeSubViewPi_field_polyTime (J := J) (K := J) ComputableInPolyTime.id' id
    (fun h => encSubViewWords_received_polyTime h)
  have hpost := encSimStepResult_mk_polyTime J hcJ hrJ
  exact ((hExt.preprocess harg).map hpost).congr
    fun ⟨n, d, ((m₀W, m₁W), σ, out1W)⟩ => by
      simp only [runSingleSubSimWord, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]
      exact (PMF.bind_pure_comp _ _).symm

/-- Distributional identity for `runSingleSubSimWord` given an extension `simExt` matching
`S₂ n d` on `otSubEncoding` simulator inputs. -/
theorem eval_runSingleSubSimWord {Desc : Type} {encDesc : Desc ↪ List Bool}
    {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec}
    {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 (fun n d s => (sc₂ n d).Received s))
    {J : Finset (Fin 2)}
    (S₂ : SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) J)
    (simExt : List Bool → ProbComp (List Bool)) (n : ℕ) (d : Desc)
    (hExt : ∀ (q : (s : J) → OTIn (M n d) s.val) (a : (s : J) → OTOut (M n d) s.val),
      ProbComp.eval (simExt (encSimInput
          (otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding ⟨n, d, q, a⟩)) =
        (ProbComp.eval (S₂ n d q a)).map fun v =>
          (otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding.view.encCoalition
            n d J v)
    (q : (s : J) → OTIn (M n d) s.val) (a : (s : J) → OTOut (M n d) s.val)
    (m₀W m₁W : List Bool) (σ : Bool) (out1W : List Bool)
    (hm0 : ∀ h0 : (0 : Fin 2) ∈ J, m₀W = mEnc.enc (mEnc.rep n d (q ⟨0, h0⟩).1))
    (hm1 : ∀ h0 : (0 : Fin 2) ∈ J, m₁W = mEnc.enc (mEnc.rep n d (q ⟨0, h0⟩).2))
    (hσ : ∀ h1 : (1 : Fin 2) ∈ J, σ = q ⟨1, h1⟩)
    (ho1 : ∀ h1 : (1 : Fin 2) ∈ J, out1W = mEnc.enc (mEnc.rep n d (a ⟨1, h1⟩))) :
    ProbComp.eval (runSingleSubSimWord encDesc J simExt (n, d, ((m₀W, m₁W), σ, out1W))) =
      (ProbComp.eval (S₂ n d q a)).map fun v =>
        SimStepResult.mk
          (fun j : J => coins₂.enc j.val (coins₂.rep n d j.val (v j).coins))
          (fun j : J => received₂.enc j.val (received₂.rep n d j.val (v j).received)) := by
  let E := otSubEncoding (sub := sub) mEnc coins₂ received₂
  have hqWord : (encPi (Index := J) encBits fun j =>
        Fin.cases (encProd encBits encBits (m₀W, m₁W)) (fun _ => encBool σ) j.val) =
      E.toEncoding.input.encCoalition n d J q := by
    rw [Detail.encCoalition_eq_encPi]
    refine congrArg (encPi (Index := J) encBits) (funext fun ⟨jval, hj⟩ => ?_)
    fin_cases jval
    · simp only [hm0 hj, hm1 hj]
      rfl
    · simp only [hσ hj]
      rfl
  have haWord :
      (encPi (Index := J) encBits fun j => Fin.cases (encUnit ()) (fun _ => out1W) j.val) =
      E.toEncoding.output.encCoalition n d J a := by
    rw [Detail.encCoalition_eq_encPi]
    refine congrArg (encPi (Index := J) encBits) (funext fun ⟨jval, hj⟩ => ?_)
    fin_cases jval
    · rfl
    · simp only [ho1 hj]
      rfl
  have hparam : encProd encUnary (encProd encDesc (encProd encBits encBits)) (n, d,
      encPi (Index := J) encBits fun j =>
        Fin.cases (encProd encBits encBits (m₀W, m₁W)) (fun _ => encBool σ) j.val,
      encPi (Index := J) encBits fun j => Fin.cases (encUnit ()) (fun _ => out1W) j.val) =
      encSimInput E.toEncoding ⟨n, d, q, a⟩ := by
    rw [hqWord, haWord, encSimInput_apply]
    rfl
  dsimp only [runSingleSubSimWord]
  rw [ProbComp.eval_bind, hparam, hExt q a]
  simp only [PMF.bind_map, Function.comp_def, ProbComp.eval_pure]
  refine congrArg (fun fn => PMF.map fn (ProbComp.eval (S₂ n d q a))) (funext fun v => ?_)
  change SimStepResult.mk
      (fun j => ((Decoder.pi (Index := J) Detail.decSubViewWords).decode
        (E.toEncoding.view.encCoalition n d J v) j).coins)
      (fun j => ((Decoder.pi (Index := J) Detail.decSubViewWords).decode
        (E.toEncoding.view.encCoalition n d J v) j).received) = _
  simp_rw [Detail.decodePi_decSubViewWords_encCoalition E n d J v]
  rfl

/-- Unfolding `liftSingleOTSim` when the embedded sub-coalition equals `J`. -/
theorem eval_liftSingleOTSim_refl {Desc : Type} {encDesc : Desc ↪ List Bool}
    {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec}
    {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    {J : Finset (Fin 2)}
    (S₂ : SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) J)
    (n : ℕ) (d : Desc) {J' : Finset (Fin 2)} (hJ : J' = J)
    (qJ : (s : J') → OTIn (M n d) s.val) (aJ : (s : J') → OTOut (M n d) s.val)
    {β : Type}
    (g : ((s : J') → PartyView (OTIn (M n d)) (Coins₂ n d) (sc₂ n d) s.val) → PMF β) :
    (ProbComp.eval (liftSingleOTSim mEnc sub W₂ S₂ J' n d qJ aJ)).bind g =
      (ProbComp.eval (S₂ n d (fun s : J => qJ ⟨s.val, hJ ▸ s.property⟩)
          (fun s : J => aJ ⟨s.val, hJ ▸ s.property⟩))).bind
        (fun v => g (fun s : J' => v ⟨s.val, hJ ▸ s.property⟩)) := by
  subst hJ
  simp only [liftSingleOTSim]
  rfl

/-- Distributional identity for `List.mapM` of `runSingleSubSimWord` against `expandSimSteps`
along `seqOTSteps`. -/
theorem eval_mapM_seqOTSim {Desc : Type} (encDesc : Desc ↪ List Bool)
    {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 (fun n d s => (sc₂ n d).Received s))
    (J : Finset (Fin 2)) (S₂ : SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) J)
    (simExt : List Bool → ProbComp (List Bool)) (n : ℕ) (d : Desc) (k : ℕ)
    {State Out : Fin 2 → Type}
    (qStep : Fin k → (s : Fin 2) → State s → OTIn (M n d) s)
    (output : (s : Fin 2) → State s → (Fin k → OTOut (M n d) s) → Out s)
    (stI : (i : J) → State i.val)
    (ansI : (i : J) → Fin k → OTOut (M n d) i.val)
    (items : List ((List Bool × List Bool) × Bool × List Bool))
    (hlen : items.length = k)
    (hstep : ∀ t : Fin k,
      ProbComp.eval (runSingleSubSimWord encDesc J simExt (n, d, items.get (t.cast hlen.symm))) =
        (ProbComp.eval (S₂ n d
          (fun s : J => qStep t s.val (stI s))
          (fun s : J => ansI s t))).map fun v =>
          SimStepResult.mk
            (fun j : J => coins₂.enc j.val (coins₂.rep n d j.val (v j).coins))
            (fun j : J => received₂.enc j.val (received₂.rep n d j.val (v j).received)))
    {α : Type}
    (f : (J → List (List Bool)) → (J → List (List Bool)) → α) :
    (ProbComp.eval (items.mapM fun item =>
        runSingleSubSimWord encDesc J simExt (n, d, item))).map
      (fun rs => f
        (fun i => rs.map fun r => r.coinsJ i)
        (fun i => rs.map fun r => r.recvJ i)) =
    (ProbComp.eval (expandSimSteps (fun _ J' => liftSingleOTSim mEnc sub W₂ S₂ J' n d) J
        (seqOTSteps k qStep output) stI
        (fun i => seqOTReceived k i.val (ansI i)))).map
      (fun res => f
        (fun i => (seqBatchOTCoinsRep (M := M) coins₂ n d i.val k (res i).1).map
          (coins₂.enc i.val))
        (fun i => (seqBatchOTReceivedRep (M := M) sc₂ received₂ n d i.val k (res i).2).map
          (received₂.enc i.val))) := by
  induction k generalizing State Out items f with
  | zero =>
    rcases List.length_eq_zero_iff.mp hlen with rfl
    rw [ProbComp.eval_mapM]
    simp only [List.mapM_nil, seqOTSteps, expandSimSteps, seqBatchOTCoinsRep, seqBatchOTReceivedRep,
      List.map_nil]
    rw [show (pure [] : PMF _) = PMF.pure [] from rfl,
      show ProbComp.eval (pure fun _ : J => ((), ())) = PMF.pure _ from ProbComp.eval_pure _,
      PMF.pure_map, PMF.pure_map]
    simp only [List.map_nil]
  | succ k ih =>
    cases items with
    | nil => simp at hlen
    | cons hd tl =>
      have hlenTl : tl.length = k := Nat.succ.inj hlen
      rw [ProbComp.eval_mapM]
      dsimp only [Function.comp_def]
      rw [List.mapM_cons]
      simp only [pmf_norm]
      have h0 := hstep 0
      change ProbComp.eval (runSingleSubSimWord encDesc J simExt (n, d, hd)) = _ at h0
      rw [h0, PMF.bind_map]
      conv_rhs =>
        rw [seqOTSteps, expandSimSteps]
        simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_pure_comp]
      rw [eval_liftSingleOTSim_refl mEnc sub W₂ S₂ n d (subCoalition_refl J)]
      simp only [PMF.map_bind, PMF.pure_map]
      refine congrArg (PMF.bind _) (funext fun v => ?_)
      let State' : Fin 2 → Type := fun s => State s ×
        (Round.oracle (m := 2) (spec := otSpec (M n d)) ()
          (Function.Embedding.refl (Fin 2))).Received s
      let stI' : (i : J) → State' i.val :=
        fun i => (stI i, (seqOTReceived (k + 1) i.val (ansI i)).1)
      have hih := ih (State := State') (fun j s st => qStep j.succ s st.1)
        (fun s st ans => output s st.1 (Fin.cons (st.2 s rfl) ans)) stI' (fun i t => ansI i t.succ)
        tl hlenTl (fun t => by
          simpa only [List.get_eq_getElem, Fin.val_cast, Fin.val_succ, List.getElem_cons_succ]
            using hstep t.succ)
        (fun cs rs => f
          (fun i => coins₂.enc i.val (coins₂.rep n d i.val (v i).coins) :: cs i)
          (fun i => received₂.enc i.val (received₂.rep n d i.val (v i).received) :: rs i))
      rw [ProbComp.eval_mapM] at hih
      refine Eq.trans ?_ (hih.trans (Eq.trans
        (congrArg (fun g => PMF.map g _) (funext fun res => ?_)) (PMF.bind_pure_comp _ _).symm))
      · simp only [Function.comp_def, List.map_cons]
        exact PMF.bind_pure_comp _ _
      · exact congr (congrArg f rfl) (funext fun i =>
          seqBatchOTReceivedRep_cons (M := M) received₂ n d k
            (fun s => (v ⟨s.val, mem_subCoalition.mp s.property⟩).received) (fun j => (res j).2) i)

private theorem isPPT_seqBatchOTComposedSimFamily_of_items {Desc : Type}
    {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 (fun n d s => (sc₂ n d).Received s)) {J : Finset (Fin 2)}
    {S₂ : SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) J}
    (hS₂ : S₂.IsPPT (otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding)
    (itemsFn : SimInput (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) J →
      List ((List Bool × List Bool) × Bool × List Bool))
    (hitems : ComputableInPolyTime itemsFn
      (encSimInput (batchSubEncoding (sub := sub) k mEnc coins₂ received₂).toEncoding)
      (encList (encProd (encProd encBits encBits) (encProd encBool encBits))))
    (hitemsEq : ∀ (n : ℕ) (d : Desc)
      (xI : (i : J) → (batchOTSpec (k n) (M n d)).Query () i.val)
      (yI : (i : J) → (batchOTSpec (k n) (M n d)).Answer () i.val),
      ∃ f : Fin (k n) → (List Bool × List Bool) × Bool × List Bool,
        itemsFn ⟨n, d, xI, yI⟩ = List.ofFn f ∧
        (∀ (h0 : (0 : Fin 2) ∈ J) (t : Fin (k n)), (f t).1 =
          (mEnc.enc (mEnc.rep n d (xI ⟨0, h0⟩ t false)),
           mEnc.enc (mEnc.rep n d (xI ⟨0, h0⟩ t true)))) ∧
        (∀ (h1 : (1 : Fin 2) ∈ J) (t : Fin (k n)), (f t).2.1 = xI ⟨1, h1⟩ t) ∧
        (∀ (h1 : (1 : Fin 2) ∈ J) (t : Fin (k n)), (f t).2.2 =
          mEnc.enc (mEnc.rep n d (yI ⟨1, h1⟩ t)))) :
    (seqBatchOTComposedSimFamily k mEnc sub W₂ S₂).IsPPT
      (batchSubEncoding (sub := sub) k mEnc coins₂ received₂).toEncoding := by
  let E := batchSubEncoding (sub := sub) k mEnc coins₂ received₂
  let encSim := encSimInput (I := J) E.toEncoding
  let simExt := Detail.pptWordExt (hS₂.map ComputableInPolyTime.id'.encoding_comp)
  let decIn := Decoder.pi (Index := J) Decoder.bits
  let stepFn (x : SimInput (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) J) q :=
    runSingleSubSimWord encDesc J simExt (x.secParam, x.desc, q)
  have hStep : IsPPTOn
      (encProd encSim (encProd (encProd encBits encBits) (encProd encBool encBits)))
      (encSimStepResult J) (fun q => stepFn q.1 q.2) :=
    (isPPTOn_runSingleSubSimWord J (Detail.isPPTOn_pptWordExt _)).preprocess
      ((encSimInput_secParam_polyTime E.toEncoding (ComputableInPolyTime.fst encSim _)).prod
        ((encSimInput_desc_polyTime E.toEncoding (ComputableInPolyTime.fst encSim _)).prod
          (ComputableInPolyTime.snd encSim _)))
  let assembleSim (x : SimInput (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) J)
      (rs : List (SimStepResult J)) : (i : J) → SubViewWords := fun i =>
    ⟨(decIn.decode (E.toEncoding.input.encCoalition x.secParam x.desc J x.inputs)) i,
      encList encBits (rs.map fun r => r.coinsJ i), encList encBits (rs.map fun r => r.recvJ i)⟩
  have hasm : ComputableInPolyTime (fun q => assembleSim q.1 q.2)
      (encProd encSim (encList (encSimStepResult J)))
      (encDPi fun i : J => E.toEncoding.view.enc i.val) := by
    let hsnd := ComputableInPolyTime.snd encSim (encList (encSimStepResult J))
    refine ComputableInPolyTime.dpi fun i => encSubViewWords_mk_polyTime
      (((ComputableInPolyTime.pi_apply (Index := J) encBits i).comp
        (decIn.computableInPolyTime.comp
          (encSimInput_inputs_polyTime E.toEncoding ComputableInPolyTime.id'))).comp
        (ComputableInPolyTime.fst encSim _))
      (mapStepField_polyTime hsnd (encSimStepResult_coinsJ_polyTime J ComputableInPolyTime.id') i)
      (mapStepField_polyTime hsnd (encSimStepResult_recvJ_polyTime J ComputableInPolyTime.id') i)
  refine ((hStep.mapMWith hitems).map_with hasm).congr fun ⟨n, d, xI, yI⟩ => ?_
  obtain ⟨f, hfn, hf0, hf1, hfo1⟩ := hitemsEq n d xI yI
  have hlen : (itemsFn ⟨n, d, xI, yI⟩).length = k n := by rw [hfn, List.length_ofFn]
  simp only [ProbComp.eval_map, seqBatchOTComposedSimFamily, composeSim, seqBatchOT,
    seqBatchOTSim, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.map_bind,
    PMF.pure_map, stepFn]
  have heval := eval_mapM_seqOTSim encDesc mEnc sub W₂ coins₂ received₂ J S₂ simExt n d (k n)
    (fun j s (st : (batchOTSpec (k n) (M n d)).Query () s × Unit) => batchOTQueryAt j s st.1)
    (fun s _ ans => batchOTAnswerOfRounds s ans) (fun i => (xI i, ()))
    (fun i => batchOTRoundAnswers i.val (yI i)) (itemsFn ⟨n, d, xI, yI⟩) hlen (fun t => by
      have hget : (itemsFn ⟨n, d, xI, yI⟩).get (t.cast hlen.symm) = f t := by
        simp only [List.get_eq_getElem, Fin.val_cast, hfn, List.getElem_ofFn, Fin.eta]
      rw [hget]
      exact eval_runSingleSubSimWord mEnc sub coins₂ received₂ S₂ simExt n d
        (fun q a => by
          have h := Detail.eval_pptWordExt (hS₂.map ComputableInPolyTime.id'.encoding_comp)
            ⟨n, d, q, a⟩
          simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def] at h
          exact h.trans rfl)
        (fun s : J => batchOTQueryAt t s.val (xI s))
        (fun s : J => batchOTRoundAnswers s.val (yI s) t)
        (f t).1.1 (f t).1.2 (f t).2.1 (f t).2.2
        (fun h0 => congrArg Prod.fst (hf0 h0 t)) (fun h0 => congrArg Prod.snd (hf0 h0 t))
        (fun h1 => hf1 h1 t) (fun h1 => hfo1 h1 t))
    (α := (i : J) → SubViewWords) (fun cs rs i => SubViewWords.mk
      ((decIn.decode (E.toEncoding.input.encCoalition n d J xI)) i)
      (encList encBits (cs i)) (encList encBits (rs i)))
  refine heval.trans (Eq.trans (congrArg (fun fn => PMF.map fn _)
      (funext fun _ => funext fun i => ?_)) (PMF.bind_pure_comp _ _).symm)
  rw [SubViewWords.mk.injEq]
  exact ⟨Detail.decodePi_bits_encCoalition (batchQueryEncoding k mEnc) n d J xI i,
    (encList_eq_encList_bits_map (coins₂.enc i.val) _).symm,
    (encList_eq_encList_bits_map (received₂.enc i.val) _).symm⟩

/-- `seqBatchOTComposedSimFamily` is uniform strict PPT for `batchSubEncoding` whenever `S₂`
is uniform strict PPT for `otSubEncoding`. -/
theorem isPPT_seqBatchOTComposedSimFamily {Desc : Type} {encDesc : Desc ↪ List Bool}
    (k : ℕ → ℕ) {M : ℕ → Desc → Type} (mEnc : SeqBatchOTMsgEncoding Desc encDesc M)
    {spec₂ : ℕ → Desc → MultiOracleSpec} {sc₂ : (n : ℕ) → (d : Desc) → Schedule 2 (spec₂ n d)}
    {Coins₂ : (n : ℕ) → (d : Desc) → Fin 2 → Type}
    (sub : (n : ℕ) → (d : Desc) →
      Protocol 2 (spec₂ n d) (sc₂ n d) (OTIn (M n d)) (Coins₂ n d) (OTOut (M n d)))
    (W₂ : (n : ℕ) → (d : Desc) → MultiOracleWorld (spec₂ n d))
    (coins₂ : PartyEncoding Desc 2 Coins₂)
    (received₂ : PartyEncoding Desc 2 (fun n d s => (sc₂ n d).Received s)) {J : Finset (Fin 2)}
    {S₂ : SimulatorFamily (seqBatchOTSingleFamily M spec₂ sc₂ Coins₂ sub) J}
    (hS₂ : S₂.IsPPT (otSubEncoding (sub := sub) mEnc coins₂ received₂).toEncoding) :
    (seqBatchOTComposedSimFamily k mEnc sub W₂ S₂).IsPPT
      (batchSubEncoding (sub := sub) k mEnc coins₂ received₂).toEncoding := by
  let E := batchSubEncoding (sub := sub) k mEnc coins₂ received₂
  let encSim := encSimInput (I := J) E.toEncoding
  let decP := Decoder.pi (Index := J) Decoder.bits
  let decPairs := Decoder.list (Decoder.pair Decoder.bits Decoder.bits)
  let inW (x : SimInput (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) J) : List Bool :=
    E.toEncoding.input.encCoalition x.secParam x.desc J x.inputs
  let outW (x : SimInput (seqBatchOTComposedFamily k M spec₂ sc₂ Coins₂ sub) J) : List Bool :=
    E.toEncoding.output.encCoalition x.secParam x.desc J x.outputs
  have hdecIn := decP.computableInPolyTime.comp
    (encSimInput_inputs_polyTime E.toEncoding (ComputableInPolyTime.id' (encIn := encSim)))
  have hdecOut := decP.computableInPolyTime.comp
    (encSimInput_outputs_polyTime E.toEncoding (ComputableInPolyTime.id' (encIn := encSim)))
  let hq0 (h0 : (0 : Fin 2) ∈ J) := decPairs.computableInPolyTime.comp
    ((ComputableInPolyTime.pi_apply (Index := J) encBits ⟨0, h0⟩).comp hdecIn)
  let hrecv1 (h1 : (1 : Fin 2) ∈ J) := (ComputableInPolyTime.zip encBool encBits).comp
    (((bits_encList_polyTime encBool).1.comp
        ((ComputableInPolyTime.pi_apply (Index := J) encBits ⟨1, h1⟩).comp hdecIn)).prod
      ((Decoder.list Decoder.bits).computableInPolyTime.comp
        ((ComputableInPolyTime.pi_apply (Index := J) encBits ⟨1, h1⟩).comp hdecOut)))
  have hdec0 n d xI (h0 : (0 : Fin 2) ∈ J) :
      decPairs.decode (decP.decode (E.toEncoding.input.encCoalition n d J xI) ⟨0, h0⟩) =
        List.ofFn fun t : Fin (k n) =>
          (mEnc.enc (mEnc.rep n d (xI ⟨0, h0⟩ t false)),
           mEnc.enc (mEnc.rep n d (xI ⟨0, h0⟩ t true))) := by
    rw [Detail.decodePi_bits_encCoalition]
    exact decode_batchQueryWord_zero k mEnc n d (xI ⟨0, h0⟩)
  have hdecRecv1 n d xI yI (h1 : (1 : Fin 2) ∈ J) :
      ((decP.decode (E.toEncoding.input.encCoalition n d J xI) ⟨1, h1⟩).zip
        ((Decoder.list Decoder.bits).decode
          (decP.decode (E.toEncoding.output.encCoalition n d J yI) ⟨1, h1⟩))) =
        List.ofFn fun t : Fin (k n) =>
          (xI ⟨1, h1⟩ t, mEnc.enc (mEnc.rep n d (yI ⟨1, h1⟩ t))) := by
    dsimp only [E, batchSubEncoding, SubProtocolEncoding.toEncoding]
    rw [Detail.decodePi_bits_encCoalition (batchQueryEncoding k mEnc),
      Detail.decodePi_bits_encCoalition (batchAnswerEncoding k mEnc),
      decode_batchAnswerWord_one k mEnc n d (yI ⟨1, h1⟩)]
    exact Cslib.ForMathlib.List.zip_ofFn (fun t : Fin (k n) => xI ⟨1, h1⟩ t) _
  by_cases h0 : (0 : Fin 2) ∈ J <;> by_cases h1 : (1 : Fin 2) ∈ J
  · refine isPPT_seqBatchOTComposedSimFamily_of_items k mEnc sub W₂ coins₂ received₂ hS₂
      (fun x => (decPairs.decode ((decP.decode (inW x)) ⟨0, h0⟩)).zip
        (((decP.decode (inW x)) ⟨1, h1⟩).zip
          ((Decoder.list Decoder.bits).decode ((decP.decode (outW x)) ⟨1, h1⟩))))
      ((ComputableInPolyTime.zip _ _).comp ((hq0 h0).prod (hrecv1 h1)))
      fun n d xI yI => ⟨_, by
        dsimp only [inW, outW]
        rw [hdec0 n d xI h0, hdecRecv1 n d xI yI h1, Cslib.ForMathlib.List.zip_ofFn],
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · refine isPPT_seqBatchOTComposedSimFamily_of_items k mEnc sub W₂ coins₂ received₂ hS₂
      (fun x => (decPairs.decode ((decP.decode (inW x)) ⟨0, h0⟩)).map fun p => (p, false, []))
      ((ComputableInPolyTime.map (ComputableInPolyTime.id'.prod
        (ComputableInPolyTime.const (false, ([] : List Bool))))).comp (hq0 h0))
      fun n d xI yI => ⟨_, by
        dsimp only [inW]
        rw [hdec0 n d xI h0, List.map_ofFn],
        fun _ _ => rfl, fun h1' _ => (h1 h1').elim, fun h1' _ => (h1 h1').elim⟩
  · refine isPPT_seqBatchOTComposedSimFamily_of_items k mEnc sub W₂ coins₂ received₂ hS₂
      (fun x => (((decP.decode (inW x)) ⟨1, h1⟩).zip
        ((Decoder.list Decoder.bits).decode ((decP.decode (outW x)) ⟨1, h1⟩))).map
        fun p => (([], []), p))
      ((ComputableInPolyTime.map
        (encB := encProd (encProd encBits encBits) (encProd encBool encBits))
        ((ComputableInPolyTime.const (([] : List Bool), ([] : List Bool))).prod
          ComputableInPolyTime.id')).comp (hrecv1 h1))
      fun n d xI yI => ⟨_, by
        dsimp only [inW, outW]
        rw [hdecRecv1 n d xI yI h1, List.map_ofFn],
        fun h0' _ => (h0 h0').elim, fun _ _ => rfl, fun _ _ => rfl⟩
  · have hEmpty : J = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
      fin_cases j <;> contradiction
    subst hEmpty
    exact (SimulatorFamily.isPPT_empty E.toEncoding).congr fun x =>
      Cslib.Probability.PMF.eq_of_subsingleton _ _

end Cslib.Crypto.Protocols.MPC
