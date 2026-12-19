/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.Composition.ViewEncoding
public import CslibFrontier.Crypto.Protocols.MPC.GMW.OTBridge
public import CslibFrontier.Crypto.Protocols.MPC.GMW.ProbDDH.Composition

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# Composed DDH-OT View Encodings and Subprotocol Word Kernels

Defines the word encodings (`ddhOTComposedViewWords`, `encDDHOTComposedViews`,
`DDHOTComposedGuessInput`, `encDDHOTComposedGuessInput`, `encBitOTDDHOTGuessInput`) and
polynomial-time step predicates (`encOTInBool`, `encRoundOracleBoolReceived`, `OTBoolStepsPolyTime`,
`Schedule.FiniteMessages`), together with the internal single-round fair-coin DDH-OT word kernels
(`ProbDDH.Internal.*`) shared by `CslibFrontier.Crypto.Protocols.MPC.GMW.ProbDDH.StepPPT`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ddhOTComposedViewWords`,
  `Cslib.Crypto.Protocols.MPC.encDDHOTComposedViews`,
  `Cslib.Crypto.Protocols.MPC.DDHOTComposedGuessInput`,
  `Cslib.Crypto.Protocols.MPC.encDDHOTComposedGuessInput`,
  `Cslib.Crypto.Protocols.MPC.encBitOTDDHOTGuessInput`,
  `Cslib.Crypto.Protocols.MPC.encOTInBool`,
  `Cslib.Crypto.Protocols.MPC.encRoundOracleBoolReceived`,
  `Cslib.Crypto.Protocols.MPC.OTBoolStepsPolyTime`,
  `Cslib.Crypto.Protocols.MPC.Schedule.FiniteMessages`.

## Main results

* `Cslib.Crypto.Protocols.MPC.finiteMessages_seqBatchOTSchedule`,
  `Cslib.Crypto.Protocols.MPC.otBoolStepsPolyTime_of_finite`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.MPC.Composition
open Turing.MultiTapeTM

/-- Extract `PlainViewWords` from party `i`'s view in an outer protocol composed with
`F.ddhOTProbProtocol`. -/
@[expose] noncomputable def ddhOTComposedViewWords (F : PrimeOrderGroupFamily) {m : ℕ} {d : F.Desc}
    {sc₁ : Schedule m (otSpec (F.Carrier d))} {In Coins₁ : Fin m → Type}
    (encIn : (i : Fin m) → In i ↪ List Bool) (encCoins₁ : (i : Fin m) → Coins₁ i ↪ List Bool)
    (encMsg : sc₁.OuterMessageEncodings) (i : Fin m)
    (v : DDHOTComposedView (F.Carrier d) In Coins₁ sc₁ i) : PlainViewWords where
  input := encIn i v.input
  coins := Schedule.encComposedCoins (encCoins₁ i) (fun _ => ddhOTSlotCoinsEnc) v.coins
  received := Schedule.receivedWords _
    (Schedule.MessageEncodings.compose (fun _ => ddhOTMessageEncodings F d) sc₁ encMsg) v.received

/-- Encoding of a coalition's composed views as a table (`encPi`) of `encPlainViewWords`. -/
@[expose] noncomputable def encDDHOTComposedViews (F : PrimeOrderGroupFamily) {m : ℕ}
    {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))} {In Coins₁ : F.Desc → Fin m → Type}
    (encIn : (d : F.Desc) → (i : Fin m) → In d i ↪ List Bool)
    (encCoins₁ : (d : F.Desc) → (i : Fin m) → Coins₁ d i ↪ List Bool)
    (encMsg : (d : F.Desc) → (sc₁ d).OuterMessageEncodings) (I : Finset (Fin m)) (d : F.Desc) :
    ((i : I) → DDHOTComposedView (F.Carrier d) (In d) (Coins₁ d) (sc₁ d) i) ↪ List Bool where
  toFun vs := encPi encPlainViewWords fun i =>
    ddhOTComposedViewWords F (encIn d) (encCoins₁ d) (encMsg d) i.val (vs i)
  inj' _ _ h := funext fun i => by
    rcases PlainViewWords.mk.inj
        (congrFun ((encPi encPlainViewWords).injective h) i) with ⟨hin, hco, hrec⟩
    exact PartyView.ext ((encIn d i.val).injective hin)
      ((Schedule.encComposedCoins (encCoins₁ d i.val) (fun _ => ddhOTSlotCoinsEnc)).injective hco)
      (Schedule.receivedWords_injective _ _ hrec)

/-- The input passed to a distinguisher of an outer protocol composed with `F.ddhOTProbProtocol`:
unary security parameter `secParam`, group parameters `desc`, coalition views `views`, and all
parties' outputs `outputs`. -/
structure DDHOTComposedGuessInput (F : PrimeOrderGroupFamily) {m : ℕ}
    {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))}
    {In Coins₁ Out : F.Desc → Fin m → Type} (I : Finset (Fin m)) where
  /-- The security parameter, encoded in unary. -/
  secParam : ℕ
  /-- The public group parameters. -/
  desc : F.Desc
  /-- The corrupted coalition's composed views. -/
  views : (i : I) → DDHOTComposedView (F.Carrier desc) (In desc) (Coins₁ desc) (sc₁ desc) i
  /-- All parties' outputs. -/
  outputs : (i : Fin m) → Out desc i

section EncDDHOTComposedGuessInput

variable {m : ℕ} {F : PrimeOrderGroupFamily}
  {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))} {In Coins₁ Out : F.Desc → Fin m → Type}

noncomputable section

/-- Encoding of `DDHOTComposedGuessInput`: unary `secParam`, `F.encDesc`, `encDDHOTComposedViews`,
and `encDPi (encOut desc)`, all but the last framed. -/
enc_structure encDDHOTComposedGuessInput
    (encIn : (d : F.Desc) → (i : Fin m) → In d i ↪ List Bool)
    (encCoins₁ : (d : F.Desc) → (i : Fin m) → Coins₁ d i ↪ List Bool)
    (encOut : (d : F.Desc) → (i : Fin m) → Out d i ↪ List Bool)
    (encMsg : (d : F.Desc) → (sc₁ d).OuterMessageEncodings) (I : Finset (Fin m)) :
    DDHOTComposedGuessInput F (sc₁ := sc₁) (In := In) (Coins₁ := Coins₁) (Out := Out) I where
  secParam : encUnary, desc : F.encDesc,
  views : (encDDHOTComposedViews F encIn encCoins₁ encMsg I desc)
    using (encDDHOTComposedViews F encIn encCoins₁ encMsg I desc).injective,
  outputs : (encDPi (encOut desc)) using (encDPi (encOut desc)).injective

end

end EncDDHOTComposedGuessInput

/-- Encoding of `DDHOTComposedGuessInput` for a `bitOTOfGroupOT`-composed `otSpec Bool` protocol. -/
noncomputable abbrev encBitOTDDHOTGuessInput (F : PrimeOrderGroupFamily) {m : ℕ}
    {sc₀ : Schedule m (otSpec Bool)} {In Coins₀ Out : Fin m → Type}
    (encIn : (i : Fin m) → In i ↪ List Bool) (encCoins₀ : (i : Fin m) → Coins₀ i ↪ List Bool)
    (encOut : (i : Fin m) → Out i ↪ List Bool) (encMsg : sc₀.OuterMessageEncodings)
    (I : Finset (Fin m)) :=
  encDDHOTComposedGuessInput (F := F) (fun _ => encIn)
    (fun _ => encUnitComposedCoins (sc₀ := sc₀) encCoins₀) (fun _ => encOut)
    (fun d => Schedule.OuterMessageEncodings.compose
      (sc₂ := fun _ => seqBatchOTSchedule 1 (F.Carrier d)) (fun _ => ()) sc₀ encMsg) I

/-- Per-slot encoding of `OTIn Bool`: pair of Booleans for slot `0`, Boolean for slot `1`. -/
@[expose] def encOTInBool : (s : Fin 2) → OTIn Bool s ↪ List Bool :=
  Fin.cases (motive := fun s => OTIn Bool s ↪ List Bool) (encProd encBool encBool)
    (fun _ => encBool)

/-- Encoding of a party's received record for an `otSpec Bool` oracle round. -/
@[expose] def encRoundOracleBoolReceived {m : ℕ} (parties : Fin 2 ↪ Fin m) (i : Fin m) :
    (Round.oracle (spec := otSpec Bool) () parties).Received i ↪ List Bool where
  toFun recv := if h : parties 1 = i then encBool (recv 1 h) else []
  inj' f g h := Round.received_oracle_ext fun s hs => by
    fin_cases s
    · rfl
    · have hs' : parties 1 = i := hs
      simp only [dite_eq_left hs'] at h
      exact encBool.injective h

/-- Structural polynomial-time computability of `Steps State Out sc₀` over `otSpec Bool` relative
to state, output, and outer message encodings. -/
@[expose, reducible] def OTBoolStepsPolyTime {m : ℕ} :
    {sc₀ : Schedule m (otSpec Bool)} → {State Out : Fin m → Type} →
    ((i : Fin m) → State i ↪ List Bool) → ((i : Fin m) → Out i ↪ List Bool) →
    sc₀.OuterMessageEncodings → Steps State Out sc₀ → Prop
  | [], _, _, encState, encOut, _, .done output =>
    ∀ i, ComputableInPolyTime (output i) (encState i) (encOut i)
  | .message s₀ _ _ :: rest, _, _, encState, encOut, (em, er), .message send next =>
    ComputableInPolyTime send (encState s₀) em ∧
      OTBoolStepsPolyTime (sc₀ := rest)
        (fun i => encProd (encState i) (encRoundMessageReceived em i)) encOut er next
  | .oracle () parties :: rest, _, _, encState, encOut, er, .oracle query next =>
    (∀ s, ComputableInPolyTime (query s) (encState (parties s)) (encOTInBool s)) ∧
      OTBoolStepsPolyTime (sc₀ := rest)
        (fun i => encProd (encState i) (encRoundOracleBoolReceived parties i)) encOut er next

/-- Every point-to-point message type in `sc` is finite. -/
@[expose] def Schedule.FiniteMessages {m : ℕ} {spec : MultiOracleSpec} : Schedule m spec → Prop
  | [] => True
  | .message _ _ Msg :: rest => Finite Msg ∧ Schedule.FiniteMessages rest
  | .oracle _ _ :: rest => Schedule.FiniteMessages rest

/-- Every `seqBatchOTSchedule t M` has no message rounds and hence satisfies `FiniteMessages`. -/
theorem finiteMessages_seqBatchOTSchedule (t : ℕ) (M : Type) :
    (seqBatchOTSchedule t M).FiniteMessages := by
  induction t with
  | zero => trivial
  | succ _ ih => exact ih

/-- Any `Steps` over an `otSpec Bool` schedule with finite states and finite message types
satisfies `OTBoolStepsPolyTime` via `ComputableInPolyTime.of_finite`. -/
theorem otBoolStepsPolyTime_of_finite {m : ℕ} {sc₀ : Schedule m (otSpec Bool)}
    {State Out : Fin m → Type} (encState : (i : Fin m) → State i ↪ List Bool)
    (encOut : (i : Fin m) → Out i ↪ List Bool) (encMsg : sc₀.OuterMessageEncodings)
    (steps : Steps State Out sc₀) (hSt : ∀ i, Finite (State i)) (hMsg : sc₀.FiniteMessages) :
    OTBoolStepsPolyTime encState encOut encMsg steps := by
  induction steps with
  | done output =>
    intro i
    have := hSt i
    exact ComputableInPolyTime.of_finite (output i)
  | @message _ _ s₀ r₀ Msg _ send next ih =>
    have := hSt s₀
    have := hMsg.1
    refine ⟨ComputableInPolyTime.of_finite send, ih _ encOut encMsg.2 (fun i => by
      have := hSt i
      have : Finite ((Round.message (spec := otSpec Bool) s₀ r₀ Msg).Received i) := by
        dsimp only [Round.Received]
        infer_instance
      infer_instance) hMsg.2⟩
  | @oracle _ _ op parties _ query next ih =>
    have : ∀ s : Fin 2, Finite (OTOut Bool s) := fun s => by
      fin_cases s
      · exact inferInstanceAs (Finite Unit)
      · exact inferInstanceAs (Finite Bool)
    refine ⟨fun s => by
      have := hSt (parties s)
      exact ComputableInPolyTime.of_finite (query s), ih _ encOut encMsg (fun i => by
      have := hSt i
      have : Finite ((Round.oracle (spec := otSpec Bool) () parties).Received i) := Pi.finite
      infer_instance) hMsg⟩

/-! ### Internal Fair-Coin DDH-OT Subprotocol Word Kernels -/

namespace ProbDDH.Internal

private def ddhOTViewPair : (s : Fin 2) → DDHOTViewWords s → List (List Bool) × List (List Bool) :=
  Fin.cases (motive := fun s => DDHOTViewWords s → List (List Bool) × List (List Bool))
    (fun sv =>
      ([encDDHOTSenderBitCoins
          ⟨sv.exponentBits, sv.coinR₀Bits, sv.coinS₀Bits, sv.coinR₁Bits, sv.coinS₁Bits⟩],
        [encProd encBits encBits (sv.branchKey₀, sv.branchKey₁)]))
    (fun _ rv =>
      ([rv.coinBits],
        [rv.firstMessage,
          encProd (encProd encBits encBits) (encProd encBits encBits)
            ((rv.ephemeral₀, rv.body₀), (rv.ephemeral₁, rv.body₁))]))

/-- `(coinWords, recvWords)` appended to each party `i : I` by one DDH-OT oracle round along
`parties`. -/
def ddhOTSlotWords {m : ℕ} (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m)
    (vw : (s : subCoalition parties I) → DDHOTViewWords s.val) (i : I) :
    List (List Bool) × List (List Bool) :=
  if h0 : parties 0 = i.val then
    ddhOTViewPair 0 (vw ⟨0, mem_subCoalition.2 (h0.symm ▸ i.property)⟩)
  else if h1 : parties 1 = i.val then
    ddhOTViewPair 1 (vw ⟨1, mem_subCoalition.2 (h1.symm ▸ i.property)⟩)
  else ([], [])

private theorem ddhOTViewPair_polyTime {γ : Type} {enc : γ ↪ List Bool} (F : PrimeOrderGroupFamily)
    (s : Fin 2) {f : γ → DDHOTViewWords s}
    (hf : ComputableInPolyTime f enc (F.ddhOTEncoding.view.enc s)) :
    ComputableInPolyTime (fun a => ddhOTViewPair s (f a)) enc
      (encProd (encList encBits) (encList encBits)) := by
  fin_cases s
  · change ComputableInPolyTime
      (fun a => ([encDDHOTSenderBitCoins
        ⟨(f a).exponentBits, (f a).coinR₀Bits, (f a).coinS₀Bits,
          (f a).coinR₁Bits, (f a).coinS₁Bits⟩],
        [encProd encBits encBits ((f a).branchKey₀, (f a).branchKey₁)]))
      enc (encProd (encList encBits) (encList encBits))
    have _ : ComputableInPolyTime f enc encDDHOTSenderViewWords := hf
    realize_ppt
  · change ComputableInPolyTime
      (fun a => ([(f a).coinBits], [(f a).firstMessage,
        encProd (encProd encBits encBits) (encProd encBits encBits)
          (((f a).ephemeral₀, (f a).body₀), ((f a).ephemeral₁, (f a).body₁))]))
      enc (encProd (encList encBits) (encList encBits))
    have _ : ComputableInPolyTime f enc encDDHOTReceiverViewWords := hf
    realize_ppt

/-- Polynomial-time computability of `ddhOTSlotWords`. -/
theorem ddhOTSlotWords_polyTime {γ : Type} {enc : γ ↪ List Bool} (F : PrimeOrderGroupFamily)
    {m : ℕ} (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m)
    {vw : (a : γ) → (s : subCoalition parties I) → DDHOTViewWords s.val}
    (hvw : ComputableInPolyTime vw enc
      (encDPi fun s : subCoalition parties I => F.ddhOTEncoding.view.enc s.val)) :
    ComputableInPolyTime (fun a => ddhOTSlotWords I parties (vw a)) enc
      (encPi (encProd (encList encBits) (encList encBits))) := by
  refine ComputableInPolyTime.pi fun i => ?_
  unfold ddhOTSlotWords
  by_cases h0 : parties 0 = i.val
  · simp only [dite_eq_left h0]
    exact ddhOTViewPair_polyTime F 0 ((ComputableInPolyTime.dpi_apply
      (fun s : subCoalition parties I => F.ddhOTEncoding.view.enc s.val)
      ⟨0, mem_subCoalition.2 (h0.symm ▸ i.property)⟩).comp hvw)
  · simp only [dite_eq_right h0]
    by_cases h1 : parties 1 = i.val
    · simp only [dite_eq_left h1]
      exact ddhOTViewPair_polyTime F 1 ((ComputableInPolyTime.dpi_apply
        (fun s : subCoalition parties I => F.ddhOTEncoding.view.enc s.val)
        ⟨1, mem_subCoalition.2 (h1.symm ▸ i.property)⟩).comp hvw)
    · simp only [dite_eq_right h1]
      exact .const ([], [])

/-- `ddhOTSlotWords` agrees with `Schedule.subCoinsWords` (`.1`) and `Schedule.receivedWords` (`.2`)
on a single DDH-OT oracle round. -/
theorem ddhOTSlotWords_eq (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {m : ℕ}
    (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m)
    (v : (s : subCoalition parties I) → PartyView (OTIn (F.Carrier d))
      (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) s.val)
    (i : I) :
    ddhOTSlotWords I parties (fun s => F.ddhOTEncoding.view.rep n d s.val (v s)) i =
      ((List.finRange 2).filterMap (fun s =>
          if h : parties s = i.val then
            some (ddhOTSlotCoinsEnc s (pushTupleRestrict parties I (fun t => (v t).coins) i s h))
          else none),
        Schedule.receivedWords ((ddhOTSchedule (F.Carrier d)).map (Round.embed parties))
          (Schedule.MessageEncodings.embed parties (ddhOTSchedule (F.Carrier d))
            (ddhOTMessageEncodings F d))
          (pushScheduleReceivedRestrict parties I (ddhOTSchedule (F.Carrier d))
            (fun s => (v s).received) i)) := by
  have hfr : List.finRange 2 = [0, 1] := by decide
  rw [hfr]
  unfold ddhOTSlotWords
  simp only [List.filterMap_cons, List.filterMap_nil, pushTupleRestrict]
  by_cases h0 : parties 0 = i.val
  · have h1 : parties 1 ≠ i.val := fun h1 =>
      absurd (parties.injective (h0.trans h1.symm)) (by decide)
    simp only [h0, h1, ↓reduceDIte]
    exact Prod.ext rfl (Schedule.receivedWords_pushRestrict parties I i 0 h0
      (ddhOTSchedule (F.Carrier d)) (ddhOTMessageEncodings F d)
      (fun s => (v s).received)).symm
  · by_cases h1 : parties 1 = i.val
    · simp only [h0, h1, ↓reduceDIte]
      exact Prod.ext rfl (Schedule.receivedWords_pushRestrict parties I i 1 h1
        (ddhOTSchedule (F.Carrier d)) (ddhOTMessageEncodings F d)
        (fun s => (v s).received)).symm
    · simp only [h0, h1, ↓reduceDIte]
      exact Prod.ext rfl (Schedule.receivedWords_embed_of_forall_ne parties
        (fun s => by fin_cases s <;> assumption) _ _ _).symm

/-- Splitting `Schedule.receivedWords` across the head `seqBatchOTSchedule 1` oracle round. -/
theorem ddhOT_receivedWords_oracle (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (parties : Fin 2 ↪ Fin m) (rest : Schedule m (otSpec Bool))
    (encMsg : rest.OuterMessageEncodings) (i : Fin m)
    (rHead : Schedule.Received ((ddhOTSchedule (F.Carrier d)).map (Round.embed parties)) i)
    (rTail : Schedule.Received (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
      (seqOT1Schedule (F.Carrier d) rest)) i) :
    Schedule.receivedWords (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
      (seqOT1Schedule (F.Carrier d) (.oracle () parties :: rest)))
      (Schedule.MessageEncodings.compose (fun _ => ddhOTMessageEncodings F d) _
        (Schedule.OuterMessageEncodings.compose (fun _ => ()) (.oracle () parties :: rest) encMsg))
      (Schedule.Received.append
        (sc₁ := (ddhOTSchedule (F.Carrier d)).map (Round.embed parties)) rHead rTail) =
    Schedule.receivedWords ((ddhOTSchedule (F.Carrier d)).map (Round.embed parties))
      (Schedule.MessageEncodings.embed parties (ddhOTSchedule (F.Carrier d))
        (ddhOTMessageEncodings F d)) rHead ++
    Schedule.receivedWords (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
      (seqOT1Schedule (F.Carrier d) rest))
      (Schedule.MessageEncodings.compose (fun _ => ddhOTMessageEncodings F d) _
        (Schedule.OuterMessageEncodings.compose (fun _ => ()) rest encMsg)) rTail :=
  (Schedule.receivedWords_append
    ((ddhOTSchedule (F.Carrier d)).map
      (Round.embed ((Function.Embedding.refl (Fin 2)).trans parties)))
    (Schedule.MessageEncodings.embed ((Function.Embedding.refl (Fin 2)).trans parties)
      (ddhOTSchedule (F.Carrier d)) (ddhOTMessageEncodings F d))
    (Schedule.MessageEncodings.compose (fun _ => ddhOTMessageEncodings F d)
      (seqOT1Schedule (F.Carrier d) rest)
      (Schedule.OuterMessageEncodings.compose (fun _ => ()) rest encMsg))
    rHead rTail).trans (congrArg (· ++ _) rfl)

/-- Group-element OT query induced by a Boolean OT query via `bitToGroup (F.generator d)`. -/
@[expose] def bitOTGroupQuery (F : PrimeOrderGroupFamily) (d : F.Desc)
    (q : (s : Fin 2) → OTIn Bool s) : (s : Fin 2) → OTIn (F.Carrier d) s :=
  Fin.cases (motive := fun s => OTIn (F.Carrier d) s)
    (bitToGroup (F.generator d) (q 0).1, bitToGroup (F.generator d) (q 0).2) (fun _ => q 1)

/-- Lifting a Boolean OT query by `bitToGroup` commutes with `otOutputs`. -/
theorem otOutputs_bitOTGroupQuery (F : PrimeOrderGroupFamily) (d : F.Desc)
    (q : (s : Fin 2) → OTIn Bool s) (s : Fin 2) :
    otOutputs (bitOTGroupQuery F d q) s =
      Fin.cases (motive := fun s => OTOut (F.Carrier d) s) ()
        (fun _ => (bitToGroup (F.generator d) (otOutputs q 1 : Bool) : F.Carrier d)) s := by
  fin_cases s
  · rfl
  · let b : Bool := q 1
    change (if b then bitToGroup (F.generator d) (q 0).2
      else bitToGroup (F.generator d) (q 0).1) =
      bitToGroup (F.generator d) (if b then (q 0).2 else (q 0).1)
    cases b <;> rfl

/-- DDH challenge kernel (`ddhOTProbReduction` without continuation) at a corrupted-receiver round
`J = {1}` on a Boolean OT query lifted by `bitToGroup`. -/
@[expose] noncomputable def ddhOTChallengeViewProg (F : PrimeOrderGroupFamily) (x : F.DDHInput)
    (q : (s : Fin 2) → OTIn Bool s) :
    ProbComp ((s : ({1} : Finset (Fin 2))) → PartyView (OTIn (F.Carrier x.groupParameters))
      (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
      (ddhOTSchedule (F.Carrier x.groupParameters)) s.val) := do
  let bBits ← F.sampleExpBits x.secParam x.groupParameters
  let rBits ← F.sampleExpBits x.secParam x.groupParameters
  let sBits ← F.sampleExpBits x.secParam x.groupParameters
  let d := x.groupParameters
  let b : ZMod (F.order d) := BitString.binaryValue bBits
  let r : ZMod (F.order d) := BitString.binaryValue rBits
  let s : ZMod (F.order d) := BitString.binaryValue sBits
  let qg := bitOTGroupQuery F d q
  let σ : Bool := q 1
  let e := r • F.generator d + s • x.leftPublic
  let c_σ := b • e + if σ then (qg 0).2 else (qg 0).1
  let c_other := x.candidateShared - b • x.rightPublic + if σ then (qg 0).1 else (qg 0).2
  return singletonView (ddhOTReceiverViewWith (C₀ := DDHOTSenderBitCoins) σ bBits x.leftPublic
    (if σ then ((x.rightPublic, c_other), (e, c_σ)) else ((e, c_σ), (x.rightPublic, c_other))))

section KernelPPT

variable {γ : Type} {enc : γ ↪ List Bool}

/-- Polynomial-time computability of the Boolean OT receiver output. -/
theorem otOutputs_bool_polyTime {q : γ → (s : Fin 2) → OTIn Bool s}
    (hq : ComputableInPolyTime q enc (encDPi encOTInBool)) :
    ComputableInPolyTime (fun a => (otOutputs (q a) 1 : Bool)) enc encBool := by
  let f0 : γ → Bool × Bool := fun a => q a 0
  let f1 : γ → Bool := fun a => q a 1
  have _ : ComputableInPolyTime f0 enc (encProd encBool encBool) :=
    (ComputableInPolyTime.dpi_apply encOTInBool 0).comp hq
  have _ : ComputableInPolyTime f1 enc encBool :=
    (ComputableInPolyTime.dpi_apply encOTInBool 1).comp hq
  exact (by realize_ppt : ComputableInPolyTime
      (fun a => if f1 a then (f0 a).2 else (f0 a).1) enc encBool).of_enc_eq fun _ => rfl

variable (F : PrimeOrderGroupFamily)

private theorem encode_bitToGroup_polyTime {d : γ → F.Desc} {b : γ → Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun a => F.encode (d a) (bitToGroup (F.generator (d a)) (b a)))
      enc encBits :=
  (hb.ite' (F.computableInPolyTime_encode_generator hd)
    (F.computableInPolyTime_encode_zero hd)).of_enc_eq fun a => by cases b a <;> rfl

private theorem bitOTGroupQuery_coords_polyTime {d : γ → F.Desc}
    {q : γ → (s : Fin 2) → OTIn Bool s}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hq : ComputableInPolyTime q enc (encDPi encOTInBool)) :
    ComputableInPolyTime
        (fun a => F.encode (d a) (bitToGroup (F.generator (d a)) (q a 0).1)) enc encBits ∧
      ComputableInPolyTime
        (fun a => F.encode (d a) (bitToGroup (F.generator (d a)) (q a 0).2)) enc encBits ∧
      ComputableInPolyTime (fun a => (q a 1 : Bool)) enc encBool := by
  have _ : ComputableInPolyTime (fun a => (q a 0 : Bool × Bool)) enc (encProd encBool encBool) :=
    (ComputableInPolyTime.dpi_apply encOTInBool 0).comp hq
  exact ⟨encode_bitToGroup_polyTime F hd
      (by realize_ppt : ComputableInPolyTime (fun a => (q a 0).1) enc encBool),
    encode_bitToGroup_polyTime F hd
      (by realize_ppt : ComputableInPolyTime (fun a => (q a 0).2) enc encBool),
    (ComputableInPolyTime.dpi_apply encOTInBool 1).comp hq⟩

private theorem simInput_bitOTGroupQuery_polyTime (J : Finset (Fin 2))
    {n : γ → ℕ} {d : γ → F.Desc} {q : γ → (s : Fin 2) → OTIn Bool s}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hq : ComputableInPolyTime q enc (encDPi encOTInBool)) :
    ComputableInPolyTime
      (fun a =>
        ({ secParam := n a, desc := d a
           inputs := J.restrict (bitOTGroupQuery F (d a) (q a))
           outputs := J.restrict (otOutputs (bitOTGroupQuery F (d a) (q a))) } :
          SimInput F.ddhOTProbFamily J))
      enc (encSimInput F.ddhOTEncoding) := by
  obtain ⟨_, _, hq1⟩ := bitOTGroupQuery_coords_polyTime F hd hq
  have hin : ComputableInPolyTime
      (fun a => F.ddhOTEncoding.input.encCoalition (n a) (d a) J
        (J.restrict (bitOTGroupQuery F (d a) (q a)))) enc encBits :=
    (ComputableInPolyTime.dpi
      (values := fun a (s : J) =>
        F.ddhOTEncoding.input.rep (n a) (d a) s.val (bitOTGroupQuery F (d a) (q a) s.val))
      (enc := fun s : J => F.ddhOTEncoding.input.enc s.val) fun ⟨s, _⟩ => by
        fin_cases s
        · change ComputableInPolyTime
            (fun a => (F.encode (d a) (bitToGroup (F.generator (d a)) (q a 0).1),
              F.encode (d a) (bitToGroup (F.generator (d a)) (q a 0).2)))
            enc (encProd encBits encBits)
          realize_ppt
        · exact hq1).encoding_comp
  have hout : ComputableInPolyTime
      (fun a => F.ddhOTEncoding.output.encCoalition (n a) (d a) J
        (J.restrict (otOutputs (bitOTGroupQuery F (d a) (q a))))) enc encBits :=
    (ComputableInPolyTime.dpi
      (values := fun a (s : J) =>
        F.ddhOTEncoding.output.rep (n a) (d a) s.val
          (otOutputs (bitOTGroupQuery F (d a) (q a)) s.val))
      (enc := fun s : J => F.ddhOTEncoding.output.enc s.val) fun ⟨s, _⟩ => by
        fin_cases s
        · exact .const ()
        · exact (encode_bitToGroup_polyTime F hd (otOutputs_bool_polyTime hq)).of_enc_eq fun a => by
            change F.encode (d a) (otOutputs (bitOTGroupQuery F (d a) (q a)) 1) = _
            rw [otOutputs_bitOTGroupQuery]
            rfl).encoding_comp
  exact encSimInput_mk_polyTime F.ddhOTEncoding hn hd hin hout

/-- Uniform strict-PPT witness for `F.ddhOTProbSimAll` on a Boolean OT query lifted by
`bitToGroup`. -/
theorem isPPTOn_ddhOTProbSimAll_bitOT (J : Finset (Fin 2))
    {n : γ → ℕ} {d : γ → F.Desc} {q : γ → (s : Fin 2) → OTIn Bool s}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hq : ComputableInPolyTime q enc (encDPi encOTInBool)) :
    IsPPTOn enc (encDPi fun s : J => F.ddhOTEncoding.view.enc s.val) fun a =>
      (fun v s => F.ddhOTEncoding.view.rep (n a) (d a) s.val (v s)) <$>
        F.ddhOTProbSimAll (n a) (d a) J
          (J.restrict (bitOTGroupQuery F (d a) (q a)))
          (J.restrict (otOutputs (bitOTGroupQuery F (d a) (q a)))) := by
  have hsim : IsPPTOn (encSimInput F.ddhOTEncoding)
      (encDPi fun s : J => F.ddhOTEncoding.view.enc s.val) fun y =>
        (fun v s => F.ddhOTEncoding.view.rep y.secParam y.desc s.val (v s)) <$>
          F.ddhOTProbSimAll y.secParam y.desc J y.inputs y.outputs := by
    have hcases : ∀ K : Finset (Fin 2), K = ∅ ∨ K = {0} ∨ K = {1} ∨ K = Finset.univ := by decide
    rcases hcases J with rfl | rfl | rfl | rfl
    · exact (SimulatorFamily.isPPT_empty F.ddhOTEncoding).congr fun _ => by
        simp [PrimeOrderGroupFamily.ddhOTProbSimAll_empty]
    · exact F.isPPT_ddhOTSenderSimProb.congr fun _ => by
        simp [PrimeOrderGroupFamily.ddhOTProbSimAll_sender]
    · exact F.isPPT_ddhOTReceiverSimProb.congr fun _ => by
        simp [PrimeOrderGroupFamily.ddhOTProbSimAll_receiver]
    · exact F.isPPT_ddhOTFullSimProb.congr fun _ => by
        simp [PrimeOrderGroupFamily.ddhOTProbSimAll_univ]
  exact hsim.preprocess (simInput_bitOTGroupQuery_polyTime F J hn hd hq)

/-- Uniform strict-PPT witness for `(F.ddhOTProbProtocol n d).realJointProg noOracleWorld J` on a
Boolean OT query lifted by `bitToGroup`, returning the encoded view words of `J`. -/
theorem isPPTOn_ddhOTRealJoint_bitOT (J : Finset (Fin 2))
    {n : γ → ℕ} {d : γ → F.Desc} {q : γ → (s : Fin 2) → OTIn Bool s}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hq : ComputableInPolyTime q enc (encDPi encOTInBool)) :
    IsPPTOn enc (encDPi fun s : J => F.ddhOTEncoding.view.enc s.val) fun a =>
      (fun r s => F.ddhOTEncoding.view.rep (n a) (d a) s.val (r.1 s)) <$>
        (F.ddhOTProbProtocol (n a) (d a)).realJointProg noOracleWorld J
          (bitOTGroupQuery F (d a) (q a)) := by
  have hfull := F.isPPT_ddhOTFullSimProb.preprocess
    (simInput_bitOTGroupQuery_polyTime F Finset.univ hn hd hq)
  refine (hfull.map (ComputableInPolyTime.dpi fun s =>
    ComputableInPolyTime.dpi_apply (fun t : (Finset.univ : Finset (Fin 2)) =>
      F.ddhOTEncoding.view.enc t.val) ⟨s.val, Finset.mem_univ _⟩)).congr fun a => ?_
  have huniv := congrArg (PMF.map fun r (s : J) =>
      F.ddhOTEncoding.view.rep (n a) (d a) s.val (r.1 ⟨s.val, Finset.mem_univ _⟩))
    (F.idealJoint_ddhOTProb_univ (n a) (d a) (bitOTGroupQuery F (d a) (q a)))
  simpa only [Protocol.eval_realJointProg, Protocol.realJoint, idealJoint, otFunctionality,
    Functionality.ofDeterministic, PMF.map, Prod.map, Finset.restrict, pmf_norm, Function.comp_def]
    using huniv

/-- Uniform strict-PPT witness for `ddhOTChallengeViewProg`. -/
theorem isPPTOn_ddhOTChallengeViewProg (J : Finset (Fin 2)) (hJ : J = {1})
    {x : γ → F.DDHInput} {q : γ → (s : Fin 2) → OTIn Bool s}
    (hx : ComputableInPolyTime x enc F.encDDHInput)
    (hq : ComputableInPolyTime q enc (encDPi encOTInBool)) :
    IsPPTOn enc (encDPi fun s : J => F.ddhOTEncoding.view.enc s.val) fun a =>
      (fun v s => F.ddhOTEncoding.view.rep (x a).secParam (x a).groupParameters s.val
        (v ⟨s.val, hJ ▸ s.property⟩)) <$> ddhOTChallengeViewProg F (x a) (q a) := by
  subst hJ
  have hd := F.encDDHInput_groupParameters_polyTime hx
  have _ := F.isPPTOn_sampleExpBits (F.encDDHInput_secParam_polyTime hx) hd
  obtain ⟨_, _, _⟩ := bitOTGroupQuery_coords_polyTime F hd hq
  have hview : IsPPTOn enc encDDHOTReceiverViewWords (fun a => do
      let b ← F.sampleExpBits (x a).secParam (x a).groupParameters
      let r ← F.sampleExpBits (x a).secParam (x a).groupParameters
      let s ← F.sampleExpBits (x a).secParam (x a).groupParameters
      pure (F.ddhOTReceiverViewWordsOf (x a)
        (F.encode _ (bitToGroup (F.generator (x a).groupParameters) (q a 0).1))
        (F.encode _ (bitToGroup (F.generator (x a).groupParameters) (q a 0).2))
        (q a 1) b r s)) := by
    realize_ppt
  refine (hview.map (ComputableInPolyTime.dpi
    (values := fun v (i : ({1} : Finset (Fin 2))) => (Finset.mem_singleton.mp i.property).symm ▸ v)
    (enc := fun s : ({1} : Finset (Fin 2)) => F.ddhOTEncoding.view.enc s.val) fun ⟨s, hs⟩ => by
      obtain rfl := Finset.mem_singleton.mp hs
      exact .id')).congr fun a => ?_
  simp only [ddhOTChallengeViewProg, PMF.map, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun b => congrArg (PMF.bind _) (funext fun r =>
    congrArg (PMF.bind _) (funext fun s => congrArg PMF.pure (funext fun ⟨i, hi⟩ => ?_))))
  obtain rfl := Finset.mem_singleton.mp hi
  exact F.ddhOTReceiverViewWordsOf_eq (x a) _ _ (q a 1) b r s

end KernelPPT

end ProbDDH.Internal

end Cslib.Crypto.Protocols.MPC
