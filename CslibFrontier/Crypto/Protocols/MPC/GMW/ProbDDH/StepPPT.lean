/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.GMW.ProbDDH.Composition
public import CslibFrontier.Crypto.Protocols.MPC.GMW.ProbDDH.Encodings

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Subsingleton
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Uniform Strict-PPT Certification for `bitOTOfGroupOT` + Fair-Coin DDH-OT Composition

Certifies that `F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg ...)`,
`ddhOTProbHybridDistinguisher`, and the optionless challenge sampler `ddhOTProbRoundGuessSampler`
are uniform strict PPT (`IsPPTOn` / `DDHDistinguisher.IsPPT`) for any fixed-schedule
`otSpec Bool`-hybrid protocol `Q` with PPT coin samplers and `OTBoolStepsPolyTime` steps, yielding
`DDH.negligible_setupSemiHonestAdvantage_compose_bitOT_ddhOTProb`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ddhOTProbRoundGuessSampler`: optionless typed DDH-OT round-`j`
  challenge sampler for a fixed-schedule `otSpec Bool` protocol composed with `bitOTOfGroupOT`.

## Main results

* `Cslib.Crypto.Protocols.MPC.isPPT_ddhOTProbRoundEnvProg`,
  `Cslib.Crypto.Protocols.MPC.isPPT_ddhOTProbHybridDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.isPPTOn_ddhOTProbRoundGuessSampler`,
  `Cslib.Crypto.Protocols.MPC.eval_roundEnvToDDHDistinguisher_eq_bind_ddhOTProbRoundGuessSampler`,
  `Cslib.Crypto.Protocols.MPC.DDH.negligible_setupSemiHonestAdvantage_compose_bitOT_ddhOTProb`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.MPC.Composition
open ProbDDH.Internal
open Turing.MultiTapeTM
open scoped NNReal

/-! ### Option-PPT and Word-Kernel Helpers -/

section StepHelpers

private abbrev KernelWords {m : ℕ} (I : Finset (Fin m)) (Out : Fin m → Type) : Type :=
  ((i : I) → List (List Bool)) × ((i : I) → List (List Bool)) × ((i : Fin m) → Out i)

private noncomputable abbrev encKernelWords {m : ℕ} (I : Finset (Fin m)) {Out : Fin m → Type}
    (encOut : (i : Fin m) → Out i ↪ List Bool) : KernelWords I Out ↪ List Bool :=
  encProd (encPi (encList encBits)) (encProd (encPi (encList encBits)) (encDPi encOut))

private abbrev BitOTSubRes (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ} (I : Finset (Fin m))
    (sc₀ : Schedule m (otSpec Bool)) (Out : Fin m → Type) : Type :=
  ((i : I) → Schedule.SubCoins (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))
      (seqOT1Schedule (F.Carrier d) sc₀) i.val ×
    Schedule.Received (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
      (seqOT1Schedule (F.Carrier d) sc₀)) i.val) × ((i : Fin m) → Out i)

private abbrev BitOTGuessInput (F : PrimeOrderGroupFamily) {m : ℕ}
    (sc₀ : Schedule m (otSpec Bool)) (In Coins₀ Out : Fin m → Type) (I : Finset (Fin m)) : Type :=
  DDHOTComposedGuessInput (F := F) (sc₁ := fun d => seqOT1Schedule (F.Carrier d) sc₀)
    (In := fun _ => In) (Coins₁ := fun _ => Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀)
    (Out := fun _ => Out) I

private theorem isPPTOn_optionMap_pair {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {prog : α → ProbComp (Option β)} {f : α × β → γ}
    (hprog : IsPPTOn encA (encSilentOption encB) prog)
    (hf : ComputableInPolyTime f (encProd encA encB) encC) :
    IsPPTOn encA (encSilentOption encC) fun a => Option.map (fun b => f (a, b)) <$> prog a := by
  have hproj : ComputableInPolyTime (fun ⟨⟨a, _⟩, b⟩ => (a, b))
      (encProd (encProd encA (encSilentOption encB)) encB) (encProd encA encB) := by realize_ppt
  have hmap := (ComputableInPolyTime.optionMapWithInput
    (f := fun (p : α × Option β) b => f (p.1, b))
    (.snd encA (encSilentOption encB)) ((hf.comp hproj).of_enc_eq fun _ => rfl)).isPPTOn
  exact (hprog.bind_pair hmap).congr fun a => by
    simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
    rfl

private theorem isPPTOn_optionGetD_of_isSome {α β : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {prog : α → ProbComp (Option β)}
    (hprog : IsPPTOn encIn (encSilentOption encOut) prog) (fallback : α → β)
    (hsome : ∀ a o, o ∈ (ProbComp.eval (prog a)).support → o.isSome = true) :
    IsPPTOn encIn encOut fun a => (fun o => o.getD (fallback a)) <$> prog a := by
  have htail : ComputableInPolyTime (fun o : Option β => (encSilentOption encOut o).tail)
      (encSilentOption encOut) encBits :=
    (ComputableInPolyTime.tail (encA := encBool)).comp ComputableInPolyTime.id'.encoding_comp
  refine (hprog.map htail).congr_enc id (fun _ => rfl) fun a => ?_
  simp only [id_eq, PMF.map, pmf_norm, coe_encBits, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun o ho => ?_
  cases o with
  | none => exact absurd (hsome a none ho) Bool.false_ne_true
  | some _ => rfl

private def prependMsgWord {m : ℕ} {I : Finset (Fin m)} {Out : Fin m → Type}
    (r₀ : Fin m) (msgWord : List Bool) (w : KernelWords I Out) : KernelWords I Out :=
  let (c, r, o) := w
  (c, (fun i : I => if i.val = r₀ then msgWord :: r i else r i), o)

private def prependDDHOTSlotWords {m : ℕ} (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m)
    {Out : Fin m → Type} (vw : (s : subCoalition parties I) → DDHOTViewWords s.val)
    (w : KernelWords I Out) : KernelWords I Out :=
  let (c, r, o) := w
  (fun i => (ddhOTSlotWords I parties vw i).1 ++ c i,
   fun i => (ddhOTSlotWords I parties vw i).2 ++ r i, o)

private theorem stateAfterMessage_polyTime {γ : Type} {enc : γ ↪ List Bool} {m : ℕ}
    {State : Fin m → Type} (encState : (i : Fin m) → State i ↪ List Bool)
    {s₀ r₀ : Fin m} {Msg : Type} (em : Msg ↪ List Bool)
    {st : (a : γ) → (i : Fin m) → State i} {msg : γ → Msg}
    (hst : ComputableInPolyTime st enc (encDPi encState))
    (hmsg : ComputableInPolyTime msg enc em) :
    ComputableInPolyTime
      (fun a i => (st a i, Round.deliverMessage (spec := otSpec Bool) (sender := s₀)
        (receiver := r₀) (msg a) i))
      enc (encDPi fun i => encProd (encState i) (encRoundMessageReceived em i)) := by
  refine ComputableInPolyTime.dpi fun i => ?_
  have _ := (ComputableInPolyTime.dpi_apply encState i).comp hst
  have _ : ComputableInPolyTime
      (fun a => Round.deliverMessage (spec := otSpec Bool) (sender := s₀) (receiver := r₀)
        (msg a) i) enc (encRoundMessageReceived em i) := by
    by_cases hi : i = r₀
    · exact hmsg.of_enc_eq fun _ => by simp [encRoundMessageReceived, hi]
    · exact (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).of_enc_eq fun _ => by
        simp [encRoundMessageReceived, hi]
  realize_ppt

private theorem stateAfterOracleBool_polyTime {γ : Type} {enc : γ ↪ List Bool} {m : ℕ}
    {State : Fin m → Type} (encState : (i : Fin m) → State i ↪ List Bool)
    (parties : Fin 2 ↪ Fin m) {st : (a : γ) → (i : Fin m) → State i}
    {q : (a : γ) → (s : Fin 2) → OTIn Bool s}
    (hst : ComputableInPolyTime st enc (encDPi encState))
    (hq : ComputableInPolyTime q enc (encDPi encOTInBool)) :
    ComputableInPolyTime
      (fun a i => (st a i, Round.deliverOracle (spec := otSpec Bool) (op := ()) parties
        (otOutputs (q a)) i))
      enc (encDPi fun i => encProd (encState i) (encRoundOracleBoolReceived parties i)) := by
  have hans := otOutputs_bool_polyTime hq
  refine ComputableInPolyTime.dpi fun i => ?_
  have _ := (ComputableInPolyTime.dpi_apply encState i).comp hst
  have _ : ComputableInPolyTime
      (fun a => Round.deliverOracle (spec := otSpec Bool) (op := ()) parties (otOutputs (q a)) i)
      enc (encRoundOracleBoolReceived parties i) := by
    by_cases hi : parties 1 = i
    · exact hans.of_enc_eq fun _ => by
        simp only [encRoundOracleBoolReceived, Function.Embedding.coeFn_mk, dite_eq_left hi,
          Round.deliverOracle_apply]
        rfl
    · exact (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).of_enc_eq fun _ => by
        simp [encRoundOracleBoolReceived, hi]
  realize_ppt

private theorem prependMsgWord_polyTime {γ : Type} {enc : γ ↪ List Bool} {m : ℕ}
    (I : Finset (Fin m)) {Out : Fin m → Type} (encOut : (i : Fin m) → Out i ↪ List Bool)
    {Msg : Type} (em : Msg ↪ List Bool) (r₀ : Fin m) {msg : γ → Msg}
    (hmsg : ComputableInPolyTime msg enc em) :
    let encW := encKernelWords I encOut
    ComputableInPolyTime (fun p : γ × KernelWords I Out => prependMsgWord r₀ (em (msg p.1)) p.2)
      (encProd enc encW) encW := by
  intro encW
  have _ : ComputableInPolyTime (fun p : γ × KernelWords I Out => em (msg p.1))
      (encProd enc encW) encBits := (hmsg.comp (.fst enc encW)).encoding_comp
  have _ : ComputableInPolyTime
      (fun ⟨a, _, r, _⟩ => fun i : I => if i.val = r₀ then em (msg a) :: r i else r i)
      (encProd enc encW) (encPi (encList encBits)) :=
    ComputableInPolyTime.pi fun i => by
      have _ := (ComputableInPolyTime.pi_apply (encList encBits) i).comp
        (by realize_ppt : ComputableInPolyTime (fun ⟨_, _, r, _⟩ => r)
          (encProd enc encW) (encPi (encList encBits)))
      by_cases hi : i.val = r₀
      · simp only [hi, ↓reduceIte]
        realize_ppt
      · simp only [hi, ↓reduceIte]
        realize_ppt
  realize_ppt [prependMsgWord]

private theorem kernelWords_done_polyTime {γ : Type} {enc : γ ↪ List Bool} {m : ℕ}
    (I : Finset (Fin m)) {State Out : Fin m → Type}
    (encState : (i : Fin m) → State i ↪ List Bool) (encOut : (i : Fin m) → Out i ↪ List Bool)
    {output : (i : Fin m) → State i → Out i} {st : γ → (i : Fin m) → State i}
    (hout : ∀ i, ComputableInPolyTime (output i) (encState i) (encOut i))
    (hst : ComputableInPolyTime st enc (encDPi encState)) :
    ComputableInPolyTime
      (fun a : γ => ((fun _ : I => []), (fun _ : I => []), fun i => output i (st a i)))
      enc (encKernelWords I encOut) := by
  have _ : ComputableInPolyTime (fun a i => output i (st a i)) enc (encDPi encOut) :=
    ComputableInPolyTime.dpi fun i =>
      (hout i).comp ((ComputableInPolyTime.dpi_apply encState i).comp hst)
  realize_ppt

private theorem isPPTOn_nat_lt_dispatch {α : Type} {enc : α ↪ List Bool}
    (f : ℕ → α → ProbComp Bool) (R : ℕ) (hf : ∀ j < R, IsPPTOn enc encBool (f j)) :
    IsPPTOn (encProd enc encUnary) encBool
      (fun p : α × ℕ => if p.2 < R then f p.2 p.1 else pure false) := by
  induction R with
  | zero =>
    refine IsPPTOn.congr (program := fun _ => pure false) (by realize_ppt) fun p => by
      simp only [Nat.not_lt_zero, ↓reduceIte]
  | succ k ih =>
    have _ := ih fun j hj => hf j (Nat.lt_succ_of_lt hj)
    have _ := hf k (Nat.lt_succ_self k)
    refine IsPPTOn.congr (program := fun p : α × ℕ =>
      if p.2 = k then f k p.1 else if p.2 < k then f p.2 p.1 else pure false)
      (by realize_ppt) fun p => by
        by_cases h : p.2 = k
        · simp [h]
        · simp [Nat.le_iff_lt_or_eq, h]

section FamilyHelpers

variable (F : PrimeOrderGroupFamily)

private theorem prependDDHOTSlotWords_polyTime {m : ℕ} (I : Finset (Fin m))
    (parties : Fin 2 ↪ Fin m) {Out : Fin m → Type} (encOut : (i : Fin m) → Out i ↪ List Bool) :
    let encV := encDPi fun s : subCoalition parties I => F.ddhOTEncoding.view.enc s.val
    let encW := encKernelWords I encOut
    ComputableInPolyTime
      (fun p : ((s : subCoalition parties I) → DDHOTViewWords s.val) × KernelWords I Out =>
        prependDDHOTSlotWords I parties p.1 p.2)
      (encProd encV encW) encW := by
  intro encV encW
  have hslots := ddhOTSlotWords_polyTime F I parties (.fst encV encW)
  have mk {proj : List (List Bool) × List (List Bool) → List (List Bool)}
      {pick : KernelWords I Out → (i : I) → List (List Bool)}
      (hproj : ComputableInPolyTime proj
        (encProd (encList encBits) (encList encBits)) (encList encBits))
      (hpick : ComputableInPolyTime (fun p : _ × KernelWords I Out => pick p.2)
        (encProd encV encW) (encPi (encList encBits))) :
      ComputableInPolyTime (fun p => fun i => proj (ddhOTSlotWords I parties p.1 i) ++ pick p.2 i)
        (encProd encV encW) (encPi (encList encBits)) :=
    ComputableInPolyTime.pi fun i => by
      have _ : ComputableInPolyTime (fun p => proj (ddhOTSlotWords I parties p.1 i))
          (encProd encV encW) (encList encBits) :=
        hproj.comp ((ComputableInPolyTime.pi_apply _ i).comp hslots)
      have _ : ComputableInPolyTime (fun p => pick p.2 i)
          (encProd encV encW) (encList encBits) :=
        (ComputableInPolyTime.pi_apply (encList encBits) i).comp hpick
      realize_ppt
  have hC := mk (proj := Prod.fst) (pick := fun ⟨c, _, _⟩ => c) (by realize_ppt) (by realize_ppt)
  have hR := mk (proj := Prod.snd) (pick := fun ⟨_, r, _⟩ => r) (by realize_ppt) (by realize_ppt)
  have hO : ComputableInPolyTime (fun ⟨_, _, _, o⟩ => o) (encProd encV encW) (encDPi encOut) := by
    realize_ppt
  exact (hC.prod (hR.prod hO)).of_enc_eq fun ⟨_, _, _, _⟩ => rfl

private noncomputable def kernelResWords (d : F.Desc) {m : ℕ} (I : Finset (Fin m))
    (sc₀ : Schedule m (otSpec Bool)) (encMsg : sc₀.OuterMessageEncodings) {Out : Fin m → Type}
    (res : BitOTSubRes F d I sc₀ Out) : KernelWords I Out :=
  (fun i => Schedule.subCoinsWords (fun _ => ddhOTSlotCoinsEnc) _ (res.1 i).1,
   fun i => Schedule.receivedWords _
     (Schedule.MessageEncodings.compose (fun _ => ddhOTMessageEncodings F d) _
       (Schedule.OuterMessageEncodings.compose (fun _ => ()) sc₀ encMsg)) (res.1 i).2,
   res.2)

private abbrev prependOracleRes (d : F.Desc) {m : ℕ} (I : Finset (Fin m))
    (parties : Fin 2 ↪ Fin m) (rest : Schedule m (otSpec Bool)) {Out : Fin m → Type}
    (v : (s : subCoalition parties I) → PartyView (OTIn (F.Carrier d))
      (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) s.val)
    (res : BitOTSubRes F d I rest Out) : BitOTSubRes F d I (.oracle () parties :: rest) Out :=
  (fun i : I =>
    ((pushTupleRestrict parties I (fun s => (v s).coins) i, (res.1 i).1),
      Schedule.Received.append
        (pushScheduleReceivedRestrict parties I (ddhOTSchedule (F.Carrier d))
          (fun s => (v s).received) i) (res.1 i).2), res.2)

private abbrev prependMsgRes (d : F.Desc) {m : ℕ} (I : Finset (Fin m)) {s₀ r₀ : Fin m}
    {Msg : Type} (rest : Schedule m (otSpec Bool)) {Out : Fin m → Type} (msg : Msg)
    (res : BitOTSubRes F d I rest Out) : BitOTSubRes F d I (.message s₀ r₀ Msg :: rest) Out :=
  (fun i : I => ((res.1 i).1, (Round.deliverMessage (spec := noOracleSpec)
    (sender := s₀) (receiver := r₀) msg i.val, (res.1 i).2)), res.2)

private theorem kernelResWords_message_eq (d : F.Desc) {m : ℕ} (I : Finset (Fin m))
    {s₀ r₀ : Fin m} {Msg : Type} (em : Msg ↪ List Bool) (rest : Schedule m (otSpec Bool))
    (er : rest.OuterMessageEncodings) {Out : Fin m → Type} (msg : Msg)
    (res : BitOTSubRes F d I rest Out) :
    prependMsgWord r₀ (em msg) (kernelResWords F d I rest er res) =
      kernelResWords F d I (.message s₀ r₀ Msg :: rest) (em, er)
        (prependMsgRes F d I rest (s₀ := s₀) (r₀ := r₀) msg res) :=
  Prod.ext rfl (Prod.ext (funext fun i => by
    by_cases hi : i.val = r₀ <;>
      simp [prependMsgWord, kernelResWords, Schedule.OuterMessageEncodings.compose,
        Schedule.MessageEncodings.compose, Schedule.receivedWords, hi]) rfl)

private theorem kernelResWords_oracle_eq (n : ℕ) (d : F.Desc) {m : ℕ} (I : Finset (Fin m))
    (parties : Fin 2 ↪ Fin m) (rest : Schedule m (otSpec Bool)) {Out : Fin m → Type}
    (encMsg : rest.OuterMessageEncodings)
    (v : (s : subCoalition parties I) → PartyView (OTIn (F.Carrier d))
      (TwoPartyFamily DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) s.val)
    (res : BitOTSubRes F d I rest Out) :
    prependDDHOTSlotWords I parties (fun s => F.ddhOTEncoding.view.rep n d s.val (v s))
        (kernelResWords F d I rest encMsg res) =
      kernelResWords F d I (.oracle () parties :: rest) encMsg
        (prependOracleRes F d I parties rest v res) :=
  Prod.ext
    (funext fun i => congrArg (· ++ _) (congrArg Prod.fst (ddhOTSlotWords_eq F n d I parties v i)))
    (Prod.ext (funext fun i =>
      (congrArg (· ++ _) (congrArg Prod.snd (ddhOTSlotWords_eq F n d I parties v i))).trans
        (ddhOT_receivedWords_oracle F d parties rest encMsg i.val _ _).symm) rfl)

private theorem isPPTOn_oracle_step_opt {γ : Type} {enc : γ ↪ List Bool} {m : ℕ}
    (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m) (rest : Schedule m (otSpec Bool))
    {Out : Fin m → Type} (encOut : (i : Fin m) → Out i ↪ List Bool)
    (encMsg : rest.OuterMessageEncodings) {x : γ → F.DDHInput} {α : γ → Type}
    {head : (a : γ) → ProbComp (α a)}
    {tail : (a : γ) → ProbComp (Option (BitOTSubRes F (x a).groupParameters I rest Out))}
    {extract : (a : γ) → α a → (s : subCoalition parties I) →
      PartyView (OTIn (F.Carrier (x a).groupParameters))
        (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (ddhOTSchedule (F.Carrier (x a).groupParameters)) s.val}
    (hhead : IsPPTOn enc (encDPi fun s : subCoalition parties I => F.ddhOTEncoding.view.enc s.val)
      fun a => (fun v s => F.ddhOTEncoding.view.rep (x a).secParam (x a).groupParameters s.val
        (extract a v s)) <$> head a)
    (htail : IsPPTOn enc (encSilentOption (encKernelWords I encOut)) fun a =>
      Option.map (kernelResWords F (x a).groupParameters I rest encMsg) <$> tail a) :
    IsPPTOn enc (encSilentOption (encKernelWords I encOut)) fun a =>
      Option.map (kernelResWords F (x a).groupParameters I (.oracle () parties :: rest) encMsg) <$>
        (do
          let v ← head a
          let res? ← tail a
          pure (res?.map
            (prependOracleRes F (x a).groupParameters I parties rest (extract a v)))) := by
  let encV := encDPi fun s : subCoalition parties I => F.ddhOTEncoding.view.enc s.val
  have _ := prependDDHOTSlotWords_polyTime F I parties encOut
  refine (hhead.bind_pair (isPPTOn_optionMap_pair (htail.preprocess (.fst enc encV))
    (by realize_ppt : ComputableInPolyTime
      (fun ⟨⟨_, vw⟩, w⟩ => prependDDHOTSlotWords I parties vw w)
      (encProd (encProd enc encV) (encKernelWords I encOut)) (encKernelWords I encOut)))).congr
    fun a => ?_
  dsimp only
  simp only [PMF.map, pmf_norm, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun v => congrArg (PMF.bind _) (funext fun res? => ?_))
  cases res? with
  | none => rfl
  | some res =>
    exact congrArg (PMF.pure ∘ some)
      (kernelResWords_oracle_eq F (x a).secParam (x a).groupParameters I parties rest encMsg
        (extract a v) res)

private theorem bitOTGroupQuery_eq (d : F.Desc) (q : (s : Fin 2) → OTIn Bool s) :
    (fun s : Fin 2 =>
      Fin.cases (motive := fun s => OTIn Bool s × Unit → OTIn (F.Carrier d) s)
        (fun ⟨(m₀, m₁), _⟩ => (bitToGroup (F.generator d) m₀, bitToGroup (F.generator d) m₁))
        (fun _ ⟨b, _⟩ => b) s (q s, ())) = bitOTGroupQuery F d q := by
  funext s
  fin_cases s <;> rfl

private theorem bitOTNextState_of_ans (d : F.Desc) {m : ℕ} {State : Fin m → Type}
    (parties : Fin 2 ↪ Fin m) (rest : Schedule m (otSpec Bool))
    (query : (s : Fin 2) → State (parties s) → OTIn Bool s) (st : (i : Fin m) → State i)
    (ans : (s : Fin 2) → OTOut (F.Carrier d) s)
    (hans : ans = otOutputs (bitOTGroupQuery F d fun s => query s (st (parties s)))) :
    (fun i => ((st i, Round.deliverOracle (spec := otSpec Bool) (op := ()) parties
        (otOutputs fun s => query s (st (parties s))) i), Schedule.unitSubCoins rest i)) =
    fun i : Fin m => ((st i,
        fun (s : Fin 2) (hs : parties s = i) =>
          Fin.cases (motive := fun s =>
              OTIn Bool s × Unit → (Fin 1 → OTOut (F.Carrier d) s) → OTOut Bool s)
            (fun _ _ => ()) (fun _ _ a => groupToBit (F.generator d) (a 0)) s
            (query s (hs.symm ▸ st i), ())
            (Fin.cons (Round.deliverOracle (spec := otSpec (F.Carrier d)) (op := ())
              parties ans i s hs) Fin.elim0)),
      Schedule.unitSubCoins rest i) := by
  subst hans
  funext i
  refine Prod.ext (Prod.ext rfl (funext fun s => funext fun hs => ?_)) rfl
  fin_cases s
  · rfl
  · change otOutputs (fun s => query s (st (parties s))) 1 =
      groupToBit (F.generator d)
        (otOutputs (bitOTGroupQuery F d (fun s => query s (st (parties s)))) 1)
    rw [otOutputs_bitOTGroupQuery]
    exact (groupToBit_leftInverse (F.generator_ne_zero d) _).symm

private theorem realJointProg_ddhOT_snd_eq (n : ℕ) (d : F.Desc) (J : Finset (Fin 2))
    (q : (s : Fin 2) → OTIn (F.Carrier d) s)
    {r : ((s : J) → PartyView (OTIn (F.Carrier d)) (TwoPartyFamily DDHOTSenderBitCoins (List Bool))
        (ddhOTSchedule (F.Carrier d)) s.val) × ((s : Fin 2) → OTOut (F.Carrier d) s)}
    (hr : r ∈ (ProbComp.eval ((F.ddhOTProbProtocol n d).realJointProg noOracleWorld J q)).support) :
    r.2 = otOutputs q := by
  supp_cases hr [Protocol.eval_realJointProg, Protocol.realJoint,
    PrimeOrderGroupFamily.ddhOTProbProtocol, evalWith_ddhOTProtocolWith] with
      ⟨⟨_, _⟩, ⟨_, -, _, -, hpair⟩, rfl⟩
  exact congrArg Prod.snd hpair

/-! ### Unified Structural PPT Induction on `bitOTOfGroupOT`-Composed `Steps` -/

private noncomputable def ddhRoundPost (x : F.DDHInput)
    (e : Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier x.groupParameters))
      (fun _ => ddhOTSchedule (F.Carrier x.groupParameters))
      (fun _ => TwoPartyFamily DDHOTSenderBitCoins (List Bool))) : ProbComp Bool :=
  match e with
  | .inl b => pure b
  | .inr c =>
    if h : c.coalition = {1} then
      F.ddhOTProbReduction x.secParam x.groupParameters c.query
        (fun r => c.guess (fun s => r.1 ⟨s.val, h ▸ s.property⟩, r.2))
        x.leftPublic x.rightPublic x.candidateShared
    else pure false

/-- Unified typed hybrid step interpreter for `bitOTOfGroupOT`-composed `otSpec Bool` steps:
`mode = none` runs all remaining oracle rounds under the ideal simulator `F.ddhOTProbSimAll`,
while `mode = some j` runs `realJointProg` on the first `j` oracle rounds, injects the DDH
challenge view `ddhOTChallengeViewProg` at oracle round `j` (returning `none` if the sub-coalition
is not `{1}`), and switches to `mode = none` afterwards. -/
private noncomputable def bitOTHybridStepsTypedOpt (x : F.DDHInput) {m : ℕ}
    (I : Finset (Fin m)) {sc₀ : Schedule m (otSpec Bool)} {State Out : Fin m → Type}
    (steps : Steps State Out sc₀) (mode : Option ℕ) (st : (i : Fin m) → State i) :
    ProbComp (Option (BitOTSubRes F x.groupParameters I sc₀ Out)) :=
  match steps, mode with
  | .done output, _ =>
    pure (some (fun _ => ((), ()), fun i => output i (st i)))
  | .message (sender := s₀) (receiver := r₀) send next, mode =>
    (Option.map (prependMsgRes F x.groupParameters I _ (send (st s₀)))) <$>
      bitOTHybridStepsTypedOpt x I next mode fun i =>
        (st i, Round.deliverMessage (spec := otSpec Bool) (sender := s₀) (receiver := r₀)
          (send (st s₀)) i)
  | .oracle (op := op) (parties := parties) (sc := rest) query next, none =>
    match op with
    | () => do
      let qg := bitOTGroupQuery F x.groupParameters fun s => query s (st (parties s))
      let v ← F.ddhOTProbSimAll x.secParam x.groupParameters (subCoalition parties I)
        ((subCoalition parties I).restrict qg) ((subCoalition parties I).restrict (otOutputs qg))
      let res? ← bitOTHybridStepsTypedOpt x I next none fun i =>
        (st i, Round.deliverOracle (spec := otSpec Bool) (op := ()) parties
          (otOutputs fun s => query s (st (parties s))) i)
      pure (res?.map (prependOracleRes F x.groupParameters I parties rest v))
  | .oracle (op := op) (parties := parties) (sc := rest) query next, some 0 =>
    match op with
    | () =>
      if hc : subCoalition parties I = ({1} : Finset (Fin 2)) then do
        let v ← ddhOTChallengeViewProg F x fun s => query s (st (parties s))
        let res? ← bitOTHybridStepsTypedOpt x I next none fun i =>
          (st i, Round.deliverOracle (spec := otSpec Bool) (op := ()) parties
            (otOutputs fun s => query s (st (parties s))) i)
        pure (res?.map (prependOracleRes F x.groupParameters I parties rest
          (fun s => v ⟨s.val, hc ▸ s.property⟩)))
      else pure none
  | .oracle (op := op) (parties := parties) (sc := rest) query next, some (j + 1) =>
    match op with
    | () => do
      let r ← (F.ddhOTProbProtocol x.secParam x.groupParameters).realJointProg noOracleWorld
        (subCoalition parties I) (bitOTGroupQuery F x.groupParameters fun s =>
          query s (st (parties s)))
      let res? ← bitOTHybridStepsTypedOpt x I next (some j) fun i =>
        (st i, Round.deliverOracle (spec := otSpec Bool) (op := ()) parties
          (otOutputs fun s => query s (st (parties s))) i)
      pure (res?.map (prependOracleRes F x.groupParameters I parties rest r.1))

private theorem eval_bitOTHybridStepsTypedOpt_none (x : F.DDHInput) {m : ℕ} (I : Finset (Fin m))
    {sc₀ : Schedule m (otSpec Bool)} {State Out : Fin m → Type}
    (steps : Steps State Out sc₀) (st : (i : Fin m) → State i)
    (K : BitOTSubRes F x.groupParameters I sc₀ Out → ProbComp Bool) :
    ProbComp.eval
        (kernelProg (fun _ J q => idealJoint (otWorld (F.Carrier x.groupParameters) ()) J
            (F.ddhOTProbSimAll x.secParam x.groupParameters J) q)
          I (Steps.compose (fun _ => bitOTOfGroupOT (F.generator x.groupParameters)) steps)
          (fun i => (st i, Schedule.unitSubCoins sc₀ i)) >>= K) =
      ProbComp.eval
        (bitOTHybridStepsTypedOpt F x I steps none st >>= fun r? => r?.elim (pure false) K) := by
  induction steps with
  | done _ =>
    simp [bitOTHybridStepsTypedOpt, Steps.compose, kernelProg, pmf_norm]
  | @message _ _ s₀ r₀ _ rest send next ih =>
    simp only [bitOTHybridStepsTypedOpt, Steps.compose, kernelProg, kernelProg_mapState,
      pmf_norm, Function.comp_def, Option.elim_map]
    have hih := ih (fun i => (st i, Round.deliverMessage (spec := otSpec Bool) (sender := s₀)
      (receiver := r₀) (send (st s₀)) i))
      fun res => K (prependMsgRes F x.groupParameters I rest (send (st s₀)) res)
    simp only [ProbComp.eval_bind] at hih
    exact hih
  | @oracle _ _ op parties rest query next ih =>
    rcases op with ⟨⟩
    simp only [bitOTHybridStepsTypedOpt, Steps.compose, bitOTOfGroupOT, mappedOT, seqOTSteps,
      Steps.embed, Steps.mapState, Steps.append, kernelProg, kernelProg_mapState, idealJoint,
      otWorld, otFunctionality, Functionality.ofDeterministic, Schedule.unitSubCoins,
      pullRoundReceived, pmf_norm, ← bitOTGroupQuery_eq]
    refine congrArg (PMF.bind _) (funext fun v => ?_)
    have hih := ih
      (fun i => (st i, Round.deliverOracle (spec := otSpec Bool) (op := ()) parties
        (otOutputs fun s => query s (st (parties s))) i))
      fun res => K (prependOracleRes F x.groupParameters I parties rest v res)
    rw [bitOTNextState_of_ans F x.groupParameters parties rest query st _
      (congrArg otOutputs (bitOTGroupQuery_eq F x.groupParameters _))] at hih
    simp only [ProbComp.eval_bind, Option.elim_map, Function.comp_def] at hih ⊢
    exact hih

private theorem eval_roundEnvProg_ddh_eq_typedOpt (x : F.DDHInput) {m : ℕ} (I : Finset (Fin m))
    {sc₀ : Schedule m (otSpec Bool)} {State Out : Fin m → Type}
    (steps : Steps State Out sc₀) (j : ℕ) (st : (i : Fin m) → State i)
    (K : BitOTSubRes F x.groupParameters I sc₀ Out → ProbComp Bool) :
    ProbComp.eval
        (roundEnvProg (otWorld (F.Carrier x.groupParameters))
            (fun _ => F.ddhOTProbSimAll x.secParam x.groupParameters)
            (fun _ J q => (F.ddhOTProbProtocol x.secParam x.groupParameters).realJointProg
              noOracleWorld J q)
            I (Steps.compose (fun _ => bitOTOfGroupOT (F.generator x.groupParameters)) steps) j
            (fun i => (st i, Schedule.unitSubCoins sc₀ i)) K >>= ddhRoundPost F x) =
      ProbComp.eval
        (bitOTHybridStepsTypedOpt F x I steps (some j) st >>=
          fun r? => r?.elim (pure false) K) := by
  induction steps generalizing j with
  | done _ =>
    simp [bitOTHybridStepsTypedOpt, Steps.compose, roundEnvProg, ddhRoundPost, pmf_norm]
  | @message _ _ s₀ r₀ _ rest send next ih =>
    simp only [bitOTHybridStepsTypedOpt, Steps.compose, roundEnvProg, roundEnvProg_mapState,
      pmf_norm, Function.comp_def, Option.elim_map]
    have hih := ih j (fun i => (st i, Round.deliverMessage (spec := otSpec Bool) (sender := s₀)
      (receiver := r₀) (send (st s₀)) i))
      fun res => K (prependMsgRes F x.groupParameters I rest (send (st s₀)) res)
    simp only [ProbComp.eval_bind] at hih
    exact hih
  | @oracle _ _ op parties rest query next ih =>
    rcases op with ⟨⟩
    cases j with
    | zero =>
      by_cases hc : subCoalition parties I = ({1} : Finset (Fin 2))
      · simp only [bitOTHybridStepsTypedOpt, Steps.compose, bitOTOfGroupOT, mappedOT, seqOTSteps,
          Steps.embed, Steps.mapState, Steps.append, Schedule.unitSubCoins, pullRoundReceived,
          Function.Embedding.refl_trans, roundEnvProg, ddhRoundPost, dite_eq_left hc,
          PrimeOrderGroupFamily.ddhOTProbReduction, ddhOTReductionWithCoinsOf,
          ddhOTChallengeViewProg, roundDistinguisher, kernelProg_mapState, pmf_norm]
        refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
          congrArg (PMF.bind _) (funext fun _ => ?_)))
        have hnext := bitOTNextState_of_ans F x.groupParameters parties rest query st _
          (congrArg otOutputs (bitOTGroupQuery_eq F x.groupParameters _))
        rw [← ProbComp.eval_bind]
        refine ((congrArg (fun st' => ProbComp.eval (kernelProg _ I _ st' >>= _)) hnext.symm).trans
          (eval_bitOTHybridStepsTypedOpt_none F x I next _ _)).trans ?_
        simp only [ProbComp.eval_bind, Option.elim_map, Function.comp_def]
        rfl
      · simp [bitOTHybridStepsTypedOpt, Steps.compose, bitOTOfGroupOT, mappedOT, seqOTSteps,
          Steps.embed, Steps.mapState, Steps.append, Schedule.unitSubCoins, pullRoundReceived,
          Function.Embedding.refl_trans, roundEnvProg, ddhRoundPost, dite_eq_right hc, pmf_norm]
    | succ j =>
      simp only [bitOTHybridStepsTypedOpt, Steps.compose, bitOTOfGroupOT, mappedOT, seqOTSteps,
        Steps.embed, Steps.mapState, Steps.append, Schedule.unitSubCoins, pullRoundReceived,
        Function.Embedding.refl_trans, roundEnvProg, roundEnvProg_mapState, pmf_norm,
        ← bitOTGroupQuery_eq]
      refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
      have hr2 := realJointProg_ddhOT_snd_eq F x.secParam x.groupParameters
        (subCoalition parties I) (bitOTGroupQuery F x.groupParameters fun s =>
          query s (st (parties s))) (by
          rw [← bitOTGroupQuery_eq]
          exact hr)
      have hih := ih j
        (fun i => (st i, Round.deliverOracle (spec := otSpec Bool) (op := ()) parties
          (otOutputs fun s => query s (st (parties s))) i))
        fun res => K (prependOracleRes F x.groupParameters I parties rest r.1 res)
      rw [bitOTNextState_of_ans F x.groupParameters parties rest query st r.2 hr2] at hih
      simp only [ProbComp.eval_bind, Option.elim_map, Function.comp_def] at hih ⊢
      exact hih

private theorem isSome_of_mem_support_bitOTHybridStepsTypedOpt {x : F.DDHInput} {m : ℕ}
    {I : Finset (Fin m)} {sc₀ : Schedule m (otSpec Bool)} {State Out : Fin m → Type}
    (steps : Steps State Out sc₀) (mode : Option ℕ) (st : (i : Fin m) → State i)
    (hj : mode.elim True fun j => nthOracleSubCoalition I sc₀ j = some {1}) {r? : Option _}
    (hr : r? ∈ (ProbComp.eval (bitOTHybridStepsTypedOpt F x I steps mode st)).support) :
    r?.isSome = true := by
  induction steps generalizing mode with
  | done _ =>
    simp only [bitOTHybridStepsTypedOpt, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
    subst hr
    rfl
  | message _ _ ih =>
    simp only [bitOTHybridStepsTypedOpt, ProbComp.eval_map, PMF.mem_support_map_iff] at hr
    rcases hr with ⟨_, hr₀, rfl⟩
    simpa [Option.isSome_map] using ih mode _ hj hr₀
  | @oracle _ _ op parties _ _ _ ih =>
    rcases op with ⟨⟩
    match mode with
    | none =>
      simp only [bitOTHybridStepsTypedOpt] at hr
      supp_cases hr with ⟨_, _, _, hres, rfl⟩
      simpa [Option.isSome_map] using ih none _ trivial hres
    | some 0 =>
      have hc : subCoalition parties I = ({1} : Finset (Fin 2)) := by
        simpa [nthOracleSubCoalition] using hj
      simp only [bitOTHybridStepsTypedOpt, dite_eq_left hc] at hr
      supp_cases hr with ⟨_, _, _, hres, rfl⟩
      simpa [Option.isSome_map] using ih none _ trivial hres
    | some (j + 1) =>
      simp only [bitOTHybridStepsTypedOpt] at hr
      supp_cases hr with ⟨_, _, _, hres, rfl⟩
      simpa [Option.isSome_map] using ih (some j) _ hj hres

private theorem isPPTOn_bitOTHybridStepsWordOpt {m : ℕ} (I : Finset (Fin m))
    {sc₀ : Schedule m (otSpec Bool)} {State Out : Fin m → Type}
    (encState : (i : Fin m) → State i ↪ List Bool) (encOut : (i : Fin m) → Out i ↪ List Bool)
    (encMsg : sc₀.OuterMessageEncodings) (steps : Steps State Out sc₀)
    (hsteps : OTBoolStepsPolyTime encState encOut encMsg steps) :
    ∀ (mode : Option ℕ) {γ : Type} {enc : γ ↪ List Bool} {x : γ → F.DDHInput}
      {st : (a : γ) → (i : Fin m) → State i},
      ComputableInPolyTime x enc F.encDDHInput →
      ComputableInPolyTime st enc (encDPi encState) →
      IsPPTOn enc (encSilentOption (encKernelWords I encOut)) fun a =>
        Option.map (kernelResWords F (x a).groupParameters I sc₀ encMsg) <$>
          bitOTHybridStepsTypedOpt F (x a) I steps mode (st a) := by
  induction steps with
  | done output =>
    intro mode γ enc x st _ hst
    have _ := kernelWords_done_polyTime I encState encOut hsteps hst
    refine (by realize_ppt : IsPPTOn enc (encSilentOption (encKernelWords I encOut)) fun a =>
        pure (some (fun _ => [], fun _ => [], fun i => output i (st a i)))).congr fun a => by
      simp [bitOTHybridStepsTypedOpt, kernelResWords, Schedule.compose, Schedule.subCoinsWords,
        Schedule.receivedWords, pmf_norm]
  | @message _ _ s₀ r₀ _ rest send next ih =>
    intro mode γ enc x st hx hst
    rcases encMsg with ⟨em, er⟩
    rcases hsteps with ⟨hsend, hnext⟩
    have hmsg := hsend.comp ((ComputableInPolyTime.dpi_apply encState s₀).comp hst)
    have hih := ih _ encOut er hnext mode hx
      (stateAfterMessage_polyTime encState (s₀ := s₀) (r₀ := r₀) em hst hmsg)
    refine (isPPTOn_optionMap_pair hih (prependMsgWord_polyTime I encOut em r₀ hmsg)).congr
      fun a => ?_
    simp only [bitOTHybridStepsTypedOpt, pmf_norm, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun r? => ?_)
    cases r? with
    | none => rfl
    | some r => exact congrArg (PMF.pure ∘ some) (kernelResWords_message_eq F (x a).groupParameters
        I em rest er (s₀ := s₀) (r₀ := r₀) (send (st a s₀)) r).symm
  | @oracle _ _ op parties rest query next ih =>
    intro mode γ enc x st hx hst
    rcases op with ⟨⟩
    rcases hsteps with ⟨hquery, hnext⟩
    have hq := ComputableInPolyTime.dpi fun s =>
      (hquery s).comp ((ComputableInPolyTime.dpi_apply encState (parties s)).comp hst)
    have hst' := stateAfterOracleBool_polyTime encState parties hst hq
    have hn := F.encDDHInput_secParam_polyTime hx
    have hd := F.encDDHInput_groupParameters_polyTime hx
    match mode with
    | none =>
      exact isPPTOn_oracle_step_opt F I parties rest encOut encMsg
        (isPPTOn_ddhOTProbSimAll_bitOT F (subCoalition parties I) hn hd hq)
        (ih _ encOut encMsg hnext none hx hst')
    | some 0 =>
      by_cases hc : subCoalition parties I = ({1} : Finset (Fin 2))
      · refine (isPPTOn_oracle_step_opt F I parties rest encOut encMsg
          (isPPTOn_ddhOTChallengeViewProg F (subCoalition parties I) hc hx hq)
          (ih _ encOut encMsg hnext none hx hst')).congr fun a => by
          simp [bitOTHybridStepsTypedOpt, dite_eq_left hc]
      · refine ((ComputableInPolyTime.const (encIn := enc)
            (encOut := encSilentOption (encKernelWords I encOut)) none).isPPTOn).congr fun a => by
          simp [bitOTHybridStepsTypedOpt, dite_eq_right hc, pmf_norm]
    | some (j + 1) =>
      exact isPPTOn_oracle_step_opt F I parties rest encOut encMsg
        (isPPTOn_ddhOTRealJoint_bitOT F (subCoalition parties I) hn hd hq)
        (ih _ encOut encMsg hnext (some j) hx hst')

/-! ### Unified Option-Returning Challenge Sampler -/

section ChallengeSampler

variable {m : ℕ} {sc₀ : Schedule m (otSpec Bool)} {In Coins₀ Out : Fin m → Type}

private theorem bitOTInputOnDDH_polyTime (encIn : (i : Fin m) → In i ↪ List Bool)
    {x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi encIn)) :
    ComputableInPolyTime (fun a : F.DDHInput => x a.secParam a.groupParameters)
      F.encDDHInput (encDPi encIn) :=
  hx.comp ((F.encDDHInput_secParam_polyTime .id').prod
    (F.encDDHInput_groupParameters_polyTime .id'))

private noncomputable def ddhOTGuessTuple (encIn : (i : Fin m) → In i ↪ List Bool)
    (encCoins₀ : (i : Fin m) → Coins₀ i ↪ List Bool) (encOut : (i : Fin m) → Out i ↪ List Bool)
    (I : Finset (Fin m)) (x : (i : Fin m) → In i) (a : F.DDHInput) (c₀ : (i : Fin m) → Coins₀ i)
    (w : KernelWords I Out) : ℕ × F.Desc × List Bool × List Bool :=
  let (c, r, o) := w
  (a.secParam, a.groupParameters,
    encPi encPlainViewWords fun i : I =>
      ⟨encIn i.val (x i.val),
        encProd encBits (encList encBits) (encCoins₀ i.val (c₀ i.val), c i), r i⟩,
    encDPi encOut o)

private theorem ddhOTGuessTuple_polyTime (encIn : (i : Fin m) → In i ↪ List Bool)
    (encCoins₀ : (i : Fin m) → Coins₀ i ↪ List Bool) (encOut : (i : Fin m) → Out i ↪ List Bool)
    (I : Finset (Fin m)) {x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi encIn)) :
    let encC := encDPi encCoins₀
    let encW := encKernelWords I encOut
    ComputableInPolyTime
      (fun ⟨⟨a, c₀⟩, w⟩ => ddhOTGuessTuple F encIn encCoins₀ encOut I
        (x a.secParam a.groupParameters) a c₀ w)
      (encProd (encProd F.encDDHInput encC) encW)
      (encProd encUnary (encProd F.encDesc (encProd encBits encBits))) := by
  intro encC encW
  have hx' := bitOTInputOnDDH_polyTime F encIn hx
  have hA : ComputableInPolyTime (fun ⟨⟨a, _⟩, _⟩ => a)
      (encProd (encProd F.encDDHInput encC) encW) F.encDDHInput := by realize_ppt
  have _ := F.encDDHInput_secParam_polyTime hA
  have _ := F.encDDHInput_groupParameters_polyTime hA
  have _ := @encPlainViewWords_mk_polyTime
  have hC0 : ComputableInPolyTime (fun ⟨⟨_, c₀⟩, _⟩ => c₀)
      (encProd (encProd F.encDDHInput encC) encW) encC := by realize_ppt
  have hC : ComputableInPolyTime (fun ⟨_, c, _, _⟩ => c)
      (encProd (encProd F.encDDHInput encC) encW) (encPi (encList encBits)) := by realize_ppt
  have hR : ComputableInPolyTime (fun ⟨_, _, r, _⟩ => r)
      (encProd (encProd F.encDDHInput encC) encW) (encPi (encList encBits)) := by realize_ppt
  have _ : ComputableInPolyTime
      (fun ⟨⟨a, c₀⟩, c, r, _⟩ => encPi encPlainViewWords fun i : I =>
        ⟨encIn i.val (x a.secParam a.groupParameters i.val),
          encProd encBits (encList encBits) (encCoins₀ i.val (c₀ i.val), c i), r i⟩)
      (encProd (encProd F.encDDHInput encC) encW) encBits :=
    (ComputableInPolyTime.pi fun i : I => by
      have _ := (ComputableInPolyTime.dpi_apply encIn i.val).comp (hx'.comp hA)
      have _ := (ComputableInPolyTime.dpi_apply encCoins₀ i.val).comp hC0
      have _ := (ComputableInPolyTime.pi_apply (encList encBits) i).comp hC
      have _ := (ComputableInPolyTime.pi_apply (encList encBits) i).comp hR
      realize_ppt).encoding_comp
  realize_ppt [ddhOTGuessTuple]

variable (Q : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)

private noncomputable def ddhOTProbRoundTypedOpt (I : Finset (Fin m))
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i) (j : ℕ) (a : F.DDHInput) :
    ProbComp (Option (BitOTGuessInput F sc₀ In Coins₀ Out I)) := do
  let c₀ ← OracleComp.pi Q.sampleCoins
  let res? ← bitOTHybridStepsTypedOpt F a I Q.steps (some j) fun i =>
    (x a.secParam a.groupParameters i, c₀ i)
  return res?.map fun res =>
    { secParam := a.secParam
      desc := a.groupParameters
      views := fun i =>
        ⟨x a.secParam a.groupParameters i.val,
          ((c₀ i.val, Schedule.unitSubCoins sc₀ i.val), (res.1 i).1), (res.1 i).2⟩
      outputs := res.2 }

private theorem isPPTOn_ddhOTProbRoundTypedOpt (encIn : (i : Fin m) → In i ↪ List Bool)
    (encCoins₀ : (i : Fin m) → Coins₀ i ↪ List Bool) (encOut : (i : Fin m) → Out i ↪ List Bool)
    (encMsg : sc₀.OuterMessageEncodings)
    (hcoins : ∀ i, IsPPTOn encUnit (encCoins₀ i) (fun _ : Unit => Q.sampleCoins i))
    (hsteps : OTBoolStepsPolyTime (fun i => encProd (encIn i) (encCoins₀ i)) encOut encMsg Q.steps)
    (I : Finset (Fin m)) {x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi encIn)) (j : ℕ) :
    IsPPTOn F.encDDHInput
      (encSilentOption (encBitOTDDHOTGuessInput F encIn encCoins₀ encOut encMsg I))
      (ddhOTProbRoundTypedOpt F Q I x j) := by
  let encC := encDPi encCoins₀
  have hpi : IsPPTOn F.encDDHInput encC (fun _ => OracleComp.pi Q.sampleCoins) :=
    (IsPPTOn.dpi hcoins).preprocess (.const ())
  have hx' := bitOTInputOnDDH_polyTime F encIn hx
  have hst : ComputableInPolyTime
      (fun p : F.DDHInput × ((i : Fin m) → Coins₀ i) =>
        fun i => (x p.1.secParam p.1.groupParameters i, p.2 i))
      (encProd F.encDDHInput encC) (encDPi fun i => encProd (encIn i) (encCoins₀ i)) :=
    ComputableInPolyTime.dpi fun i =>
      ((ComputableInPolyTime.dpi_apply encIn i).comp (hx'.comp (.fst F.encDDHInput encC))).prod
        ((ComputableInPolyTime.dpi_apply encCoins₀ i).comp (.snd F.encDDHInput encC))
  have hwordopt := isPPTOn_bitOTHybridStepsWordOpt F I _ encOut encMsg Q.steps hsteps (some j)
    (.fst F.encDDHInput encC) hst
  have hmapped := isPPTOn_optionMap_pair hwordopt
    (ddhOTGuessTuple_polyTime F encIn encCoins₀ encOut I hx)
  refine (hpi.bind_pair hmapped).congr_enc id (fun _ => rfl) fun a => ?_
  simp only [id_eq, ddhOTProbRoundTypedOpt, pmf_norm, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun c₀ => congrArg (PMF.bind _) (funext fun res? => ?_))
  cases res? with
  | none => rfl
  | some _ =>
    simp only [Option.map_some, encSilentOption_some, encBitOTDDHOTGuessInput,
      encDDHOTComposedGuessInput_apply]
    rfl

private theorem eval_roundEnvToDDHDistinguisher_eq_bind_typedOpt (I : Finset (Fin m))
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i)
    (D : DDHOTComposedDist F (fun d => seqOT1Schedule (F.Carrier d) sc₀) (fun _ => In)
      (fun _ => Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀) (fun _ => Out) I)
    (j : ℕ) (a : F.DDHInput) :
    ProbComp.eval (F.roundEnvToDDHDistinguisher
        (ddhOTProbRoundEnvProg F (fun d => Q.compose fun _ => bitOTOfGroupOT (F.generator d))
          I x D j)
        a.secParam a.groupParameters a.leftPublic a.rightPublic a.candidateShared) =
      ProbComp.eval (ddhOTProbRoundTypedOpt F Q I x j a >>= fun y? =>
        y?.elim (pure false) fun y => D y.secParam y.desc (y.views, y.outputs)) := by
  simp only [PrimeOrderGroupFamily.roundEnvToDDHDistinguisher, ddhOTProbRoundEnvProg,
    composeRoundEnvProg, Protocol.compose, ddhOTProbRoundTypedOpt, pmf_norm]
  rw [ProbComp.eval_pi_congr (q := fun i => (fun c₁ => (c₁, Schedule.unitSubCoins sc₀ i)) <$>
      Q.sampleCoins i) (fun i => by
        have := Schedule.subsingleton_unitSubCoins sc₀ i
        simp only [ProbComp.eval_bind, Probability.PMF.eq_of_subsingleton _
          (PMF.pure (Schedule.unitSubCoins sc₀ i)), pmf_norm]
        rfl),
    ProbComp.eval_pi_map]
  simp only [pmf_norm, roundEnvProg_mapState]
  refine congrArg (PMF.bind _) (funext fun c₀ => ?_)
  have hev := eval_roundEnvProg_ddh_eq_typedOpt F a I Q.steps j
    (fun i => (x a.secParam a.groupParameters i, c₀ i))
    (fun res => D a.secParam a.groupParameters
      (fun i : I => ⟨x a.secParam a.groupParameters i.val,
        ((c₀ i.val, Schedule.unitSubCoins sc₀ i.val), (res.1 i).1), (res.1 i).2⟩, res.2))
  refine (congrArg (PMF.bind _) (funext (g := fun e => ProbComp.eval (ddhRoundPost F a e))
    fun e => by cases e <;> rfl)).trans ?_
  rw [← ProbComp.eval_bind, hev]
  simp only [ProbComp.eval_bind, Option.elim_map, Function.comp_def]

private theorem isSome_of_mem_support_ddhOTProbRoundTypedOpt (I : Finset (Fin m))
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i) (j : ℕ)
    (hj : j ∈ receiverOracleRounds I sc₀) (a : F.DDHInput) {y? : Option _}
    (hy : y? ∈ (ProbComp.eval (ddhOTProbRoundTypedOpt F Q I x j a)).support) :
    y?.isSome = true := by
  simp only [ddhOTProbRoundTypedOpt] at hy
  supp_cases hy with ⟨_, _, _, hres, rfl⟩
  simpa [Option.isSome_map] using
    isSome_of_mem_support_bitOTHybridStepsTypedOpt F Q.steps (some j) _
      (Finset.mem_filter.mp hj).2 hres

private noncomputable def defaultDDHOTComposedGuessInput (I : Finset (Fin m))
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i) (j : ℕ)
    (hj : j ∈ receiverOracleRounds I sc₀) (a : F.DDHInput) :
    BitOTGuessInput F sc₀ In Coins₀ Out I :=
  Classical.choose
    (show ∃ y, some y ∈ (ProbComp.eval (ddhOTProbRoundTypedOpt F Q I x j a)).support by
      obtain ⟨y?, hy⟩ := PMF.support_nonempty (ProbComp.eval (ddhOTProbRoundTypedOpt F Q I x j a))
      cases y? with
      | none =>
        exact absurd (isSome_of_mem_support_ddhOTProbRoundTypedOpt F Q I x j hj a hy)
          Bool.false_ne_true
      | some y => exact ⟨y, hy⟩)

end ChallengeSampler

end FamilyHelpers

end StepHelpers

/-! ### Public PPT Certificates and Asymptotic `DDH` Security -/

section PublicPPT

variable (F : PrimeOrderGroupFamily) {m : ℕ} {sc₀ : Schedule m (otSpec Bool)}
  {In Coins₀ Out : Fin m → Type} (Q : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)

/-- Optionless typed DDH-OT round-`j` challenge sampler for a fixed-schedule `otSpec Bool`
protocol `Q` composed with `bitOTOfGroupOT`, producing a `DDHOTComposedGuessInput` directly for
any corrupted-receiver round `j ∈ receiverOracleRounds I sc₀` without branching on `D`. -/
noncomputable def ddhOTProbRoundGuessSampler (I : Finset (Fin m))
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i) (j : ℕ)
    (hj : j ∈ receiverOracleRounds I sc₀) (a : F.DDHInput) :
    ProbComp (DDHOTComposedGuessInput (F := F) (sc₁ := fun d => seqOT1Schedule (F.Carrier d) sc₀)
      (In := fun _ => In) (Coins₁ := fun _ => Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀)
      (Out := fun _ => Out) I) :=
  (fun o => o.getD (defaultDDHOTComposedGuessInput F Q I x j hj a)) <$>
    ddhOTProbRoundTypedOpt F Q I x j a

/-- Equivalence between `F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg ...)` and running any
`D` directly on `ddhOTProbRoundGuessSampler`, for every `j ∈ receiverOracleRounds I sc₀` and
every `D` (without requiring `D` to be PPT). -/
theorem eval_roundEnvToDDHDistinguisher_eq_bind_ddhOTProbRoundGuessSampler (I : Finset (Fin m))
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i)
    (D : DDHOTComposedDist F (fun d => seqOT1Schedule (F.Carrier d) sc₀) (fun _ => In)
      (fun _ => Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀) (fun _ => Out) I)
    (j : ℕ) (hj : j ∈ receiverOracleRounds I sc₀) (a : F.DDHInput) :
    ProbComp.eval (F.roundEnvToDDHDistinguisher
        (ddhOTProbRoundEnvProg F (fun d => Q.compose fun _ => bitOTOfGroupOT (F.generator d))
          I x D j)
        a.secParam a.groupParameters a.leftPublic a.rightPublic a.candidateShared) =
      (ProbComp.eval (ddhOTProbRoundGuessSampler F Q I x j hj a)).bind fun y =>
        ProbComp.eval (D y.secParam y.desc (y.views, y.outputs)) := by
  rw [eval_roundEnvToDDHDistinguisher_eq_bind_typedOpt F Q I x D j a]
  simp only [ddhOTProbRoundGuessSampler, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun y? hy => ?_
  have hsome := isSome_of_mem_support_ddhOTProbRoundTypedOpt F Q I x j hj a hy
  cases y? with
  | none => exact absurd hsome Bool.false_ne_true
  | some _ => rfl

section CertifiedRounds

variable (encIn : (i : Fin m) → In i ↪ List Bool)
  (encCoins₀ : (i : Fin m) → Coins₀ i ↪ List Bool)
  (encOut : (i : Fin m) → Out i ↪ List Bool) (encMsg : sc₀.OuterMessageEncodings)
  (hcoins : ∀ i, IsPPTOn encUnit (encCoins₀ i) (fun _ : Unit => Q.sampleCoins i))
  (hsteps : OTBoolStepsPolyTime (fun i => encProd (encIn i) (encCoins₀ i)) encOut encMsg Q.steps)
  (I : Finset (Fin m)) {x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i}
  (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
    (encProd encUnary F.encDesc) (encDPi encIn))

include hcoins hsteps hx

/-- **Uniform strict-PPT certificate for `ddhOTProbRoundEnvProg`:** for any fixed-schedule
`otSpec Bool`-hybrid protocol `Q` composed with `bitOTOfGroupOT (F.generator d)` whose coin
samplers (`hcoins`) and steps (`hsteps`) are polynomial time, any polynomial-time input family `x`,
and any uniform strict-PPT distinguisher `D` on `encDDHOTComposedGuessInput`, the DDH distinguisher
`F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F ... I x D j)` is uniform strict PPT
(`DDHDistinguisher.IsPPT`). -/
theorem isPPT_ddhOTProbRoundEnvProg
    {D : DDHOTComposedDist F (fun d => seqOT1Schedule (F.Carrier d) sc₀) (fun _ => In)
      (fun _ => Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀) (fun _ => Out) I}
    (hD : IsPPTOn (encBitOTDDHOTGuessInput F encIn encCoins₀ encOut encMsg I) encBool
      fun y => D y.secParam y.desc (y.views, y.outputs)) (j : ℕ) :
    (F.roundEnvToDDHDistinguisher
      (ddhOTProbRoundEnvProg F (fun d => Q.compose fun _ => bitOTOfGroupOT (F.generator d))
        I x D j)).IsPPT := by
  have hopt := isPPTOn_ddhOTProbRoundTypedOpt F Q encIn encCoins₀ encOut encMsg hcoins hsteps I hx j
  have helim := IsPPTOn.optionElim
    (opt := (Prod.snd : F.DDHInput × Option (BitOTGuessInput F sc₀ In Coins₀ Out I) → Option _))
    (onSome := fun _ y => D y.secParam y.desc (y.views, y.outputs))
    (.snd F.encDDHInput _) (ComputableInPolyTime.const (encOut := encBool) false).isPPTOn
    (hD.preprocess (.snd _ _))
  exact (hopt.bind_pair helim).congr fun a =>
    (eval_roundEnvToDDHDistinguisher_eq_bind_typedOpt F Q I x D j a).symm

/-- Uniform strict-PPT certificate for `ddhOTProbRoundGuessSampler` into
`encDDHOTComposedGuessInput`. -/
theorem isPPTOn_ddhOTProbRoundGuessSampler (j : ℕ) (hj : j ∈ receiverOracleRounds I sc₀) :
    IsPPTOn F.encDDHInput (encBitOTDDHOTGuessInput F encIn encCoins₀ encOut encMsg I)
      (ddhOTProbRoundGuessSampler F Q I x j hj) :=
  isPPTOn_optionGetD_of_isSome
    (isPPTOn_ddhOTProbRoundTypedOpt F Q encIn encCoins₀ encOut encMsg hcoins hsteps I hx j)
    (fun a => defaultDDHOTComposedGuessInput F Q I x j hj a)
    (fun a _ hy => isSome_of_mem_support_ddhOTProbRoundTypedOpt F Q I x j hj a hy)

end CertifiedRounds

end PublicPPT

/-- Uniform strict-PPT certificate for the single-distinguisher dyadic-index hybrid reduction
`ddhOTProbHybridDistinguisher F R (fun d => Q.compose fun _ => bitOTOfGroupOT (F.generator d))`
for any fixed-schedule `otSpec Bool`-hybrid protocol `Q` with PPT coin samplers and polynomial-time
steps. -/
theorem isPPT_ddhOTProbHybridDistinguisher (F : PrimeOrderGroupFamily) (R : ℕ) {m : ℕ}
    {sc₀ : Schedule m (otSpec Bool)} {In Coins₀ Out : Fin m → Type}
    (Q : Protocol m (otSpec Bool) sc₀ In Coins₀ Out) (encIn : (i : Fin m) → In i ↪ List Bool)
    (encCoins₀ : (i : Fin m) → Coins₀ i ↪ List Bool) (encOut : (i : Fin m) → Out i ↪ List Bool)
    (encMsg : sc₀.OuterMessageEncodings)
    (hcoins : ∀ i, IsPPTOn encUnit (encCoins₀ i) (fun _ : Unit => Q.sampleCoins i))
    (hsteps : OTBoolStepsPolyTime (fun i => encProd (encIn i) (encCoins₀ i)) encOut encMsg Q.steps)
    (I : Finset (Fin m)) {x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi encIn))
    {D : DDHOTComposedDist F (fun d => seqOT1Schedule (F.Carrier d) sc₀) (fun _ => In)
      (fun _ => Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀) (fun _ => Out) I}
    (hD : IsPPTOn (encBitOTDDHOTGuessInput F encIn encCoins₀ encOut encMsg I) encBool
      fun y => D y.secParam y.desc (y.views, y.outputs)) :
    (ddhOTProbHybridDistinguisher F R
      (fun d => Q.compose fun _ => bitOTOfGroupOT (F.generator d)) I x D).IsPPT :=
  (isPPTOn_sampleDyadicIndex (ComputableInPolyTime.const R)).bind_pair
    (isPPTOn_nat_lt_dispatch (enc := F.encDDHInput)
      (fun j a => F.roundEnvToDDHDistinguisher
        (ddhOTProbRoundEnvProg F (fun d => Q.compose fun _ => bitOTOfGroupOT (F.generator d))
          I x D j) a.secParam a.groupParameters a.leftPublic a.rightPublic a.candidateShared)
      R fun j _ => isPPT_ddhOTProbRoundEnvProg F Q encIn encCoins₀ encOut encMsg hcoins hsteps I hx
        hD j)

/-- Asymptotic `DDH` security corollary for composing any fixed-schedule perfectly private
`otSpec Bool`-hybrid protocol `Q` (with PPT coin samplers and polynomial-time steps) with
`bitOTOfGroupOT (F.generator d)` and `F.ddhOTProbProtocol`. Step toward #1212 and #5293. -/
theorem DDH.negligible_setupSemiHonestAdvantage_compose_bitOT_ddhOTProb
    {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup)
    {m : ℕ} {sc₀ : Schedule m (otSpec Bool)} {In Coins₀ Out : Fin m → Type}
    (Q : Protocol m (otSpec Bool) sc₀ In Coins₀ Out) (encIn : (i : Fin m) → In i ↪ List Bool)
    (encCoins₀ : (i : Fin m) → Coins₀ i ↪ List Bool) (encOut : (i : Fin m) → Out i ↪ List Bool)
    (encMsg : sc₀.OuterMessageEncodings)
    (hcoins : ∀ i, IsPPTOn encUnit (encCoins₀ i) (fun _ : Unit => Q.sampleCoins i))
    (hsteps : OTBoolStepsPolyTime (fun i => encProd (encIn i) (encCoins₀ i)) encOut encMsg Q.steps)
    (f : Functionality m In Out) (I : Finset (Fin m))
    (S₁ : (d : F.Desc) → CoalitionSimulator (seqOT1Schedule (F.Carrier d) sc₀) In
      (Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀) Out I)
    {x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi encIn))
    (hP : ∀ nSec d, ProbComp.eval (idealJoint f I (S₁ d) (x nSec d)) =
      (Q.compose fun _ => bitOTOfGroupOT (F.generator d)).realJoint (otWorld (F.Carrier d)) I
        (x nSec d))
    {D : DDHOTComposedDist F (fun d => seqOT1Schedule (F.Carrier d) sc₀) (fun _ => In)
      (fun _ => Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀) (fun _ => Out) I}
    (hD : IsPPTOn (encBitOTDDHOTGuessInput F encIn encCoins₀ encOut encMsg I) encBool
      fun y => D y.secParam y.desc (y.views, y.outputs)) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec)
        (fun d => (Q.compose fun _ => bitOTOfGroupOT (F.generator d)).compose
          fun _ => F.ddhOTProbProtocol nSec d)
        (fun _ => noOracleWorld) (fun _ => f) I
        (fun d => composeSim (Q.compose fun _ => bitOTOfGroupOT (F.generator d)) (S₁ d)
          (fun _ => F.ddhOTProbSimAll nSec d))
        (x nSec) (D nSec) := by
  let P (d : F.Desc) := Q.compose fun _ => bitOTOfGroupOT (F.generator d)
  have _ : Negligible fun nSec =>
      ∑ j ∈ receiverOracleRounds I sc₀,
        Game.advantage
          (F.ddhRealGame setup
            (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)
          (F.ddhRandomGame setup
            (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec) :=
    (Negligible.sum (receiverOracleRounds I sc₀) fun j _ =>
      hDDH _ (isPPT_ddhOTProbRoundEnvProg F Q encIn encCoins₀ encOut encMsg hcoins hsteps I hx
        hD j)).congr fun nSec => Finset.sum_apply nSec _ _
  have hle (nSec : ℕ) := (advantage_bind_compose_ddhOTProb_le F setup nSec P f I S₁ x
    (hP nSec) D).trans_eq (show _ =
      (∑ j ∈ receiverOracleRounds I sc₀,
        Game.advantage
          (F.ddhRealGame setup
            (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)
          (F.ddhRandomGame setup
            (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)) +
        (((senderOracleRounds I sc₀).card * 2 +
            (receiverOracleRounds I sc₀).card * 14 : ℕ) : ℝ≥0) / 2 ^ nSec by
      push_cast
      ring)
  negligible using hle

end Cslib.Crypto.Protocols.MPC
