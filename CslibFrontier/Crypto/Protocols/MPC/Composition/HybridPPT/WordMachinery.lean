/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
public import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridPPT.System

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-level step transformers for fixed-schedule MPC composition

Internal word-level machinery imported privately by `HybridPPT.lean` to construct and certify the
composed simulator, the outer-protocol reduction `composeEnvToOuterEnv`, and the `j`-th round
hybrid environment `composeRoundEnvToSubEnv`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Detail.decSubViewWords`: total decoder for `encSubViewWords`.
* `Cslib.Crypto.Protocols.MPC.CompositionSystem.expandSimWord`: word-level simulator expansion
  along an `OuterStepsPPT` schedule.
* `Cslib.Crypto.Protocols.MPC.CompositionSystem.kernelSuffixWord`: word-level ideal kernel suffix
  execution along an `OuterStepsPPT` schedule.
* `Cslib.Crypto.Protocols.MPC.CompositionSystem.choosePrefix`,
  `Cslib.Crypto.Protocols.MPC.CompositionSystem.choosePrefixWord`: real-execution prefix runner
  and its word-level mirror certifying `composeRoundEnvToSubEnv.choose`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto
open _root_.Cslib.Crypto.Protocols.MPC.Composition Turing.MultiTapeTM
open scoped NNReal

namespace Detail

/-- Unfold `PartyEncoding.encAll` as `encPi encBits` of the per-party encoded words. -/
theorem encAll_eq_encPi {Desc : Type} {m : ℕ} {Val : ℕ → Desc → Fin m → Type}
    (e : PartyEncoding Desc m Val) (n : ℕ) (d : Desc) (x : (i : Fin m) → Val n d i) :
    e.encAll n d x = encPi (Index := Fin m) encBits fun i => e.enc i (e.rep n d i (x i)) := by
  simp only [PartyEncoding.encAll, Function.Embedding.coeFn_mk, encDPi_apply]

/-- Unfold `PartyEncoding.encCoalition` as `encPi encBits` of the coalition's encoded words. -/
theorem encCoalition_eq_encPi {Desc : Type} {m : ℕ} {Val : ℕ → Desc → Fin m → Type}
    (e : PartyEncoding Desc m Val) (n : ℕ) (d : Desc) (I : Finset (Fin m))
    (x : (i : I) → Val n d i.val) :
    e.encCoalition n d I x =
      encPi (Index := I) encBits fun i => e.enc i.val (e.rep n d i.val (x i)) := by
  simp only [PartyEncoding.encCoalition, Function.Embedding.coeFn_mk, encDPi_apply]

/-- `(Decoder.pi Decoder.bits).decode` recovers party `s`'s encoded word from
`PartyEncoding.encAll`. -/
theorem decodePi_bits_encAll {Desc : Type} {m : ℕ} {X : ℕ → Desc → Fin m → Type}
    (e : PartyEncoding Desc m X) (n : ℕ) (d : Desc) (x : (i : Fin m) → X n d i) (s : Fin m) :
    (Decoder.pi (Index := Fin m) Decoder.bits).decode (e.encAll n d x) s =
      e.enc s (e.rep n d s (x s)) := by
  rw [encAll_eq_encPi, (Decoder.pi Decoder.bits).decode_enc]

/-- `(Decoder.pi Decoder.bits).decode` recovers coalition party `s`'s encoded word from
`PartyEncoding.encCoalition`. -/
theorem decodePi_bits_encCoalition {Desc : Type} {m : ℕ} {X : ℕ → Desc → Fin m → Type}
    (e : PartyEncoding Desc m X) (n : ℕ) (d : Desc) (I : Finset (Fin m))
    (x : (i : I) → X n d i.val) (s : I) :
    (Decoder.pi (Index := I) Decoder.bits).decode (e.encCoalition n d I x) s =
      e.enc s.val (e.rep n d s.val (x s)) := by
  rw [encCoalition_eq_encPi, (Decoder.pi Decoder.bits).decode_enc]

/-- Total word-level extension of a strict-PPT program into `encBits`. -/
noncomputable def pptWordExt {α : Type} {enc : α ↪ List Bool}
    {f : α → ProbComp (List Bool)} (hf : IsPPTOn enc encBits f) :
    List Bool → ProbComp (List Bool) :=
  Classical.choose (hf.exists_extension ComputableInPolyTime.id' fun _ => rfl)

/-- `pptWordExt hf` is uniform strict PPT on raw bit words. -/
theorem isPPTOn_pptWordExt {α : Type} {enc : α ↪ List Bool}
    {f : α → ProbComp (List Bool)} (hf : IsPPTOn enc encBits f) :
    IsPPTOn encBits encBits (pptWordExt hf) :=
  (Classical.choose_spec (hf.exists_extension ComputableInPolyTime.id' fun _ => rfl)).1

/-- On encoded inputs `enc a`, `pptWordExt hf` has the exact distribution of `f a`. -/
theorem eval_pptWordExt {α : Type} {enc : α ↪ List Bool}
    {f : α → ProbComp (List Bool)} (hf : IsPPTOn enc encBits f) (a : α) :
    ProbComp.eval (pptWordExt hf (enc a)) = ProbComp.eval (f a) :=
  (Classical.choose_spec (hf.exists_extension ComputableInPolyTime.id' fun _ => rfl)).2 a

/-- Total word-level extension of a strict-PPT Boolean program. -/
noncomputable def pptBoolExt {α : Type} {enc : α ↪ List Bool} {f : α → ProbComp Bool}
    (hf : IsPPTOn enc encBool f) : List Bool → ProbComp Bool :=
  Classical.choose hf.exists_bool_extension

/-- `pptBoolExt hf` is uniform strict PPT on raw bit words. -/
theorem isPPTOn_pptBoolExt {α : Type} {enc : α ↪ List Bool} {f : α → ProbComp Bool}
    (hf : IsPPTOn enc encBool f) :
    IsPPTOn encBits encBool (pptBoolExt hf) :=
  (Classical.choose_spec hf.exists_bool_extension).1

/-- On encoded inputs `enc a`, `pptBoolExt hf` has the exact distribution of `f a`. -/
theorem eval_pptBoolExt {α : Type} {enc : α ↪ List Bool} {f : α → ProbComp Bool}
    (hf : IsPPTOn enc encBool f) (a : α) :
    ProbComp.eval (pptBoolExt hf (enc a)) = ProbComp.eval (f a) :=
  (Classical.choose_spec hf.exists_bool_extension).2 a

/-- Decoding a framed pair `encProd e₁ e₂ p` with `Decoder.pair Decoder.bits Decoder.bits` recovers
`(e₁ p.1, e₂ p.2)`. -/
private theorem decode_encProd_bits {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool)
    (p : α × β) :
    (Decoder.pair Decoder.bits Decoder.bits).decode (encProd e₁ e₂ p) = (e₁ p.1, e₂ p.2) := by
  simpa only [encProd_apply, encBits_apply] using
    (Decoder.pair Decoder.bits Decoder.bits).decode_enc (e₁ p.1, e₂ p.2)

/-- Total word-level extension of a deterministic polynomial-time function into `encBits`. -/
private noncomputable def detWordExt {α : Type} {enc : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) : List Bool → List Bool :=
  Classical.choose hf.exists_bits_extension

private theorem detWordExt_polyTime {α : Type} {enc : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (detWordExt hf) encBits encBits :=
  (Classical.choose_spec hf.exists_bits_extension).1

private theorem detWordExt_apply {α : Type} {enc : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) (a : α) :
    detWordExt hf (enc a) = f a :=
  (Classical.choose_spec hf.exists_bits_extension).2 a

private theorem detWordExt_param_apply {Desc : Type} {encDesc : Desc ↪ List Bool}
    {Val : ℕ → Desc → Type} {encVal : (n : ℕ) → (d : Desc) → Val n d ↪ List Bool}
    {f : ParamValue Desc Val → List Bool}
    (hf : ComputableInPolyTime f (encParamValue encDesc encVal) encBits)
    (n : ℕ) (d : Desc) (v : Val n d) :
    detWordExt hf (encProd encUnary (encProd encDesc encBits) (n, d, encVal n d v)) =
      f ⟨n, d, v⟩ :=
  detWordExt_apply hf ⟨n, d, v⟩

/-- Total decoder for `encSubViewWords`. -/
def decSubViewWords : Decoder encSubViewWords :=
  (Decoder.pair Decoder.bits (Decoder.pair Decoder.bits Decoder.bits)).map
    (fun (i, c, r) => ⟨i, c, r⟩)
    (fun s => (s.input, (s.coins, s.received)))
    (fun _ => rfl) fun _ => rfl

/-- `(Decoder.pi decSubViewWords).decode` recovers a corrupted slot's encoded view components from
`E.toEncoding.view.encCoalition`. -/
theorem decodePi_decSubViewWords_encCoalition {k : ℕ} {Sub : ProtocolFamily k}
    (E : SubProtocolEncoding Sub) (n : ℕ) (d : Sub.Desc) (J : Finset (Fin k))
    (v : (s : J) → PartyView (Sub.In n d) (Sub.Coins n d) (Sub.sc n d) s) (s : J) :
    (Decoder.pi (Index := J) decSubViewWords).decode (E.toEncoding.view.encCoalition n d J v) s =
      ⟨E.input.enc s (E.input.rep n d s (v s).input),
       E.coins.enc s (E.coins.rep n d s (v s).coins),
       E.received.enc s (E.received.rep n d s (v s).received)⟩ := by
  have hpi : E.toEncoding.view.encCoalition n d J v =
      encPi (Index := J) encSubViewWords fun t => E.toEncoding.view.rep n d t.val (v t) := by
    simp only [PartyEncoding.encCoalition, Function.Embedding.coeFn_mk, encDPi_apply,
      encPi_apply, encList_eq_encList_bits_map encSubViewWords, List.map_ofFn]
    rfl
  rw [hpi, (Decoder.pi decSubViewWords).decode_enc]
  rfl

end Detail

open Detail

namespace CompositionSystem

variable {m : ℕ} (S : CompositionSystem m)

/-! ### Word-level step transformers -/

noncomputable section WordMachinery

/-- Prepend one oracle round's subprotocol `(coins, received)` words (decoded from a coalition view
word `vWord`) onto each corrupted party's composed sub-view word `tailWord`. -/
def prependSubViewWord {k m : ℕ} (parties : Fin k ↪ Fin m) (I : Finset (Fin m))
    (vWord : List Bool) (tailWord : (i : I) → List Bool) (i : I) : List Bool :=
  let cr := match slotOf parties i.val with
    | none => ([], [])
    | some ⟨s, hs⟩ =>
      let w := (Decoder.pi (Index := subCoalition parties I) decSubViewWords).decode vWord
        ⟨s, mem_subCoalition.2 (hs.symm ▸ i.property)⟩
      (w.coins, w.received)
  encProd (encProd encBits encBits) encBits (cr, tailWord i)

/-- `prependSubViewWord` is computable in polynomial time. -/
theorem prependSubViewWord_polyTime {k m : ℕ} (parties : Fin k ↪ Fin m)
    (I : Finset (Fin m)) :
    ComputableInPolyTime
      (fun p : List Bool × ((i : I) → List Bool) => prependSubViewWord parties I p.1 p.2)
      (encProd encBits (encPi encBits)) (encPi encBits) := by
  refine ComputableInPolyTime.pi fun i => ?_
  have _ := (ComputableInPolyTime.pi_apply encBits i).comp
    (ComputableInPolyTime.snd encBits (encPi (Index := I) encBits))
  dsimp only [prependSubViewWord]
  cases hslot : slotOf parties i.val with
  | none => polytime
  | some s =>
    have hdec := (ComputableInPolyTime.pi_apply encSubViewWords
      (⟨s.val, mem_subCoalition.2 (s.property.symm ▸ i.property)⟩ :
        subCoalition parties I)).comp
      ((Decoder.pi (Index := subCoalition parties I) decSubViewWords).computableInPolyTime.comp
        (ComputableInPolyTime.fst encBits (encPi (Index := I) encBits)))
    have _ := encSubViewWords_coins_polyTime hdec
    have _ := encSubViewWords_received_polyTime hdec
    polytime

private theorem prependSubViewWord_eq {k m : ℕ} {Sub : ProtocolFamily k}
    (E : SubProtocolEncoding Sub) (n : ℕ) (d : Sub.Desc) (parties : Fin k ↪ Fin m)
    (I : Finset (Fin m))
    (v : (s : subCoalition parties I) → PartyView (Sub.In n d) (Sub.Coins n d) (Sub.sc n d) s)
    (tailWord : (i : I) → List Bool) (i : I) :
    prependSubViewWord parties I (E.toEncoding.view.encCoalition n d (subCoalition parties I) v)
        tailWord i =
      encProd (encProd encBits encBits) encBits
        ((encSlotTuple parties (fun s => ((E.coins.rep n d s).trans (E.coins.enc s))) i.val
            (pushTupleRestrict parties I (fun s => (v s).coins) i),
          encEmbeddedReceived parties (Sub.sc n d)
            (fun s => ((E.received.rep n d s).trans (E.received.enc s))) i.val
            (pushScheduleReceivedRestrict parties I (Sub.sc n d) (fun s => (v s).received) i)),
         tailWord i) := by
  rw [prependSubViewWord, encSlotTuple_apply, encEmbeddedReceived_apply]
  cases hslot : slotOf parties i.val with
  | none => rfl
  | some s =>
    rcases s with ⟨s, hs⟩
    rcases i with ⟨iVal, hi⟩
    dsimp only at hs ⊢
    subst hs
    rw [decodePi_decSubViewWords_encCoalition, pullScheduleReceived_pushScheduleReceivedRestrict]
    rfl

/-- Prepend one message round's word `msgWord` onto `r₀`'s composed sub-view word in `I`. -/
def prependMsgSubViewWord {m : ℕ} (r₀ : Fin m) (I : Finset (Fin m))
    (msgWord : List Bool) (tailWord : (i : I) → List Bool) (i : I) : List Bool :=
  encProd encBits encBits (if i.val = r₀ then msgWord else [], tailWord i)

/-- `prependMsgSubViewWord` is computable in polynomial time. -/
theorem prependMsgSubViewWord_polyTime {m : ℕ} (r₀ : Fin m) (I : Finset (Fin m)) :
    ComputableInPolyTime
      (fun p : List Bool × ((i : I) → List Bool) => prependMsgSubViewWord r₀ I p.1 p.2)
      (encProd encBits (encPi encBits)) (encPi encBits) := by
  refine ComputableInPolyTime.pi fun i => ?_
  have _ := (ComputableInPolyTime.pi_apply encBits i).comp
    (ComputableInPolyTime.snd encBits (encPi (Index := I) encBits))
  dsimp only [prependMsgSubViewWord]
  by_cases h : i.val = r₀ <;> simp only [h, ↓reduceIte] <;> polytime

/-- `prependMsgSubViewWord` on an encoded message matches `encRoundMessageReceived` on
`Round.deliverMessage`. -/
theorem prependMsgSubViewWord_eq {m : ℕ} {spec : MultiOracleSpec} {s₀ r₀ : Fin m}
    {Msg : Type} (encMsg : Msg ↪ List Bool) (I : Finset (Fin m)) (msg : Msg)
    (tailWord : (i : I) → List Bool) (i : I) :
    prependMsgSubViewWord r₀ I (encMsg msg) tailWord i =
      encProd encBits encBits
        (encRoundMessageReceived encMsg i.val (Round.deliverMessage (spec := spec) (sender := s₀)
          (receiver := r₀) msg i.val), tailWord i) := by
  dsimp only [prependMsgSubViewWord, encRoundMessageReceived, Round.deliverMessage]
  by_cases hi : i.val = r₀ <;> simp only [hi, ↓reduceIte, ↓reduceDIte] <;> rfl

/-- Deliver a message word `msgWord` to party `r₀` in the encoded state tuple `stWords`. -/
private def deliverMsgStateWord {m : ℕ} (r₀ : Fin m) (stWords : Fin m → List Bool)
    (msgWord : List Bool) (i : Fin m) : List Bool :=
  encProd encBits encBits (stWords i, if i = r₀ then msgWord else [])

private theorem deliverMsgStateWord_eq {m : ℕ} {spec : MultiOracleSpec} {s₀ r₀ : Fin m}
    {Msg : Type} {State : Fin m → Type} (encState : (i : Fin m) → State i ↪ List Bool)
    (encMsg : Msg ↪ List Bool) (st : (i : Fin m) → State i) (msg : Msg) :
    deliverMsgStateWord r₀ (fun i => encState i (st i)) (encMsg msg) =
      fun i => encProd (encState i) (encRoundMessageReceived encMsg i)
        (st i, Round.deliverMessage (spec := spec) (sender := s₀) (receiver := r₀) msg i) :=
  funext fun i => by
    dsimp only [deliverMsgStateWord, encRoundMessageReceived, Round.deliverMessage]
    by_cases hi : i = r₀ <;> simp only [hi, ↓reduceIte, ↓reduceDIte] <;> rfl

private theorem deliverMsgStateWord_polyTime {m : ℕ} (r₀ : Fin m) :
    ComputableInPolyTime
      (fun p : (Fin m → List Bool) × List Bool => deliverMsgStateWord r₀ p.1 p.2)
      (encProd (encPi encBits) encBits) (encPi encBits) := by
  refine ComputableInPolyTime.pi fun i => ?_
  have _ := (ComputableInPolyTime.pi_apply encBits i).comp
    (ComputableInPolyTime.fst (encPi (Index := Fin m) encBits) encBits)
  dsimp only [deliverMsgStateWord]
  by_cases h : i = r₀ <;> simp only [h, ↓reduceIte] <;> polytime

/-- Deliver an encoded oracle answer tuple `ansAllWord` to `parties` in `stWords`. -/
def deliverOracleStateWord {k m : ℕ} (parties : Fin k ↪ Fin m)
    (stWords : Fin m → List Bool) (ansAllWord : List Bool) (i : Fin m) : List Bool :=
  encProd encBits encBits (stWords i, match slotOf parties i with
    | none => []
    | some ⟨s, _⟩ => (Decoder.pi (Index := Fin k) Decoder.bits).decode ansAllWord s)

/-- `deliverOracleStateWord` is computable in polynomial time. -/
theorem deliverOracleStateWord_polyTime {k m : ℕ} (parties : Fin k ↪ Fin m) :
    ComputableInPolyTime
      (fun p : (Fin m → List Bool) × List Bool => deliverOracleStateWord parties p.1 p.2)
      (encProd (encPi encBits) encBits) (encPi encBits) := by
  refine ComputableInPolyTime.pi fun i => ?_
  have _ := (ComputableInPolyTime.pi_apply encBits i).comp
    (ComputableInPolyTime.fst (encPi (Index := Fin m) encBits) encBits)
  dsimp only [deliverOracleStateWord]
  cases hslot : slotOf parties i with
  | none => polytime
  | some s =>
    have _ := (ComputableInPolyTime.pi_apply encBits s.val).comp
      ((Decoder.pi (Index := Fin k) Decoder.bits).computableInPolyTime.comp
        (ComputableInPolyTime.snd (encPi (Index := Fin m) encBits) encBits))
    polytime

private theorem deliverOracleStateWord_eq {k m : ℕ} {Desc : Type}
    {Ans : ℕ → Desc → Fin k → Type} (aEnc : PartyEncoding Desc k Ans) (n : ℕ) (d : Desc)
    (parties : Fin k ↪ Fin m) (stWords : Fin m → List Bool) (ans : (s : Fin k) → Ans n d s)
    (i : Fin m) :
    deliverOracleStateWord parties stWords (aEnc.encAll n d ans) i =
      encProd encBits encBits (stWords i,
        encSlotTuple parties (fun s => ((aEnc.rep n d s).trans (aEnc.enc s))) i
          (Round.deliverOracle (spec := indexedOracleSpec Unit (fun _ => k)
            (fun _ _ _ _ => Unit) (fun n d _ => Ans n d) n d) (op := ()) parties ans i)) := by
  rw [deliverOracleStateWord, encSlotTuple_apply, encAll_eq_encPi,
    (Decoder.pi Decoder.bits).decode_enc]
  cases hslot : slotOf parties i with
  | none => rfl
  | some s => rcases s with ⟨s, hs⟩; rfl

/-- Extract the word-level simulator program for `(op, J)` from an optional subprotocol simulator
collection `S₂`; returns `fun _ => pure []` when `S₂ op J = none` or when the supplied simulator is
not uniform strict PPT for `E.subEncoding op`. -/
def subSimWord (E : S.Encoding)
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (op : S.Op) (J : Finset (Fin (S.arity op))) : List Bool → ProbComp (List Bool) :=
  match S₂ op J with
  | none => fun _ => pure []
  | some sim =>
    open Classical in
    if h : sim.IsPPT (E.subEncoding op) then
      pptWordExt (hf := (show IsPPTOn (encSimInput (E.subEncoding op)) encBits fun y =>
        (E.subEncoding op).view.encCoalition y.secParam y.desc J <$>
          sim y.secParam y.desc y.inputs y.outputs from
          (isPPTOn_iff_encoded.mp h).congr fun y => by
            simp only [ProbComp.eval_map, PMF.map_comp]; rfl))
    else fun _ => pure []

/-- `subSimWord` is uniform strict PPT on raw bit words for every optional simulator collection
`S₂`. -/
theorem isPPTOn_subSimWord (E : S.Encoding)
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (op : S.Op) (J : Finset (Fin (S.arity op))) :
    IsPPTOn encBits encBits (S.subSimWord E S₂ op J) := by
  classical
  dsimp only [subSimWord]
  cases hopt : S₂ op J with
  | none => exact (ComputableInPolyTime.const []).isPPTOn
  | some sim =>
    dsimp only
    split_ifs with h
    · exact isPPTOn_pptWordExt _
    · exact (ComputableInPolyTime.const []).isPPTOn

private theorem eval_subSimWord_of_isPPT (E : S.Encoding)
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (op : S.Op) (J : Finset (Fin (S.arity op))) (hsome : (S₂ op J).isSome)
    (h : ((S₂ op J).get hsome).IsPPT (E.subEncoding op))
    (n : ℕ) (d : S.Desc) (qJ : (s : J) → S.Query n d op s) (aJ : (s : J) → S.Answer n d op s) :
    ProbComp.eval (S.subSimWord E S₂ op J
        (encProd encUnary (encProd E.desc (encProd encBits encBits))
          (n, d, encPi encBits fun s => (E.query op).enc s.val ((E.query op).rep n d s.val (qJ s)),
            encPi encBits fun s => (E.answer op).enc s.val ((E.answer op).rep n d s.val (aJ s))))) =
      (ProbComp.eval ((S₂ op J).get hsome n d qJ aJ)).map
        ((E.subEncoding op).view.encCoalition n d J) := by
  classical
  obtain ⟨sim, hopt⟩ := Option.isSome_iff_exists.mp hsome
  rw [Option.get_of_eq_some _ hopt] at h ⊢
  dsimp only [subSimWord]
  rw [hopt]
  dsimp only
  rw [dite_eq_left h]
  have harg : encSimInput (E.subEncoding op) ⟨n, d, qJ, aJ⟩ =
      encProd encUnary (encProd E.desc (encProd encBits encBits))
        (n, d, encPi encBits fun s => (E.query op).enc s.val ((E.query op).rep n d s.val (qJ s)),
          encPi encBits fun s => (E.answer op).enc s.val ((E.answer op).rep n d s.val (aJ s))) := by
    simp only [encSimInput_apply, encSimInputFields, PartyEncoding.encCoalition,
      Function.Embedding.coeFn_mk, encDPi_apply]
  rw [← harg, eval_pptWordExt]
  exact ProbComp.eval_map _ _

/-- Every `(op, J)` occurring along `sc` for outer coalition `I` is supplied by `S₂` with a uniform
strict-PPT simulator for `E.subEncoding op`. -/
@[expose] def PartialSubSimIsPPT (E : S.Encoding) (I : Finset (Fin m))
    (sc : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer)
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J)) : Prop :=
  ∀ (j : ℕ) (hj : j < sc.oracleRounds),
    ∃ sim, S₂ (sc.nthOp j hj) (sc.nthSubCoalition I j hj) = some sim ∧
      sim.IsPPT (E.subEncoding (sc.nthOp j hj))

/-- Every occurring oracle round `(op, J)` under `PartialSubSimIsPPT` has `isSome` on `S₂`. -/
theorem PartialSubSimIsPPT.isSome {S : CompositionSystem m} {E : S.Encoding}
    {I : Finset (Fin m)} {sc : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer}
    {S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J)}
    (h : S.PartialSubSimIsPPT E I sc S₂) (j : ℕ) (hj : j < sc.oracleRounds) :
    (S₂ (sc.nthOp j hj) (sc.nthSubCoalition I j hj)).isSome := by
  rcases h j hj with ⟨_, hsim, _⟩
  simp only [hsim, Option.isSome_some]

private theorem PartialSubSimIsPPT.get_isPPT {S : CompositionSystem m} {E : S.Encoding}
    {I : Finset (Fin m)} {sc : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer}
    {S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J)}
    (h : S.PartialSubSimIsPPT E I sc S₂) (j : ℕ) (hj : j < sc.oracleRounds) :
    ((S₂ (sc.nthOp j hj) (sc.nthSubCoalition I j hj)).get (h.isSome j hj)).IsPPT
      (E.subEncoding (sc.nthOp j hj)) := by
  rcases h j hj with ⟨_, hsim, hSim⟩
  simpa only [hsim, Option.get_some] using hSim

/-- A total `SubSimulatorsIsPPT` collection lifts to `PartialSubSimIsPPT` via `some`. -/
theorem partialSubSimIsPPT_some (E : S.Encoding) (I : Finset (Fin m))
    {S₂ : S.SubSimulators} (hS₂ : S.SubSimulatorsIsPPT E I S₂) :
    S.PartialSubSimIsPPT E I S.sc₁ (fun op J => some (S₂ op J)) :=
  fun j hj => ⟨S₂ _ _, rfl, hS₂ j hj⟩

/-- Expand a simulated outer execution along `steps : Steps State (S.Out n d) (sc.atParam n d)`
invoking optional subprotocol simulators `S₂` only on `(op, J)` pairs occurring in `sc`. -/
@[expose] def expandSimStepsOpt (I : Finset (Fin m))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (n : ℕ) (d : S.Desc) :
    {sc : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer} →
    {State : Fin m → Type} →
    (∀ (j : ℕ) (hj : j < sc.oracleRounds),
      (S₂ (sc.nthOp j hj) (sc.nthSubCoalition I j hj)).isSome) →
    Steps State (S.Out n d) (sc.atParam n d) →
    ((i : I) → State i.val) → ((i : I) → (sc.atParam n d).Received i.val) →
    ProbComp ((i : I) → Schedule.SubCoins (fun op => S.Coins₂ op n d) (sc.atParam n d) i.val ×
      Schedule.Received (Schedule.compose (fun op => S.sc₂ op n d) (sc.atParam n d)) i.val)
  | .nil, _, _, .done _, _, _ => pure (fun _ => ((), ()))
  | .message _ _ _ rest, _, hSome, .message _ next, stI, recvI => do
    let tail ← expandSimStepsOpt I S₂ n d (sc := rest) hSome next
      (fun i => (stI i, (recvI i).1)) (fun i => (recvI i).2)
    return fun i => ((tail i).1, ((recvI i).1, (tail i).2))
  | .oracle op parties rest, _, hSome, .oracle query next, stI, recvI => do
    let J := subCoalition parties I
    let qJ : (s : J) → S.Query n d op s.val :=
      fun s => query s.val (stI ⟨parties s.val, mem_subCoalition.1 s.property⟩)
    let aJ : (s : J) → S.Answer n d op s.val :=
      fun s => (recvI ⟨parties s.val, mem_subCoalition.1 s.property⟩).1 s.val rfl
    let v_sub ← (S₂ op J).get (hSome 0 (Nat.zero_lt_succ _)) n d qJ aJ
    let tail ← expandSimStepsOpt I S₂ n d (sc := rest)
      (fun j hj => hSome (j + 1) (Nat.succ_lt_succ hj)) next
      (fun i => (stI i, (recvI i).1)) (fun i => (recvI i).2)
    return fun i =>
      ((pushTupleRestrict parties I (fun s => (v_sub s).coins) i, (tail i).1),
        Schedule.Received.append
          (pushScheduleReceivedRestrict parties I (S.sc₂ op n d) (fun s => (v_sub s).received) i)
          (tail i).2)

/-- On a total simulator collection lifted via `some`, `expandSimStepsOpt` agrees with
`expandSimSteps`. -/
theorem expandSimStepsOpt_some {sc : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer}
    {State : Fin m → Type} (I : Finset (Fin m)) (S₂ : S.SubSimulators)
    (n : ℕ) (d : S.Desc) (steps : Steps State (S.Out n d) (sc.atParam n d))
    (stI : (i : I) → State i.val) (recvI : (i : I) → (sc.atParam n d).Received i.val) :
    S.expandSimStepsOpt I (fun op J => some (S₂ op J)) n d (fun _ _ => rfl) steps stI recvI =
      expandSimSteps (fun op J => S₂ op J n d) I steps stI recvI := by
  induction sc generalizing State with
  | nil => cases steps; rfl
  | message _ _ _ _ ih =>
    cases steps with
    | message _ next => simp only [expandSimStepsOpt, expandSimSteps, ih]
  | oracle _ _ _ ih =>
    cases steps with
    | oracle _ next => simp only [expandSimStepsOpt, expandSimSteps, Option.get_some, ih]

/-- Running `steps.evalWith W₁` and then expanding with `expandSimStepsOpt` equals `kernelRun`
against any kernel `μ` agreeing with `idealJoint` on occurring rounds. -/
theorem evalWith_bind_expandSimStepsOpt_eq_kernelRun
    {sc : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer} {State : Fin m → Type}
    {n : ℕ} {d : S.Desc}
    (W₁ : MultiOracleWorld (indexedOracleSpec S.Op S.arity S.Query S.Answer n d))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (I : Finset (Fin m))
    (hSome : ∀ (j : ℕ) (hj : j < sc.oracleRounds),
      (S₂ (sc.nthOp j hj) (sc.nthSubCoalition I j hj)).isSome)
    (μ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      ((s : Fin (S.arity op)) → S.Query n d op s) →
      PMF (((s : J) → PartyView (S.Query n d op) (S.Coins₂ op n d) (S.sc₂ op n d) s) ×
        ((s : Fin (S.arity op)) → S.Answer n d op s)))
    (hμ : ∀ (j : ℕ) (hj : j < sc.oracleRounds)
        (q : (s : Fin (S.arity (sc.nthOp j hj))) → S.Query n d (sc.nthOp j hj) s),
      μ (sc.nthOp j hj) (sc.nthSubCoalition I j hj) q =
        ProbComp.eval (idealJoint (W₁ (sc.nthOp j hj)) (sc.nthSubCoalition I j hj)
          ((S₂ (sc.nthOp j hj) (sc.nthSubCoalition I j hj)).get (hSome j hj) n d) q))
    (steps : Steps State (S.Out n d) (sc.atParam n d)) (st : (i : Fin m) → State i) :
    ((steps.evalWith W₁ st).bind fun recv₁ =>
      (ProbComp.eval (S.expandSimStepsOpt I S₂ n d hSome steps (I.restrict st)
        (I.restrict recv₁))).map fun sub => (sub, fun i => steps.outputAt i (st i) (recv₁ i))) =
    kernelRun μ I steps st := by
  induction sc generalizing State with
  | nil =>
    cases steps with
    | done =>
      simp only [expandSimStepsOpt, Steps.evalWith_done, Steps.outputAt, kernelRun, pmf_norm]
  | message _ _ _ _ ih =>
    cases steps with
    | message _ next =>
      rw [kernelRun, ← ih hSome hμ]
      simp only [expandSimStepsOpt, Steps.evalWith_message, Steps.outputAt, Finset.restrict_def,
        pmf_norm]
      rfl
  | oracle op parties _ ih =>
    cases steps with
    | oracle query next =>
      rw [kernelRun, hμ 0 (Nat.zero_lt_succ _)]
      simp only [← ih (fun j hj => hSome (j + 1) (Nat.succ_lt_succ hj))
        (fun j hj => hμ (j + 1) (Nat.succ_lt_succ hj)),
        expandSimStepsOpt, Steps.evalWith_oracle, idealJoint, Finset.restrict_def,
        Steps.outputAt, pmf_norm]
      refine congrArg (ProbComp.eval (W₁ op fun s => query s (st (parties s)))).bind
        (funext fun ans => ?_)
      rw [PMF.bind_comm]
      exact congrArg (ProbComp.eval _).bind (funext fun _ => rfl)

/-- Word-level ideal sub-functionality program for `op`. -/
def idealFuncWord (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (hComp : S.ComponentsPPT E W₂ f₂) (op : S.Op) : List Bool → ProbComp (List Bool) :=
  pptWordExt (hComp.idealFunc op)

/-- `idealFuncWord` is uniform strict PPT on raw bit words. -/
theorem isPPTOn_idealFuncWord (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (hComp : S.ComponentsPPT E W₂ f₂) (op : S.Op) :
    IsPPTOn encBits encBits (S.idealFuncWord E W₂ f₂ hComp op) :=
  isPPTOn_pptWordExt (hComp.idealFunc op)

private theorem encParamValue_query_eq (E : S.Encoding) (op : S.Op) (n : ℕ) (d : S.Desc)
    (q : (s : Fin (S.arity op)) → S.Query n d op s) :
    encParamValue E.desc (fun n d => (E.query op).encAll n d) ⟨n, d, q⟩ =
      encProd encUnary (encProd E.desc encBits)
        (n, d, encPi encBits fun s => (E.query op).enc s ((E.query op).rep n d s (q s))) := by
  simp only [encParamValue_apply, PartyEncoding.encAll, Function.Embedding.coeFn_mk, encDPi_apply]

private theorem eval_idealFuncWord (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (hComp : S.ComponentsPPT E W₂ f₂) (op : S.Op)
    (n : ℕ) (d : S.Desc) (q : (s : Fin (S.arity op)) → S.Query n d op s) :
    ProbComp.eval (S.idealFuncWord E W₂ f₂ hComp op
        (encProd encUnary (encProd E.desc encBits)
          (n, d, encPi encBits fun s => (E.query op).enc s ((E.query op).rep n d s (q s))))) =
      (ProbComp.eval (f₂ op n d q)).map ((E.answer op).encAll n d) := by
  rw [idealFuncWord, ← S.encParamValue_query_eq E op n d q, eval_pptWordExt]
  exact ProbComp.eval_map _ _

/-- Word-level real joint subprotocol program for `op`, returning the decoded pair
`(vUnivWord, ansAllWord) : List Bool × List Bool`. -/
def subRealWord (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (hComp : S.ComponentsPPT E W₂ f₂) (op : S.Op) : List Bool → ProbComp (List Bool × List Bool) :=
  fun w => (Decoder.pair Decoder.bits Decoder.bits).decode <$>
    pptWordExt (isPPTOn_iff_encoded.mp (hComp.subReal op)) w

/-- `subRealWord` is uniform strict PPT from `encBits` to `encProd encBits encBits`. -/
theorem isPPTOn_subRealWord (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (hComp : S.ComponentsPPT E W₂ f₂) (op : S.Op) :
    IsPPTOn encBits (encProd encBits encBits) (S.subRealWord E W₂ f₂ hComp op) :=
  (isPPTOn_pptWordExt _).map (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime

private theorem eval_subRealWord (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (hComp : S.ComponentsPPT E W₂ f₂) (op : S.Op)
    (n : ℕ) (d : S.Desc) (q : (s : Fin (S.arity op)) → S.Query n d op s) :
    ProbComp.eval (S.subRealWord E W₂ f₂ hComp op
        (encProd encUnary (encProd E.desc encBits)
          (n, d, encPi encBits fun s => (E.query op).enc s ((E.query op).rep n d s (q s))))) =
      (ProbComp.eval ((S.sub op n d).realJointProg (W₂ n d) Finset.univ q)).map
        (fun r => ((E.subEncoding op).view.encCoalition n d Finset.univ r.1,
          (E.answer op).encAll n d r.2)) := by
  rw [subRealWord, ProbComp.eval_map, ← S.encParamValue_query_eq E op n d q, eval_pptWordExt]
  simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def,
    (Decoder.pair Decoder.bits Decoder.bits).decode_enc]

/-! #### Word-level simulator expansion (`expandSimWord`) -/

/-- Word-level input record for `expandSimWord`. -/
structure ExpandSimInput (Desc : Type) {m : ℕ} (I : Finset (Fin m)) where
  /-- Security parameter, encoded in unary. -/
  secParam : ℕ
  /-- Public parameters. -/
  desc : Desc
  /-- Encoded states of corrupted parties in `I`. -/
  stI : (i : I) → List Bool
  /-- Encoded outer received transcripts of corrupted parties in `I`. -/
  recvI : (i : I) → List Bool

/-- Structural encoding for `ExpandSimInput`. -/
enc_structure encExpandSimInput (Desc : Type) (encDesc : Desc ↪ List Bool)
    (I : Finset (Fin m)) : ExpandSimInput Desc I where
  secParam : encUnary, desc : encDesc,
  stI : (encPi (Index := I) encBits), recvI : (encPi (Index := I) encBits)

/-- Word-level simulator expansion along `OuterStepsPPT`, corresponding to `expandSimSteps`. -/
def expandSimWord {Desc Op : Type} {arity : Op → ℕ}
    {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}
    {encDesc : Desc ↪ List Bool}
    {qEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Query n d op)}
    {aEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Answer n d op)}
    {Out : ℕ → Desc → Fin m → Type} {outEnc : PartyEncoding Desc m Out}
    (I : Finset (Fin m))
    (simW : (op : Op) → (J : Finset (Fin (arity op))) → List Bool → ProbComp (List Bool)) :
    {sc : ScheduleFamily m Desc Op arity Query Answer} →
    {State : ℕ → Desc → Fin m → Type} →
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool} →
    {steps : (n : ℕ) → (d : Desc) → Steps (State n d) (Out n d) (sc.atParam n d)} →
    OuterStepsPPT encDesc qEnc aEnc outEnc sc State encState steps →
    ExpandSimInput Desc I → ProbComp ((i : I) → List Bool)
  | .nil, _, _, _, .done _ _, _ => pure (fun _ => encProd encUnit encUnit ((), ()))
  | .message _ _ _ _, _, _, _, .message _ _ _ next, inp => do
    let dec := (Decoder.pair Decoder.bits Decoder.bits).decode
    let nextStI := fun i : I => encProd encBits encBits (inp.stI i, (dec (inp.recvI i)).1)
    let restRecv := fun i : I => (dec (inp.recvI i)).2
    let tail ← expandSimWord I simW next ⟨inp.secParam, inp.desc, nextStI, restRecv⟩
    return fun i : I => encProd encBits encBits ((dec (inp.recvI i)).1, tail i)
  | .oracle op parties _, _, _, _, .oracle _ hquery next, inp => do
    let dec := (Decoder.pair Decoder.bits Decoder.bits).decode
    let J := subCoalition parties I
    let qJ : J → List Bool := fun s =>
      detWordExt (hquery s.val) (encProd encUnary (encProd encDesc encBits)
        (inp.secParam, inp.desc, inp.stI ⟨parties s.val, mem_subCoalition.1 s.property⟩))
    let aJ : J → List Bool := fun s =>
      (dec (inp.recvI ⟨parties s.val, mem_subCoalition.1 s.property⟩)).1
    let vWord ← simW op J (encProd encUnary (encProd encDesc (encProd encBits encBits))
      (inp.secParam, inp.desc, encPi encBits qJ, encPi encBits aJ))
    let nextStI := fun i : I => encProd encBits encBits (inp.stI i, (dec (inp.recvI i)).1)
    let restRecv := fun i : I => (dec (inp.recvI i)).2
    let tail ← expandSimWord I simW next ⟨inp.secParam, inp.desc, nextStI, restRecv⟩
    return prependSubViewWord parties I vWord tail

private theorem expandSimNext_polyTime {Desc : Type} (encDesc : Desc ↪ List Bool)
    (I : Finset (Fin m)) :
    ComputableInPolyTime
      (fun inp : ExpandSimInput Desc I =>
        ExpandSimInput.mk inp.secParam inp.desc
          (fun i : I => encProd encBits encBits
            (inp.stI i, ((Decoder.pair Decoder.bits Decoder.bits).decode (inp.recvI i)).1))
          (fun i : I => ((Decoder.pair Decoder.bits Decoder.bits).decode (inp.recvI i)).2))
      (encExpandSimInput Desc encDesc I) (encExpandSimInput Desc encDesc I) := by
  have _ := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  have _ : ComputableInPolyTime
      (fun inp : ExpandSimInput Desc I => fun i : I => encProd encBits encBits
        (inp.stI i, ((Decoder.pair Decoder.bits Decoder.bits).decode (inp.recvI i)).1))
      (encExpandSimInput Desc encDesc I) (encPi encBits) :=
    ComputableInPolyTime.pi fun i => by
      have _ := (ComputableInPolyTime.pi_apply encBits i).comp
        (encExpandSimInput_stI_polyTime Desc encDesc I ComputableInPolyTime.id')
      have _ := (ComputableInPolyTime.pi_apply encBits i).comp
        (encExpandSimInput_recvI_polyTime Desc encDesc I ComputableInPolyTime.id')
      polytime
  have _ : ComputableInPolyTime
      (fun inp : ExpandSimInput Desc I => fun i : I =>
        ((Decoder.pair Decoder.bits Decoder.bits).decode (inp.recvI i)).2)
      (encExpandSimInput Desc encDesc I) (encPi encBits) :=
    ComputableInPolyTime.pi fun i => by
      have _ := (ComputableInPolyTime.pi_apply encBits i).comp
        (encExpandSimInput_recvI_polyTime Desc encDesc I ComputableInPolyTime.id')
      polytime
  polytime

/-- `expandSimWord` is uniform strict PPT whenever every simulator word program `simW op J` is
uniform strict PPT. -/
theorem isPPTOn_expandSimWord {Desc Op : Type} {arity : Op → ℕ}
    {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}
    {encDesc : Desc ↪ List Bool}
    {qEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Query n d op)}
    {aEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Answer n d op)}
    {Out : ℕ → Desc → Fin m → Type} {outEnc : PartyEncoding Desc m Out}
    (I : Finset (Fin m))
    (simW : (op : Op) → (J : Finset (Fin (arity op))) → List Bool → ProbComp (List Bool))
    (hsimW : ∀ op J, IsPPTOn encBits encBits (simW op J))
    {sc : ScheduleFamily m Desc Op arity Query Answer}
    {State : ℕ → Desc → Fin m → Type}
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool}
    {steps : (n : ℕ) → (d : Desc) → Steps (State n d) (Out n d) (sc.atParam n d)}
    (w : OuterStepsPPT encDesc qEnc aEnc outEnc sc State encState steps) :
    IsPPTOn (encExpandSimInput Desc encDesc I) (encPi encBits) (expandSimWord I simW w) := by
  have _ := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  have _ := expandSimNext_polyTime encDesc I
  induction w with
  | done _ _ =>
    change IsPPTOn (encExpandSimInput Desc encDesc I) (encPi encBits) fun _ =>
      pure (fun _ => encProd encUnit encUnit ((), ()))
    realize_ppt
  | @message _ _ _ _ _ _ _ _ _ _ next ih =>
    have _ : ComputableInPolyTime
        (fun q : ExpandSimInput Desc I × ((i : I) → List Bool) => fun i : I =>
          encProd encBits encBits
            (((Decoder.pair Decoder.bits Decoder.bits).decode (q.1.recvI i)).1, q.2 i))
        (encProd (encExpandSimInput Desc encDesc I) (encPi (Index := I) encBits))
        (encPi (Index := I) encBits) :=
      ComputableInPolyTime.pi fun i => by
        have _ := (ComputableInPolyTime.pi_apply encBits i).comp
          (encExpandSimInput_recvI_polyTime Desc encDesc I
            (ComputableInPolyTime.fst (encExpandSimInput Desc encDesc I)
              (encPi (Index := I) encBits)))
        have _ := (ComputableInPolyTime.pi_apply encBits i).comp
          (ComputableInPolyTime.snd (encExpandSimInput Desc encDesc I)
            (encPi (Index := I) encBits))
        polytime
    change IsPPTOn (encExpandSimInput Desc encDesc I) (encPi (Index := I) encBits) fun inp => do
      let tail ← expandSimWord I simW next _
      return fun i : I => encProd encBits encBits
        (((Decoder.pair Decoder.bits Decoder.bits).decode (inp.recvI i)).1, tail i)
    realize_ppt
  | @oracle op parties _ _ _ _ _ hquery next ih =>
    have _ : ComputableInPolyTime
        (fun inp : ExpandSimInput Desc I => fun s : subCoalition parties I =>
          detWordExt (hquery s.val) (encProd encUnary (encProd encDesc encBits)
            (inp.secParam, inp.desc, inp.stI ⟨parties s.val, mem_subCoalition.1 s.property⟩)))
        (encExpandSimInput Desc encDesc I) (encPi encBits) :=
      ComputableInPolyTime.pi fun s => by
        have _ := detWordExt_polyTime (hquery s.val)
        have _ := (ComputableInPolyTime.pi_apply encBits
          ⟨parties s.val, mem_subCoalition.1 s.property⟩).comp
          (encExpandSimInput_stI_polyTime Desc encDesc I ComputableInPolyTime.id')
        polytime
    have _ : ComputableInPolyTime
        (fun inp : ExpandSimInput Desc I => fun s : subCoalition parties I =>
          ((Decoder.pair Decoder.bits Decoder.bits).decode
            (inp.recvI ⟨parties s.val, mem_subCoalition.1 s.property⟩)).1)
        (encExpandSimInput Desc encDesc I) (encPi encBits) :=
      ComputableInPolyTime.pi fun s => by
        have _ := (ComputableInPolyTime.pi_apply encBits
          ⟨parties s.val, mem_subCoalition.1 s.property⟩).comp
          (encExpandSimInput_recvI_polyTime Desc encDesc I ComputableInPolyTime.id')
        polytime
    have _ := hsimW op (subCoalition parties I)
    have _ := prependSubViewWord_polyTime parties I
    change IsPPTOn (encExpandSimInput Desc encDesc I) (encPi encBits) fun inp => do
      let vWord ← simW op (subCoalition parties I) _
      let tail ← expandSimWord I simW next _
      return prependSubViewWord parties I vWord tail
    realize_ppt

/-- `prependSubViewWord` on an encoded subprotocol coalition view and encoded continuation
sub-views equals `encComposedSubView` at an `.oracle` round. -/
theorem prependSubViewWord_oracle_eq (E : S.Encoding) (op : S.Op)
    (parties : Fin (S.arity op) ↪ Fin m) (I : Finset (Fin m))
    {rest : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer}
    {State : ℕ → S.Desc → Fin m → Type}
    {encState : (n : ℕ) → (d : S.Desc) → (i : Fin m) → State n d i ↪ List Bool}
    {query : (n : ℕ) → (d : S.Desc) → (s : Fin (S.arity op)) →
      State n d (parties s) → S.Query n d op s}
    {hquery : ∀ s, ComputableInPolyTime
      (fun p : ParamValue S.Desc (fun n d => State n d (parties s)) =>
        (E.query op).enc s ((E.query op).rep p.secParam p.desc s (query p.secParam p.desc s p.val)))
      (encParamValue E.desc (fun n d => encState n d (parties s))) encBits}
    {nextSteps : (n : ℕ) → (d : S.Desc) → Steps (fun i => State n d i ×
      (Round.oracle (spec := indexedOracleSpec S.Op S.arity S.Query S.Answer n d)
        op parties).Received i)
      (S.Out n d) (rest.atParam n d)}
    (next : OuterStepsPPT E.desc E.query E.answer E.output rest _ _ nextSteps)
    (n : ℕ) (d : S.Desc)
    (v_sub : (s : subCoalition parties I) →
      PartyView (S.Query n d op) (S.Coins₂ op n d) (S.sc₂ op n d) s.val)
    (tail : (i : I) → Schedule.SubCoins (fun op => S.Coins₂ op n d) (rest.atParam n d) i.val ×
      (Schedule.compose (fun op => S.sc₂ op n d) (rest.atParam n d)).Received i.val) :
    prependSubViewWord parties I ((E.subEncoding op).view.encCoalition n d (subCoalition parties I)
        v_sub)
      (fun j => next.encComposedSubView S.sc₂ S.Coins₂ E.coins₂ E.received₂ n d j.val (tail j)) =
      fun i => (OuterStepsPPT.oracle query hquery next).encComposedSubView S.sc₂ S.Coins₂
        E.coins₂ E.received₂ n d i.val
        ((pushTupleRestrict parties I (fun s => (v_sub s).coins) i, (tail i).1),
         (pushScheduleReceivedRestrict parties I (S.sc₂ op n d)
           (fun s => (v_sub s).received) i).append (tail i).2) :=
  funext fun i => (prependSubViewWord_eq (E.subProtocolEncoding op) n d parties I v_sub _ i).trans
    (OuterStepsPPT.encComposedSubView_oracle ..).symm

/-- `deliverOracleStateWord` on encoded states and an encoded answer tuple produces the next-round
product state encoding for `Round.deliverOracle`. -/
theorem deliverOracleStateWord_eq' (E : S.Encoding) (op : S.Op)
    (parties : Fin (S.arity op) ↪ Fin m) {State : Fin m → Type}
    (encState : (i : Fin m) → State i ↪ List Bool) (n : ℕ) (d : S.Desc)
    (st : (i : Fin m) → State i) (ans : (s : Fin (S.arity op)) → S.Answer n d op s) :
    deliverOracleStateWord parties (fun i => encState i (st i)) ((E.answer op).encAll n d ans) =
      fun i => encProd (encState i)
        (encSlotTuple parties (fun s => ((E.answer op).rep n d s).trans ((E.answer op).enc s)) i)
        (st i, Round.deliverOracle
          (spec := indexedOracleSpec S.Op S.arity S.Query S.Answer n d) (op := op)
          parties ans i) :=
  funext fun i => deliverOracleStateWord_eq (E.answer op) n d parties _ ans i

/-- Exact distribution equality between `expandSimWord` and encoded `expandSimStepsOpt` whenever
`S₂` satisfies `PartialSubSimIsPPT`. -/
theorem eval_expandSimWord_eq (E : S.Encoding) (I : Finset (Fin m))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    {sc : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer}
    {State : ℕ → S.Desc → Fin m → Type}
    {encState : (n : ℕ) → (d : S.Desc) → (i : Fin m) → State n d i ↪ List Bool}
    {steps : (n : ℕ) → (d : S.Desc) → Steps (State n d) (S.Out n d) (sc.atParam n d)}
    (w : OuterStepsPPT E.desc E.query E.answer E.output sc State encState steps)
    (hSub : S.PartialSubSimIsPPT E I sc S₂)
    (n : ℕ) (d : S.Desc) (stI : (i : I) → State n d i.val)
    (recvI : (i : I) → (sc.atParam n d).Received i.val) :
    ProbComp.eval (expandSimWord I (S.subSimWord E S₂) w
        ⟨n, d, fun i => encState n d i.val (stI i),
          fun i => w.encOuterReceived n d i.val (recvI i)⟩) =
      (ProbComp.eval (S.expandSimStepsOpt I S₂ n d hSub.isSome (steps n d) stI recvI)).map
        (fun res i =>
          w.encComposedSubView S.sc₂ S.Coins₂ E.coins₂ E.received₂ n d i.val (res i)) := by
  induction w with
  | done _ _ =>
    simp only [expandSimWord, expandSimStepsOpt, OuterStepsPPT.encComposedSubView, pmf_norm]
  | @message s₀ r₀ Msg rest State encState encMsg send _ _ next ih =>
    have hdec (i : I) := decode_encProd_bits (encRoundMessageReceived (encMsg n d) i.val)
      (next.encOuterReceived n d i.val) (recvI i)
    have hst : (fun i : I => encProd encBits encBits
        (encState n d i.val (stI i), encRoundMessageReceived (encMsg n d) i.val (recvI i).1)) =
        fun i : I => encProd (encState n d i.val) (encRoundMessageReceived (encMsg n d) i.val)
          (stI i, (recvI i).1) := rfl
    simp only [expandSimWord, expandSimStepsOpt, OuterStepsPPT.encOuterReceived, hdec, hst,
      pmf_norm]
    rw [ih hSub (fun i => (stI i, (recvI i).1)) (fun i => (recvI i).2)]
    simp only [pmf_norm]; rfl
  | @oracle op parties rest State encState query _ hquery next ih =>
    have hdec (i : I) := decode_encProd_bits
      (encSlotTuple parties (fun s => ((E.answer op).rep n d s).trans ((E.answer op).enc s)) i.val)
      (next.encOuterReceived n d i.val) (recvI i)
    have hqJ (s : subCoalition parties I) :
        detWordExt (hquery s.val) (encProd encUnary (encProd E.desc encBits)
          (n, d, encState n d (parties s.val)
            (stI ⟨parties s.val, mem_subCoalition.1 s.property⟩))) =
        (E.query op).enc s.val ((E.query op).rep n d s.val
          (query n d s.val (stI ⟨parties s.val, mem_subCoalition.1 s.property⟩))) :=
      detWordExt_apply (hquery s.val) ⟨n, d, _⟩
    have haJ (s : subCoalition parties I) :
        ((Decoder.pair Decoder.bits Decoder.bits).decode
          (encProd (encSlotTuple parties
            (fun t => ((E.answer op).rep n d t).trans ((E.answer op).enc t)) (parties s.val))
            (next.encOuterReceived n d (parties s.val))
            (recvI ⟨parties s.val, mem_subCoalition.1 s.property⟩))).1 =
        (E.answer op).enc s.val ((E.answer op).rep n d s.val
          ((recvI ⟨parties s.val, mem_subCoalition.1 s.property⟩).1 s.val rfl)) := by
      rw [hdec ⟨parties s.val, mem_subCoalition.1 s.property⟩, encSlotTuple_apply,
        slotOf_eq_some parties rfl]
      rfl
    have hst : (fun i : I => encProd encBits encBits (encState n d i.val (stI i),
        encSlotTuple parties (fun s => ((E.answer op).rep n d s).trans ((E.answer op).enc s))
          i.val (recvI i).1)) =
        fun i : I => encProd (encState n d i.val)
          (encSlotTuple parties (fun s => ((E.answer op).rep n d s).trans ((E.answer op).enc s))
            i.val) (stI i, (recvI i).1) := rfl
    simp only [expandSimWord, expandSimStepsOpt, OuterStepsPPT.encOuterReceived, hdec, hqJ, haJ,
      hst, S.eval_subSimWord_of_isPPT E S₂ op (subCoalition parties I)
        (hSub.isSome 0 (Nat.zero_lt_succ _)) (hSub.get_isPPT 0 (Nat.zero_lt_succ _)), pmf_norm]
    refine congrArg (PMF.bind _) (funext fun v_sub => ?_)
    rw [ih (fun j hj => hSub (j + 1) (Nat.succ_lt_succ hj))
      (fun i => (stI i, (recvI i).1)) (fun i => (recvI i).2)]
    simp only [pmf_norm]
    refine congrArg (PMF.bind _) (funext fun tail =>
      congrArg PMF.pure (S.prependSubViewWord_oracle_eq E op parties I next n d v_sub tail))

/-! #### Word-level ideal kernel suffix (`kernelSuffixWord`) -/

/-- Word-level input record for `kernelSuffixWord` and `choosePrefixWord`. -/
structure KernelSuffixInput (Desc : Type) (m : ℕ) where
  /-- Security parameter, encoded in unary. -/
  secParam : ℕ
  /-- Public parameters. -/
  desc : Desc
  /-- Encoded states of all `m` outer parties. -/
  st : Fin m → List Bool

/-- Word-level output record for `kernelSuffixWord`. -/
structure KernelSuffixResult {m : ℕ} (I : Finset (Fin m)) where
  /-- Encoded composed sub-views of corrupted parties in `I`. -/
  subViews : (i : I) → List Bool
  /-- Encoded outputs of all `m` outer parties. -/
  outputs : Fin m → List Bool

/-- Structural encoding for `KernelSuffixInput`. -/
enc_structure encKernelSuffixInput (Desc : Type) (encDesc : Desc ↪ List Bool) :
    KernelSuffixInput Desc m where
  secParam : encUnary, desc : encDesc, st : (encPi (Index := Fin m) encBits)

/-- Structural encoding for `KernelSuffixResult`. -/
enc_structure encKernelSuffixResult (I : Finset (Fin m)) : KernelSuffixResult I where
  subViews : (encPi (Index := I) encBits), outputs : (encPi (Index := Fin m) encBits)

/-- Word-level ideal execution along `OuterStepsPPT`, corresponding to `kernelProg` on ideal
functionalities `f₂` and simulators `S₂`. -/
def kernelSuffixWord {Desc Op : Type} {arity : Op → ℕ}
    {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}
    {encDesc : Desc ↪ List Bool}
    {qEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Query n d op)}
    {aEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Answer n d op)}
    {Out : ℕ → Desc → Fin m → Type} {outEnc : PartyEncoding Desc m Out}
    (I : Finset (Fin m))
    (funcW : (op : Op) → List Bool → ProbComp (List Bool))
    (simW : (op : Op) → (J : Finset (Fin (arity op))) → List Bool → ProbComp (List Bool)) :
    {sc : ScheduleFamily m Desc Op arity Query Answer} →
    {State : ℕ → Desc → Fin m → Type} →
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool} →
    {steps : (n : ℕ) → (d : Desc) → Steps (State n d) (Out n d) (sc.atParam n d)} →
    OuterStepsPPT encDesc qEnc aEnc outEnc sc State encState steps →
    KernelSuffixInput Desc m → ProbComp (KernelSuffixResult I)
  | .nil, _, _, _, .done _ houtput, inp =>
    pure ⟨fun _ => encProd encUnit encUnit ((), ()),
      fun i => detWordExt (houtput i)
        (encProd encUnary (encProd encDesc encBits) (inp.secParam, inp.desc, inp.st i))⟩
  | .message s₀ r₀ _ _, _, _, _, .message _ _ hsend next, inp => do
    let msgWord := detWordExt hsend
      (encProd encUnary (encProd encDesc encBits) (inp.secParam, inp.desc, inp.st s₀))
    let res ← kernelSuffixWord I funcW simW next
      ⟨inp.secParam, inp.desc, deliverMsgStateWord r₀ inp.st msgWord⟩
    return ⟨prependMsgSubViewWord r₀ I msgWord res.subViews, res.outputs⟩
  | .oracle op parties _, _, _, _, .oracle _ hquery next, inp => do
    let qWords : Fin (arity op) → List Bool := fun s =>
      detWordExt (hquery s)
        (encProd encUnary (encProd encDesc encBits) (inp.secParam, inp.desc, inp.st (parties s)))
    let ansAll ← funcW op
      (encProd encUnary (encProd encDesc encBits) (inp.secParam, inp.desc, encPi encBits qWords))
    let J := subCoalition parties I
    let vWord ← simW op J (encProd encUnary (encProd encDesc (encProd encBits encBits))
      (inp.secParam, inp.desc, encPi encBits (fun s : J => qWords s.val),
        encPi encBits (fun s : J =>
          (Decoder.pi (Index := Fin (arity op)) Decoder.bits).decode ansAll s.val)))
    let res ← kernelSuffixWord I funcW simW next
      ⟨inp.secParam, inp.desc, deliverOracleStateWord parties inp.st ansAll⟩
    return ⟨prependSubViewWord parties I vWord res.subViews, res.outputs⟩

private theorem kernelQueryWords_polyTime {Desc : Type} {encDesc : Desc ↪ List Bool}
    {m : ℕ} {Index : Type} [Fintype Index] (parties : Index → Fin m)
    {State : ℕ → Desc → Fin m → Type}
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool}
    {f : (s : Index) → ParamValue Desc (fun n d => State n d (parties s)) → List Bool}
    (hf : ∀ s, ComputableInPolyTime (f s)
      (encParamValue encDesc fun n d => encState n d (parties s)) encBits) :
    ComputableInPolyTime (fun inp : KernelSuffixInput Desc m => fun s : Index =>
        detWordExt (hf s) (encProd encUnary (encProd encDesc encBits)
          (inp.secParam, inp.desc, inp.st (parties s))))
      (encKernelSuffixInput Desc encDesc) (encPi encBits) :=
  ComputableInPolyTime.pi fun s => by
    have _ := detWordExt_polyTime (hf s)
    have _ := (ComputableInPolyTime.pi_apply encBits (parties s)).comp
      (encKernelSuffixInput_st_polyTime Desc encDesc ComputableInPolyTime.id')
    polytime

/-- `kernelSuffixWord` is uniform strict PPT whenever `funcW` and `simW` are uniform strict PPT. -/
theorem isPPTOn_kernelSuffixWord {Desc Op : Type} {arity : Op → ℕ}
    {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}
    {encDesc : Desc ↪ List Bool}
    {qEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Query n d op)}
    {aEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Answer n d op)}
    {Out : ℕ → Desc → Fin m → Type} {outEnc : PartyEncoding Desc m Out}
    (I : Finset (Fin m))
    (funcW : (op : Op) → List Bool → ProbComp (List Bool))
    (simW : (op : Op) → (J : Finset (Fin (arity op))) → List Bool → ProbComp (List Bool))
    (hfuncW : ∀ op, IsPPTOn encBits encBits (funcW op))
    (hsimW : ∀ op J, IsPPTOn encBits encBits (simW op J))
    {sc : ScheduleFamily m Desc Op arity Query Answer}
    {State : ℕ → Desc → Fin m → Type}
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool}
    {steps : (n : ℕ) → (d : Desc) → Steps (State n d) (Out n d) (sc.atParam n d)}
    (w : OuterStepsPPT encDesc qEnc aEnc outEnc sc State encState steps) :
    IsPPTOn (encKernelSuffixInput Desc encDesc) (encKernelSuffixResult I)
      (kernelSuffixWord I funcW simW w) := by
  induction w with
  | done _ houtput =>
    have _ := kernelQueryWords_polyTime (fun i : Fin m => i) houtput
    change IsPPTOn (encKernelSuffixInput Desc encDesc) (encKernelSuffixResult I) fun _ =>
      pure ⟨_, _⟩
    realize_ppt
  | @message s₀ r₀ _ _ _ _ _ _ _ hsend next ih =>
    have _ := detWordExt_polyTime hsend
    have _ := (ComputableInPolyTime.pi_apply encBits s₀).comp
      (encKernelSuffixInput_st_polyTime Desc encDesc .id')
    have _ := deliverMsgStateWord_polyTime r₀
    have _ := prependMsgSubViewWord_polyTime r₀ I
    change IsPPTOn (encKernelSuffixInput Desc encDesc) (encKernelSuffixResult I) fun _ => do
      let res ← kernelSuffixWord I funcW simW next _
      return ⟨prependMsgSubViewWord r₀ I _ res.subViews, res.outputs⟩
    realize_ppt
  | @oracle op parties _ _ _ _ _ hquery next ih =>
    have _ := kernelQueryWords_polyTime parties hquery
    have _ : ComputableInPolyTime
        (fun q : KernelSuffixInput Desc m × List Bool => fun s : subCoalition parties I =>
          detWordExt (hquery s.val) (encProd encUnary (encProd encDesc encBits)
            (q.1.secParam, q.1.desc, q.1.st (parties s.val))))
        (encProd (encKernelSuffixInput Desc encDesc) encBits) (encPi encBits) :=
      (kernelQueryWords_polyTime (fun s : subCoalition parties I => parties s.val)
        (fun s => hquery s.val)).comp (.fst (encKernelSuffixInput Desc encDesc) encBits)
    have _ : ComputableInPolyTime
        (fun q : KernelSuffixInput Desc m × List Bool => fun s : subCoalition parties I =>
          (Decoder.pi (Index := Fin (arity op)) Decoder.bits).decode q.2 s.val)
        (encProd (encKernelSuffixInput Desc encDesc) encBits) (encPi encBits) :=
      ComputableInPolyTime.pi fun s => (ComputableInPolyTime.pi_apply encBits s.val).comp
        ((Decoder.pi (Index := Fin (arity op)) Decoder.bits).computableInPolyTime.comp
          (.snd _ encBits))
    have _ := hfuncW op
    have _ := hsimW op (subCoalition parties I)
    have _ := deliverOracleStateWord_polyTime parties
    have _ := prependSubViewWord_polyTime parties I
    change IsPPTOn (encKernelSuffixInput Desc encDesc) (encKernelSuffixResult I) fun _ => do
      let _ ← funcW op _
      let vWord ← simW op (subCoalition parties I) _
      let res ← kernelSuffixWord I funcW simW next _
      return ⟨prependSubViewWord parties I vWord res.subViews, res.outputs⟩
    realize_ppt

/-- Exact distribution equality between `kernelSuffixWord` and encoded `kernelRun` against any
kernel `μ` agreeing with `idealJoint` on occurring rounds. -/
theorem eval_kernelSuffixWord_eq (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (I : Finset (Fin m)) (hComp : S.ComponentsPPT E W₂ f₂)
    {sc : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer}
    {State : ℕ → S.Desc → Fin m → Type}
    {encState : (n : ℕ) → (d : S.Desc) → (i : Fin m) → State n d i ↪ List Bool}
    {steps : (n : ℕ) → (d : S.Desc) → Steps (State n d) (S.Out n d) (sc.atParam n d)}
    (w : OuterStepsPPT E.desc E.query E.answer E.output sc State encState steps)
    (hSub : S.PartialSubSimIsPPT E I sc S₂) (n : ℕ) (d : S.Desc)
    (μ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      ((s : Fin (S.arity op)) → S.Query n d op s) →
      PMF (((s : J) → PartyView (S.Query n d op) (S.Coins₂ op n d) (S.sc₂ op n d) s) ×
        ((s : Fin (S.arity op)) → S.Answer n d op s)))
    (hμ : ∀ (j : ℕ) (hj : j < sc.oracleRounds)
        (q : (s : Fin (S.arity (sc.nthOp j hj))) → S.Query n d (sc.nthOp j hj) s),
      μ (sc.nthOp j hj) (sc.nthSubCoalition I j hj) q =
        ProbComp.eval (idealJoint (f₂ (sc.nthOp j hj) n d) (sc.nthSubCoalition I j hj)
          ((S₂ (sc.nthOp j hj) (sc.nthSubCoalition I j hj)).get (hSub.isSome j hj) n d) q))
    (st : (i : Fin m) → State n d i) :
    ProbComp.eval (kernelSuffixWord I (S.idealFuncWord E W₂ f₂ hComp)
        (S.subSimWord E S₂) w ⟨n, d, fun i => encState n d i (st i)⟩) =
      (kernelRun μ I (steps n d) st).map (fun res =>
        ⟨fun i => w.encComposedSubView S.sc₂ S.Coins₂ E.coins₂ E.received₂ n d i.val (res.1 i),
         fun i => E.output.enc i (E.output.rep n d i (res.2 i))⟩) := by
  induction w with
  | done _ houtput =>
    simp only [kernelSuffixWord, kernelRun, OuterStepsPPT.encComposedSubView, pmf_norm]
    exact congrArg PMF.pure (congrArg (KernelSuffixResult.mk _)
      (funext fun i => detWordExt_apply (houtput i) ⟨n, d, st i⟩))
  | @message s₀ r₀ Msg rest State encState encMsg send _ hsend next ih =>
    have hst := deliverMsgStateWord_eq
      (spec := indexedOracleSpec S.Op S.arity S.Query S.Answer n d) (s₀ := s₀) (r₀ := r₀)
      (encState n d) (encMsg n d) st (send n d (st s₀))
    simp only [kernelSuffixWord, kernelRun, detWordExt_param_apply hsend, hst, pmf_norm,
      ih hSub hμ]
    refine congrArg (PMF.bind _) (funext fun res => congrArg PMF.pure
      (congrArg (KernelSuffixResult.mk · _) (funext fun i => ?_)))
    rw [OuterStepsPPT.encComposedSubView_message]
    exact prependMsgSubViewWord_eq (encMsg n d) I (send n d (st s₀)) _ i
  | @oracle op parties rest State encState query _ hquery next ih =>
    let q (s : Fin (S.arity op)) := query n d s (st (parties s))
    have hq (s : Fin (S.arity op)) := detWordExt_param_apply (hquery s) n d (st (parties s))
    simp only [kernelSuffixWord, kernelRun, hμ 0 (Nat.zero_lt_succ _), idealJoint, hq, pmf_norm]
    rw [S.eval_idealFuncWord E W₂ f₂ hComp op n d q]
    simp only [pmf_norm]
    refine congrArg (PMF.bind _) (funext fun ans => ?_)
    simp only [decodePi_bits_encAll]
    rw [S.eval_subSimWord_of_isPPT E S₂ op (subCoalition parties I)
      (hSub.isSome 0 (Nat.zero_lt_succ _)) (hSub.get_isPPT 0 (Nat.zero_lt_succ _))
      n d (fun s => q s.val) (fun s => ans s.val)]
    simp only [pmf_norm]
    refine congrArg (PMF.bind _) (funext fun v_sub => ?_)
    rw [S.deliverOracleStateWord_eq' E op parties (encState n d) n d st ans,
      ih (fun j hj => hSub (j + 1) (Nat.succ_lt_succ hj))
        (fun j hj => hμ (j + 1) (Nat.succ_lt_succ hj))]
    simp only [pmf_norm]
    exact congrArg (PMF.bind _) (funext fun res => congrArg PMF.pure
      (congrArg (KernelSuffixResult.mk · _)
        (S.prependSubViewWord_oracle_eq E op parties I next n d v_sub res.1)))

/-! #### Word-level real-execution prefix (`choosePrefix`, `choosePrefixWord`) -/

/-- Restrict a full `Finset.univ`-indexed word table to a sub-coalition `J`. -/
private def restrictWordTable {k : ℕ} (J : Finset (Fin k)) (w : List Bool) : List Bool :=
  encPi encBits fun s : J =>
    (Decoder.pi (Index := (Finset.univ : Finset (Fin k))) Decoder.bits).decode w
      ⟨s.val, Finset.mem_univ _⟩

private theorem restrictWordTable_polyTime {k : ℕ} (J : Finset (Fin k)) :
    ComputableInPolyTime (restrictWordTable J) encBits encBits := by
  have hpi : ComputableInPolyTime (fun w : List Bool => fun s : J =>
      (Decoder.pi (Index := (Finset.univ : Finset (Fin k))) Decoder.bits).decode w
        ⟨s.val, Finset.mem_univ _⟩)
      encBits (encPi encBits) :=
    ComputableInPolyTime.pi fun s =>
      (ComputableInPolyTime.pi_apply encBits
        (⟨s.val, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin k)))).comp
        (Decoder.pi (Index := (Finset.univ : Finset (Fin k))) Decoder.bits).computableInPolyTime
  exact hpi.encoding_comp

/-- Result of running the first `j` oracle rounds of `S.outer` on real subprotocol executions. -/
structure PrefixResult (S : CompositionSystem m) (op : S.Op) (n : ℕ) (d : S.Desc) where
  /-- Typed query tuple for the `j`-th oracle round. -/
  query : (s : Fin (S.arity op)) → S.Query n d op s
  /-- Encoded party states immediately before the `j`-th oracle round. -/
  stWords : Fin m → List Bool
  /-- Encoded prefix transcript of earlier messages and real subprotocol views. -/
  prefWord : List Bool

/-- Run the first `j` oracle rounds of `S.outer` using real subprotocol executions `realJointProg`,
returning the `j`-th oracle round's typed query tuple alongside encoded states and prefix word. -/
@[expose] def choosePrefix (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d)) (I : Finset (Fin m)) :
    {sc : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer} →
    {State : ℕ → S.Desc → Fin m → Type} →
    {encState : (n : ℕ) → (d : S.Desc) → (i : Fin m) → State n d i ↪ List Bool} →
    {steps : (n : ℕ) → (d : S.Desc) → Steps (State n d) (S.Out n d) (sc.atParam n d)} →
    OuterStepsPPT E.desc E.query E.answer E.output sc State encState steps →
    (j : ℕ) → (hj : j < sc.oracleRounds) → (n : ℕ) → (d : S.Desc) →
    ((i : Fin m) → State n d i) → ProbComp (PrefixResult S (sc.nthOp j hj) n d)
  | .nil, _, _, _, .done _ _, _, hj, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | .message s₀ _ _ _, _, _, _, .message encMsg send _ next, j, hj, n, d, st => do
    let msg := send n d (st s₀)
    let res ← choosePrefix E W₂ I next j hj n d (fun i => (st i, Round.deliverMessage msg i))
    return ⟨res.query, res.stWords, encProd encBits encBits (encMsg n d msg, res.prefWord)⟩
  | .oracle _ parties _, _, encState, _, .oracle query _ _, 0, _, n, d, st =>
    pure ⟨fun s => query n d s (st (parties s)), fun i => encState n d i (st i), []⟩
  | .oracle op parties _, _, _, _, .oracle query _ next, j + 1, hj, n, d, st => do
    let q : (s : Fin (S.arity op)) → S.Query n d op s := fun s => query n d s (st (parties s))
    let r ← (S.sub op n d).realJointProg (W₂ n d) Finset.univ q
    let vJWord := (E.subEncoding op).view.encCoalition n d (subCoalition parties I)
      (fun s => r.1 ⟨s.val, Finset.mem_univ _⟩)
    let res ← choosePrefix E W₂ I next j (Nat.lt_of_succ_lt_succ hj) n d
      (fun i => (st i, Round.deliverOracle
        (spec := indexedOracleSpec S.Op S.arity S.Query S.Answer n d) (op := op) parties r.2 i))
    return ⟨res.query, res.stWords, encProd encBits encBits (vJWord, res.prefWord)⟩

/-- Word-level output record for `choosePrefixWord`. -/
structure PrefixWordResult (m : ℕ) where
  /-- Encoded query tuple word for the `j`-th oracle round. -/
  queryWord : List Bool
  /-- Encoded party states immediately before the `j`-th oracle round. -/
  stWords : Fin m → List Bool
  /-- Encoded prefix transcript of earlier messages and real subprotocol views. -/
  prefWord : List Bool

/-- Structural encoding for `PrefixWordResult`. -/
enc_structure encPrefixWordResult : PrefixWordResult m where
  queryWord : encBits, stWords : (encPi (Index := Fin m) encBits), prefWord : encBits

/-- Word-level mirror of `choosePrefix`, certifying `choose` in `composeRoundEnvToSubEnv`. -/
def choosePrefixWord {Desc Op : Type} {arity : Op → ℕ}
    {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}
    {encDesc : Desc ↪ List Bool}
    {qEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Query n d op)}
    {aEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Answer n d op)}
    {Out : ℕ → Desc → Fin m → Type} {outEnc : PartyEncoding Desc m Out}
    (I : Finset (Fin m))
    (subW : (op : Op) → List Bool → ProbComp (List Bool × List Bool)) :
    {sc : ScheduleFamily m Desc Op arity Query Answer} →
    {State : ℕ → Desc → Fin m → Type} →
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool} →
    {steps : (n : ℕ) → (d : Desc) → Steps (State n d) (Out n d) (sc.atParam n d)} →
    OuterStepsPPT encDesc qEnc aEnc outEnc sc State encState steps →
    (j : ℕ) → j < sc.oracleRounds → KernelSuffixInput Desc m → ProbComp (PrefixWordResult m)
  | .nil, _, _, _, .done _ _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | .message s₀ r₀ _ _, _, _, _, .message _ _ hsend next, j, hj, inp => do
    let msgWord := detWordExt hsend
      (encProd encUnary (encProd encDesc encBits) (inp.secParam, inp.desc, inp.st s₀))
    let res ← choosePrefixWord I subW next j hj
      ⟨inp.secParam, inp.desc, deliverMsgStateWord r₀ inp.st msgWord⟩
    return ⟨res.queryWord, res.stWords, encProd encBits encBits (msgWord, res.prefWord)⟩
  | .oracle op parties _, _, _, _, .oracle _ hquery _, 0, _, inp =>
    pure ⟨encPi encBits fun s : Fin (arity op) => detWordExt (hquery s)
        (encProd encUnary (encProd encDesc encBits) (inp.secParam, inp.desc, inp.st (parties s))),
      inp.st, []⟩
  | .oracle op parties _, _, _, _, .oracle _ hquery next, j + 1, hj, inp => do
    let qWords : Fin (arity op) → List Bool := fun s => detWordExt (hquery s)
      (encProd encUnary (encProd encDesc encBits) (inp.secParam, inp.desc, inp.st (parties s)))
    let r ← subW op
      (encProd encUnary (encProd encDesc encBits) (inp.secParam, inp.desc, encPi encBits qWords))
    let vJWord := restrictWordTable (subCoalition parties I) r.1
    let res ← choosePrefixWord I subW next j (Nat.lt_of_succ_lt_succ hj)
      ⟨inp.secParam, inp.desc, deliverOracleStateWord parties inp.st r.2⟩
    return ⟨res.queryWord, res.stWords, encProd encBits encBits (vJWord, res.prefWord)⟩

/-- `choosePrefixWord` is uniform strict PPT whenever `subW` is uniform strict PPT. -/
theorem isPPTOn_choosePrefixWord {Desc Op : Type} {arity : Op → ℕ}
    {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}
    {encDesc : Desc ↪ List Bool}
    {qEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Query n d op)}
    {aEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Answer n d op)}
    {Out : ℕ → Desc → Fin m → Type} {outEnc : PartyEncoding Desc m Out}
    (I : Finset (Fin m))
    (subW : (op : Op) → List Bool → ProbComp (List Bool × List Bool))
    (hsubW : ∀ op, IsPPTOn encBits (encProd encBits encBits) (subW op))
    {sc : ScheduleFamily m Desc Op arity Query Answer}
    {State : ℕ → Desc → Fin m → Type}
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool}
    {steps : (n : ℕ) → (d : Desc) → Steps (State n d) (Out n d) (sc.atParam n d)}
    (w : OuterStepsPPT encDesc qEnc aEnc outEnc sc State encState steps)
    (j : ℕ) (hj : j < sc.oracleRounds) :
    IsPPTOn (encKernelSuffixInput Desc encDesc) encPrefixWordResult
      (choosePrefixWord I subW w j hj) := by
  induction w generalizing j with
  | done _ _ => exact absurd hj (Nat.not_lt_zero _)
  | @message s₀ r₀ _ _ _ _ _ _ _ hsend next ih =>
    have _ := detWordExt_polyTime hsend
    have _ := (ComputableInPolyTime.pi_apply encBits s₀).comp
      (encKernelSuffixInput_st_polyTime Desc encDesc .id')
    have _ := deliverMsgStateWord_polyTime r₀
    have _ := ih j hj
    change IsPPTOn (encKernelSuffixInput Desc encDesc) encPrefixWordResult fun _ => do
      let res ← choosePrefixWord I subW next j hj _
      return ⟨res.queryWord, res.stWords, encProd encBits encBits (_, res.prefWord)⟩
    realize_ppt
  | @oracle op parties _ _ _ _ _ hquery next ih =>
    have _ := kernelQueryWords_polyTime parties hquery
    cases j with
    | zero =>
      change IsPPTOn (encKernelSuffixInput Desc encDesc) encPrefixWordResult fun inp =>
        pure ⟨encPi encBits _, inp.st, []⟩
      realize_ppt
    | succ j =>
      have _ := hsubW op
      have _ := deliverOracleStateWord_polyTime parties
      have _ := restrictWordTable_polyTime (subCoalition parties I)
      have _ := ih j (Nat.lt_of_succ_lt_succ hj)
      change IsPPTOn (encKernelSuffixInput Desc encDesc) encPrefixWordResult fun _ => do
        let r ← subW op _
        let res ← choosePrefixWord I subW next j (Nat.lt_of_succ_lt_succ hj) _
        return ⟨res.queryWord, res.stWords,
          encProd encBits encBits (restrictWordTable (subCoalition parties I) r.1, res.prefWord)⟩
      realize_ppt

/-- Exact distribution equality between `choosePrefixWord` on `subRealWord` and encoded
`choosePrefix`. -/
theorem eval_choosePrefixWord_eq (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (hComp : S.ComponentsPPT E W₂ f₂) (I : Finset (Fin m))
    {sc : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer}
    {State : ℕ → S.Desc → Fin m → Type}
    {encState : (n : ℕ) → (d : S.Desc) → (i : Fin m) → State n d i ↪ List Bool}
    {steps : (n : ℕ) → (d : S.Desc) → Steps (State n d) (S.Out n d) (sc.atParam n d)}
    (w : OuterStepsPPT E.desc E.query E.answer E.output sc State encState steps)
    (j : ℕ) (hj : j < sc.oracleRounds) (n : ℕ) (d : S.Desc)
    (st : (i : Fin m) → State n d i) :
    ProbComp.eval (choosePrefixWord I (S.subRealWord E W₂ f₂ hComp) w j hj
        ⟨n, d, fun i => encState n d i (st i)⟩) =
      (ProbComp.eval (S.choosePrefix E W₂ I w j hj n d st)).map
        (fun r => ⟨(E.query (sc.nthOp j hj)).encAll n d r.query, r.stWords, r.prefWord⟩) := by
  induction w generalizing j with
  | done _ _ => exact absurd hj (Nat.not_lt_zero _)
  | @message s₀ r₀ Msg rest State encState encMsg send _ hsend next ih =>
    have hst := deliverMsgStateWord_eq
      (spec := indexedOracleSpec S.Op S.arity S.Query S.Answer n d) (s₀ := s₀) (r₀ := r₀)
      (encState n d) (encMsg n d) st (send n d (st s₀))
    simp only [choosePrefixWord, choosePrefix, detWordExt_param_apply hsend, hst, pmf_norm, ih j hj]
  | @oracle op parties rest State encState query _ hquery next ih =>
    let q (s : Fin (S.arity op)) := query n d s (st (parties s))
    have hq (s : Fin (S.arity op)) := detWordExt_param_apply (hquery s) n d (st (parties s))
    cases j with
    | zero =>
      simp only [choosePrefixWord, choosePrefix, hq, pmf_norm, ScheduleFamily.nthOp,
        PartyEncoding.encAll]
      rfl
    | succ j =>
      simp only [choosePrefixWord, choosePrefix, hq, pmf_norm]
      rw [S.eval_subRealWord E W₂ f₂ hComp op n d q]
      simp only [pmf_norm]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      have hvJ : restrictWordTable (subCoalition parties I)
            ((E.subEncoding op).view.encCoalition n d Finset.univ r.1) =
          (E.subEncoding op).view.encCoalition n d (subCoalition parties I)
            (fun s => r.1 ⟨s.val, Finset.mem_univ _⟩) := by
        simp only [restrictWordTable, PartyEncoding.encCoalition, Function.Embedding.coeFn_mk,
          encDPi_apply, (Decoder.pi Decoder.bits).decode_enc]
      rw [hvJ, S.deliverOracleStateWord_eq' E op parties (encState n d) n d st r.2,
        ih j (Nat.lt_of_succ_lt_succ hj)]
      simp only [pmf_norm]

end WordMachinery

end CompositionSystem

end Cslib.Crypto.Protocols.MPC
