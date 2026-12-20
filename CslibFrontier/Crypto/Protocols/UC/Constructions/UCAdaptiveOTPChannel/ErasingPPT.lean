/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingDDH
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingFlags
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT DDH Reduction Certification for the Erasing Adaptive DH-OTP Channel

Provides total polynomial-time word ports (`bhNetPort`, `bhAdaptiveNetPort`,
`bhAdaptivePartyInterface`, `bhDummyInterface`) for the adaptive dummy-adversary execution
interface `BHDummySpec` of `UCAdaptiveOTPChannel`, certifies both `bhDDHDistinguisher` and
`bhDDHDistinguisherSampled` as uniform strict-PPT DDH distinguishers (`isPPT_bhDDHDistinguisher`,
`isPPT_bhDDHDistinguisherSampled`), derives the asymptotic `Computational.Close` DDH hybrid hop
between `bhOTPChannel` and `bhMidMachine ... true` (`close_bhReal_bhMid_true_of_ddh`), and
certifies the concrete `8`-call zero-padding environment `bhZeroPadEnv` as uniform strict oracle
PPT (`isOraclePPTOn_bhZeroPadEnv`, #5293, #8377).

## Model boundary

Every result here holds in this library's pull-based, snapshot adaptive UC word model (original
library construction, not an ITM UC theorem [Canetti2020] and not a full `fsmtGroupAdaptive`
emulation theorem). `bhDDHMachine` is completely deterministic (no group-exponent sampling), so the
reduction incurs zero statistical slack and preserves group-element word length bounds
(`F.elemLenBound desc`) across all reachable states. Certifying `bhOTPChannel` itself or
`bhOTPSim` as strict PPT and proving full realization of `fsmtGroupAdaptive` remain open under
#8377.

## Main definitions

* `Cslib.Crypto.Protocols.UC.bhNetPort`: total polynomial-time word port for `BHNetQ` / `BHNetR`.
* `Cslib.Crypto.Protocols.UC.bhAdaptiveNetPort`: total polynomial-time word port for
  `AdaptiveNetQ 2 SmtInput BHNetQ` / `AdaptiveNetR (List Bool) BHNetR BHView`.
* `Cslib.Crypto.Protocols.UC.bhAdaptivePartyInterface`: two-channel `WordInterface` for
  `adaptivePartySpec 2 SmtInput (List Bool)` (party activations via `smtParty`, status via
  2-bit `Finset (Fin 2)` words).
* `Cslib.Crypto.Protocols.UC.bhDummyInterface`: combined three-channel `WordInterface BHDummySpec`.

## Main results

* `Cslib.Crypto.Protocols.UC.isPPT_bhDDHDistinguisher`: `bhDDHDistinguisher F C₀ Z z` is uniform
  strict PPT for every initial corruption schedule `C₀` whose non-emptiness predicate
  `fun κ => decide (C₀ κ ≠ ∅)` is computable in polynomial time, every uniform strict oracle-PPT
  adaptive environment `Z` over `bhDummyInterface`, and every fixed auxiliary word `z`.
* `Cslib.Crypto.Protocols.UC.isPPT_bhDDHDistinguisherSampled`: `bhDDHDistinguisherSampled F C₀ Z
  draw` is uniform strict PPT under the same condition on `C₀` when `draw` is a uniform strict-PPT
  auxiliary-input sampler.
* `Cslib.Crypto.Protocols.UC.close_bhReal_bhMid_true_of_ddh`: asymptotic `Computational.Close` DDH
  hybrid hop between real erasing `bhOTPChannel F d` (with `adaptiveDummyAdversary C₀`) and
  `bhMidMachine F (d κ) (C₀ κ) true` under `PrimeOrderGroupFamily.DDH`, for every initial
  corruption schedule `C₀` (no computability hypothesis on `C₀`).
* `Cslib.Crypto.Protocols.UC.isOraclePPTOn_bhZeroPadEnv`: the concrete `8`-call zero-padding
  environment `bhZeroPadEnv F d` is uniform strict oracle PPT over `bhDummyInterface` whenever
  `fun κ => F.encode (d κ) 0` is computable in polynomial time.

## References

* [D. Beaver, S. Haber, *Cryptographic Protocols Provably Secure Against Dynamic
  Adversaries*][BeaverHaber1992], EUROCRYPT '92, LNCS 658, pp. 307–323, 1993: erasing DH-OTP
  protocol design.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5 (Attack Game 10.6, Definition 10.8, DDH).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: adaptive UC context (not claimed
  equivalent to this pull-based word model).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Total word ports and `WordInterface BHDummySpec` -/

/-- Total polynomial-time word port for the three authenticated slots `BHNetQ` / `BHNetR`. -/
@[expose] def bhNetPort : WordPort BHNetQ BHNetR :=
  WordPort.ofEquiv
    (port_equiv% (BHNetQ ≃ (Unit ⊕ Unit ⊕ Unit) ⊕ (List Bool ⊕ List Bool ⊕ List Bool))
      | .leakA <=> .inl (.inl ())
      | .leakB <=> .inl (.inr (.inl ()))
      | .leakC <=> .inl (.inr (.inr ()))
      | .deliverA w <=> .inr (.inl w)
      | .deliverB w <=> .inr (.inr (.inl w))
      | .deliverC w <=> .inr (.inr (.inr w)))
    (Decoder.sum (Decoder.unit.sum (Decoder.unit.sum .unit))
      (Decoder.bits.sum (Decoder.bits.sum .bits)))
    (port_equiv% (BHNetR ≃ Option (Option (List Bool)))
      | .ack <=> none
      | .leak o <=> some o)
    (.option (.option .bits))

/-- Total polynomial-time word port for the adaptive routed network interface
`AdaptiveNetQ 2 SmtInput BHNetQ` / `AdaptiveNetR (List Bool) BHNetR BHView`. -/
@[expose] def bhAdaptiveNetPort :
    WordPort (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView) :=
  let viewDec :=
    (Decoder.sum (Decoder.option .nat |>.pair ((Decoder.option .bits).pair .bool))
      ((Decoder.option .bits).pair (.option .bits))).mapEquiv
      (port_equiv% (BHView ≃
          (Option ℕ × Option (List Bool) × Bool) ⊕ (Option (List Bool) × Option (List Bool)))
        | .sender e m s <=> .inl (e, m, s)
        | .receiver k d <=> .inr (k, d))
  let reportDec :=
    (viewDec.pair (.option viewDec.list)).mapEquiv
      (port_equiv% (CorruptionReport BHView ≃ BHView × Option (List BHView))
        | ⟨cur, hist⟩ <=> (cur, hist))
  WordPort.ofEquiv
    (port_equiv% (AdaptiveNetQ 2 SmtInput BHNetQ ≃ (Fin 2 × SmtInput) ⊕ Fin 2 ⊕ BHNetQ)
      | .party i x <=> .inl (i, x)
      | .corrupt i <=> .inr (.inl i)
      | .net q <=> .inr (.inr q))
    (smtParty.queryDecoder.sum ((WordPort.finDecoder 2).sum bhNetPort.queryDecoder))
    (port_equiv% (AdaptiveNetR (List Bool) BHNetR BHView ≃
        Option (List Bool) ⊕ Option (CorruptionReport BHView) ⊕ BHNetR)
      | .party o <=> .inl o
      | .corrupt r <=> .inr (.inl r)
      | .net r <=> .inr (.inr r))
    (smtParty.replyDecoder.sum ((Decoder.option reportDec).sum bhNetPort.replyDecoder))

/-- Two-channel `WordInterface` for `adaptivePartySpec 2 SmtInput (List Bool)`:
channel `.inl ()` carries party activations via `smtParty`, and channel `.inr ()` carries
`.status` queries returning 2-bit `Finset (Fin 2)` encodings. -/
@[expose] def bhAdaptivePartyInterface : WordInterface (adaptivePartySpec 2 SmtInput (List Bool)) :=
  let finsetEquiv : Finset (Fin 2) ≃ Bool × Bool :=
    { toFun := fun s => (decide ((0 : Fin 2) ∈ s), decide ((1 : Fin 2) ∈ s))
      invFun := fun p => (if p.1 then {0} else ∅) ∪ (if p.2 then {1} else ∅)
      left_inv := fun s => by
        ext i
        fin_cases i <;> by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s <;>
          simp [h0, h1]
      right_inv := fun ⟨b₀, b₁⟩ => by cases b₀ <;> cases b₁ <;> decide }
  let finsetDec : Decoder (finsetEquiv.toEmbedding.trans (encProd encBool encBool)) :=
    (Decoder.bool.pair .bool).mapEquiv finsetEquiv
  { Channel := Unit ⊕ Unit
    channel := fun
      | .party _ _ => .inl ()
      | .status => .inr ()
    request := fun
      | .party i x => smtParty.query (i, x)
      | .status => []
    decodeQuery := fun
      | .inl (), w =>
        let p := smtParty.queryDecoder.decode w
        .party p.1 p.2
      | .inr (), _ => .status
    decodeQuery_request := fun
      | .party i x => by simp [smtParty.queryDecoder.decode_enc]
      | .status => rfl
    reply := fun
      | .party _ _ => smtParty.reply
      | .status => finsetEquiv.toEmbedding.trans (encProd encBool encBool)
    decodeReply := fun
      | .party _ _ => smtParty.replyDecoder.decode
      | .status => finsetDec.decode
    decodeReply_reply := fun
      | .party _ _, r => smtParty.replyDecoder.decode_enc r
      | .status, s => finsetDec.decode_enc s
    replyNormalize := fun c w => match c with
      | .inl () => smtParty.reply (smtParty.replyDecoder.decode w)
      | .inr () =>
        (finsetEquiv.toEmbedding.trans (encProd encBool encBool)) (finsetDec.decode w)
    reply_decodeReply := fun
      | .party _ _, _ => rfl
      | .status, _ => rfl
    computable_replyNormalize := by
      have _ := smtParty.replyDecoder.computableInPolyTime
      have _ := finsetDec.computableInPolyTime
      refine ComputableInPolyTime.finite_cases
        (input := encProd (encFinite (Unit ⊕ Unit)) encBits) (output := encBits)
        (tagEncoding := encFinite (Unit ⊕ Unit))
        (tag := Prod.fst) (branch := fun c p => match c with
          | .inl () => smtParty.reply (smtParty.replyDecoder.decode p.2)
          | .inr () => (finsetEquiv.toEmbedding.trans (encProd encBool encBool))
              (finsetDec.decode p.2))
        (.fst _ _) ?_
      rintro (⟨⟩ | ⟨⟩) <;> realize_ppt
    requestNormalize := fun c w => match c with
      | .inl () => smtParty.query (smtParty.queryDecoder.decode w)
      | .inr () => []
    request_decodeQuery := fun
      | .inl (), _ => ⟨rfl, rfl⟩
      | .inr (), _ => ⟨rfl, rfl⟩
    computable_requestNormalize := by
      have _ := smtParty.queryDecoder.computableInPolyTime
      refine ComputableInPolyTime.finite_cases
        (input := encProd (encFinite (Unit ⊕ Unit)) encBits) (output := encBits)
        (tagEncoding := encFinite (Unit ⊕ Unit))
        (tag := Prod.fst) (branch := fun c p => match c with
          | .inl () => smtParty.query (smtParty.queryDecoder.decode p.2)
          | .inr () => [])
        (.fst _ _) ?_
      rintro (⟨⟩ | ⟨⟩) <;> realize_ppt }

/-- Three-channel `WordInterface` for `BHDummySpec`, combining `bhAdaptivePartyInterface`
and `WordInterface.net bhAdaptiveNetPort`. -/
abbrev bhDummyInterface : WordInterface BHDummySpec :=
  WordInterface.sum bhAdaptivePartyInterface (WordInterface.net bhAdaptiveNetPort)

/-! ### State encoding, reachable word-length invariant, and word-level deterministic handler -/

noncomputable section

private enc_structure encBHDDHState : BHDDHState where
  aborted : encBool,
  pubA : (encSilentOption encBits),
  deliveredA : (encSilentOption encBits),
  pubB : (encSilentOption encBits),
  deliveredB : (encSilentOption encBits),
  pubC : (encSilentOption encBits),
  pendingMsg : (encSilentOption encBits),
  senderSent : encBool,
  recvActive : encBool,
  recvHasKey : encBool,
  delivered : (encSilentOption encBits),
  corrupted : (encFinite (Finset (Fin 2)))

private def bhReplyBound (F : PrimeOrderGroupFamily) (desc : F.Desc) : ℕ :=
  8 * F.elemLenBound desc + 32

private def bhStateBound (F : PrimeOrderGroupFamily) (desc : F.Desc) : ℕ :=
  16 * F.elemLenBound desc + 64

private def optWordBounded (B : ℕ) (o : Option (List Bool)) : Prop :=
  ∀ w, o = some w → w.length ≤ B

private theorem optWordBounded_none {B : ℕ} : optWordBounded B none :=
  fun _ h => by cases h

private structure BHDDHInv (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (st : BHDDHState) : Prop where
  pubA : optWordBounded (F.elemLenBound desc) st.pubA
  deliveredA : optWordBounded (F.elemLenBound desc) st.deliveredA
  pubB : optWordBounded (F.elemLenBound desc) st.pubB
  deliveredB : optWordBounded (F.elemLenBound desc) st.deliveredB
  pubC : optWordBounded (F.elemLenBound desc) st.pubC
  pendingMsg : optWordBounded (F.elemLenBound desc) st.pendingMsg
  delivered : optWordBounded (F.elemLenBound desc) st.delivered

private theorem length_encSilentOption_bits_le {B : ℕ} {o : Option (List Bool)}
    (ho : optWordBounded B o) : (encSilentOption encBits o).length ≤ B + 1 := by
  cases o with
  | none => simp
  | some w =>
    have hw := ho w rfl
    enc_len

private theorem length_encBHDDHState_le {F : PrimeOrderGroupFamily} {desc : F.Desc}
    {st : BHDDHState} (hI : BHDDHInv F desc st) :
    (encBHDDHState st).length ≤ bhStateBound F desc := by
  have hcor : (encFinite (Finset (Fin 2)) st.corrupted).length ≤ 4 :=
    (length_encFinite_lt st.corrupted).le.trans (by rw [Nat.card_eq_fintype_card]; decide)
  have h1 := length_encSilentOption_bits_le hI.pubA
  have h2 := length_encSilentOption_bits_le hI.deliveredA
  have h3 := length_encSilentOption_bits_le hI.pubB
  have h4 := length_encSilentOption_bits_le hI.deliveredB
  have h5 := length_encSilentOption_bits_le hI.pubC
  have h6 := length_encSilentOption_bits_le hI.pendingMsg
  have h7 := length_encSilentOption_bits_le hI.delivered
  enc_len [encBHDDHState_apply, encBHDDHStateFields, bhStateBound]

private theorem bhDDHInv_init (F : PrimeOrderGroupFamily) (desc : F.Desc) (ab : Bool) :
    BHDDHInv F desc { aborted := ab, corrupted := ∅ } :=
  ⟨optWordBounded_none, optWordBounded_none, optWordBounded_none, optWordBounded_none,
   optWordBounded_none, optWordBounded_none, optWordBounded_none⟩

private def bhDDHFinishWord (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (wK : List Bool)
    (st : BHDDHState) : BHDDHState :=
  if !st.senderSent && st.pubA.isSome && st.pendingMsg.isSome && st.deliveredB.isSome then
    let wM := st.pendingMsg.getD []
    if F.isElem (desc, wM) then
      { st with pendingMsg := none, senderSent := true, pubC := some (F.add (desc, wM, wK)) }
    else st
  else st

private theorem bhDDHFinishWord_eq (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (kElem : F.Carrier desc) (st : BHDDHState) :
    bhDDHFinishWord F desc (F.encode desc kElem) st = bhDDHFinish F desc kElem st := by
  dsimp only [bhDDHFinishWord, bhDDHFinish]
  cases st.senderSent <;> cases st.pubA <;> cases st.pendingMsg <;> cases st.deliveredB <;> try rfl
  rename_i wA wM wB
  simp only [Bool.not_false, Option.isSome_some, Bool.and_self, ↓reduceIte, Option.getD_some]
  cases h : F.isElem (desc, wM) with
  | false => simp [(F.decode_eq_none_iff).mpr ((F.isElem_eq_false_iff desc wM).mp h)]
  | true =>
    obtain ⟨m, _, henc⟩ := F.exists_decode_eq_some_of_isElem h
    simp [← henc, F.decode_encode, F.add_encode]

private theorem bhDDHInv_finish (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (kElem : F.Carrier desc) {st : BHDDHState} (hI : BHDDHInv F.toPrimeOrderGroupFamily desc st) :
    BHDDHInv F.toPrimeOrderGroupFamily desc (bhDDHFinish F desc kElem st) := by
  dsimp only [bhDDHFinish]
  split_ifs
  · cases hA : st.pubA <;> cases hM : st.pendingMsg <;> cases hB : st.deliveredB <;> try exact hI
    rename_i wA wM wB
    dsimp only
    cases F.decode desc wM with
    | none => exact hI
    | some _ =>
      dsimp only
      exact { hI with
        pubA := hA ▸ hI.pubA
        deliveredB := hB ▸ hI.deliveredB
        pubC := fun _ h => Option.some.inj h ▸ F.length_encode_le_elemLenBound desc _
        pendingMsg := optWordBounded_none }
  · exact hI

private def bhDDHPartyStepWord (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (wA wB wK : List Bool) (i : Fin 2) (x : SmtInput) (st : BHDDHState) : List Bool × BHDDHState :=
  if st.aborted || decide (i ∈ st.corrupted) then (smtParty.reply none, st)
  else if i = 0 then
    let oM := SmtInput.equivOption x
    let w := oM.getD []
    if oM.isSome && st.pendingMsg.isNone && !st.senderSent && F.isElem (desc, w) then
      (smtParty.reply none,
        bhDDHFinishWord F desc wK { st with pubA := some wA, pendingMsg := some w })
    else (smtParty.reply none, bhDDHFinishWord F desc wK st)
  else
    let s₁ := { st with recvActive := true }
    if s₁.pubB.isNone && s₁.deliveredA.isSome then
      (smtParty.reply s₁.delivered, { s₁ with pubB := some wB, recvHasKey := true })
    else (smtParty.reply s₁.delivered, s₁)

private def bhDDHNetStepWord (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (wB wK : List Bool) :
    AdaptiveNetQ 2 SmtInput BHNetQ → BHDDHState → List Bool × BHDDHState
  | .party i _, st =>
    if st.aborted || decide (i ∉ st.corrupted) then (bhAdaptiveNetPort.reply (.party none), st)
    else if i = 0 then (bhAdaptiveNetPort.reply (.party none), st)
    else (bhAdaptiveNetPort.reply (.party st.delivered), { st with recvActive := true })
  | .corrupt i, st =>
    if st.aborted then (bhAdaptiveNetPort.reply (.corrupt none), st)
    else if !st.senderSent then
      (bhAdaptiveNetPort.reply (.corrupt none), { st with aborted := true })
    else
      let rep :=
        if i = 0 then
          bhAdaptiveNetPort.reply
            (.corrupt (some { current := .sender none none true, history := none }))
        else
          bhAdaptiveNetPort.reply (.corrupt (some
            { current := .receiver (if st.recvHasKey then some wK else none) st.delivered,
              history := none }))
      (rep, { st with corrupted := insert i st.corrupted })
  | .net .leakA, st =>
    (if st.aborted then bhAdaptiveNetPort.reply (.net .ack)
     else bhAdaptiveNetPort.reply (.net (.leak st.pubA)), st)
  | .net .leakB, st =>
    (if st.aborted then bhAdaptiveNetPort.reply (.net .ack)
     else bhAdaptiveNetPort.reply (.net (.leak st.pubB)), st)
  | .net .leakC, st =>
    (if st.aborted then bhAdaptiveNetPort.reply (.net .ack)
     else bhAdaptiveNetPort.reply (.net (.leak st.pubC)), st)
  | .net (.deliverA w), st =>
    if !st.aborted && st.deliveredA.isNone && decide (st.pubA = some w) then
      let s₁ := { st with deliveredA := some w }
      if s₁.recvActive && s₁.pubB.isNone then
        (bhAdaptiveNetPort.reply (.net .ack), { s₁ with pubB := some wB, recvHasKey := true })
      else (bhAdaptiveNetPort.reply (.net .ack), s₁)
    else (bhAdaptiveNetPort.reply (.net .ack), st)
  | .net (.deliverB w), st =>
    if !st.aborted && st.deliveredB.isNone && decide (st.pubB = some w) then
      (bhAdaptiveNetPort.reply (.net .ack), { st with deliveredB := some w })
    else (bhAdaptiveNetPort.reply (.net .ack), st)
  | .net (.deliverC w), st =>
    if !st.aborted && st.delivered.isNone && decide (st.pubC = some w) && st.recvHasKey &&
        F.isElem (desc, w) then
      let wD := F.toPrimeOrderGroupFamily.wordSub desc w wK
      (bhAdaptiveNetPort.reply (.net .ack), { st with recvHasKey := false, delivered := some wD })
    else (bhAdaptiveNetPort.reply (.net .ack), st)

private def bhDDHHandleWord (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (wA wB wK : List Bool) :
    AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ → BHDDHState →
      List Bool × BHDDHState
  | .inl (.party i x), st => bhDDHPartyStepWord F desc wA wB wK i x st
  | .inl .status, st =>
    let s : Finset (Fin 2) := if st.aborted then ∅ else st.corrupted
    (bhAdaptivePartyInterface.reply .status s, st)
  | .inr q, st => bhDDHNetStepWord F desc wB wK q st

private theorem bhDDHHandle_eq_word (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (aElem bElem kElem : F.Carrier desc)
    (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ) (st : BHDDHState) :
    Machine.closeEval ((bhDDHHandle F desc aElem bElem kElem q).run st) =
      PMF.pure (Prod.map (bhDummyInterface.decodeReply q) id
        (bhDDHHandleWord F desc (F.encode desc aElem) (F.encode desc bElem)
          (F.encode desc kElem) q st)) := by
  suffices h : (Machine.closeEval ((bhDDHHandle F desc aElem bElem kElem q).run st)).map
      (Prod.map (bhDummyInterface.reply q) id) =
      PMF.pure (bhDDHHandleWord F desc (F.encode desc aElem) (F.encode desc bElem)
        (F.encode desc kElem) q st) by
    have hmap := congrArg (PMF.map (Prod.map (bhDummyInterface.decodeReply q) id)) h
    rw [PMF.map_comp, PMF.pure_map, show (Prod.map (bhDummyInterface.decodeReply q)
        (id : BHDDHState → BHDDHState) ∘ Prod.map (bhDummyInterface.reply q) id) = id from
      funext fun ⟨_, _⟩ => by simp [bhDummyInterface.decodeReply_reply], PMF.map_id] at hmap
    exact hmap
  rcases q with (⟨i, x⟩ | ⟨⟩) | (⟨i, x⟩ | ⟨i⟩ | (⟨⟩ | w | ⟨⟩ | w | ⟨⟩ | w))
  · dsimp only [bhDDHHandle, bhDDHHandleWord, bhDDHPartyStepWord, StateT.run, bhDummyInterface,
      WordInterface.sum, bhAdaptivePartyInterface]
    cases x <;>
      simp only [SmtInput.equivOption, Equiv.coe_fn_mk, Option.isSome_none, Option.isSome_some,
        Option.getD_some, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
        bhDDHFinishWord_eq] <;>
      split_ifs <;>
      simp only [Machine.closeEval_pure, PMF.pure_map] <;>
      rfl
  · simp only [bhDDHHandle, bhDDHHandleWord, StateT.run, bhDummyInterface, WordInterface.sum,
      Machine.closeEval_pure, PMF.pure_map, Prod.map_apply, id_eq]
    rfl
  case inr.net.deliverC =>
    dsimp only [bhDDHHandle, bhDDHHandleWord, bhDDHNetStepWord, StateT.run,
      bhDummyInterface, WordInterface.sum, WordInterface.net]
    cases st.aborted <;> simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, Machine.closeEval_pure, PMF.pure_map, Prod.map_apply, id_eq]
    cases st.delivered <;> cases st.recvHasKey
    case none.true =>
      by_cases hpub : st.pubC = some w
      · cases he : F.isElem (desc, w) with
        | false =>
          simp [hpub, (F.decode_eq_none_iff).mpr ((F.isElem_eq_false_iff desc w).mp he),
            Machine.closeEval_pure]
        | true =>
          obtain ⟨cElem, hdec, henc⟩ := F.exists_decode_eq_some_of_isElem he
          simp only [Option.isNone_none, hpub, decide_true, Bool.true_and, ↓reduceIte, hdec,
            Machine.closeEval_pure, PMF.pure_map, Prod.map_apply, id_eq]
          rw [← henc, PrimeOrderGroupFamily.wordSub_encode]
      · simp [hpub, Machine.closeEval_pure]
    all_goals simp [Machine.closeEval_pure]
  all_goals
    dsimp only [bhDDHHandle, bhDDHHandleWord, bhDDHNetStepWord, StateT.run,
      bhDummyInterface, WordInterface.sum, WordInterface.net]
    cases st.aborted <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_or,
        Bool.true_or, Bool.false_eq_true, ↓reduceIte, Machine.closeEval_pure, PMF.pure_map,
        Prod.map_apply, id_eq]
  all_goals
    split_ifs <;> simp only [Machine.closeEval_pure, PMF.pure_map, Prod.map_apply, id_eq]

private theorem bhDDHHandleWord_aborted (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (wA wB wK : List Bool) (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ)
    {st : BHDDHState} (hab : st.aborted = true) :
    (bhDDHHandleWord F desc wA wB wK q st).2.aborted = true := by
  rcases q with (⟨_, _⟩ | ⟨⟩) | (⟨_, _⟩ | ⟨_⟩ | (⟨⟩ | _ | ⟨⟩ | _ | ⟨⟩ | _)) <;>
    simp [bhDDHHandleWord, bhDDHPartyStepWord, bhDDHNetStepWord, hab]

private theorem bhDDHHandleWord_inv (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (aElem bElem kElem : F.Carrier desc)
    (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ)
    {st : BHDDHState} (hI : BHDDHInv F.toPrimeOrderGroupFamily desc st) :
    BHDDHInv F.toPrimeOrderGroupFamily desc
      (bhDDHHandleWord F desc (F.encode desc aElem) (F.encode desc bElem)
        (F.encode desc kElem) q st).2 := by
  let Fp := F.toPrimeOrderGroupFamily
  let B := Fp.elemLenBound desc
  have hEnc (g : F.Carrier desc) : optWordBounded B (some (F.encode desc g)) :=
    fun _ h => Option.some.inj h ▸ F.length_encode_le_elemLenBound desc g
  rcases q with (⟨i, x⟩ | ⟨⟩) | (⟨i, _⟩ | ⟨i⟩ | (⟨⟩ | w | ⟨⟩ | w | ⟨⟩ | w))
  case inl.party =>
    dsimp only [bhDDHHandleWord, bhDDHPartyStepWord]
    split_ifs with h1 h2 h3 h4
    · exact hI
    · rw [bhDDHFinishWord_eq]
      refine bhDDHInv_finish F desc kElem
        { hI with pubA := hEnc aElem, pendingMsg := fun _ h => ?_ }
      cases h
      obtain ⟨m, _, henc⟩ := F.exists_decode_eq_some_of_isElem (Bool.and_eq_true _ _ |>.mp h3).2
      exact henc ▸ F.length_encode_le_elemLenBound desc m
    · rw [bhDDHFinishWord_eq]
      exact bhDDHInv_finish F desc kElem hI
    · exact { hI with pubB := hEnc bElem }
    · exact { hI with }
  case inr.party | inr.corrupt =>
    dsimp only [bhDDHHandleWord, bhDDHNetStepWord]
    split_ifs <;> exact { hI with }
  case inr.net.deliverA =>
    dsimp only [bhDDHHandleWord, bhDDHNetStepWord]
    split_ifs with h1 h2
    · exact { hI with
        deliveredA := (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h1).2) ▸ hI.pubA
        pubB := hEnc bElem }
    · exact { hI with
        deliveredA := (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h1).2) ▸ hI.pubA }
    · exact hI
  case inr.net.deliverB =>
    dsimp only [bhDDHHandleWord, bhDDHNetStepWord]
    split_ifs with h1
    · exact { hI with
        deliveredB := (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h1).2) ▸ hI.pubB }
    · exact hI
  case inr.net.deliverC =>
    dsimp only [bhDDHHandleWord, bhDDHNetStepWord]
    split_ifs with h1
    · exact { hI with
        delivered := fun _ he => by
          obtain ⟨cElem, _, henc⟩ := F.exists_decode_eq_some_of_isElem
            (Bool.and_eq_true _ _ |>.mp h1).2
          rw [← Option.some.inj he, ← henc, PrimeOrderGroupFamily.wordSub_encode]
          exact F.length_encode_le_elemLenBound desc _ }
    · exact hI
  all_goals exact hI

private theorem bhDDHHandleWord_reply_len (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (aElem bElem kElem : F.Carrier desc)
    (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ)
    {st : BHDDHState} (hI : BHDDHInv F.toPrimeOrderGroupFamily desc st) :
    (bhDDHHandleWord F desc (F.encode desc aElem) (F.encode desc bElem)
      (F.encode desc kElem) q st).1.length ≤ bhReplyBound F.toPrimeOrderGroupFamily desc := by
  let Fp := F.toPrimeOrderGroupFamily
  let B := F.elemLenBound desc
  have hEncK : optWordBounded B (some (F.encode desc kElem)) :=
    fun _ h => Option.some.inj h ▸ F.length_encode_le_elemLenBound desc kElem
  have hconst32 {w : List Bool} (h : w.length ≤ 32) : w.length ≤ bhReplyBound Fp desc :=
    h.trans (Nat.le_add_left _ _)
  have hnetAck : (bhAdaptiveNetPort.reply (.net .ack)).length ≤ bhReplyBound Fp desc :=
    hconst32 (by decide)
  have hparty {o} (ho : optWordBounded B o) : (smtParty.reply o).length ≤ bhReplyBound Fp desc := by
    have _ := length_encSilentOption_bits_le ho
    change (encSilentOption encBits o).length ≤ 8 * B + 32
    omega
  have hnetParty {o} (ho : optWordBounded B o) :
      (bhAdaptiveNetPort.reply (.party o)).length ≤ bhReplyBound Fp desc := by
    have _ := length_encSilentOption_bits_le ho
    change (encSum (encSilentOption encBits) encUnit (.inl o)).length ≤ 8 * B + 32
    enc_len
  have hnetLeak {o} (ho : optWordBounded B o) :
      (if st.aborted then bhAdaptiveNetPort.reply (.net .ack)
       else bhAdaptiveNetPort.reply (.net (.leak o))).length ≤ bhReplyBound Fp desc := by
    split_ifs
    · exact hnetAck
    · have _ := length_encSilentOption_bits_le ho
      change (encSum encUnit (encSum encUnit (encSilentOption (encSilentOption encBits)))
        (.inr (.inr (some o)))).length ≤ 8 * B + 32
      enc_len
  have hcorRecv {o} (ho : optWordBounded B o) :
      (bhAdaptiveNetPort.reply
        (.corrupt (some { current := .receiver o st.delivered, history := none }))).length ≤
        bhReplyBound Fp desc := by
    have _ := length_encSilentOption_bits_le hI.delivered
    have _ := length_encSilentOption_bits_le ho
    change (encSum encUnit (encSum (encSilentOption (encProd
      (encSum encUnit (encProd (encSilentOption encBits) (encSilentOption encBits)))
      (encSilentOption encUnit))) encUnit)
      (.inr (.inl (some (.inr (o, st.delivered), none))))).length ≤ 8 * B + 32
    enc_len
  rcases q with (⟨i, x⟩ | ⟨⟩) | (⟨i, _⟩ | ⟨i⟩ | (⟨⟩ | _ | ⟨⟩ | _ | ⟨⟩ | _))
  case inl.party =>
    dsimp only [bhDDHHandleWord, bhDDHPartyStepWord]
    split_ifs <;> first | exact hparty optWordBounded_none | exact hparty hI.delivered
  case inl.status =>
    refine hconst32 ?_
    change (encProd encBool encBool _).length ≤ 32
    enc_len
  case inr.party =>
    dsimp only [bhDDHHandleWord, bhDDHNetStepWord]
    split_ifs <;> first | exact hnetParty optWordBounded_none | exact hnetParty hI.delivered
  case inr.corrupt =>
    dsimp only [bhDDHHandleWord, bhDDHNetStepWord]
    split_ifs <;> dsimp only <;> first
      | exact hconst32 (by decide)
      | exact hcorRecv hEncK
      | exact hcorRecv optWordBounded_none
  case inr.net.leakA => exact hnetLeak hI.pubA
  case inr.net.leakB => exact hnetLeak hI.pubB
  case inr.net.leakC => exact hnetLeak hI.pubC
  all_goals
    dsimp only [bhDDHHandleWord, bhDDHNetStepWord]
    split_ifs <;> exact hnetAck

/-! ### Polynomial-time certification of the word-level handler -/

@[local fun_prop] private theorem computable_bhDDHFinishWord (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {desc : α → F.Desc} {wK : α → List Bool}
    {st : α → BHDDHState} (hdesc : ComputableInPolyTime desc enc F.encDesc)
    (hwK : ComputableInPolyTime wK enc encBits)
    (hst : ComputableInPolyTime st enc encBHDDHState) :
    ComputableInPolyTime (fun a => bhDDHFinishWord F (desc a) (wK a) (st a)) enc encBHDDHState := by
  have _ := F.computableInPolyTime_isElem
  realize_ppt [bhDDHFinishWord]

@[local fun_prop] private theorem computable_bhAdaptiveNetReply_party {α : Type}
    {enc : α ↪ List Bool} {o : α → Option (List Bool)}
    (ho : ComputableInPolyTime o enc (encSilentOption encBits)) :
    ComputableInPolyTime (fun a => bhAdaptiveNetPort.reply (.party (o a))) enc encBits :=
  (by realize_ppt : ComputableInPolyTime (fun a => (Sum.inl (o a) : Option (List Bool) ⊕ Unit))
    enc (encSum (encSilentOption encBits) encUnit)).encoding_comp.of_enc_eq fun _ => rfl

@[local fun_prop] private theorem computable_bhAdaptiveNetReply_netLeak {α : Type}
    {enc : α ↪ List Bool} {o : α → Option (List Bool)}
    (ho : ComputableInPolyTime o enc (encSilentOption encBits)) :
    ComputableInPolyTime (fun a => bhAdaptiveNetPort.reply (.net (.leak (o a)))) enc encBits :=
  (by realize_ppt : ComputableInPolyTime
    (fun a => (Sum.inr (Sum.inr (some (o a))) : Unit ⊕ Unit ⊕ Option (Option (List Bool))))
    enc (encSum encUnit (encSum encUnit (encSilentOption (encSilentOption encBits))))).encoding_comp
    |>.of_enc_eq fun _ => rfl

@[local fun_prop] private theorem computable_bhAdaptiveNetReply_corruptRecv {α : Type}
    {enc : α ↪ List Bool} {o₁ o₂ : α → Option (List Bool)}
    (h₁ : ComputableInPolyTime o₁ enc (encSilentOption encBits))
    (h₂ : ComputableInPolyTime o₂ enc (encSilentOption encBits)) :
    ComputableInPolyTime
      (fun a => bhAdaptiveNetPort.reply
        (.corrupt (some { current := .receiver (o₁ a) (o₂ a), history := none })))
      enc encBits :=
  (by realize_ppt : ComputableInPolyTime (fun a =>
    (Sum.inr (Sum.inl (some (Sum.inr (o₁ a, o₂ a), none))) :
      Unit ⊕ Option ((Unit ⊕ Option (List Bool) × Option (List Bool)) × Option Unit) ⊕ Unit))
    enc (encSum encUnit (encSum (encSilentOption (encProd (encSum encUnit
      (encProd (encSilentOption encBits) (encSilentOption encBits)))
      (encSilentOption encUnit))) encUnit))).encoding_comp.of_enc_eq fun _ => rfl

private theorem computable_bhDDHNetStepWord (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool}
    {desc : α → F.Desc} {wB wK w : α → List Bool} {st : α → BHDDHState}
    (hdesc : ComputableInPolyTime desc enc F.encDesc)
    (hwB : ComputableInPolyTime wB enc encBits)
    (hwK : ComputableInPolyTime wK enc encBits)
    (hw : ComputableInPolyTime w enc encBits)
    (hst : ComputableInPolyTime st enc encBHDDHState) :
    ComputableInPolyTime
      (fun a => bhDDHNetStepWord F (desc a) (wB a) (wK a)
        (bhAdaptiveNetPort.queryDecoder.decode (w a)) (st a))
      enc (encProd encBits encBHDDHState) := by
  let eOut := encProd encBits encBHDDHState
  let step (a) (q) := bhDDHNetStepWord F (desc a) (wB a) (wK a) q (st a)
  have _ := F.computableInPolyTime_isElem
  have hqSum := (ComputableInPolyTime.of_eq (encIn := bhAdaptiveNetPort.query)
    (encOut := encSum smtParty.query (encSum (encFinEnum (Fin 2)) bhNetPort.query))
    (f := fun | .party i x => Sum.inl (i, x) | .corrupt i => .inr (.inl i)
              | .net nq => .inr (.inr nq))
    fun q => by cases q <;> rfl).comp (bhAdaptiveNetPort.queryDecoder.computableInPolyTime.comp hw)
  have hNetQ := ComputableInPolyTime.of_eq (encIn := bhNetPort.query)
    (encOut := encSum (encSum encUnit (encSum encUnit encUnit))
      (encSum encBits (encSum encBits encBits))) (f := fun nq => match nq with
      | .leakA => Sum.inl (.inl ()) | .leakB => .inl (.inr (.inl ()))
      | .leakC => .inl (.inr (.inr ())) | .deliverA u => .inr (.inl u)
      | .deliverB u => .inr (.inr (.inl u)) | .deliverC u => .inr (.inr (.inr u)))
    fun nq => by cases nq <;> rfl
  let fL (q : BHNetQ) (a : α) (_ : Unit) := step a (.net q)
  let fD (g : List Bool → BHNetQ) (a : α) (u : List Bool) := step a (.net (g u))
  have hL (q : BHNetQ) (hq : q = .leakA ∨ q = .leakB ∨ q = .leakC) :
      ComputableInPolyTime (fun p : α × Unit => fL q p.1 p.2) (encProd enc encUnit) eOut := by
    rcases hq with rfl | rfl | rfl <;> realize_ppt [fL, step, bhDDHNetStepWord]
  have hD (g : List Bool → BHNetQ) (hg : g = .deliverA ∨ g = .deliverB ∨ g = .deliverC) :
      ComputableInPolyTime (fun p : α × List Bool => fD g p.1 p.2) (encProd enc encBits) eOut := by
    rcases hg with rfl | rfl | rfl <;> realize_ppt [fD, step, bhDDHNetStepWord]
  let sum3 {β γ} (f₀ f₁ f₂ : α → β → γ) (a) := Sum.elim (f₀ a) (fun t => Sum.elim (f₁ a) (f₂ a) t)
  have hSum3 {β} {eb : β ↪ List Bool} {f₀ f₁ f₂ : α → β → List Bool × BHDDHState}
      (h₀ : ComputableInPolyTime (fun p => f₀ p.1 p.2) (encProd enc eb) eOut)
      (h₁ : ComputableInPolyTime (fun p => f₁ p.1 p.2) (encProd enc eb) eOut)
      (h₂ : ComputableInPolyTime (fun p => f₂ p.1 p.2) (encProd enc eb) eOut) :=
    ComputableInPolyTime.sumElimSnd (left := f₀) (right := fun a t => Sum.elim (f₁ a) (f₂ a) t)
      h₀ (ComputableInPolyTime.sumElimSnd h₁ h₂)
  have hParty : ComputableInPolyTime (fun p : α × (Fin 2 × SmtInput) =>
      match p.2 with | (i, x) => step p.1 (.party i x)) (encProd enc smtParty.query) eOut := by
    let pIdx : α × (Fin 2 × SmtInput) → Fin 2 | (_, (i, _)) => i
    have _ : ComputableInPolyTime pIdx (encProd enc smtParty.query) (encFinEnum (Fin 2)) :=
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd enc _)).of_enc_eq
        fun ⟨_, ⟨_, _⟩⟩ => rfl
    change ComputableInPolyTime (fun p => step p.1 (.party (pIdx p) .recv)) _ _
    realize_ppt [step, bhDDHNetStepWord]
  have hCorrupt : ComputableInPolyTime (fun p : α × Fin 2 => step p.1 (.corrupt p.2))
      (encProd enc (encFinEnum (Fin 2))) eOut := by
    realize_ppt [step, bhDDHNetStepWord]
  exact (ComputableInPolyTime.sumElimWithInput
    (left := fun a ix => match ix with | (i, x) => step a (.party i x))
    (right := fun a s => Sum.elim (fun i => step a (.corrupt i)) (fun nq => step a (.net nq)) s)
    hqSum hParty (ComputableInPolyTime.sumElimSnd (left := fun a i => step a (.corrupt i))
      (right := fun a nq => step a (.net nq)) hCorrupt
      (((ComputableInPolyTime.sumElimSnd (left := sum3 (fL .leakA) (fL .leakB) (fL .leakC))
        (right := sum3 (fD .deliverA) (fD .deliverB) (fD .deliverC))
        (hSum3 (hL .leakA (.inl rfl)) (hL .leakB (.inr (.inl rfl))) (hL .leakC (.inr (.inr rfl))))
        (hSum3 (hD .deliverA (.inl rfl)) (hD .deliverB (.inr (.inl rfl))) (hD .deliverC
          (.inr (.inr rfl))))).comp ((ComputableInPolyTime.fst enc _).prod (hNetQ.comp
        (ComputableInPolyTime.snd enc _)))).of_enc_eq fun ⟨_, q⟩ => by cases q <;> rfl))).of_enc_eq
    fun a => by cases h : bhAdaptiveNetPort.queryDecoder.decode (w a) <;> simp [h, eOut, step]

private theorem computable_bhDDHHandleWord_call (F : DecodablePrimeOrderGroupFamily) :
    let Fp := F.toPrimeOrderGroupFamily
    ComputableInPolyTime
      (fun z : (F.DDHInput × List Bool) × (bhDummyInterface.Channel × List Bool) × BHDDHState =>
        let (a, (ch, w), st) := z
        bhDDHHandleWord F a.1.groupParameters
          (F.encode a.1.groupParameters a.1.leftPublic)
          (F.encode a.1.groupParameters a.1.rightPublic)
          (F.encode a.1.groupParameters a.1.candidateShared)
          (bhDummyInterface.decodeQuery ch w) st)
      (encHandlerCall (encProd Fp.encDDHInput encBits) (encFinite bhDummyInterface.Channel)
        encBHDDHState)
      (encProd encBits encBHDDHState) := by
  let Fp := F.toPrimeOrderGroupFamily
  let Call := (F.DDHInput × List Bool) × (bhDummyInterface.Channel × List Bool) × BHDDHState
  let eH := encHandlerCall (encProd Fp.encDDHInput encBits) (encFinite bhDummyInterface.Channel)
    encBHDDHState
  have hx : ComputableInPolyTime (fun z : Call => z.1.1) eH Fp.encDDHInput := by
    realize_ppt [eH, encHandlerCall]
  have hw : ComputableInPolyTime (fun z : Call => z.2.1.2) eH encBits := by
    realize_ppt [eH, encHandlerCall]
  have hst : ComputableInPolyTime (fun z : Call => z.2.2) eH encBHDDHState := by
    realize_ppt [eH, encHandlerCall]
  have hdesc := Fp.encDDHInput_groupParameters_polyTime hx
  have _ := Fp.encDDHInput_leftPublic_polyTime hx
  have hwB := Fp.encDDHInput_rightPublic_polyTime hx
  have hwK := Fp.encDDHInput_candidateShared_polyTime hx
  have _ := F.computableInPolyTime_isElem
  refine (ComputableInPolyTime.finite_cases (input := eH)
    (tagEncoding := encFinite bhDummyInterface.Channel) (tag := fun z : Call => z.2.1.1)
    (branch := fun c z =>
      bhDDHHandleWord F z.1.1.groupParameters
        (F.encode z.1.1.groupParameters z.1.1.leftPublic)
        (F.encode z.1.1.groupParameters z.1.1.rightPublic)
        (F.encode z.1.1.groupParameters z.1.1.candidateShared)
        (bhDummyInterface.decodeQuery c z.2.1.2) z.2.2)
    (by realize_ppt [eH, encHandlerCall]) fun c => ?_).of_enc_eq fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ => rfl
  rcases c with (⟨⟩ | ⟨⟩) | ⟨⟩
  · have _ := (WordPort.computable_partyIndex (n := 2) smtIn).comp hw
    have _ : ComputableInPolyTime
        (fun z : Call => SmtInput.equivOption (smtParty.queryDecoder.decode z.2.1.2).2)
        eH (encSilentOption encBits) :=
      ((ComputableInPolyTime.snd (encFinEnum (Fin 2)) smtIn.query).comp
        (smtParty.queryDecoder.computableInPolyTime.comp hw)).of_enc_eq fun _ => rfl
    have hsmtReply : ∀ o : Option (List Bool), smtParty.reply o = encSilentOption encBits o :=
      fun _ => rfl
    dsimp only [bhDDHHandleWord, bhDDHPartyStepWord, bhDummyInterface, WordInterface.sum,
      bhAdaptivePartyInterface]
    simp only [hsmtReply]
    realize_ppt
  · have _ : ComputableInPolyTime
        (fun s : Finset (Fin 2) => bhAdaptivePartyInterface.reply .status s)
        (encFinite (Finset (Fin 2))) encBits := ComputableInPolyTime.of_finite _
    dsimp only [bhDDHHandleWord, bhDummyInterface, WordInterface.sum, bhAdaptivePartyInterface]
    realize_ppt
  · exact computable_bhDDHNetStepWord F hdesc hwB hwK hw hst

/-! ### Uniform strict-PPT certificates and asymptotic DDH hybrid hop -/

private theorem runWith_aborted_map_eq_pure_false {Q : Type} {spec : Q → Type}
    (h : (q : Q) → StateT BHDDHState PMF (spec q))
    (hstep : ∀ q s, s.aborted = true → ∀ r s', (r, s') ∈ (h q s).support → s'.aborted = true)
    (p : ProbOracleComp spec Bool) {st : BHDDHState} (hab : st.aborted = true) :
    (ProbOracleComp.runWith h p st).map (fun res => if res.2.aborted then false else res.1) =
      PMF.pure false :=
  (PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ hm => by
    simp only [Function.comp_apply,
      ProbOracleComp.runWith_invariant h (fun s => s.aborted = true) hstep p st hab _ _ hm,
      ↓reduceIte]).trans (PMF.bind_const _ _)

private theorem isPPTOn_bhDDHRun (F : DecodablePrimeOrderGroupFamily)
    {C₀ : ℕ → Finset (Fin 2)}
    (hC₀ : ComputableInPolyTime (fun κ => decide (C₀ κ ≠ ∅)) encUnary encBool)
    {Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView)}
    (hZ : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith bhDummyInterface e.replyBound (Z e.secParam e.aux)) :
    let Fp := F.toPrimeOrderGroupFamily
    IsPPTOn (encProd Fp.encDDHInput encBits) encBool fun a : F.DDHInput × List Bool =>
      bhDDHDistinguisher F C₀ Z a.2 a.1.secParam a.1.groupParameters
        a.1.leftPublic a.1.rightPublic a.1.candidateShared := by
  let Fp := F.toPrimeOrderGroupFamily
  let oracle (a : F.DDHInput × List Bool) (req : bhDummyInterface.Channel × List Bool) (st) :=
    (pure (bhDDHHandleWord F a.1.groupParameters (F.encode _ a.1.leftPublic)
      (F.encode _ a.1.rightPublic) (F.encode _ a.1.candidateShared)
      (bhDummyInterface.decodeQuery req.1 req.2) st) : ProbComp (List Bool × BHDDHState))
  have hpure {β : Type} {a b : β} (h : a ∈ (PMF.pure b).support) : a = b :=
    (PMF.mem_support_pure_iff _ _).mp h
  have heval {β : Type} {a b : β} (h : a ∈ (pure b : ProbComp β).eval.support) : a = b :=
    hpure (ProbComp.eval_pure b ▸ h)
  have hfst := ComputableInPolyTime.fst Fp.encDDHInput encBits
  have hsec := Fp.encDDHInput_secParam_polyTime hfst
  have hB := Fp.computableInPolyTime_elemLenBound (Fp.encDDHInput_groupParameters_polyTime hfst)
  have _ := hC₀.comp hsec
  have _ := hB.comp (ComputableInPolyTime.fst (encProd Fp.encDDHInput encBits) encBits)
  have hrun := hZ.isPPTOn_runState (oracle := oracle)
    (prepare := fun a => ⟨a.1.secParam, bhReplyBound Fp a.1.groupParameters, a.2⟩)
    (initial := fun a => { aborted := decide (C₀ a.1.secParam ≠ ∅), corrupted := ∅ })
    (resources := fun a _ => bhStateBound Fp a.1.groupParameters) (by realize_ppt [bhReplyBound])
    (computable_bhDDHHandleWord_call F).isPPTOn (by realize_ppt)
    (fun a st => BHDDHInv Fp a.1.groupParameters st) (fun _ => bhDDHInv_init Fp _ _)
    (by realize_ppt [bhStateBound]) (fun ⟨_, _⟩ _ _ hI _ hy => heval hy ▸
      ⟨bhDDHHandleWord_inv F _ _ _ _ _ hI, (bhDDHHandleWord_reply_len F _ _ _ _ _ hI).trans
        (Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (by decide)),
        (length_encBHDDHState_le (bhDDHHandleWord_inv F _ _ _ _ _ hI)).trans (Nat.le_add_left _ _)⟩)
  let out (r : Bool × BHDDHState) : Bool := if r.2.aborted then false else r.1
  refine (hrun.map (f := out) (by realize_ppt [out])).congr fun ⟨x, z⟩ => ?_
  let d := x.groupParameters
  let h := bhDDHHandle F d x.leftPublic x.rightPublic x.candidateShared
  let M := bhDDHMachine F d (C₀ x.secParam) x.leftPublic x.rightPublic x.candidateShared
  let s₀ : M.State := { aborted := decide (C₀ x.secParam ≠ ∅), corrupted := C₀ x.secParam }
  rw [ProbComp.eval_map, ProbOracleComp.eval_runState, show (bhDDHDistinguisher F C₀ Z z x.secParam
      d _ _ _).eval = Machine.closeEval (M.runFrom (Z x.secParam z) s₀ >>= fun r => pure (out r))
      from rfl, Machine.closeEval_bind, Machine.closeEval_runFrom,
    PMF.bind_congr_on_support _ _ _ fun _ _ => Machine.closeEval_pure _]
  change _ = (ProbOracleComp.runWith (fun q s => Machine.closeEval ((h q).run s))
    (Z x.secParam z) s₀).map out
  by_cases hc0 : C₀ x.secParam = ∅
  · simp only [s₀, hc0, ne_eq, not_true_eq_false, decide_false, ProbOracleComp.lowerWith,
      ProbOracleComp.runWith_simulate]
    simpa only [PMF.map_comp, Function.comp_def, id_eq] using (congrArg (PMF.map out)
        (ProbOracleComp.runWith_map_state_of_invariant (fun q s => Machine.closeEval ((h q).run s))
          (fun q st => ProbOracleComp.runWith (fun cw s => (oracle (x, z) cw s).eval)
            (bhDummyInterface.lowerQuery (bhReplyBound Fp d) q) st) id (BHDDHInv Fp d)
          (fun q st hI _ _ hm => (Prod.mk.inj (hpure (bhDDHHandle_eq_word F d _ _ _ q st ▸ hm))).2
            |>.symm ▸ bhDDHHandleWord_inv F d _ _ _ q hI)
          (fun q st hI => by
            rw [bhDDHHandle_eq_word F d _ _ _ q st]
            simp only [WordInterface.lowerQuery, oracle, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_query, bhDummyInterface.decodeQuery_request,
              ProbComp.eval_pure, PMF.pure_map, Prod.map, id_eq]
            exact congrArg PMF.pure (congrArg (·, _) (congrArg _
              (List.take_of_length_le (bhDDHHandleWord_reply_len F d _ _ _ q hI)).symm)))
          (Z x.secParam z) { aborted := false, corrupted := ∅ } (bhDDHInv_init Fp _ _))).symm
  · rw [runWith_aborted_map_eq_pure_false _ (fun _ _ hs _ _ hy => (Prod.mk.inj (heval hy)).2 ▸
          bhDDHHandleWord_aborted F d _ _ _ _ hs) _ (decide_eq_true hc0),
        runWith_aborted_map_eq_pure_false _ (fun q _ hs _ _ hy => by
          rw [bhDDHHandle_eq_word F d _ _ _ q _] at hy
          exact (Prod.mk.inj (hpure hy)).2 ▸ bhDDHHandleWord_aborted F d _ _ _ _ hs) _
          (decide_eq_true hc0)]

/-- Uniform strict-PPT certificate for `bhDDHDistinguisher F C₀ Z z` (#5293, #8377): for every
initial corruption schedule `C₀` whose non-emptiness predicate `fun κ => decide (C₀ κ ≠ ∅)` is
computable in polynomial time, every uniform strict oracle-PPT adaptive environment `Z` over
`bhDummyInterface`, and every fixed auxiliary word `z`, the early-abort DDH distinguisher
`bhDDHDistinguisher F C₀ Z z` is uniform strict PPT. -/
theorem isPPT_bhDDHDistinguisher (F : DecodablePrimeOrderGroupFamily)
    {C₀ : ℕ → Finset (Fin 2)}
    (hC₀ : ComputableInPolyTime (fun κ => decide (C₀ κ ≠ ∅)) encUnary encBool)
    {Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView)}
    (hZ : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith bhDummyInterface e.replyBound (Z e.secParam e.aux))
    (z : List Bool) :
    (bhDDHDistinguisher F C₀ Z z).IsPPT :=
  (isPPTOn_bhDDHRun F hC₀ hZ).preprocess
    (prepare := fun x : F.DDHInput => (x, z)) (by realize_ppt)

/-- Uniform strict-PPT certificate for `bhDDHDistinguisherSampled F C₀ Z draw` (#5293, #8377):
for every initial corruption schedule `C₀` whose non-emptiness predicate
`fun κ => decide (C₀ κ ≠ ∅)` is computable in polynomial time, every uniform strict oracle-PPT
adaptive environment `Z` over `bhDummyInterface`, and every uniform strict-PPT auxiliary-input
sampler `draw`, `bhDDHDistinguisherSampled F C₀ Z draw` is uniform strict PPT. -/
theorem isPPT_bhDDHDistinguisherSampled (F : DecodablePrimeOrderGroupFamily)
    {C₀ : ℕ → Finset (Fin 2)}
    (hC₀ : ComputableInPolyTime (fun κ => decide (C₀ κ ≠ ∅)) encUnary encBool)
    {Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView)}
    (hZ : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith bhDummyInterface e.replyBound (Z e.secParam e.aux))
    {draw : Computational.Sampler} (hdraw : IsPPTOn encUnary encBits draw) :
    (bhDDHDistinguisherSampled F C₀ Z draw).IsPPT := by
  let Fp := F.toPrimeOrderGroupFamily
  have hcomp := (IsPPTOn.keep_input (hdraw.preprocess (Fp.encDDHInput_secParam_polyTime .id'))).bind
    (isPPTOn_bhDDHRun F hC₀ hZ)
  exact hcomp.congr fun x => by
    simp only [bhDDHDistinguisherSampled, Fp, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map,
      Function.comp_def]

/-- Unregistered asymptotic DDH hybrid hop for the erasing adaptive DH-OTP channel in this
library's snapshot adaptive UC word model (original library step toward #8377 and #5293, not an
ITM UC theorem [Canetti2020] and not full `fsmtGroupAdaptive` emulation): under
`PrimeOrderGroupFamily.DDH` for `fun n => PMF.pure (d n)`, the real adaptive execution of
`bhOTPChannel F d` (with `adaptiveDummyAdversary C₀`) and the independent-key hybrid
`bhMidMachine F (d κ) (C₀ κ) true` are `Computational.Close` for every initial corruption schedule
`C₀` (with no computability hypothesis on `C₀`) and every uniform strict oracle-PPT adaptive
environment `Z` over `bhDummyInterface`. -/
theorem close_bhReal_bhMid_true_of_ddh (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {C₀ : ℕ → Finset (Fin 2)}
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    {Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView)}
    (hZ : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith bhDummyInterface e.replyBound (Z e.secParam e.aux)) :
    Computational.Close
      (adaptiveExec .adaptive (bhOTPChannel F d) (adaptiveDummyAdversary C₀ BHNetQ BHNetR) Z)
      (fun κ z => (bhMidMachine F (d κ) (C₀ κ) true).run (Z κ z)) := by
  intro draw hdraw
  have hadv := hddh _ (isPPT_bhDDHDistinguisherSampled F (C₀ := fun _ => ∅)
    (.const false) hZ hdraw)
  have hle : ∀ κ, Game.advantage
      (Computational.sampled
        (adaptiveExec .adaptive (bhOTPChannel F d) (adaptiveDummyAdversary C₀ BHNetQ BHNetR) Z)
        draw κ)
      (Computational.sampled
        (fun κ z => (bhMidMachine F (d κ) (C₀ κ) true).run (Z κ z)) draw κ) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
          (bhDDHDistinguisherSampled F (fun _ => ∅) Z draw) κ)
        (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
          (bhDDHDistinguisherSampled F (fun _ => ∅) Z draw) κ) := fun κ => by
    dsimp only [Computational.sampled]
    simp_rw [eval_bhReal_eq_bhMid_false]
    by_cases hc0 : C₀ κ = ∅
    · rw [hc0]
      have hreal0 := advantage_bhReal_bhMid_true_sampled_le_ddh F d (fun _ => ∅) Z draw κ
      simpa only [eval_bhReal_eq_bhMid_false] using hreal0
    · simp_rw [bhMid_nonempty_eq F (d κ) (C₀ κ) hc0]
      rw [Game.advantage_self]
      exact zero_le
  negligible using hle

/-! ### Concrete oracle-PPT certificate for `bhZeroPadEnv` -/

private def bhLeakOpt (w : List Bool) : Option (List Bool) :=
  match bhAdaptiveNetPort.replyDecoder.decode w with
  | .net (.leak o) => o
  | _ => none

private def bhReportEnc : CorruptionReport BHView ↪ List Bool :=
  let encView : BHView ↪ List Bool :=
    (port_equiv% (BHView ≃
        (Option ℕ × Option (List Bool) × Bool) ⊕ (Option (List Bool) × Option (List Bool)))
      | .sender e m s <=> .inl (e, m, s)
      | .receiver k d <=> .inr (k, d)).toEmbedding.trans
      (encSum (encProd (encOption encNat) (encProd (encOption encBits) encBool))
        (encProd (encOption encBits) (encOption encBits)))
  (port_equiv% (CorruptionReport BHView ≃ BHView × Option (List BHView))
    | ⟨cur, hist⟩ <=> (cur, hist)).toEmbedding.trans
    (encProd encView (encOption (encList encView)))

@[local fun_prop] private theorem computable_bhLeakOpt {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => bhLeakOpt (w a)) enc (encSilentOption encBits) :=
  (((ComputableInPolyTime.sumElim (.const none) (ComputableInPolyTime.sumElim (.const none)
      (by realize_ppt : ComputableInPolyTime (fun o : Option (Option (List Bool)) => o.getD none)
        (encSilentOption (encSilentOption encBits)) (encSilentOption encBits)))).comp
    (ComputableInPolyTime.of_eq (encIn := bhAdaptiveNetPort.reply)
      (encOut := encSum smtParty.reply
        (encSum (encSilentOption bhReportEnc) (encSilentOption (encSilentOption encBits))))
      (f := fun | .party o => Sum.inl o | .corrupt c => .inr (.inl c)
                | .net .ack => .inr (.inr none) | .net (.leak o) => .inr (.inr (some o)))
      fun r => by cases r with | party _ | corrupt _ => rfl | net nr => cases nr <;> rfl)).comp
    (bhAdaptiveNetPort.replyDecoder.computableInPolyTime.comp hw)).of_enc_eq fun a => by
      dsimp only [bhLeakOpt, Function.comp_def]
      rcases bhAdaptiveNetPort.replyDecoder.decode (w a) with _ | _ | (_ | _) <;> rfl

private theorem isOraclePPTOn_bhLeak (q : BHNetQ)
    {k : EnvParam → Option (List Bool) → ProbOracleComp BHDummySpec Bool}
    {k' : EnvParam → AdaptiveNetR (List Bool) BHNetR BHView → ProbOracleComp BHDummySpec Bool}
    (hk' : ∀ e r, k e (match r with | .net (.leak o) => o | _ => none) = k' e r)
    (hk : IsOraclePPTOn (encProd encEnvParam (encSilentOption encBits)) encBool fun p =>
      ProbOracleComp.lowerWith bhDummyInterface p.1.replyBound (k p.1 p.2)) :
    IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith bhDummyInterface e.replyBound (do
        let r ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net q))
        k' e r) :=
  (bhDummyInterface.isOraclePPTOn_lowerWith_queryBind (q := fun _ => .inr (.net q))
    (k := fun e w => k e (bhLeakOpt w)) (.const _) (.const _) (by realize_ppt)
    (hk.preprocess (by realize_ppt : ComputableInPolyTime
      (fun p : EnvParam × List Bool => (p.1, bhLeakOpt p.2))
      (encProd encEnvParam encBits) _))).congr fun e _ _ _ =>
        congrArg (ProbOracleComp.runWith _ · _) (congrArg (ProbOracleComp.lowerWith _ _)
          (congrArg _ (funext fun r => by
            rw [← hk' e r]
            simp only [bhLeakOpt, bhDummyInterface, WordInterface.sum, WordInterface.net,
              bhAdaptiveNetPort.replyDecoder.decode_enc])))

private theorem isOraclePPTOn_bhLeakDeliver (isA : Bool)
    {f : AdaptiveNetR (List Bool) BHNetR BHView → List Bool}
    (hf : ∀ r, (match r with | .net (.leak o) => o | _ => none).getD [] = f r)
    {k : EnvParam → ProbOracleComp BHDummySpec Bool}
    (hk : IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith bhDummyInterface e.replyBound (k e)) :
    IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith bhDummyInterface e.replyBound (do
        let r ← ProbOracleComp.query (spec := BHDummySpec)
          (.inr (.net (if isA then .leakA else .leakB)))
        let _ ← ProbOracleComp.query (spec := BHDummySpec)
          (.inr (.net (if isA then .deliverA (f r) else .deliverB (f r))))
        k e) := by
  let qDel (w : List Bool) : BHNetQ := if isA then .deliverA w else .deliverB w
  have hdel : ComputableInPolyTime (fun w => bhDummyInterface.request (.inr (.net (qDel w))))
      encBits encBits :=
    ((by cases isA <;> realize_ppt : ComputableInPolyTime (fun w : List Bool =>
        (Sum.inr (.inr (.inr (if isA then .inl w else .inr (.inl w)))) :
          Unit ⊕ Unit ⊕ Unit ⊕ List Bool ⊕ List Bool ⊕ Unit)) encBits
      (encSum encUnit (encSum encUnit (encSum encUnit
        (encSum encBits (encSum encBits encUnit)))))).encoding_comp).of_enc_eq
      fun _ => by cases isA <;> rfl
  exact isOraclePPTOn_bhLeak _ (k := fun e o => ProbOracleComp.query (spec := BHDummySpec)
      (.inr (.net (qDel (o.getD [])))) >>= fun _ => k e) (fun _ r => by rw [hf r])
    (bhDummyInterface.isOraclePPTOn_lowerWith_queryIgnore
      (fun p : EnvParam × Option (List Bool) => .inr (.net (qDel (p.2.getD []))))
      (.const (Sum.inr () : bhDummyInterface.Channel))
      (hdel.comp (by realize_ppt)) (by realize_ppt) (hk.preprocess (.fst _ _)))

/-- The concrete `8`-call zero-padding adaptive environment `bhZeroPadEnv F d` from
`UCAdaptiveOTPChannel.Concrete` is uniform strict oracle PPT over `bhDummyInterface` whenever the
encoded identity schedule `fun κ => F.encode (d κ) 0` is computable in polynomial time (for example
via `PrimeOrderGroupFamily.computableInPolyTime_encode_zero` when `d` is polytime; #5293, #8377). -/
theorem isOraclePPTOn_bhZeroPadEnv (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hzero : ComputableInPolyTime (fun κ => F.encode (d κ) 0) encUnary encBits) :
    IsOraclePPTOn encEnvParam encBool fun e =>
      ProbOracleComp.lowerWith bhDummyInterface e.replyBound
        (bhZeroPadEnv F d e.secParam e.aux) := by
  have hz : ComputableInPolyTime (fun e : EnvParam => F.encode (d e.secParam) 0)
      encEnvParam encBits := hzero.comp (by realize_ppt)
  have _ := hz.comp (ComputableInPolyTime.fst encEnvParam (encSilentOption encBits))
  have hP (i : Fin 2) {k : EnvParam → ProbOracleComp BHDummySpec Bool}
      (hk : IsOraclePPTOn encEnvParam encBool fun e =>
        ProbOracleComp.lowerWith bhDummyInterface e.replyBound (k e)) :=
    bhDummyInterface.isOraclePPTOn_lowerWith_queryIgnore (ea := encEnvParam)
      (lim := EnvParam.replyBound) (fun _ => .inl (.party i .recv))
      (.const (Sum.inl (Sum.inl ()) : bhDummyInterface.Channel)) (.const _) (by realize_ppt) hk
  dsimp only [bhZeroPadEnv]
  refine bhDummyInterface.isOraclePPTOn_lowerWith_queryIgnore (ea := encEnvParam)
    (lim := EnvParam.replyBound) (fun e => .inl (.party 0 (.send (F.encode (d e.secParam) 0))))
    (.const (Sum.inl (Sum.inl ()) : bhDummyInterface.Channel)) (by
      change ComputableInPolyTime (fun e : EnvParam => encProd (encFinEnum (Fin 2))
        (encSilentOption encBits) (0, some (F.encode (d e.secParam) 0))) encEnvParam encBits
      realize_ppt) (by realize_ppt) ?_
  refine isOraclePPTOn_bhLeakDeliver true
    (fun r => by rcases r with _ | _ | ((_ | _) | _) <;> rfl) ?_
  refine hP 1 (isOraclePPTOn_bhLeakDeliver false
    (fun r => by rcases r with _ | _ | ((_ | _) | _) <;> rfl) (hP 0 ?_))
  exact isOraclePPTOn_bhLeak .leakC (k := fun e o =>
      pure (decide (o = some (F.encode (d e.secParam) 0))))
    (fun _ rC => by rcases rC with _ | _ | ((_ | _) | _) <;> simp)
    (((by realize_ppt : ComputableInPolyTime (fun p : EnvParam × Option (List Bool) =>
        decide (p.2 = some (F.encode (d p.1.secParam) 0))) _ encBool).isOraclePPTOn).congr
      fun _ _ _ _ => by rw [ProbOracleComp.lowerWith_pure])

end

end Cslib.Crypto.Protocols.UC
