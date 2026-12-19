/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition
public import CslibFrontier.Crypto.Protocols.UC.PPT.AdaptiveDummy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT closure for adaptive UC hybrid absorption

Library infrastructure toward #5293 and #6043 (no cited result): equips adaptive hybrid protocols
(`CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition`) with total hybrid-view codecs, a uniform
strict-PPT predicate (`AdaptiveHybridProtocol.PPTCertificate`, `AdaptiveHybridProtocol.IsPPT`),
and directly certifies `absorbAdaptiveHybrid` in this library's word model.

No implication is claimed between these strict-PPT predicates and the call-budget predicates
(`PolyBounded`) of `UC.Adaptive`, nor to Canetti's ITM adaptive UC model ([Canetti2020],
Section 7.1).

## Main definitions

* `Cslib.Crypto.Protocols.UC.encAdaptiveHybridView`,
  `Cslib.Crypto.Protocols.UC.adaptiveHybridViewDecoder`: canonical total codec for
  `AdaptiveHybridView`.
* `Cslib.Crypto.Protocols.UC.AdaptiveStateArg`,
  `Cslib.Crypto.Protocols.UC.encAdaptiveStateArg`: input record for adaptive view and corruption
  transition certificates.
* `Cslib.Crypto.Protocols.UC.AdaptiveHybridProtocol.PPTCertificate`,
  `Cslib.Crypto.Protocols.UC.AdaptiveHybridProtocol.IsPPT`: strict-PPT predicates for adaptive
  hybrid protocols in this library's word model.

## Main results

* `Cslib.Crypto.Protocols.UC.AdaptiveEnvironment.IsPPT.absorbAdaptiveHybrid_of_reachable`,
  `Cslib.Crypto.Protocols.UC.AdaptiveEnvironment.IsPPT.absorbAdaptiveHybrid_of_erasing`: direct
  strict-PPT witnesses for `absorbAdaptiveHybrid`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Probability Turing.MultiTapeTM

/-! ### Hybrid-view codec and strict-PPT certificate for adaptive hybrid protocols -/

/-- Library construction (no cited definition): binary encoding of an `AdaptiveHybridView` as the
framed outer corruption report followed by the subroutine corruption report. -/
enc_structure encAdaptiveHybridView (Viewρ : Type) (Viewσ : Type)
    (encρ : Viewρ ↪ List Bool) (encσ : Viewσ ↪ List Bool) :
    AdaptiveHybridView Viewρ Viewσ where
  outer : (encCorruptionReport Viewρ encρ), sub : (encCorruptionReport Viewσ encσ)

/-- Library construction (no cited definition): total polynomial-time decoder for
`encAdaptiveHybridView`. -/
@[expose] def adaptiveHybridViewDecoder {Viewρ Viewσ : Type}
    {encρ : Viewρ ↪ List Bool} {encσ : Viewσ ↪ List Bool}
    (dρ : Decoder encρ) (dσ : Decoder encσ) :
    Decoder (encAdaptiveHybridView Viewρ Viewσ encρ encσ) :=
  (Decoder.pair (corruptionReportDecoder dρ) (corruptionReportDecoder dσ)).map
    (fun p => ⟨p.1, p.2⟩) (fun v => (v.outer, v.sub)) (fun _ => rfl) (fun _ => rfl)


/-- Library construction (no cited definition): input record `(secParam, party, stateWord)` for
adaptive view projection and corruption state transitions. -/
structure AdaptiveStateArg (n : ℕ) : Type where
  /-- The security parameter. -/
  secParam : ℕ
  /-- Target party index. -/
  party : Fin n
  /-- Encoded inner machine state word. -/
  stateWord : List Bool

noncomputable section

/-- Library construction (no cited definition): binary encoding of `AdaptiveStateArg n` as framed
unary `secParam`, framed `encFinite (Fin n)` party index, and raw `stateWord`. -/
enc_structure encAdaptiveStateArg (n : ℕ) : AdaptiveStateArg n where
  secParam : encUnary, party : (encFinite (Fin n)), stateWord : encBits

end

/-- Library construction (no cited definition): strict-PPT certificate for an
`AdaptiveHybridProtocol` in this library's word model, equipping `ρ.machine` with a
`PPTCertificate`, polynomial-time bounded-length `view` snapshots, and polynomial-time
additive-growth `onCorrupt` transitions. -/
structure AdaptiveHybridProtocol.PPTCertificate
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ : Type}
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    {encView : Viewρ ↪ List Bool} (dView : Decoder encView) : Type where
  /-- Strict-PPT certificate for the underlying hybrid protocol machine family. -/
  machine : UC.PPTCertificate (n := 0) (fun κ _ => ρ.machine κ)
    (WordInterface.net subParty) (WordInterface.protocol party net)
  /-- Projecting party `i`'s view from a decoded inner state is computable in polynomial time. -/
  view_poly : ComputableInPolyTime
    (fun x : AdaptiveStateArg n =>
      ρ.view x.secParam x.party ((machine.codec x.secParam ∅).decode x.stateWord))
    (encAdaptiveStateArg n) encView
  /-- State-independent upper bound on encoded view snapshot lengths. -/
  viewBound : ℕ → ℕ
  /-- `viewBound` is polynomially bounded in unary `κ`. -/
  viewBound_poly : Turing.MultiTapeTM.PolyBounded (fun κ => (encUnary κ).length) viewBound
  /-- Every party's encoded view snapshot fits in `viewBound κ` bits. -/
  view_le : ∀ κ i s, (encView (ρ.view κ i s)).length ≤ viewBound κ
  /-- Applying `ρ.onCorrupt` to a decoded inner state and re-encoding is polynomial time. -/
  onCorrupt_poly : ComputableInPolyTime
    (fun x : AdaptiveStateArg n =>
      (machine.codec x.secParam ∅).enc
        (ρ.onCorrupt x.secParam x.party ((machine.codec x.secParam ∅).decode x.stateWord)))
    (encAdaptiveStateArg n) encBits
  /-- Additive encoded-state growth bound for one `ρ.onCorrupt` transition. -/
  corruptGrowth : ℕ → ℕ
  /-- `corruptGrowth` is polynomially bounded in unary `κ`. -/
  corruptGrowth_poly : Turing.MultiTapeTM.PolyBounded (fun κ => (encUnary κ).length) corruptGrowth
  /-- Corrupting a party grows the encoded inner state by at most `corruptGrowth κ` bits. -/
  corrupt_le : ∀ κ i s,
    ((machine.codec κ ∅).enc (ρ.onCorrupt κ i s)).length ≤
      ((machine.codec κ ∅).enc s).length + corruptGrowth κ

/-- Library construction (no cited definition): an adaptive hybrid protocol is strict PPT in this
library's word model when it admits an `AdaptiveHybridProtocol.PPTCertificate`. -/
@[expose] def AdaptiveHybridProtocol.IsPPT
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ : Type}
    (ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    {encView : Viewρ ↪ List Bool} (dView : Decoder encView) : Prop :=
  Nonempty (AdaptiveHybridProtocol.PPTCertificate ρ party net subParty dView)


/-! ### Adaptive hybrid absorption (`absorbAdaptiveMachine`, `absorbAdaptiveHybrid`) -/

noncomputable section AbsorbHybrid

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ NR View₁ : Type}
  {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
  {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
  {encViewρ : Viewρ ↪ List Bool} {dViewρ : Decoder encViewρ}
  {encView₁ : View₁ ↪ List Bool} {dView₁ : Decoder encView₁}

private abbrev HandlerCall (chOut : Type) : Type :=
  PPTParam 0 × (chOut × List Bool) × List Bool

private abbrev encCall (chOut : Type) [Finite chOut] : HandlerCall chOut ↪ List Bool :=
  encProd (encPPTParam 0) (encProd (encProd (encFinite chOut) encBits) encBits)

private abbrev outerNetPort
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq : WordPort NQ NR)
    (dViewρ : Decoder encViewρ) (dView₁ : Decoder encView₁) :
    WordPort (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁)) :=
  WordPort.adaptiveNet party (WordPort.sum net (WordPort.sum subParty nq))
    (adaptiveHybridViewDecoder dViewρ dView₁)

private abbrev routerGrowth (cert : ρ.PPTCertificate party net subParty dViewρ)
    (p : PPTParam 0) (w : List Bool) : ℕ :=
  2 * (cert.machine.growth p w + cert.machine.growth p w.tail +
    cert.machine.growth p w.tail.tail.tail + cert.corruptGrowth p.secParam) +
    n * (4 * cert.viewBound p.secParam + 2) + 2 * Nat.card (Finset (Fin n))

private def liftSubPartyPortMap {AdvQ AdvR : Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (subAdv : WordPort AdvQ AdvR) :
    WordInterface.PortMap (WordInterface.net subParty)
      (WordInterface.adaptiveExec subParty subAdv) where
  queryMap p := .inl (.party p.1 p.2)
  replyBack _ r := r
  channelMap _ := .inl false
  wordMap _ w := w
  replyMap _ w := w
  channelMap_channel _ := rfl
  wordMap_request _ := rfl
  decodeReply_replyMap _ _ := rfl
  wordMap_poly := by realize_ppt
  replyMap_poly := by realize_ppt

private theorem adapt_liftSubPartyPortMap {AdvQ AdvR α : Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (subAdv : WordPort AdvQ AdvR)
    (prog : ProbOracleComp (partySpec n SubIn SubOut) α) :
    (liftSubPartyPortMap subParty subAdv).adapt prog = liftSubParty prog := by
  rw [WordInterface.PortMap.adapt, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · prog)
    (funext fun | .inl _ => rfl | .inr _ => id_map _)

private theorem support_lowerWith_liftSubParty {AdvQ AdvR α : Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (subAdv : WordPort AdvQ AdvR)
    (limit : ℕ) (prog : ProbOracleComp (partySpec n SubIn SubOut) α) :
    OracleComp.support (ProbOracleComp.lowerWith (WordInterface.adaptiveExec subParty subAdv) limit
        (liftSubParty prog)) =
      OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net subParty) limit prog) :=
  adapt_liftSubPartyPortMap subParty subAdv prog ▸
    (liftSubPartyPortMap subParty subAdv).support_lowerWith_adapt (fun _ _ => rfl) limit prog

private abbrev routerMetaEnc (n : ℕ) (encViewρ : Viewρ ↪ List Bool) :
    Finset (Fin n) × (Fin n → List Viewρ) ↪ List Bool :=
  encProd (encFinite (Finset (Fin n))) (encPi (Index := Fin n) (encList encViewρ))

private def routerMetaDecoder (n : ℕ) (dViewρ : Decoder encViewρ) :
    Decoder (routerMetaEnc n encViewρ) :=
  Decoder.pair (Decoder.finite (Finset (Fin n))) (Decoder.pi (Index := Fin n) (Decoder.list dViewρ))

private def routerStateCodec {S : Type}
    (inner : WordCodec S) (dViewρ : Decoder encViewρ) :
    WordCodec (AdaptiveRouterState S Viewρ n) where
  enc :=
    (⟨fun s => (s.inner, s.corrupted, s.trace), fun a b h => by
      cases a; cases b; cases h; rfl⟩ : _ ↪ _).trans
      (encProd inner.enc (routerMetaEnc n encViewρ))
  decode w :=
    let m := (routerMetaDecoder n dViewρ).decode (dropDelimited w)
    ⟨inner.decode (undelimit w), m.1, m.2⟩
  decode_enc s := by
    cases s with | mk inn cor tr =>
    let w := delimit (inner.enc inn) ++ routerMetaEnc n encViewρ (cor, tr)
    change AdaptiveRouterState.mk (inner.decode (undelimit w))
      ((routerMetaDecoder n dViewρ).decode (dropDelimited w)).1
      ((routerMetaDecoder n dViewρ).decode (dropDelimited w)).2 = _
    dsimp only [w]
    rw [undelimit_delimit_append, dropDelimited_delimit_append, inner.decode_enc,
      (routerMetaDecoder n dViewρ).decode_enc]

private theorem routerStateCodec_enc_eq {S : Type} (inner : WordCodec S) (dViewρ : Decoder encViewρ)
    (s : AdaptiveRouterState S Viewρ n) :
    (routerStateCodec inner dViewρ).enc s =
      encProd inner.enc (routerMetaEnc n encViewρ) (s.inner, s.corrupted, s.trace) := rfl

private theorem computable_view_comp {α : Type} {encIn : α ↪ List Bool}
    (cert : ρ.PPTCertificate party net subParty dViewρ)
    (κ : α → ℕ) (i : α → Fin n) (w : α → List Bool)
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hi : ComputableInPolyTime i encIn (encFinite (Fin n)))
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime
      (fun a => ρ.view (κ a) (i a) ((cert.machine.codec (κ a) ∅).decode (w a)))
      encIn encViewρ :=
  cert.view_poly.comp (g := fun a => (⟨κ a, i a, w a⟩ : AdaptiveStateArg n)) (by realize_ppt)

private theorem computable_onCorrupt_comp {α : Type} {encIn : α ↪ List Bool}
    (cert : ρ.PPTCertificate party net subParty dViewρ)
    (κ : α → ℕ) (i : α → Fin n) (w : α → List Bool)
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hi : ComputableInPolyTime i encIn (encFinite (Fin n)))
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime
      (fun a => (cert.machine.codec (κ a) ∅).enc
        (ρ.onCorrupt (κ a) (i a) ((cert.machine.codec (κ a) ∅).decode (w a))))
      encIn encBits :=
  cert.onCorrupt_poly.comp (g := fun a => (⟨κ a, i a, w a⟩ : AdaptiveStateArg n)) (by realize_ppt)

private theorem computable_routerNormalize
    (cert : ρ.PPTCertificate party net subParty dViewρ) :
    ComputableInPolyTime
      (fun x : PPTParam 0 × List Bool =>
        (routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dViewρ).enc
          ((routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dViewρ).decode x.2))
      (encProd (encPPTParam 0) encBits) encBits := by
  have hinner : ComputableInPolyTime
      (fun x : PPTParam 0 × List Bool =>
        (cert.machine.codec x.1.secParam ∅).enc
          ((cert.machine.codec x.1.secParam ∅).decode (undelimit x.2)))
      (encProd (encPPTParam 0) encBits) encBits :=
    (cert.machine.normalize.comp (by realize_ppt : ComputableInPolyTime
      (fun x : PPTParam 0 × List Bool => (x.1, undelimit x.2)) _ _)).of_enc_eq fun x => by
        rw [Function.comp_apply, Subsingleton.elim x.1.corrupted ∅]
  have _ := (routerMetaDecoder n dViewρ).computableInPolyTime
  exact (by realize_ppt [routerMetaEnc] : ComputableInPolyTime
    (fun x : PPTParam 0 × List Bool =>
      encProd encBits (routerMetaEnc n encViewρ)
        ((cert.machine.codec x.1.secParam ∅).enc
            ((cert.machine.codec x.1.secParam ∅).decode (undelimit x.2)),
          (routerMetaDecoder n dViewρ).decode (dropDelimited x.2)))
    (encProd (encPPTParam 0) encBits) encBits).of_enc_eq fun _ => rfl

private theorem isPPTOn_absorbAdaptiveInit {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    (cert : ρ.PPTCertificate party net subParty dViewρ) :
    IsPPTOn (encPPTParam 0) encBits fun p =>
      (routerStateCodec (cert.machine.codec p.secParam ∅) dViewρ).enc <$>
        (do let s₀ ← (ρ.machine p.secParam).init
            return hybridRouterInit ρ p.secParam (C₀ p.secParam) s₀) := by
  let step (l : List (Fin n)) (x : PPTParam 0 × List Bool) : List Bool :=
    (cert.machine.codec x.1.secParam ∅).enc
      (l.foldl
        (fun acc i => if i ∈ C₀ x.1.secParam then ρ.onCorrupt x.1.secParam i acc else acc)
        ((cert.machine.codec x.1.secParam ∅).decode x.2))
  have happly : ∀ l, ComputableInPolyTime (step l) (encProd (encPPTParam 0) encBits) encBits := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      exact cert.machine.normalize.of_enc_eq fun x => by
        dsimp only [step, List.foldl_nil]
        rw [Subsingleton.elim x.1.corrupted ∅]
    | append_singleton l i ih =>
      have _ := computable_onCorrupt_comp cert (fun x => x.1.secParam) (fun _ => i) (step l)
        (by realize_ppt) (ComputableInPolyTime.const i) ih
      refine (by realize_ppt : ComputableInPolyTime
        (fun x : PPTParam 0 × List Bool =>
          if i ∈ C₀ x.1.secParam then
            (cert.machine.codec x.1.secParam ∅).enc
              (ρ.onCorrupt x.1.secParam i ((cert.machine.codec x.1.secParam ∅).decode (step l x)))
          else step l x)
        (encProd (encPPTParam 0) encBits) encBits).of_enc_eq fun x => by
        simp only [step, List.foldl_append, List.foldl_cons, List.foldl_nil]
        split_ifs <;> simp only [(cert.machine.codec x.1.secParam ∅).decode_enc]
  have hs₁ := happly (List.finRange n)
  let s₁ := step (List.finRange n)
  have htr : ComputableInPolyTime
      (fun x : PPTParam 0 × List Bool => fun i : Fin n =>
        [ρ.view x.1.secParam i ((cert.machine.codec x.1.secParam ∅).decode (s₁ x))])
      (encProd (encPPTParam 0) encBits) (encPi (Index := Fin n) (encList encViewρ)) :=
    ComputableInPolyTime.pi fun i => by
      have _ := computable_view_comp cert (fun x => x.1.secParam) (fun _ => i) s₁
        (by realize_ppt) (ComputableInPolyTime.const i) hs₁
      realize_ppt
  refine (cert.machine.init.map_with (f := fun p w => encProd encBits (routerMetaEnc n encViewρ)
      (s₁ (p, w), C₀ p.secParam, fun i =>
        [ρ.view p.secParam i ((cert.machine.codec p.secParam ∅).decode (s₁ (p, w)))]))
    (by realize_ppt [routerMetaEnc])).congr fun p => ?_
  simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
    PMF.pure_map, PMF.map_comp, Function.comp_def]
  refine congrArg (PMF.map · _) (funext fun s₀ => ?_)
  rw [Subsingleton.elim p.corrupted ∅]
  simp only [s₁, step, (cert.machine.codec p.secParam ∅).decode_enc]
  rfl

private theorem computable_corruptHybridStateWord [Nonempty (Fin n)]
    (cert : ρ.PPTCertificate party net subParty dViewρ) {chOut : Type} [Finite chOut] :
    ComputableInPolyTime
      (fun x : HandlerCall chOut =>
        let i := (Decoder.finite (Fin n)).decode x.2.1.2.tail.tail
        let s := (routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).decode x.2.2
        (routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).enc
          (corruptHybridState ρ x.1.secParam i s))
      (encCall chOut) encBits := by
  have _ := computable_routerNormalize cert
  have _ := computable_onCorrupt_comp cert (encIn := encCall chOut)
    (fun x => x.1.secParam) (fun x => (Decoder.finite (Fin n)).decode x.2.1.2.tail.tail)
    (fun x => undelimit x.2.2)
    (by realize_ppt [encCall]) (by realize_ppt [encCall]) (by realize_ppt [encCall])
  refine (by realize_ppt [encCall, routerMetaEnc] : ComputableInPolyTime
    (fun x : HandlerCall chOut =>
      let i := (Decoder.finite (Fin n)).decode x.2.1.2.tail.tail
      let m := (routerMetaDecoder n dViewρ).decode (dropDelimited x.2.2)
      if i ∈ m.1 then
        (routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).enc
          ((routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).decode x.2.2)
      else
        encProd encBits (routerMetaEnc n encViewρ)
          ((cert.machine.codec x.1.secParam ∅).enc
            (ρ.onCorrupt x.1.secParam i
              ((cert.machine.codec x.1.secParam ∅).decode (undelimit x.2.2))),
            insert i m.1, m.2))
    (encCall chOut) encBits).of_enc_eq fun x => by
    dsimp only [corruptHybridState, routerStateCodec]
    split_ifs <;> rfl

private structure RouterStep
    (cert : ρ.PPTCertificate party net subParty dViewρ)
    (dView₁ : Decoder encView₁) {chOut : Type} [Finite chOut]
    (step : PPTParam 0 → chOut → List Bool → List Bool →
      FunctionOracleComp (WordInterface.adaptiveExec subParty
        (WordPort.adaptiveNet subParty nq dView₁)).Channel (List Bool × List Bool)) : Prop where
  ppt : IsOraclePPTOn (Operation := (WordInterface.adaptiveExec subParty
      (WordPort.adaptiveNet subParty nq dView₁)).Channel)
    (encCall chOut) (encProd encBits encBits) (fun x => step x.1 x.2.1.1 x.2.1.2 x.2.2)
  preserve : ∀ (p : PPTParam 0) (ch : chOut) (w : List Bool)
    (s : AdaptiveRouterState (ρ.machine p.secParam).State Viewρ n),
    ∀ result ∈ OracleComp.support
      (step p ch w ((routerStateCodec (cert.machine.codec p.secParam ∅) dViewρ).enc s)),
      result.2.length ≤ ((routerStateCodec (cert.machine.codec p.secParam ∅) dViewρ).enc s).length +
        routerGrowth cert p w

private theorem RouterStep.congr {cert : ρ.PPTCertificate party net subParty dViewρ}
    {chOut : Type} [Finite chOut] {step step' : PPTParam 0 → chOut → List Bool → List Bool →
      FunctionOracleComp (WordInterface.adaptiveExec subParty
        (WordPort.adaptiveNet subParty nq dView₁)).Channel (List Bool × List Bool)}
    (h : RouterStep cert dView₁ step)
    (heq : ∀ p ch w state, step' p ch w state = step p ch w state) :
    RouterStep cert dView₁ step' where
  ppt := h.ppt.congr fun x _ _ _ => by rw [heq]
  preserve p ch w s result hresult := h.preserve p ch w s result (heq p ch w _ ▸ hresult)

private theorem RouterStep.cond {cert : ρ.PPTCertificate party net subParty dViewρ}
    {chOut : Type} [Finite chOut] {c : HandlerCall chOut → Bool}
    (hc : ComputableInPolyTime c (encCall chOut) encBool)
    {stepT stepF : PPTParam 0 → chOut → List Bool → List Bool →
      FunctionOracleComp (WordInterface.adaptiveExec subParty
        (WordPort.adaptiveNet subParty nq dView₁)).Channel (List Bool × List Bool)}
    (hT : RouterStep cert dView₁ stepT) (hF : RouterStep cert dView₁ stepF) :
    RouterStep cert dView₁
      (fun p ch w state => if c (p, (ch, w), state) then stepT p ch w state
        else stepF p ch w state) where
  ppt := IsOraclePPTOn.cond hc hT.ppt hF.ppt
  preserve p ch w s result hresult := by
    split_ifs at hresult
    · exact hT.preserve p ch w s result hresult
    · exact hF.preserve p ch w s result hresult

private theorem RouterStep.pureReply (cert : ρ.PPTCertificate party net subParty dViewρ)
    (nq : WordPort NQ NR) (dView₁ : Decoder encView₁) {chOut : Type} [Finite chOut]
    (rep : HandlerCall chOut → List Bool)
    (hrep : ComputableInPolyTime rep (encCall chOut) encBits) :
    RouterStep cert dView₁ (nq := nq)
      (fun p ch w state => pure (rep (p, (ch, w), state),
        (routerStateCodec (n := n) (cert.machine.codec p.secParam ∅) dViewρ).enc
          ((routerStateCodec (n := n) (cert.machine.codec p.secParam ∅) dViewρ).decode state)))
    where
  ppt := by
    have _ := computable_routerNormalize cert
    realize_ppt [encCall]
  preserve p ch w s result hresult := by
    rw [(routerStateCodec (n := n) (cert.machine.codec p.secParam ∅) dViewρ).decode_enc]
      at hresult
    rw [OracleComp.eq_of_mem_supportWith_pure hresult]
    exact Nat.le_add_right _ _

private theorem RouterStep.innerCall (cert : ρ.PPTCertificate party net subParty dViewρ)
    (nq : WordPort NQ NR) (dView₁ : Decoder encView₁) {chOut : Type} [Finite chOut]
    (cE : (WordInterface.protocol party net).Channel)
    (reqMap : List Bool → List Bool) (hreq : ComputableInPolyTime reqMap encBits encBits)
    (hgrow : ∀ p w, cert.machine.growth p (reqMap w) ≤
      cert.machine.growth p w + cert.machine.growth p w.tail +
        cert.machine.growth p w.tail.tail.tail)
    (repMap : List Bool → List Bool) (hrep : ComputableInPolyTime repMap encBits encBits) :
    let iIn := WordInterface.adaptiveExec subParty (WordPort.adaptiveNet subParty nq dView₁)
    RouterStep cert dView₁ (nq := nq) (chOut := chOut)
      (fun p _ w state =>
        let q := (WordInterface.protocol party net).decodeQuery cE (reqMap w)
        let st := (routerStateCodec (cert.machine.codec p.secParam ∅) dViewρ).decode state
        (fun result =>
          (repMap ((WordInterface.protocol party net).reply q result.1),
            (routerStateCodec (cert.machine.codec p.secParam ∅) dViewρ).enc
              (ρ.recordSnapshot p.secParam result.2 st.corrupted st.trace))) <$>
          ProbOracleComp.lowerWith iIn p.replyBound
            (liftSubParty (((ρ.machine p.secParam).handle q).run st.inner))) where
  ppt := by
    have hbase := (CertifiedStep.adapt (chOut := chOut) cert.machine
      (liftSubPartyPortMap subParty (WordPort.adaptiveNet subParty nq dView₁)) id
      ComputableInPolyTime.id' (fun _ => rfl) (fun _ => rfl)
      (fun p _ w => List.length_take_le p.replyBound w) cE reqMap hreq
      (g := fun p w => cert.machine.growth p (reqMap w)) (fun _ _ => le_rfl)).ppt.preprocess
      (prepare := fun x : HandlerCall chOut => (x.1, (x.2.1.1, x.2.1.2), undelimit x.2.2))
      (by realize_ppt [encCall, encHandlerCall] : ComputableInPolyTime _ (encCall chOut) _)
    let nextTr (z : HandlerCall chOut × (List Bool × List Bool)) (j : Fin n) :=
      ((routerMetaDecoder n dViewρ).decode (dropDelimited z.1.2.2)).2 j ++
        [ρ.view z.1.1.secParam j ((cert.machine.codec z.1.1.secParam ∅).decode z.2.2)]
    have htr' : ComputableInPolyTime nextTr (encProd (encCall chOut) (encProd encBits encBits))
        (encPi (Index := Fin n) (encList encViewρ)) :=
      ComputableInPolyTime.pi fun j => by
        have _ := computable_view_comp cert
          (encIn := encProd (encCall chOut) (encProd encBits encBits))
          (fun z => z.1.1.secParam) (fun _ => j) (fun z => z.2.2)
          (by realize_ppt [encCall]) (ComputableInPolyTime.const j) (by realize_ppt [encCall])
        realize_ppt [encCall]
    refine (hbase.map_with (f := fun x res => (repMap res.1, encProd encBits
        (routerMetaEnc n encViewρ)
        (res.2, ((routerMetaDecoder n dViewρ).decode (dropDelimited x.2.2)).1, nextTr (x, res))))
      (by realize_ppt [encCall, routerMetaEnc])).congr fun x _ _ _ => ?_
    rw [Subsingleton.elim x.1.corrupted ∅, adapt_liftSubPartyPortMap]
    simp only [Functor.map_map]
    refine congrArg (fun prog => ProbOracleComp.runWith _ prog _)
      (congrArg (· <$> _) (funext fun result => ?_))
    simp only [nextTr, (cert.machine.codec x.1.secParam ∅).decode_enc,
      AdaptiveHybridProtocol.recordSnapshot]
    rfl
  preserve p _ w s result hresult := by
    supp_cases hresult [(routerStateCodec _ dViewρ).decode_enc] with ⟨x, hx, rfl⟩
    have h1 := cert.machine.preserve p (cE, reqMap w) s.inner _ <| by
      rw [wordHandle, (cert.machine.codec p.secParam p.corrupted).decode_enc,
        OracleComp.mem_supportWith_map_iff]
      exact ⟨x, (support_lowerWith_liftSubParty ..).subset hx, rfl⟩
    rw [Subsingleton.elim p.corrupted ∅] at h1
    dsimp only at h1
    have htr : (encPi (Index := Fin n) (encList encViewρ)
        (fun j => s.trace j ++ [ρ.view p.secParam j x.2])).length ≤
        (encPi (Index := Fin n) (encList encViewρ) s.trace).length +
          n * (4 * cert.viewBound p.secParam + 2) := by
      rw [encPi_apply, encPi_apply, Cslib.Encoding.length_encList, Cslib.Encoding.length_encList]
      simp only [List.map_ofFn, List.length_ofFn, List.sum_ofFn, Function.comp_def]
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun (j : Fin (Fintype.card (Fin n))) _ =>
        let j' := (Fintype.equivFin (Fin n)).symm j
        have := cert.view_le p.secParam j' x.2
        show (encList encViewρ (s.trace j' ++ [ρ.view p.secParam j' x.2])).length ≤
          (encList encViewρ (s.trace j')).length + (2 * cert.viewBound p.secParam + 1) by
          enc_len [encList_append]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum
      have : 2 * (Fintype.card (Fin n) * (2 * cert.viewBound p.secParam + 1)) =
          n * (4 * cert.viewBound p.secParam + 2) := by
        rw [Fintype.card_fin]
        ring
      omega
    have := hgrow p w
    enc_len [routerStateCodec_enc_eq, routerMetaEnc, routerGrowth,
      AdaptiveHybridProtocol.recordSnapshot]

private theorem RouterStep.partyGuard (cert : ρ.PPTCertificate party net subParty dViewρ)
    (nq : WordPort NQ NR) (dView₁ : Decoder encView₁) {chOut : Type} [Finite chOut]
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (whenCorrupt : Bool) (reqMap : List Bool → List Bool)
    (hreq : ComputableInPolyTime reqMap encBits encBits)
    (hgrow : ∀ p w, cert.machine.growth p (reqMap w) ≤
      cert.machine.growth p w + cert.machine.growth p w.tail +
        cert.machine.growth p w.tail.tail.tail)
    {R : Type} (wrap : Option Out → R) (encR : R → List Bool)
    (repMap : List Bool → List Bool) (hrep : ComputableInPolyTime repMap encBits encBits)
    (hrepEq : ∀ o, encR (wrap o) = repMap (party.reply o)) :
    let iIn := WordInterface.adaptiveExec subParty (WordPort.adaptiveNet subParty nq dView₁)
    RouterStep cert dView₁ (nq := nq) (chOut := chOut)
      (fun p _ w state =>
        let q := party.queryDecoder.decode (reqMap w)
        let st := (routerStateCodec (cert.machine.codec p.secParam ∅) dViewρ).decode state
        let call := do
          let (out, s') ← liftSubParty (((ρ.machine p.secParam).handle (.inl q)).run st.inner)
          pure (wrap out, ρ.recordSnapshot p.secParam s' st.corrupted st.trace)
        (fun res => (encR res.1,
          (routerStateCodec (cert.machine.codec p.secParam ∅) dViewρ).enc res.2)) <$>
          ProbOracleComp.lowerWith iIn p.replyBound
            (if whenCorrupt then if q.1 ∈ st.corrupted then call else pure (wrap none, st)
              else if q.1 ∈ st.corrupted then pure (wrap none, st) else call)) := by
  have hcond : ComputableInPolyTime
      (fun x : HandlerCall chOut =>
        decide ((party.queryDecoder.decode (reqMap x.2.1.2)).1 ∈
          ((routerMetaDecoder n dViewρ).decode (dropDelimited x.2.2)).1) == whenCorrupt)
      (encCall chOut) encBool := by realize_ppt [encCall]
  refine (RouterStep.cond hcond
    (RouterStep.innerCall cert nq dView₁ (.inl ()) reqMap hreq hgrow repMap hrep)
    (RouterStep.pureReply cert nq dView₁ _
      (ComputableInPolyTime.const (repMap (party.reply none))))).congr fun p _ w state => ?_
  cases whenCorrupt <;>
    by_cases hmem : (party.queryDecoder.decode (reqMap w)).1 ∈
      ((routerMetaDecoder n dViewρ).decode (dropDelimited state)).1 <;>
    simp only [hmem, hrepEq, routerStateCodec, decide_true, decide_false, beq_self_eq_true,
      Bool.true_beq, Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, ProbOracleComp.simulate_pure,
      bind_pure_comp, Functor.map_map, map_pure] <;> rfl

private theorem isOraclePPTOn_subNetQuery
    (nq : WordPort NQ NR) (dView₁ : Decoder encView₁) {chOut : Type} [Finite chOut]
    {q : HandlerCall chOut → AdaptiveNetQ n SubIn NQ}
    (hq : ComputableInPolyTime (fun x => (WordPort.adaptiveNet subParty nq dView₁).query (q x))
      (encCall chOut) encBits)
    {repW : HandlerCall chOut → AdaptiveNetR SubOut NR View₁ → List Bool}
    (hrep : ComputableInPolyTime (fun z : HandlerCall chOut × AdaptiveNetR SubOut NR View₁ =>
      repW z.1 z.2)
      (encProd (encCall chOut) (WordPort.adaptiveNet subParty nq dView₁).reply) encBits)
    {nextW : HandlerCall chOut → List Bool}
    (hnext : ComputableInPolyTime nextW (encCall chOut) encBits) :
    let subNet := WordPort.adaptiveNet subParty nq dView₁
    let iIn := WordInterface.adaptiveExec subParty subNet
    IsOraclePPTOn (Operation := iIn.Channel) (encCall chOut) (encProd encBits encBits)
      (fun x => (fun r => (repW x r, nextW x)) <$>
        ProbOracleComp.lowerWith iIn x.1.replyBound
          (ProbOracleComp.query (spec := adaptiveExecSpec n SubIn SubOut
            (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View₁)) (.inr (q x)))) := by
  intro subNet iIn
  have hquery : IsOraclePPTOn (Operation := iIn.Channel) (encCall chOut) encBits fun x =>
      iIn.reply (.inr (q x)) <$> ProbOracleComp.lowerWith iIn x.1.replyBound
        (ProbOracleComp.query (spec := adaptiveExecSpec n SubIn SubOut
          (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View₁)) (.inr (q x))) :=
    iIn.isOraclePPTOn_lowerWith_query
      (ComputableInPolyTime.const (encOut := encFinite iIn.Channel) (.inr ())) hq
      (by realize_ppt [encCall])
  have hpost : ComputableInPolyTime
      (fun z : HandlerCall chOut × List Bool =>
        (repW z.1 (subNet.replyDecoder.decode z.2), nextW z.1))
      (encProd (encCall chOut) encBits) (encProd encBits encBits) := by
    realize_ppt [encCall]
  refine (hquery.map_with (f := fun x repB =>
    (repW x (subNet.replyDecoder.decode repB), nextW x)) hpost).congr fun x _ _ _ => ?_
  simp only [Functor.map_map]
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) (congrArg (· <$> _) (funext fun r => ?_))
  dsimp only [iIn, WordInterface.adaptiveExec, WordInterface.sum, WordInterface.net]
  rw [subNet.replyDecoder.decode_enc]

private theorem isOraclePPTOn_absorbAdaptive_subNetForward
    (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (cert : ρ.PPTCertificate party net subParty dViewρ)
    (nq : WordPort NQ NR) (dView₁ : Decoder encView₁) {chOut : Type} [Finite chOut] :
    let outerNet := outerNetPort party net subParty nq dViewρ dView₁
    let iIn := WordInterface.adaptiveExec subParty (WordPort.adaptiveNet subParty nq dView₁)
    IsOraclePPTOn (Operation := iIn.Channel) (encCall chOut) (encProd encBits encBits)
      fun x =>
        (fun res => (outerNet.reply res.1,
          (routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dViewρ).enc res.2)) <$>
          ProbOracleComp.lowerWith iIn x.1.replyBound
            (((absorbAdaptiveMachine mode (C₀ x.1.secParam) ρ x.1.secParam).handle
              (.inr (.net (.inr ((WordPort.sum subParty nq).queryDecoder.decode
                x.2.1.2.tail.tail.tail))))).run
              ((routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dViewρ).decode
                x.2.2)) := by
  intro outerNet iIn
  let subNet := WordPort.adaptiveNet subParty nq dView₁
  have hqMap : ComputableInPolyTime
      (fun q : (Fin n × SubIn) ⊕ NQ => subNet.query (routedToAdaptiveNetQ q))
      (WordPort.sum subParty nq).query encBits :=
    (by realize_ppt : ComputableInPolyTime
      (fun q : (Fin n × SubIn) ⊕ NQ =>
        Sum.elim (fun p => false :: subParty.query p) (fun r => true :: true :: nq.query r) q)
      (encSum subParty.query nq.query) encBits).of_enc_eq fun q => by cases q <;> rfl
  have hrepMap : ComputableInPolyTime
      (fun r : AdaptiveNetR SubOut NR View₁ =>
        outerNet.reply (.net (.inr (AdaptiveNetR.toRoutedNetR r))))
      subNet.reply encBits :=
    ((by realize_ppt : ComputableInPolyTime
      (fun w : List Bool =>
        if !w.headD false then true :: true :: true :: false :: w.tail
        else if !w.tail.headD false then true :: true :: true :: false :: subParty.reply none
        else true :: true :: true :: true :: w.tail.tail) encBits encBits).comp
      ((ComputableInPolyTime.id' : ComputableInPolyTime id subNet.reply subNet.reply).of_enc_eq
        (encD := encBits) fun _ => rfl)).of_enc_eq fun r => by cases r <;> rfl
  have _ := computable_routerNormalize cert
  refine (isOraclePPTOn_subNetQuery nq dView₁
    (q := fun x => routedToAdaptiveNetQ
      ((WordPort.sum subParty nq).queryDecoder.decode x.2.1.2.tail.tail.tail))
    (repW := fun _ r => outerNet.reply (.net (.inr (AdaptiveNetR.toRoutedNetR r))))
    (by realize_ppt [encCall]) (by realize_ppt [encCall])
    (by realize_ppt [encCall] : ComputableInPolyTime
      (fun x : HandlerCall chOut =>
        (routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dViewρ).enc
          ((routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dViewρ).decode x.2.2))
      (encCall chOut) encBits)).congr fun x _ _ _ => ?_
  simp only [absorbAdaptiveMachine, StateT.run, StateT.lift, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_map, bind_pure_comp, Functor.map_map]
  rfl

private theorem isOraclePPTOn_absorbAdaptive_corruptWith [Nonempty (Fin n)]
    (cert : ρ.PPTCertificate party net subParty dViewρ)
    (nq : WordPort NQ NR) (dView₁ : Decoder encView₁) {chOut : Type} [Finite chOut]
    {nextW : HandlerCall chOut → List Bool}
    (hnext : ComputableInPolyTime nextW (encCall chOut) encBits) :
    let outerNet := outerNetPort party net subParty nq dViewρ dView₁
    let iIn := WordInterface.adaptiveExec subParty (WordPort.adaptiveNet subParty nq dView₁)
    IsOraclePPTOn (Operation := iIn.Channel) (encCall chOut) (encProd encBits encBits)
      fun x =>
        let i := (Decoder.finite (Fin n)).decode x.2.1.2.tail.tail
        let s' := (routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).decode (nextW x)
        (fun rep => (outerNet.reply (.corrupt
            (combineHybridCorruptRep (ρ.corruptionReport x.1.secParam i s') rep)), nextW x)) <$>
          ProbOracleComp.lowerWith iIn x.1.replyBound
            (ProbOracleComp.query (spec := adaptiveExecSpec n SubIn SubOut
              (AdaptiveNetQ n SubIn NQ) (AdaptiveNetR SubOut NR View₁)) (.inr (.corrupt i))) := by
  intro outerNet iIn
  let subNet := WordPort.adaptiveNet subParty nq dView₁
  let idx (x : HandlerCall chOut) : Fin n := (Decoder.finite (Fin n)).decode x.2.1.2.tail.tail
  have hidx : ComputableInPolyTime idx (encCall chOut) (encFinite (Fin n)) := by
    realize_ppt [encCall]
  have hcombPoly : ComputableInPolyTime
      (fun p : CorruptionReport Viewρ × AdaptiveNetR SubOut NR View₁ =>
        outerNet.reply (.corrupt (combineHybridCorruptRep p.1 p.2)))
      (encProd (encCorruptionReport Viewρ encViewρ) subNet.reply) encBits :=
    let encP := encProd (encCorruptionReport Viewρ encViewρ) subNet.reply
    ((by realize_ppt : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          if p.2.headD false && !p.2.tail.headD false && p.2.tail.tail.headD false then
            true :: false :: true :: delimit (delimit p.1 ++ p.2.tail.tail.tail)
          else [true, false])
        (encProd encBits encBits) encBits).comp
      ((ComputableInPolyTime.id' : ComputableInPolyTime id encP encP).of_enc_eq
        (encD := encProd encBits encBits)
        (g := fun p => (encCorruptionReport Viewρ encViewρ p.1, subNet.reply p.2))
        fun _ => by simp only [encP, encProd_apply, encBits_apply])).of_enc_eq fun ⟨outerRep, r⟩ =>
      match r with
      | .party _ | .corrupt none | .net _ => rfl
      | .corrupt (some repSub) =>
        List.append_nil (true :: false :: true ::
          delimit (delimit (encCorruptionReport Viewρ encViewρ outerRep) ++
            encCorruptionReport View₁ encView₁ repSub))
  have _ := computable_view_comp cert (fun x => x.1.secParam) idx (fun x => undelimit (nextW x))
    (by realize_ppt [encCall]) hidx (by realize_ppt [encCall])
  have _ : ComputableInPolyTime
      (fun x : HandlerCall chOut =>
        if ρ.memory = .nonErasing then
          some (((routerMetaDecoder n dViewρ).decode (dropDelimited (nextW x))).2 (idx x))
        else none)
      (encCall chOut) (encSilentOption (encList encViewρ)) := by
    cases ρ.memory
    · exact ComputableInPolyTime.const none
    · have _ : ComputableInPolyTime
          (fun x : HandlerCall chOut =>
            ((routerMetaDecoder n dViewρ).decode (dropDelimited (nextW x))).2 (idx x))
          (encCall chOut) (encList encViewρ) :=
        ComputableInPolyTime.pi_apply' (by realize_ppt [encCall]) hidx
      realize_ppt [encCall]
  have hrepPoly : ComputableInPolyTime
      (fun x : HandlerCall chOut => ρ.corruptionReport x.1.secParam (idx x)
        ((routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).decode (nextW x)))
      (encCall chOut) (encCorruptionReport Viewρ encViewρ) := by
    dsimp only [AdaptiveHybridProtocol.corruptionReport, routerStateCodec]
    realize_ppt [encCall]
  refine isOraclePPTOn_subNetQuery nq dView₁ (q := fun x => .corrupt (idx x))
    (repW := fun x rep => outerNet.reply (.corrupt (combineHybridCorruptRep
      (ρ.corruptionReport x.1.secParam (idx x)
        ((routerStateCodec (cert.machine.codec x.1.secParam ∅) dViewρ).decode (nextW x))) rep)))
    ?_ ?_ hnext
  · change ComputableInPolyTime
      (fun x : HandlerCall chOut => true :: false :: encFinite (Fin n) (idx x))
      (encCall chOut) encBits
    realize_ppt [encCall]
  · exact (hcombPoly.comp (ComputableInPolyTime.pair
      (hrepPoly.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _))).of_enc_eq fun _ => rfl

private theorem isOraclePPTOn_absorbAdaptive_corrupt [Nonempty (Fin n)]
    (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (cert : ρ.PPTCertificate party net subParty dViewρ)
    (nq : WordPort NQ NR) (dView₁ : Decoder encView₁) {chOut : Type} [Finite chOut] :
    let outerNet := outerNetPort party net subParty nq dViewρ dView₁
    let iIn := WordInterface.adaptiveExec subParty (WordPort.adaptiveNet subParty nq dView₁)
    IsOraclePPTOn (Operation := iIn.Channel) (encCall chOut) (encProd encBits encBits)
      fun x =>
        (fun res => (outerNet.reply res.1,
          (routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dViewρ).enc res.2)) <$>
          ProbOracleComp.lowerWith iIn x.1.replyBound
            (((absorbAdaptiveMachine mode (C₀ x.1.secParam) ρ x.1.secParam).handle
              (.inr (.corrupt ((Decoder.finite (Fin n)).decode x.2.1.2.tail.tail)))).run
              ((routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dViewρ).decode
                x.2.2)) := by
  intro outerNet iIn
  cases mode with
  | static =>
    have _ := computable_routerNormalize cert
    let norm (x : HandlerCall chOut) : List Bool :=
      (routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dViewρ).enc
        ((routerStateCodec (n := n) (cert.machine.codec x.1.secParam ∅) dViewρ).decode x.2.2)
    have hnorm : ComputableInPolyTime norm (encCall chOut) encBits := by realize_ppt [encCall, norm]
    refine (IsOraclePPTOn.cond
      (by realize_ppt [encCall] : ComputableInPolyTime (fun x : HandlerCall chOut =>
        decide ((Decoder.finite (Fin n)).decode x.2.1.2.tail.tail ∈
          ((routerMetaDecoder n dViewρ).decode (dropDelimited x.2.2)).1)) (encCall chOut) encBool)
      (isOraclePPTOn_absorbAdaptive_corruptWith cert nq dView₁ hnorm)
      (RouterStep.pureReply cert nq dView₁ _
        (ComputableInPolyTime.const (outerNet.reply (.corrupt none)))).ppt).congr fun x _ _ _ => ?_
    dsimp only [absorbAdaptiveMachine, StateT.run, norm]
    rw [(routerStateCodec _ dViewρ).decode_enc]
    by_cases hmem : (Decoder.finite (Fin n)).decode x.2.1.2.tail.tail ∈
        ((routerMetaDecoder n dViewρ).decode (dropDelimited x.2.2)).1 <;>
      simp only [hmem, routerStateCodec, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, ProbOracleComp.simulate_pure,
        bind_pure_comp, Functor.map_map, map_pure]
    rfl
  | adaptive =>
    refine (isOraclePPTOn_absorbAdaptive_corruptWith cert nq dView₁
      (computable_corruptHybridStateWord cert (chOut := chOut))).congr fun x _ _ _ => ?_
    simp only [absorbAdaptiveMachine, StateT.run, (routerStateCodec _ dViewρ).decode_enc,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, bind_pure_comp, Functor.map_map]
    rfl

private theorem handle_absorbAdaptiveMachine_net
    (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n))
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (cert : ρ.PPTCertificate party net subParty dViewρ) :
    let outerNet := outerNetPort party net subParty nq dViewρ dView₁
    let iIn := WordInterface.adaptiveExec subParty (WordPort.adaptiveNet subParty nq dView₁)
    let iOut := WordInterface.adaptiveExec party outerNet
    let codec : StateCodec (n := 0) (fun κ _ => absorbAdaptiveMachine mode (C₀ κ) ρ κ) :=
      fun κ _ => routerStateCodec (cert.machine.codec κ ∅) dViewρ
    RouterStep cert dView₁ (nq := nq) (chOut := iOut.Channel)
      (fun p _ w state => wordHandle (fun κ _ => absorbAdaptiveMachine mode (C₀ κ) ρ κ) iIn iOut
        codec p (.inr (), w) state) := by
  intro outerNet iIn iOut codec
  let _ : Nonempty (Fin n) := ⟨(party.queryDecoder.decode []).1⟩
  let onQ (q : List Bool → AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (p : PPTParam 0) (_ : iOut.Channel) (w state : List Bool) :=
    (fun res => (outerNet.reply res.1,
      (routerStateCodec (cert.machine.codec p.secParam ∅) dViewρ).enc res.2)) <$>
      ProbOracleComp.lowerWith iIn p.replyBound
        (((absorbAdaptiveMachine mode (C₀ p.secParam) ρ p.secParam).handle (.inr (q w))).run
          ((routerStateCodec (cert.machine.codec p.secParam ∅) dViewρ).decode state))
  have hSubNet : RouterStep cert dView₁
      (onQ fun w => .net (.inr ((subParty.sum nq).queryDecoder.decode w.tail.tail.tail))) :=
    ⟨isOraclePPTOn_absorbAdaptive_subNetForward mode C₀ cert nq dView₁, fun p _ w s _ hr => by
      supp_cases hr [onQ, absorbAdaptiveMachine, StateT.run, StateT.lift,
        (routerStateCodec _ dViewρ).decode_enc, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_map, bind_pure_comp, Functor.map_map]
      exact Nat.le_add_right _ _⟩
  have hCorrupt : RouterStep cert dView₁
      (onQ fun w => .corrupt ((Decoder.finite (Fin n)).decode w.tail.tail)) :=
    ⟨isOraclePPTOn_absorbAdaptive_corrupt mode C₀ cert nq dView₁, fun p _ w s _ hr => by
      simp only [onQ, absorbAdaptiveMachine, StateT.run,
        (routerStateCodec _ dViewρ).decode_enc] at hr
      cases mode
      · split_ifs at hr <;>
          supp_cases hr [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] <;>
          exact Nat.le_add_right _ _
      · supp_cases hr [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure]
        dsimp only [corruptHybridState]
        split_ifs
        · exact Nat.le_add_right _ _
        · have := cert.corrupt_le p.secParam ((Decoder.finite (Fin n)).decode w.tail.tail) s.inner
          have := (length_encFinite_lt (insert ((Decoder.finite (Fin n)).decode w.tail.tail)
            s.corrupted)).le
          enc_len [routerStateCodec_enc_eq, routerMetaEnc, routerGrowth]⟩
  refine (RouterStep.cond (c := fun x : HandlerCall iOut.Channel => x.2.1.2.headD false)
    (by realize_ppt [encCall])
    (RouterStep.cond (c := fun x => x.2.1.2.tail.headD false) (by realize_ppt [encCall])
      (RouterStep.cond (c := fun x => x.2.1.2.tail.tail.headD false) (by realize_ppt [encCall])
        hSubNet
        ((RouterStep.innerCall cert nq dView₁ (.inr ()) (fun w => w.tail.tail.tail) (by realize_ppt)
          (fun _ _ => by omega) (fun u => true :: true :: false :: u) (by realize_ppt)).congr
          (step' := onQ fun w => .net (.inl (net.queryDecoder.decode w.tail.tail.tail)))
          fun _ _ _ _ => by
            simp only [onQ, absorbAdaptiveMachine, StateT.run, ProbOracleComp.lowerWith,
              ProbOracleComp.simulate_map, bind_pure_comp, Functor.map_map]
            rfl))
      hCorrupt)
    (RouterStep.partyGuard cert nq dView₁ hparty true List.tail ComputableInPolyTime.bitsTail
      (fun _ _ => by omega) AdaptiveNetR.party outerNet.reply (fun u => false :: u)
      (by realize_ppt) fun _ => rfl)).congr fun p _ w state => ?_
  dsimp only [wordHandle, onQ, iOut, outerNet, outerNetPort, WordInterface.adaptiveExec,
    WordInterface.sum, WordInterface.net, WordPort.adaptiveNet, WordPort.ofEquiv,
    WordPort.ofDecoder, WordPort.sum, Decoder.mapEquiv, Decoder.map, Decoder.sum,
    Equiv.coe_fn_symm_mk]
  cases w.headD false
  · rfl
  · cases w.tail.headD false
    · rfl
    · cases w.tail.tail.headD false <;> rfl

private theorem absorbAdaptiveMachine_isPPT
    (mode : CorruptionMode) {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    (dView₁ : Decoder encView₁)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT party net subParty dViewρ) :
    Machine.IsPPTFamily (n := 0) (fun κ _ => UC.absorbAdaptiveMachine mode (C₀ κ) ρ κ)
      (WordInterface.adaptiveExec subParty (WordPort.adaptiveNet subParty nq dView₁))
      (WordInterface.adaptiveExec party (outerNetPort party net subParty nq dViewρ dView₁)) := by
  obtain ⟨cert⟩ := hρ
  let iIn := WordInterface.adaptiveExec subParty (WordPort.adaptiveNet subParty nq dView₁)
  let iOut := WordInterface.adaptiveExec party (outerNetPort party net subParty nq dViewρ dView₁)
  have hch : ∀ ch : iOut.Channel, RouterStep cert dView₁ (nq := nq) (chOut := iOut.Channel)
      (fun p _ w state => wordHandle (fun κ _ => UC.absorbAdaptiveMachine mode (C₀ κ) ρ κ)
        iIn iOut (fun κ _ => routerStateCodec (cert.machine.codec κ ∅) dViewρ)
        p (ch, w) state) := by
    rintro ((_ | _) | ⟨⟨⟩⟩)
    · exact (RouterStep.partyGuard cert nq dView₁ hparty false id ComputableInPolyTime.id'
        (fun _ _ => by simp only [id_eq]; omega) id party.reply id ComputableInPolyTime.id'
        fun _ => rfl).congr fun _ _ _ _ => rfl
    · exact (RouterStep.pureReply cert nq dView₁
        (fun x => encFinite (Finset (Fin n))
          ((routerMetaDecoder n dViewρ).decode (dropDelimited x.2.2)).1)
        (by realize_ppt [encCall])).congr fun _ _ _ _ => by
          simp only [wordHandle, iOut, WordInterface.adaptiveExec, WordInterface.adaptiveParty,
            WordInterface.sum, absorbAdaptiveMachine, StateT.run, ProbOracleComp.lowerWith,
            ProbOracleComp.simulate_pure, map_pure]
          rfl
    · exact handle_absorbAdaptiveMachine_net mode C₀ hparty cert
  exact ⟨{
    codec := fun κ _ => routerStateCodec (cert.machine.codec κ ∅) dViewρ
    init := isPPTOn_absorbAdaptiveInit hC₀ cert
    normalize := computable_routerNormalize cert
    growth := routerGrowth cert
    growth_poly := by
      have hsec := (by realize_ppt : ComputableInPolyTime
        (fun x : PPTParam 0 × List Bool => x.1.secParam)
        (encProd (encPPTParam 0) encBits) encUnary).polyBounded_length
      growth_poly [cert.machine.growth_poly, cert.viewBound_poly.comp hsec,
        cert.corruptGrowth_poly.comp hsec, List.length_tail]
    handle := IsOraclePPTOn.finite_cases (tagEncoding := encFinite iOut.Channel)
      (tag := fun x : HandlerCall iOut.Channel => x.2.1.1)
      (by realize_ppt [encCall]) fun ch => (hch ch).ppt
    preserve := fun p req => (hch req.1).preserve p req.1 req.2 }⟩

private theorem length_outerNet_combineCorrupt_le
    (dViewρ : Decoder encViewρ)
    (herasing : ρ.memory = .erasing) (κ : ℕ) (i : Fin n)
    (s' : AdaptiveRouterState (ρ.machine κ).State Viewρ n)
    (rep : AdaptiveNetR SubOut NR View₁) {B vB : ℕ}
    (hrep : ((WordPort.adaptiveNet subParty nq dView₁).reply rep).length ≤ B)
    (hvL : (encViewρ (ρ.view κ i s'.inner)).length ≤ vB) :
    ((outerNetPort party net subParty nq dViewρ dView₁).reply
        (.corrupt (combineHybridCorruptRep (ρ.corruptionReport κ i s') rep))).length ≤
      4 * B + 8 * vB +
        ((outerNetPort party net subParty nq dViewρ dView₁).reply (.corrupt none)).length + 16 := by
  match rep with
  | .party _ | .corrupt none | .net _ =>
    exact show ((outerNetPort party net subParty nq dViewρ dView₁).reply (.corrupt none)).length ≤
      _ by omega
  | .corrupt (some repSub) =>
    dsimp only [combineHybridCorruptRep, AdaptiveHybridProtocol.corruptionReport]
    have hmem : ¬(ρ.memory = .nonErasing) := by simp [herasing]
    change (true :: false :: true :: encCorruptionReport View₁ encView₁ repSub).length ≤ B at hrep
    change (true :: false :: true :: encProd
      (encProd (encProd encViewρ (encSilentOption (encList encViewρ)))
        (encCorruptionReport View₁ encView₁))
      (encSilentOption (encList (encAdaptiveHybridView Viewρ View₁ encViewρ encView₁)))
      ((⟨ρ.view κ i s'.inner,
          if ρ.memory = .nonErasing then some (s'.trace i) else none⟩, repSub), none)).length ≤ _
    enc_len [hmem, ite_false] at hrep ⊢

private theorem absorbAdaptiveMachine_isReplyBounded_of_erasing
    (mode : CorruptionMode) (C₀ : ℕ → Finset (Fin n)) (dView₁ : Decoder encView₁)
    (herasing : ρ.memory = .erasing)
    (hρR : Machine.IsReplyBounded (n := 0) (fun κ _ => ρ.machine κ)
      (WordInterface.net subParty) (WordInterface.protocol party net))
    {viewBound : ℕ → ℕ} (hviewPoly : PolyBounded (fun κ => (encUnary κ).length) viewBound)
    (hviewLe : ∀ κ i s, (encViewρ (ρ.view κ i s)).length ≤ viewBound κ) :
    Machine.IsReplyBounded (n := 0) (fun κ _ => UC.absorbAdaptiveMachine mode (C₀ κ) ρ κ)
      (WordInterface.adaptiveExec subParty (WordPort.adaptiveNet subParty nq dView₁))
      (WordInterface.adaptiveExec party (outerNetPort party net subParty nq dViewρ dView₁)) := by
  let subNet := WordPort.adaptiveNet subParty nq dView₁
  let iIn := WordInterface.adaptiveExec subParty subNet
  obtain ⟨bM, hbM, hleM⟩ := hρR
  obtain ⟨bIn, hbIn, hleIn⟩ := iIn.exists_polyBounded_reply_take (n := 0)
  let c0 := (party.reply none).length + (subParty.reply none).length + Nat.card (Finset (Fin n)) +
    ((outerNetPort party net subParty nq dViewρ dView₁).reply (.party none)).length +
    ((outerNetPort party net subParty nq dViewρ dView₁).reply (.corrupt none)).length + 16
  refine ⟨fun p => bM p + 4 * bIn p + 8 * viewBound p.secParam + c0,
    by growth_poly [hbM, hbIn, hviewPoly.comp (by realize_ppt : ComputableInPolyTime
      (fun p : PPTParam 0 => p.secParam) (encPPTParam 0) encUnary).polyBounded_length],
    fun p q s ⟨rx, sx⟩ hx => ?_⟩
  dsimp only [c0, absorbAdaptiveMachine] at s sx hx ⊢
  have hinner {q₀ R} (f : protocolSpec n In Out NetQ NetR q₀ → R) {rx' : R}
      (h : (rx', sx) ∈ OracleComp.support (ProbOracleComp.lowerWith iIn p.replyBound
        (liftSubParty ((ρ.machine p.secParam).handle q₀ s.inner) >>=
          fun x => pure (f x.1, ρ.recordSnapshot p.secParam x.2 s.corrupted s.trace)))) :
      ∃ a, rx' = f a ∧ ((WordInterface.protocol party net).reply q₀ a).length ≤ bM p := by
    supp_cases h [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure] with ⟨y, hy, rfl, _⟩
    exact ⟨y.1, rfl, hleM p q₀ s.inner y (support_lowerWith_liftSubParty .. ▸ hy)⟩
  have hpure {R} {rx' a : R} (h : (rx', sx) ∈ OracleComp.support (ProbOracleComp.lowerWith iIn
      p.replyBound (pure (a, s)))) : a = rx' :=
    (Prod.mk.inj
      (OracleComp.eq_of_mem_supportWith_pure (ProbOracleComp.lowerWith_pure .. ▸ h))).1.symm
  have hqSub {qIn : AdaptiveNetQ n SubIn NQ} {R} {f : AdaptiveNetR SubOut NR View₁ → R}
      {rx' : R} {s'} (h : (rx', sx) ∈ OracleComp.support (ProbOracleComp.lowerWith iIn p.replyBound
        (ProbOracleComp.query (spec := _) (.inr qIn) >>= fun rep => pure (f rep, s')))) :
      ∃ rep, rx' = f rep ∧ (subNet.reply rep).length ≤ bIn p := by
    supp_cases h [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, WordInterface.lowerQuery] with
      ⟨_, ⟨_, ⟨w, -, rfl⟩, rfl⟩, rfl, _⟩
    exact ⟨_, rfl, hleIn p (.inr qIn) w⟩
  rcases q with (⟨i, ix⟩ | _) | (⟨i, ix⟩ | i | (qOuter | qSub)) <;>
    dsimp only [StateT.run, StateT.lift, WordInterface.adaptiveExec, WordInterface.adaptiveParty,
      WordInterface.sum, WordInterface.net] at hx ⊢
  · split_ifs at hx
    · exact hpure hx ▸ by omega
    · obtain ⟨_, rfl, h1⟩ := hinner (q₀ := .inl (i, ix)) id hx
      exact h1.trans (by omega)
  · exact hpure hx ▸ (length_encFinite_lt s.corrupted).le.trans (by omega)
  · split_ifs at hx
    · obtain ⟨_, rfl, h1⟩ := hinner (q₀ := .inl (i, ix)) AdaptiveNetR.party hx
      exact (Nat.add_le_add_right h1 1).trans (by omega)
    · exact hpure hx ▸ by omega
  · cases mode
    · split_ifs at hx
      · obtain ⟨rep, rfl, hrep⟩ := hqSub hx
        exact (length_outerNet_combineCorrupt_le dViewρ herasing p.secParam i s rep hrep
          (hviewLe p.secParam i s.inner)).trans (by omega)
      · exact hpure hx ▸ by omega
    · obtain ⟨rep, rfl, hrep⟩ := hqSub hx
      exact (length_outerNet_combineCorrupt_le dViewρ herasing p.secParam i _ rep hrep
        (hviewLe p.secParam i _)).trans (by omega)
  · obtain ⟨_, rfl, h1⟩ := hinner (q₀ := .inr qOuter) (AdaptiveNetR.net ∘ Sum.inl) hx
    exact (Nat.add_le_add_right h1 3).trans (by omega)
  · rw [bind_map_left] at hx
    obtain ⟨rep, rfl, hrep⟩ := hqSub hx
    rcases rep with out | _ | nr
    · exact (Nat.add_le_add_right (Nat.le_of_succ_le hrep) 4).trans (by omega)
    · exact show (subParty.reply none).length + 4 ≤ _ by omega
    · exact (Nat.add_le_add_right (Nat.le_of_succ_le (Nat.le_of_succ_le hrep)) 4).trans (by omega)

end AbsorbHybrid

/-- Library infrastructure (no cited result), toward #5293 and #6043: absorbing a strict-PPT
adaptive hybrid protocol into a strict-PPT adaptive environment (`absorbAdaptiveHybrid`) preserves
`AdaptiveEnvironment.IsPPT` under a caller-specific reachable reply cap. -/
theorem AdaptiveEnvironment.IsPPT.absorbAdaptiveHybrid_of_reachable
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ NR View₁ : Type}
    (mode : CorruptionMode) {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁))}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {encViewρ : Viewρ ↪ List Bool} {dViewρ : Decoder encViewρ}
    {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hZ : Z.IsPPT party (WordPort.adaptiveNet party
      (WordPort.sum net (WordPort.sum subParty nq)) (adaptiveHybridViewDecoder dViewρ dView₁)))
    (hρ : ρ.IsPPT party net subParty dViewρ)
    (hcap : Computational.ReplyCapOn (n := 0)
      (fun κ _ => UC.absorbAdaptiveMachine mode (C₀ κ) ρ κ)
      (WordInterface.adaptiveExec subParty (WordPort.adaptiveNet subParty nq dView₁))
      (WordInterface.adaptiveExec party (WordPort.adaptiveNet party
        (WordPort.sum net (WordPort.sum subParty nq))
        (adaptiveHybridViewDecoder dViewρ dView₁))) ∅ Z) :
    (absorbAdaptiveHybrid mode C₀ ρ Z).IsPPT subParty (WordPort.adaptiveNet subParty nq dView₁) :=
  let ⟨cap, hcapPoly, hreach⟩ := hcap
  Machine.isOraclePPTOn_lowerWith_link_of_reachable hZ
    (absorbAdaptiveMachine_isPPT mode hC₀ dView₁ hparty hρ) ∅ cap hcapPoly hreach

/-- Library infrastructure (no cited result), toward #5293 and #6043: absorbing a reply-bounded
`.erasing` strict-PPT adaptive hybrid protocol into a strict-PPT adaptive environment
(`absorbAdaptiveHybrid`) preserves `AdaptiveEnvironment.IsPPT`. -/
theorem AdaptiveEnvironment.IsPPT.absorbAdaptiveHybrid_of_erasing
    {n : ℕ} {In Out NetQ NetR SubIn SubOut Viewρ NQ NR View₁ : Type}
    (mode : CorruptionMode) {C₀ : ℕ → Finset (Fin n)}
    (hC₀ : ComputableInPolyTime C₀ encUnary (encFinite (Finset (Fin n))))
    {ρ : AdaptiveHybridProtocol n In Out NetQ NetR SubIn SubOut Viewρ}
    {Z : AdaptiveEnvironment n In Out
      (AdaptiveNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ))
      (AdaptiveNetR Out (NetR ⊕ RoutedNetR SubOut NR) (AdaptiveHybridView Viewρ View₁))}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    {encViewρ : Viewρ ↪ List Bool} {dViewρ : Decoder encViewρ}
    {encView₁ : View₁ ↪ List Bool} (dView₁ : Decoder encView₁)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (herasing : ρ.memory = .erasing)
    (hZ : Z.IsPPT party (WordPort.adaptiveNet party
      (WordPort.sum net (WordPort.sum subParty nq)) (adaptiveHybridViewDecoder dViewρ dView₁)))
    (hρ : ρ.IsPPT party net subParty dViewρ)
    (hρR : Machine.IsReplyBounded (n := 0) (fun κ _ => ρ.machine κ)
      (WordInterface.net subParty) (WordInterface.protocol party net)) :
    (absorbAdaptiveHybrid mode C₀ ρ Z).IsPPT subParty
      (WordPort.adaptiveNet subParty nq dView₁) := by
  obtain ⟨cert⟩ := hρ
  exact hZ.absorbAdaptiveHybrid_of_reachable mode hC₀ dView₁ hparty ⟨cert⟩
    (Computational.ReplyCapOn.of_global Z ∅
      (absorbAdaptiveMachine_isReplyBounded_of_erasing mode C₀ dView₁ herasing hρR
        cert.viewBound_poly cert.view_le))

end Cslib.Crypto.Protocols.UC
