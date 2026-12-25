/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Strict-PPT closure for UC routing and lifting wrappers

This module proves that strict-PPT certificates (`PPTCertificate`, `Machine.IsPPTFamily`,
`Protocol.IsPPT`, `Adversary.IsPPT`) in this library's word model survive the query-adapting,
static-corruption routing, and adversary-lifting wrappers of `UC.Linking`, `UC.Execution`, and
`UC.Composition`. Every construction and theorem here is library infrastructure for this word
model (not Definition 6 of [Canetti2020]).

## Modelling notes

* **Explicit inner cap in `WordInterface.isOraclePPTOn_lowerWith_adapt`.** Translating a lowered
  `J`-oracle program into a lowered `K`-oracle program via a `WordInterface.PortMap` may change
  reply word lengths (for instance, prepending a sum tag bit). The theorem takes an explicit inner
  reply bound `capIn` and a fit hypothesis `hfit` ensuring every translated `r a`-truncated reply
  fits in `capIn a` bits; stateless open substitution (`IsOraclePPTOn.isOraclePPTOn_simulate`)
  derives the reply-length bound from the handler's own certificate, so `capIn` itself needs no
  computability certificate.
* **Party-index extraction in `routeCorrupt` / `corruptRouter`.** For an arbitrary
  `party : WordPort (Fin n × In) (Option Out)`, `party.queryDecoder` certifies only the re-encoded
  pair `party.query ∘ party.queryDecoder.decode`, which does not in general expose the party index
  `Fin n` in polynomial time. Accordingly, `PPTCertificate.routeCorrupt`,
  `Machine.IsPPTFamily.routeCorrupt`, and `Protocol.IsPPT.corruptRouter` take the minimal hypothesis
  `ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1) encBits (encFinite (Fin n))`,
  which `WordPort.computable_partyIndex` discharges automatically whenever
  `party = WordPort.party input`.
* **State renormalization.** Unforwarded branches of `routeCorrupt` and the pass-through left
  branch of `Machine.liftRight` leave the underlying typed state unchanged, so on arbitrary
  (possibly off-image) state words they invoke `PPTCertificate.normalize`; the pass-through branch
  of `Machine.liftRight` likewise uses `WordInterface.computable_requestNormalize` and
  `WordInterface.computable_replyNormalize`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.WordInterface.unitBits`: single-channel identity word interface over
  bitstring queries and replies (`Unit × List Bool → List Bool`).
* `Cslib.Crypto.Protocols.UC.WordInterface.PortMap`: polynomial-time word-level translation between
  two `WordInterface`s.
* `Cslib.Crypto.Protocols.UC.WordInterface.PortMap.adapt`: typed `ProbOracleComp.simulate` adapter
  induced by a `PortMap`.
* `Cslib.Crypto.Protocols.UC.WordInterface.PortMap.inr`, `.inl`, `.sumLeft`,
  `Cslib.Crypto.Protocols.UC.subNetPortMap`: right-, left-, left-summand-lifting, and
  subroutine-network `PortMap`s.
* `Cslib.Crypto.Protocols.UC.CertifiedStep`: the joint strict-oracle-PPT plus additive state-growth
  predicate for word-level handler branches.
* `Cslib.Crypto.Protocols.UC.HybridProtocol.IsPPT`: strict-PPT predicate for hybrid protocols in
  this word model.
* `Cslib.Crypto.Protocols.UC.PPTCertificate.routeCorrupt`, `.hybridWrapWith`, `.hybridWrap`,
  `.liftRight`, `.liftAdversary`, `.hybridSim`: constructive `PPTCertificate` combinators for
  corruption routing, hybrid wrapping, lifting, and hybrid simulator composition.

## Main results

* `Cslib.Crypto.Protocols.UC.WordInterface.isOraclePPTOn_lowerWith_adapt`,
  `Cslib.Crypto.Protocols.UC.support_lowerWith_portMap_subset`, and
  `Cslib.Crypto.Protocols.UC.WordInterface.PortMap.support_lowerWith_adapt`: adapting a lowered
  program through a `PortMap` preserves `IsOraclePPTOn` and maps `OracleComp.support` into the
  inner lowered support (equally when `replyMap` is the identity).
* `Cslib.Crypto.Protocols.UC.CertifiedStep.congr`, `.byChannel`, `.pass`, `.adapt`, `.forward`:
  combinators assembling `CertifiedStep` certificates across channel dispatch, pass-through,
  `PortMap` adaptation, and query forwarding.
* `Cslib.Crypto.Protocols.UC.support_lowerWith_liftParty`,
  `Cslib.Crypto.Protocols.UC.support_lowerWith_liftRightProgram`, and
  `Cslib.Crypto.Protocols.UC.support_lowerWith_liftSubNet`: `OracleComp.support` transport for
  party-port, right-side, and subroutine-network program lifting.
* `Cslib.Crypto.Protocols.UC.routeCorrupt_step_bounds`: pointwise reply and state-size bound
  transport through `UC.routeCorrupt`.
* `Cslib.Crypto.Protocols.UC.Machine.IsPPTFamily.routeCorrupt`,
  `Cslib.Crypto.Protocols.UC.Protocol.IsPPT.corruptRouter`: static-corruption routing preserves
  strict PPT.
* `Cslib.Crypto.Protocols.UC.HybridProtocol.IsPPT.hybridWrap`: `hybridWrap` preserves strict PPT.
* `Cslib.Crypto.Protocols.UC.Machine.IsPPTFamily.liftRight`,
  `Cslib.Crypto.Protocols.UC.Adversary.IsPPT.liftAdversary`,
  `Cslib.Crypto.Protocols.UC.Adversary.IsPPT.hybridSim`: lifting a machine family or adversary
  past an arbitrary left word interface or through `hybridSim` preserves strict PPT.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 3.2 (Polynomial Time ITMs
  and Parameterized Systems) and Section 4.1 (The Model of Protocol Execution): context for UC
  polynomial time, static-corruption routing, and adversary placement. All results here are
  library constructions for this word model rather than Definition 6 of [Canetti2020].
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Probability Turing.MultiTapeTM

/-! ### Word-level port maps and lowered-program adaptation -/

/-- Library construction (no cited definition): the single-channel identity word interface over
bitstring queries and replies (`Unit × List Bool → List Bool`), passing requests and replies
unchanged so lowering at bound `L` truncates each oracle reply to `L` bits. -/
abbrev WordInterface.unitBits : WordInterface (fun _ : Unit × List Bool => List Bool) where
  Channel := Unit
  channel _ := ()
  request q := q.2
  decodeQuery _ w := ((), w)
  decodeQuery_request _ := rfl
  reply _ := encBits
  decodeReply _ w := w
  decodeReply_reply _ _ := rfl
  replyNormalize _ w := w
  reply_decodeReply _ _ := rfl
  computable_replyNormalize := ComputableInPolyTime.snd (encFinite Unit) encBits
  requestNormalize _ w := w
  request_decodeQuery _ _ := ⟨rfl, rfl⟩
  computable_requestNormalize := ComputableInPolyTime.snd (encFinite Unit) encBits

/-- Library construction (no cited definition): a polynomial-time translation between two
word-backed oracle interfaces, expressing a query-translating `ProbOracleComp.simulate` adapter on
the underlying word interface. -/
structure WordInterface.PortMap {ιJ ιK : Type} {J : ιJ → Type} {K : ιK → Type}
    (iJ : WordInterface J) (iK : WordInterface K) : Type where
  /-- Translate a `J`-query into a `K`-query. -/
  queryMap : ιJ → ιK
  /-- Translate a `K`-reply back into a `J`-reply. -/
  replyBack : (j : ιJ) → K (queryMap j) → J j
  /-- Channel translation on the word interface. -/
  channelMap : iJ.Channel → iK.Channel
  /-- Word-level query translation. -/
  wordMap : iJ.Channel → List Bool → List Bool
  /-- Word-level reply translation. -/
  replyMap : iJ.Channel → List Bool → List Bool
  /-- Compatibility of `channelMap` with `queryMap`. -/
  channelMap_channel : ∀ j, channelMap (iJ.channel j) = iK.channel (queryMap j)
  /-- Compatibility of `wordMap` with `queryMap`. -/
  wordMap_request : ∀ j, wordMap (iJ.channel j) (iJ.request j) = iK.request (queryMap j)
  /-- Compatibility of `replyMap` with `replyBack` on decoded words. -/
  decodeReply_replyMap : ∀ j w,
    iJ.decodeReply j (replyMap (iJ.channel j) w) = replyBack j (iK.decodeReply (queryMap j) w)
  /-- `wordMap` is computable in polynomial time. -/
  wordMap_poly : ComputableInPolyTime (fun x : iJ.Channel × List Bool => wordMap x.1 x.2)
    (encProd (encFinite iJ.Channel) encBits) encBits
  /-- `replyMap` is computable in polynomial time. -/
  replyMap_poly : ComputableInPolyTime (fun x : iJ.Channel × List Bool => replyMap x.1 x.2)
    (encProd (encFinite iJ.Channel) encBits) encBits

/-- Library construction (no cited definition): adapt a `J`-oracle program into a `K`-oracle
program by translating each query with `queryMap` and each reply with `replyBack`. -/
@[expose] def WordInterface.PortMap.adapt {ιJ ιK α : Type} {J : ιJ → Type} {K : ιK → Type}
    {iJ : WordInterface J} {iK : WordInterface K} (m : WordInterface.PortMap iJ iK)
    (program : ProbOracleComp J α) : ProbOracleComp K α :=
  ProbOracleComp.simulate (fun j => m.replyBack j <$> ProbOracleComp.query (m.queryMap j)) program

private theorem simulate_id_map_query {ιJ ιK α : Type} {K : ιK → Type} (f : ιJ → ιK)
    (program : ProbOracleComp (fun j => K (f j)) α) :
    ProbOracleComp.simulate (fun j => id <$> ProbOracleComp.query (spec := K) (f j)) program =
      OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => OracleComp.query (spec := probOracleSpec K) (Sum.inl k))
          fun j => ProbOracleComp.query (spec := K) (f j))
        program := by
  rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · program) (funext fun | .inl _ => rfl | .inr _ => id_map _)

/-- Library construction (no cited definition): the right-injection `PortMap` embedding `iR` into
`iL.sum iR`. Its `adapt` equals `Machine.liftRightProgram L`. -/
@[expose] def WordInterface.PortMap.inr {ιL ιR : Type} {L : ιL → Type} {R : ιR → Type}
    (iL : WordInterface L) (iR : WordInterface R) :
    WordInterface.PortMap iR (iL.sum iR) where
  queryMap := Sum.inr
  replyBack _ r := r
  channelMap := Sum.inr
  wordMap _ w := w
  replyMap _ w := w
  channelMap_channel _ := rfl
  wordMap_request _ := rfl
  decodeReply_replyMap _ _ := rfl
  wordMap_poly := by realize_ppt
  replyMap_poly := by realize_ppt

/-- Library construction (no cited definition): the left-injection `PortMap` embedding `iL` into
`iL.sum iR`. -/
@[expose] def WordInterface.PortMap.inl {ιL ιR : Type} {L : ιL → Type} {R : ιR → Type}
    (iL : WordInterface L) (iR : WordInterface R) :
    WordInterface.PortMap iL (iL.sum iR) where
  queryMap := Sum.inl
  replyBack _ r := r
  channelMap := Sum.inl
  wordMap _ w := w
  replyMap _ w := w
  channelMap_channel _ := rfl
  wordMap_request _ := rfl
  decodeReply_replyMap _ _ := rfl
  wordMap_poly := by realize_ppt
  replyMap_poly := by realize_ppt

/-- Library construction (no cited definition): lift a `WordInterface.PortMap` across the left
summand of a sum interface `iJ.sum iG → iK.sum iG`, leaving the right summand unchanged. -/
@[expose] def WordInterface.PortMap.sumLeft {ιJ ιK ιG : Type}
    {J : ιJ → Type} {K : ιK → Type} {G : ιG → Type}
    {iJ : WordInterface J} {iK : WordInterface K}
    (m : WordInterface.PortMap iJ iK) (iG : WordInterface G) :
    WordInterface.PortMap (iJ.sum iG) (iK.sum iG) where
  queryMap
    | .inl j => .inl (m.queryMap j)
    | .inr g => .inr g
  replyBack
    | .inl j, r => m.replyBack j r
    | .inr _, r => r
  channelMap
    | .inl c => .inl (m.channelMap c)
    | .inr c => .inr c
  wordMap := Sum.elim m.wordMap (fun _ w => w)
  replyMap := Sum.elim m.replyMap (fun _ w => w)
  channelMap_channel
    | .inl j => congrArg Sum.inl (m.channelMap_channel j)
    | .inr _ => rfl
  wordMap_request
    | .inl j => m.wordMap_request j
    | .inr _ => rfl
  decodeReply_replyMap
    | .inl j, w => m.decodeReply_replyMap j w
    | .inr _, _ => rfl
  wordMap_poly := by
    simpa only [WordInterface.sum] using
      WordInterface.computable_sum_channel_word m.wordMap_poly
        (ComputableInPolyTime.snd (encFinite iG.Channel) encBits)
  replyMap_poly := by
    simpa only [WordInterface.sum] using
      WordInterface.computable_sum_channel_word m.replyMap_poly
        (ComputableInPolyTime.snd (encFinite iG.Channel) encBits)

private theorem adapt_portMap_inr {ιL ιR α : Type} {L : ιL → Type} {R : ιR → Type}
    (iL : WordInterface L) (iR : WordInterface R) (program : ProbOracleComp R α) :
    (WordInterface.PortMap.inr iL iR).adapt program = Machine.liftRightProgram L program :=
  simulate_id_map_query (K := L ⊕ₒ R) Sum.inr program

private theorem adapt_portMap_inl {n : ℕ} {SubIn SubOut NQ NR α : Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq : WordPort NQ NR)
    (program : ProbOracleComp (partySpec n SubIn SubOut) α) :
    (WordInterface.PortMap.inl (WordInterface.net subParty) (WordInterface.net nq)).adapt program =
      liftParty (NetQ := NQ) (NetR := NR) program :=
  simulate_id_map_query (K := protocolSpec n SubIn SubOut NQ NR) Sum.inl program

/-- Library construction (no cited definition): `WordInterface.PortMap` embedding the subroutine's
routed network port into the composed outer routed network port `WordPort.sum party (WordPort.sum
raw (WordPort.sum sub subNet))` (`liftSubNet`). -/
@[expose] def subNetPortMap {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR) :
    WordInterface.PortMap (WordInterface.net (WordPort.sum sub subNet))
      (WordInterface.net (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet)))) where
  queryMap q := .inr (.inr q)
  replyBack _ r := subReply r
  channelMap _ := ()
  wordMap _ w := true :: true :: w
  replyMap _ w :=
    if w.headD false && w.tail.headD false then w.tail.tail
    else (WordPort.sum sub subNet).reply (.inl none)
  channelMap_channel _ := rfl
  wordMap_request _ := rfl
  decodeReply_replyMap _ w := by
    have hnone : (WordPort.sum sub subNet).replyDecoder.decode
        ((WordPort.sum sub subNet).reply (.inl none)) = .inl none :=
      (WordPort.sum sub subNet).replyDecoder.decode_enc (.inl none)
    rcases w with _ | ⟨_ | _, _ | ⟨_ | _, u⟩⟩ <;>
      first
      | (change (WordPort.sum sub subNet).replyDecoder.decode
            ((WordPort.sum sub subNet).reply (.inl none)) = .inl none; exact hnone)
      | rfl
  wordMap_poly := by polytime
  replyMap_poly := by polytime

/-- Library infrastructure (no cited result): adapting a lowered strict oracle-PPT program through
a `WordInterface.PortMap` preserves `IsOraclePPTOn`, provided every translated `r a`-truncated
reply fits inside the inner reply cap `capIn a`. -/
theorem WordInterface.isOraclePPTOn_lowerWith_adapt {ιJ ιK α β : Type}
    {J : ιJ → Type} {K : ιK → Type}
    {iJ : WordInterface J} {iK : WordInterface K} (m : WordInterface.PortMap iJ iK)
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → ProbOracleComp J β} {r capIn : α → ℕ}
    (hprogram : IsOraclePPTOn input output
      (fun a => ProbOracleComp.lowerWith iJ (capIn a) (program a)))
    (hr : ComputableInPolyTime r input encUnary)
    (hfit : ∀ a c w, (m.replyMap c (List.take (r a) w)).length ≤ capIn a) :
    IsOraclePPTOn input output
      (fun a => ProbOracleComp.lowerWith iK (r a) (m.adapt (program a))) := by
  let handler (a : α) (req : iJ.Channel × List Bool) : FunctionOracleComp iK.Channel (List Bool) :=
    m.replyMap req.1 <$> (List.take (r a) <$>
      ProbOracleComp.query (spec := fun _ : iK.Channel × List Bool => List Bool)
        (m.channelMap req.1, m.wordMap req.1 req.2))
  have hhandler : IsOraclePPTOn
      (encProd input (encProd (encFinite iJ.Channel) encBits)) encBits
      (fun pair => handler pair.1 pair.2) := by
    have hch : ComputableInPolyTime m.channelMap
        (encFinite iJ.Channel) (encFinite iK.Channel) := ComputableInPolyTime.of_finite _
    have := m.wordMap_poly
    have := m.replyMap_poly
    unfold handler
    realize_ppt
  refine (hprogram.isOraclePPTOn_simulate (operationEncoding := encFinite iJ.Channel)
      (handler := handler) (prepare := id) ComputableInPolyTime.id' hhandler).of_eq fun a => ?_
  rw [ProbOracleComp.lowerWith, ProbOracleComp.lowerWith, WordInterface.PortMap.adapt,
    ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  congr 1 with j : 1
  simp only [WordInterface.lowerQuery, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
    handler, m.channelMap_channel j, m.wordMap_request j, Functor.map_map]
  congr 1 with w : 1
  dsimp only [id_eq]
  rw [List.take_of_length_le (hfit a (iJ.channel j) w), m.decodeReply_replyMap j]

/-- Library infrastructure (no cited result): adapting through a `PortMap` maps the support of
a lowered program into the inner lowered support whenever every `b`-truncated reply maps within
`b'` bits. -/
theorem support_lowerWith_portMap_subset {ιJ ιK α : Type}
    {J : ιJ → Type} {K : ιK → Type} {iJ : WordInterface J} {iK : WordInterface K}
    (m : WordInterface.PortMap iJ iK) {b b' : ℕ}
    (hfit : ∀ c w, (m.replyMap c (List.take b w)).length ≤ b') (prog : ProbOracleComp J α) :
    OracleComp.support (ProbOracleComp.lowerWith iK b (m.adapt prog)) ⊆
      OracleComp.support (ProbOracleComp.lowerWith iJ b' prog) := by
  rw [ProbOracleComp.lowerWith, ProbOracleComp.lowerWith, WordInterface.PortMap.adapt,
    ProbOracleComp.simulate_simulate, ProbOracleComp.simulate, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.substitute_eq_interpret]
  unfold OracleComp.support
  rw [OracleComp.supportWith_interpret, OracleComp.supportWith_interpret]
  refine OracleComp.supportWith_mono (fun | .inl _ => subset_rfl | .inr j => ?_) prog
  intro v hv
  simp only [OracleComp.sumHandler, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
    WordInterface.lowerQuery, Functor.map_map, OracleComp.mem_supportWith_map_iff,
    ProbOracleComp.supportWith_query, Set.mem_univ, true_and] at hv ⊢
  obtain ⟨w, rfl⟩ := hv
  refine ⟨m.replyMap (iJ.channel j) (List.take b w), ?_⟩
  rw [List.take_of_length_le (hfit (iJ.channel j) w), m.decodeReply_replyMap j]

/-- Library infrastructure (no cited result): adapting through a `PortMap` whose word-level reply
translation is the identity leaves the support of the lowered program unchanged. -/
theorem WordInterface.PortMap.support_lowerWith_adapt {ιJ ιK α : Type}
    {J : ιJ → Type} {K : ιK → Type} {iJ : WordInterface J} {iK : WordInterface K}
    (m : WordInterface.PortMap iJ iK) (hreply : ∀ c w, m.replyMap c w = w)
    (limit : ℕ) (program : ProbOracleComp J α) :
    OracleComp.support (ProbOracleComp.lowerWith iK limit (m.adapt program)) =
      OracleComp.support (ProbOracleComp.lowerWith iJ limit program) := by
  rw [ProbOracleComp.lowerWith, ProbOracleComp.lowerWith, WordInterface.PortMap.adapt,
    ProbOracleComp.simulate_simulate, ProbOracleComp.simulate, ProbOracleComp.simulate,
    OracleComp.substitute_eq_interpret, OracleComp.substitute_eq_interpret]
  unfold OracleComp.support
  rw [OracleComp.supportWith_interpret, OracleComp.supportWith_interpret]
  refine congrArg (OracleComp.supportWith · program) (funext fun | .inl _ => rfl | .inr j => ?_)
  simp only [OracleComp.sumHandler, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
    WordInterface.lowerQuery, Functor.map_map]
  ext v
  simp only [OracleComp.mem_supportWith_map_iff, ProbOracleComp.supportWith_query,
    Set.mem_univ, true_and, ← m.decodeReply_replyMap j, hreply]

/-- Library infrastructure (no cited result): lowering a `liftParty` program through
`WordInterface.protocol subParty nq` has the same `OracleComp.support` as lowering the underlying
party-interface program through `WordInterface.net subParty`. -/
theorem support_lowerWith_liftParty {n : ℕ} {SubIn SubOut NQ NR α : Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq : WordPort NQ NR)
    (limit : ℕ) (program : ProbOracleComp (partySpec n SubIn SubOut) α) :
    OracleComp.support
        (ProbOracleComp.lowerWith (WordInterface.protocol subParty nq) limit
          (liftParty (NetQ := NQ) (NetR := NR) program)) =
      OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net subParty) limit program) :=
  adapt_portMap_inl subParty nq program ▸
    (WordInterface.PortMap.inl (WordInterface.net subParty)
      (WordInterface.net nq)).support_lowerWith_adapt (fun _ _ => rfl) limit program

private theorem subNetPortMap_reply_fit {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR)
    (b : ℕ) (c : Unit) (w : List Bool) :
    ((subNetPortMap party raw sub subNet).replyMap c (List.take b w)).length ≤
      b + ((WordPort.sum sub subNet).reply (.inl none)).length := by
  dsimp only [subNetPortMap]
  split_ifs
  · have := List.length_take_le b w
    simp only [List.length_tail]
    omega
  · exact Nat.le_add_left _ _

/-- Library infrastructure (no cited result): lowering a `liftSubNet` program through the composed
outer routed network port maps its support into the lowered subroutine support at `b + c₀`, where
`c₀ = ((WordPort.sum sub subNet).reply (.inl none)).length`. -/
theorem support_lowerWith_liftSubNet {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR α : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR)
    (b : ℕ) (prog : ProbOracleComp (netSpec (RoutedNetQ n SubIn NQ) (RoutedNetR SubOut NR)) α) :
    let c₀ := ((WordPort.sum sub subNet).reply (.inl none)).length
    OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet)))) b
      (liftSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) prog)) ⊆
    OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (WordPort.sum sub subNet)) (b + c₀) prog) := by
  intro c₀
  have hEq : liftSubNet (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) prog =
      (subNetPortMap party raw sub subNet).adapt prog :=
    (OracleComp.substitute_eq_interpret _ prog).symm
  rw [hEq]
  exact support_lowerWith_portMap_subset (subNetPortMap party raw sub subNet)
    (subNetPortMap_reply_fit party raw sub subNet b) prog

/-! ### Certified word-level handler steps -/

private abbrev HandlerCall (n : ℕ) (chOut : Type) : Type :=
  PPTParam n × (chOut × List Bool) × List Bool

private theorem polyBounded_add_tail {n : ℕ} {g : PPTParam n → List Bool → ℕ}
    (hg : PolyBounded (fun pair : PPTParam n × List Bool =>
        (encProd (encPPTParam n) encBits pair).length) (fun pair => g pair.1 pair.2)) :
    PolyBounded (fun pair : PPTParam n × List Bool =>
        (encProd (encPPTParam n) encBits pair).length)
      (fun pair => g pair.1 pair.2 + g pair.1 pair.2.tail) := by
  growth_poly [List.length_tail]

section CertifiedStep

variable {n : ℕ} {ιJ ιK ιE : Type} {J : ιJ → Type} {K : ιK → Type} {E : ιE → Type}
  {M : ℕ → Finset (Fin n) → Machine J E}
  {iJ : WordInterface J} {iK : WordInterface K} {iE : WordInterface E}
  {chOut : Type} [Finite chOut]

/-- Library construction (no cited definition): a word-level handler branch that is both strict
oracle PPT and obeys the additive encoded-state growth bound `g` relative to `cert.codec`. -/
structure CertifiedStep (cert : PPTCertificate M iJ iE) (iK : WordInterface K)
    {chOut : Type} [Finite chOut] (g : PPTParam n → List Bool → ℕ)
    (step : PPTParam n → chOut → List Bool → List Bool →
      FunctionOracleComp iK.Channel (List Bool × List Bool)) : Prop where
  /-- Strict oracle-PPT certificate for the uncurried handler branch. -/
  ppt : IsOraclePPTOn (Operation := iK.Channel)
    (encHandlerCall (encPPTParam n) (encFinite chOut) encBits) (encProd encBits encBits)
    (fun x => step x.1 x.2.1.1 x.2.1.2 x.2.2)
  /-- Additive encoded-state length preservation on every supported output. -/
  preserve : ∀ (p : PPTParam n) (ch : chOut) (w : List Bool)
    (s : (M p.secParam p.corrupted).State),
    ∀ result ∈ OracleComp.support (step p ch w ((cert.codec p.secParam p.corrupted).enc s)),
      result.2.length ≤ ((cert.codec p.secParam p.corrupted).enc s).length + g p w

variable {cert : PPTCertificate M iJ iE} {g : PPTParam n → List Bool → ℕ}

/-- Library infrastructure (no cited result): replace a `CertifiedStep` branch by a pointwise
equal handler function. -/
theorem CertifiedStep.congr
    {step step' : PPTParam n → chOut → List Bool → List Bool →
      FunctionOracleComp iK.Channel (List Bool × List Bool)}
    (h : CertifiedStep cert iK g step)
    (heq : ∀ p ch w state, step' p ch w state = step p ch w state) :
    CertifiedStep cert iK g step' where
  ppt := h.ppt.congr fun x _ _ _ => by rw [heq]
  preserve p ch w s result hresult :=
    h.preserve p ch w s result (heq p ch w _ ▸ hresult)

/-- Library infrastructure (no cited result): assemble a `CertifiedStep` by finite case split over
the exported channel `chOut`. -/
theorem CertifiedStep.byChannel
    {step : PPTParam n → chOut → List Bool → List Bool →
      FunctionOracleComp iK.Channel (List Bool × List Bool)}
    (h : ∀ ch : chOut, CertifiedStep cert iK (chOut := chOut) g
      (fun p _ w state => step p ch w state)) :
    CertifiedStep cert iK g step where
  ppt := IsOraclePPTOn.finite_cases (Operation := iK.Channel) (Tag := chOut)
    (tagEncoding := encFinite chOut) (tag := fun x : HandlerCall n chOut => x.2.1.1)
    (branch := fun ch (x : HandlerCall n chOut) => step x.1 ch x.2.1.2 x.2.2)
    (by unfold encHandlerCall; realize_ppt)
    fun ch => (h ch).ppt
  preserve p ch := (h ch).preserve p ch

private theorem CertifiedStep.cond
    (b : PPTParam n → List Bool → Bool)
    (hb : ComputableInPolyTime (fun x : PPTParam n × List Bool => b x.1 x.2)
      (encProd (encPPTParam n) encBits) encBool)
    {stepT stepF : PPTParam n → chOut → List Bool → List Bool →
      FunctionOracleComp iK.Channel (List Bool × List Bool)}
    (hT : CertifiedStep cert iK g stepT) (hF : CertifiedStep cert iK g stepF) :
    CertifiedStep cert iK g
      (fun p ch w state => if b p w then stepT p ch w state else stepF p ch w state) where
  ppt := IsOraclePPTOn.cond (by unfold encHandlerCall; realize_ppt) hT.ppt hF.ppt
  preserve p ch w s result hresult := by
    by_cases hbw : b p w = true
    · simp only [hbw, ↓reduceIte] at hresult; exact hT.preserve p ch w s result hresult
    · simp only [hbw] at hresult; exact hF.preserve p ch w s result hresult

/-- Library infrastructure (no cited result): branch between two certified steps on the leading
bit `w.headD false` of the request word. -/
theorem CertifiedStep.condHead
    {stepT stepF : PPTParam n → chOut → List Bool → List Bool →
      FunctionOracleComp iK.Channel (List Bool × List Bool)}
    (hT : CertifiedStep cert iK g stepT) (hF : CertifiedStep cert iK g stepF) :
    CertifiedStep cert iK g
      (fun p ch w state => if w.headD false then stepT p ch w state else stepF p ch w state) :=
  CertifiedStep.cond (fun _ w => w.headD false) (by polytime) hT hF

private theorem CertifiedStep.mapReply
    (f : List Bool → List Bool) (hf : ComputableInPolyTime f encBits encBits)
    {step : PPTParam n → chOut → List Bool → List Bool →
      FunctionOracleComp iK.Channel (List Bool × List Bool)}
    (h : CertifiedStep cert iK g step) :
    CertifiedStep cert iK g
      (fun p ch w state => (fun out : List Bool × List Bool => (f out.1, out.2)) <$>
        step p ch w state) where
  ppt := h.ppt.map (by realize_ppt)
  preserve p ch w s result hresult := by
    obtain ⟨out, hout, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    exact h.preserve p ch w s out hout

/-- Library infrastructure (no cited result): prepend a constant tag bit `b` to the reply word
produced by a certified step. -/
theorem CertifiedStep.tagReply
    {step : PPTParam n → chOut → List Bool → List Bool →
      FunctionOracleComp iK.Channel (List Bool × List Bool)}
    (b : Bool) (h : CertifiedStep cert iK g step) :
    CertifiedStep cert iK g
      (fun p ch w state => (fun out : List Bool × List Bool => (b :: out.1, out.2)) <$>
        step p ch w state) :=
  h.mapReply (fun u => b :: u) (by polytime)

private theorem CertifiedStep.pureReply (cert : PPTCertificate M iJ iE) (iK : WordInterface K)
    (replyWord : List Bool) :
    CertifiedStep cert iK (chOut := chOut) g
      (fun p _ _ state => pure (replyWord,
        (cert.codec p.secParam p.corrupted).enc
          ((cert.codec p.secParam p.corrupted).decode state))) where
  ppt := by
    have := cert.normalize
    unfold encHandlerCall
    realize_ppt
  preserve p _ _ s result hresult := by
    rw [(cert.codec p.secParam p.corrupted).decode_enc] at hresult
    rw [OracleComp.eq_of_mem_supportWith_pure hresult]
    exact Nat.le_add_right _ _

/-- Library infrastructure (no cited result): pass a request through to `cert`'s handler on
channel `cE` after applying `reqMap`, keeping the imported interface unchanged. -/
theorem CertifiedStep.pass (cert : PPTCertificate M iJ iE)
    (cE : iE.Channel) (reqMap : List Bool → List Bool)
    (hreq : ComputableInPolyTime reqMap encBits encBits)
    (hgrow : ∀ p w, cert.growth p (reqMap w) ≤ g p w) :
    CertifiedStep cert iJ (chOut := chOut) g
      (fun p _ w state => wordHandle M iJ iE cert.codec p (cE, reqMap w) state) where
  ppt := cert.handle.preprocess
    (prepare := fun x : HandlerCall n chOut => (x.1, (cE, reqMap x.2.1.2), x.2.2))
    (by unfold encHandlerCall; realize_ppt)
  preserve p _ w s result hresult :=
    (cert.preserve p (cE, reqMap w) s result hresult).trans (Nat.add_le_add_left (hgrow p w) _)

/-- Library infrastructure (no cited result): adapt a branch of `cert`'s handler through a
`WordInterface.PortMap` `m` with a polynomial-time parameter shift `paramShift` whose `replyBound`
covers every translated `p.replyBound`-truncated reply. -/
theorem CertifiedStep.adapt (cert : PPTCertificate M iJ iE)
    (m : WordInterface.PortMap iJ iK)
    (paramShift : PPTParam n → PPTParam n)
    (hparam : ComputableInPolyTime paramShift (encPPTParam n) (encPPTParam n))
    (hsec : ∀ p, (paramShift p).secParam = p.secParam)
    (hcor : ∀ p, (paramShift p).corrupted = p.corrupted)
    (hfit : ∀ p c w, (m.replyMap c (List.take p.replyBound w)).length ≤ (paramShift p).replyBound)
    (cE : iE.Channel) (reqMap : List Bool → List Bool)
    (hreq : ComputableInPolyTime reqMap encBits encBits)
    (hgrow : ∀ p w, cert.growth (paramShift p) (reqMap w) ≤ g p w) :
    CertifiedStep cert iK (chOut := chOut) g
      (fun p _ w state =>
        (fun result => (iE.reply (iE.decodeQuery cE (reqMap w)) result.1,
          (cert.codec p.secParam p.corrupted).enc result.2)) <$>
          ProbOracleComp.lowerWith iK p.replyBound
            (m.adapt (((M p.secParam p.corrupted).handle (iE.decodeQuery cE (reqMap w))).run
              ((cert.codec p.secParam p.corrupted).decode state)))) where
  ppt := by
    let prog (x : HandlerCall n chOut) : ProbOracleComp J (List Bool × List Bool) :=
      let q := iE.decodeQuery cE (reqMap x.2.1.2)
      (fun result => (iE.reply q result.1,
        (cert.codec x.1.secParam x.1.corrupted).enc result.2)) <$>
        (((M x.1.secParam x.1.corrupted).handle q).run
          ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2))
    have hwh : ∀ (κ₁ κ₂ : ℕ) (C₁ C₂ : Finset (Fin n)), κ₁ = κ₂ → C₁ = C₂ →
        ∀ rb c req st,
          wordHandle M iJ iE cert.codec ⟨κ₁, rb, C₁⟩ (c, req) st =
            ProbOracleComp.lowerWith iJ rb
              (let q := iE.decodeQuery c req
               (fun result => (iE.reply q result.1, (cert.codec κ₂ C₂).enc result.2)) <$>
                 (((M κ₂ C₂).handle q).run ((cert.codec κ₂ C₂).decode st))) := by
      rintro κ₁ κ₂ C₁ C₂ rfl rfl rb c req st
      simp only [wordHandle, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map]
    have hprep : ComputableInPolyTime
        (fun x : HandlerCall n chOut => (paramShift x.1, (cE, reqMap x.2.1.2), x.2.2))
        (encHandlerCall (encPPTParam n) (encFinite chOut) encBits)
        (encHandlerCall (encPPTParam n) (encFinite iE.Channel) encBits) := by
      unfold encHandlerCall; realize_ppt
    have hprog : IsOraclePPTOn (Operation := iJ.Channel)
        (encHandlerCall (encPPTParam n) (encFinite chOut) encBits)
        (encProd encBits encBits)
        (fun x => ProbOracleComp.lowerWith iJ (paramShift x.1).replyBound (prog x)) :=
      (cert.handle.preprocess hprep).congr fun x _ o t =>
        congrArg (fun pr => ProbOracleComp.runWith o pr t)
          (hwh (paramShift x.1).secParam x.1.secParam (paramShift x.1).corrupted x.1.corrupted
            (hsec x.1) (hcor x.1) (paramShift x.1).replyBound cE (reqMap x.2.1.2) x.2.2)
    refine (WordInterface.isOraclePPTOn_lowerWith_adapt m hprog
      (by unfold encHandlerCall; realize_ppt) fun x c w => hfit x.1 c w).congr fun x _ _ _ => ?_
    simp only [prog, WordInterface.PortMap.adapt, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_map]
  preserve p _ w s result hresult := by
    obtain ⟨x, hx, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    have hsub := support_lowerWith_portMap_subset m (b := p.replyBound)
      (b' := (paramShift p).replyBound) (fun c u => hfit p c u) _ hx
    have hstep : ∀ (κ₁ κ₂ : ℕ) (C₁ C₂ : Finset (Fin n)), κ₁ = κ₂ → C₁ = C₂ →
        ∀ (rb : ℕ) (st : (M κ₂ C₂).State)
          (y : E (iE.decodeQuery cE (reqMap w)) × (M κ₂ C₂).State),
          y ∈ OracleComp.support (ProbOracleComp.lowerWith iJ rb
            (((M κ₂ C₂).handle (iE.decodeQuery cE (reqMap w))).run
              ((cert.codec κ₂ C₂).decode ((cert.codec κ₂ C₂).enc st)))) →
          ((cert.codec κ₂ C₂).enc y.2).length ≤
            ((cert.codec κ₂ C₂).enc st).length + cert.growth ⟨κ₁, rb, C₁⟩ (reqMap w) := by
      rintro κ₁ κ₂ C₁ C₂ rfl rfl rb st y hy
      have hmem : (iE.reply (iE.decodeQuery cE (reqMap w)) y.1, (cert.codec κ₁ C₁).enc y.2) ∈
          OracleComp.support (wordHandle M iJ iE cert.codec ⟨κ₁, rb, C₁⟩ (cE, reqMap w)
            ((cert.codec κ₁ C₁).enc st)) := by
        rw [wordHandle, OracleComp.mem_supportWith_map_iff]
        exact ⟨y, hy, rfl⟩
      exact cert.preserve ⟨κ₁, rb, C₁⟩ (cE, reqMap w) st _ hmem
    exact (hstep (paramShift p).secParam p.secParam (paramShift p).corrupted p.corrupted
      (hsec p) (hcor p) (paramShift p).replyBound s x hsub).trans
      (Nat.add_le_add_left (hgrow p w) _)

/-- Library infrastructure (no cited result): forward a decoded request directly to channel `cK`
of `iK` while renormalizing the encoded state word through `cert.codec`. -/
theorem CertifiedStep.forward (cert : PPTCertificate M iJ iE) (iK : WordInterface K)
    (cK : iK.Channel) (reqMap : List Bool → List Bool)
    (hreq : ComputableInPolyTime reqMap encBits encBits) :
    CertifiedStep cert iK (chOut := chOut) g
      (fun p _ w state =>
        (fun r => (r,
          (cert.codec p.secParam p.corrupted).enc
            ((cert.codec p.secParam p.corrupted).decode state))) <$>
          (iK.reply (iK.decodeQuery cK (reqMap w)) <$>
            ProbOracleComp.lowerWith iK p.replyBound
              (ProbOracleComp.query (spec := K) (iK.decodeQuery cK (reqMap w))))) where
  ppt :=
    (iK.isOraclePPTOn_lowerWith_decodeQuery (by unfold encHandlerCall; realize_ppt)
      (by unfold encHandlerCall; realize_ppt) (by unfold encHandlerCall; realize_ppt)).map_with
      (f := fun (x : HandlerCall n chOut) r =>
        (r, (cert.codec x.1.secParam x.1.corrupted).enc
          ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2)))
      (by have := cert.normalize; unfold encHandlerCall; realize_ppt)
  preserve p _ w s result hresult := by
    rw [(cert.codec p.secParam p.corrupted).decode_enc] at hresult
    obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    exact Nat.le_add_right _ _

end CertifiedStep

/-! ### Static-corruption routing (`routeCorrupt` and `corruptRouter`) -/

private theorem certifiedStep_routeCorrupt
    {n : ℕ} {ιI : Type} {I : ιI → Type} {In Out NetQ NetR : Type}
    {M : ℕ → Finset (Fin n) → Machine I (protocolSpec n In Out NetQ NetR)}
    {iI : WordInterface I}
    {party : WordPort (Fin n × In) (Option Out)} {netPort : WordPort NetQ NetR}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (cert : PPTCertificate M iI (WordInterface.protocol party netPort)) :
    CertifiedStep cert iI
      (chOut := (WordInterface.protocol party (WordPort.sum party netPort)).Channel)
      (fun p w => cert.growth p w + cert.growth p w.tail)
      (fun p ch w state =>
        wordHandle (fun κ C => UC.routeCorrupt C (M κ C)) iI
          (WordInterface.protocol party (WordPort.sum party netPort)) cert.codec
          p (ch, w) state) := by
  have hcorrupt (reqMap : List Bool → List Bool)
      (hreq : ComputableInPolyTime reqMap encBits encBits) :
      ComputableInPolyTime
        (fun x : PPTParam n × List Bool =>
          decide ((party.queryDecoder.decode (reqMap x.2)).1 ∈ x.1.corrupted))
        (encProd (encPPTParam n) encBits) encBool := by realize_ppt
  refine CertifiedStep.byChannel fun ch => ?_
  rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · refine (CertifiedStep.cond
        (fun p w => decide ((party.queryDecoder.decode w).1 ∈ p.corrupted))
        (hcorrupt id ComputableInPolyTime.id')
        (CertifiedStep.pureReply cert iI (party.reply none))
        (CertifiedStep.pass cert (.inl ()) id ComputableInPolyTime.id'
          (fun _ _ => Nat.le_add_right _ _))).congr fun p _ w state => ?_
    dsimp only [wordHandle, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      UC.routeCorrupt]
    by_cases hmem : (party.queryDecoder.decode w).1 ∈ p.corrupted <;>
      simp only [hmem, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
        ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure, map_pure]
    rfl
  · refine (CertifiedStep.condHead
        ((CertifiedStep.pass cert (.inr ()) List.tail ComputableInPolyTime.bitsTail
          (fun _ _ => Nat.le_add_left _ _)).tagReply true)
        (CertifiedStep.cond
          (fun p w => decide ((party.queryDecoder.decode w.tail).1 ∈ p.corrupted))
          (hcorrupt List.tail ComputableInPolyTime.bitsTail)
          ((CertifiedStep.pass cert (.inl ()) List.tail ComputableInPolyTime.bitsTail
            (fun _ _ => Nat.le_add_left _ _)).tagReply false)
          (CertifiedStep.pureReply cert iI
            ((WordPort.sum party netPort).reply (.inl none))))).congr fun p _ w state => ?_
    dsimp only [wordHandle, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      WordPort.sum, Decoder.sum]
    cases w.headD false
    · rw [ite_eq_right Bool.false_ne_true]
      dsimp only [UC.routeCorrupt, UC.routeNet]
      by_cases hmem : (party.queryDecoder.decode w.tail).1 ∈ p.corrupted <;>
        simp only [hmem, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, StateT.run_map,
          StateT.run_pure, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
          ProbOracleComp.simulate_pure, map_pure, Functor.map_map, encSum_inl] <;> rfl
    · rw [ite_eq_left rfl]
      simp only [UC.routeCorrupt, UC.routeNet, StateT.run_map, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_map, Functor.map_map, encSum_inr]
      rfl

/-- Library construction (no cited definition): lift a `PPTCertificate` through `routeCorrupt`,
preserving the state codec and adding `cert.growth p w.tail` to cover tag-stripped routed
requests. -/
@[expose] def PPTCertificate.routeCorrupt
    {n : ℕ} {ιI : Type} {I : ιI → Type} {In Out NetQ NetR : Type}
    {M : ℕ → Finset (Fin n) → Machine I (protocolSpec n In Out NetQ NetR)}
    {iI : WordInterface I}
    {party : WordPort (Fin n × In) (Option Out)} {netPort : WordPort NetQ NetR}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (cert : PPTCertificate M iI (WordInterface.protocol party netPort)) :
    PPTCertificate (fun κ C => UC.routeCorrupt C (M κ C))
      iI (WordInterface.protocol party (WordPort.sum party netPort)) where
  codec := cert.codec
  init := cert.init
  normalize := cert.normalize
  growth p w := cert.growth p w + cert.growth p w.tail
  growth_poly := by exact polyBounded_add_tail cert.growth_poly
  handle := by exact (certifiedStep_routeCorrupt hparty cert).ppt
  preserve p req := by exact (certifiedStep_routeCorrupt hparty cert).preserve p req.1 req.2

/-- Library infrastructure (no cited result): static-corruption routing (`routeCorrupt`) preserves
`Machine.IsPPTFamily` whenever the party port exposes the decoded party index in polynomial time
(automatic for `WordPort.party` via `WordPort.computable_partyIndex`). -/
theorem Machine.IsPPTFamily.routeCorrupt {n : ℕ} {ιI : Type} {I : ιI → Type}
    {In Out NetQ NetR : Type}
    {M : ℕ → Finset (Fin n) → Machine I (protocolSpec n In Out NetQ NetR)}
    {iI : WordInterface I}
    {party : WordPort (Fin n × In) (Option Out)} {netPort : WordPort NetQ NetR}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (h : Machine.IsPPTFamily M iI (WordInterface.protocol party netPort)) :
    Machine.IsPPTFamily (fun κ C => UC.routeCorrupt C (M κ C))
      iI (WordInterface.protocol party (WordPort.sum party netPort)) :=
  let ⟨cert⟩ := h
  ⟨cert.routeCorrupt hparty⟩

/-- Library infrastructure (no cited result): static-corruption routing (`corruptRouter`) preserves
`Protocol.IsPPT` whenever the party port exposes the decoded party index in polynomial time
(automatic for `WordPort.party` via `WordPort.computable_partyIndex`). -/
theorem Protocol.IsPPT.corruptRouter {n : ℕ} {In Out NetQ NetR : Type}
    {π : Protocol n In Out NetQ NetR}
    {party : WordPort (Fin n × In) (Option Out)} {netPort : WordPort NetQ NetR}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (h : π.IsPPT party netPort) :
    Protocol.IsPPT (fun κ C => UC.corruptRouter C (π κ C))
      party (WordPort.sum party netPort) :=
  Machine.IsPPTFamily.routeCorrupt hparty h

/-- Library infrastructure (no cited result): transport pointwise per-activation reply and
state-size bounds on `M` through `UC.routeCorrupt`. Any additive bound `bound : ℕ → ℕ` satisfying
`∀ L, bound L + 1 ≤ bound (L + 1)` and covering `(party.reply none).length` at `L = 0` absorbs the
`1`-bit `WordPort.sum` tag on routed requests and replies. -/
theorem routeCorrupt_step_bounds
    {n : ℕ} {ιI : Type} {I : ιI → Type} {In Out NetQ NetR : Type}
    (M : Machine I (protocolSpec n In Out NetQ NetR))
    (C : Finset (Fin n)) (iI : WordInterface I) (limit : ℕ)
    (party : WordPort (Fin n × In) (Option Out)) (netPort : WordPort NetQ NetR)
    (size : M.State → ℕ) (bound : ℕ → ℕ)
    (hsucc : ∀ L, bound L + 1 ≤ bound (L + 1))
    (hnone : (party.reply none).length ≤ bound 0)
    {q : (Fin n × In) ⊕ RoutedNetQ n In NetQ} {s : M.State}
    {y : protocolSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) q × M.State}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith iI limit
      (((UC.routeCorrupt C M).handle q).run s)))
    (hpartyStep : ∀ (i : Fin n) (x : In),
      (q = .inl (i, x) ∧ i ∉ C) ∨ (q = .inr (.inl (i, x)) ∧ i ∈ C) →
      ∀ (r : Option Out) (s' : M.State),
        (r, s') ∈ OracleComp.support (ProbOracleComp.lowerWith iI limit
          ((M.handle (.inl (i, x))).run s)) →
        (party.reply r).length ≤ size s + bound (party.query (i, x)).length ∧
          size s' ≤ size s + bound (party.query (i, x)).length)
    (hnetStep : ∀ (bq : NetQ), q = .inr (.inr bq) →
      ∀ (r : NetR) (s' : M.State),
        (r, s') ∈ OracleComp.support (ProbOracleComp.lowerWith iI limit
          ((M.handle (.inr bq)).run s)) →
        (netPort.reply r).length ≤ size s + bound (netPort.query bq).length ∧
          size s' ≤ size s + bound (netPort.query bq).length) :
    ((WordInterface.protocol party (WordPort.sum party netPort)).reply q y.1).length ≤
        size s +
          bound ((WordInterface.protocol party (WordPort.sum party netPort)).request q).length ∧
      size y.2 ≤
        size s +
          bound ((WordInterface.protocol party (WordPort.sum party netPort)).request q).length := by
  have hzero : ∀ L : ℕ, bound 0 ≤ bound L := by
    intro L
    induction L with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans ((Nat.le_succ _).trans (hsucc k))
  rcases y with ⟨r, sy⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
  · dsimp only [UC.routeCorrupt] at hy
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, StateT.run_pure] at hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hy)
      have hz := hzero (party.query (i, x)).length
      simp only [WordInterface.protocol, WordInterface.sum, WordInterface.net, Sum.elim_inl]
      exact ⟨by omega, Nat.le_add_right _ _⟩
    · simp only [hi, ↓reduceIte] at hy
      exact hpartyStep i x (.inl ⟨rfl, hi⟩) r sy hy
  · dsimp only [UC.routeCorrupt, UC.routeNet] at hy
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, StateT.run_map] at hy
      dsimp only [ProbOracleComp.lowerWith] at hy
      rw [ProbOracleComp.simulate_map] at hy
      obtain ⟨⟨r0, s'⟩, hr0, heq⟩ := OracleComp.mem_supportWith_map_iff.mp hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨hrep, hst⟩ := hpartyStep i x (.inr ⟨rfl, hi⟩) r0 s' hr0
      have hsuc := hsucc (party.query (i, x)).length
      simp only [WordInterface.protocol, WordInterface.sum, WordInterface.net, WordPort.sum,
        Sum.elim_inr, encSum_inl, List.length_cons]
      exact ⟨by omega, by omega⟩
    · simp only [hi, ↓reduceIte, StateT.run_pure] at hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OracleComp.eq_of_mem_supportWith_pure hy)
      have hz := hzero (party.query (i, x)).length
      have hsuc := hsucc (party.query (i, x)).length
      simp only [WordInterface.protocol, WordInterface.sum, WordInterface.net, WordPort.sum,
        Sum.elim_inr, encSum_inl, List.length_cons]
      exact ⟨by omega, Nat.le_add_right _ _⟩
  · dsimp only [UC.routeCorrupt, UC.routeNet] at hy
    rw [StateT.run_map] at hy
    dsimp only [ProbOracleComp.lowerWith] at hy
    rw [ProbOracleComp.simulate_map] at hy
    obtain ⟨⟨r0, s'⟩, hr0, heq⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨hrep, hst⟩ := hnetStep bq rfl r0 s' hr0
    have hsuc := hsucc (netPort.query bq).length
    simp only [WordInterface.protocol, WordInterface.sum, WordInterface.net, WordPort.sum,
      Sum.elim_inr, encSum_inr, List.length_cons]
    exact ⟨by omega, by omega⟩

/- Checked non-vacuity witness for `routeCorrupt_step_bounds` over `Machine.id` with non-empty
oracle interface, exercising all routed channels and corruption branches. -/
private example :
    let boolPort : WordPort Bool Bool :=
      { query := encBool, queryDecoder := Decoder.bool,
        reply := encBool, replyDecoder := Decoder.bool }
    let party : WordPort (Fin 2 × Bool) (Option Bool) := WordPort.party boolPort
    let iU := WordInterface.protocol party boolPort
    let iR := WordInterface.protocol party (WordPort.sum party boolPort)
    ∃ cert : PPTCertificate
        (fun (_ : ℕ) (C : Finset (Fin 2)) =>
          UC.routeCorrupt C (Machine.id (protocolSpec 2 Bool Bool Bool Bool)))
        iU iR,
      ∀ (p : PPTParam 2) q s y,
        y ∈ OracleComp.support (ProbOracleComp.lowerWith iU p.replyBound
          (((UC.routeCorrupt p.corrupted
            (Machine.id (protocolSpec 2 Bool Bool Bool Bool))).handle q).run s)) →
        (iR.reply q y.1).length ≤
            ((cert.codec p.secParam p.corrupted).enc s).length + 2 * (iR.request q).length + 2 ∧
          ((cert.codec p.secParam p.corrupted).enc y.2).length ≤
            ((cert.codec p.secParam p.corrupted).enc s).length +
              2 * (iR.request q).length + 2 := by
  intro boolPort party iU iR
  obtain ⟨cert⟩ := Machine.isPPTFamily_id (n := 2) iU
  have hparty := WordPort.computable_partyIndex (n := 2) boolPort
  refine ⟨cert.routeCorrupt hparty, fun p q s y hy => ?_⟩
  have hb := routeCorrupt_step_bounds (Machine.id (protocolSpec 2 Bool Bool Bool Bool))
    p.corrupted iU p.replyBound party boolPort
    (fun s => ((cert.codec p.secParam p.corrupted).enc s).length) (fun L => 2 * L + 2)
    (fun _ => by omega) (by decide) hy
    (fun i x _ r s' _ => by
      have hr : (party.reply r).length ≤ 2 := by rcases r with _ | (_ | _) <;> decide
      have hs : ((cert.codec p.secParam p.corrupted).enc s').length ≤
          ((cert.codec p.secParam p.corrupted).enc s).length := by
        cases s; cases s'; exact le_rfl
      dsimp only [party, boolPort] at hr ⊢
      omega)
    (fun bq _ r s' _ => by
      have hr : (boolPort.reply r).length ≤ 2 := by cases r <;> decide
      have hs : ((cert.codec p.secParam p.corrupted).enc s').length ≤
          ((cert.codec p.secParam p.corrupted).enc s).length := by
        cases s; cases s'; exact le_rfl
      dsimp only [boolPort] at hr ⊢
      omega)
  exact ⟨hb.1.trans (Nat.le_of_eq (Nat.add_assoc _ _ _).symm),
    hb.2.trans (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)⟩

/-! ### Hybrid wrapper (`hybridWrap`) -/

/-- Library construction (no cited definition; follows the typed-object-plus-encoding convention
of `AdversaryOf.IsPPT`, not Definition 6 of [Canetti2020]): a hybrid protocol is strict PPT in this
library's word model for its party port `party`, network port `net`, and the party port `subParty`
of its subroutine. No implication to or from `HybridProtocol.PolyBounded` is claimed. -/
@[expose] def HybridProtocol.IsPPT {n : ℕ} {In Out NetQ NetR SubIn SubOut : Type}
    (ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) : Prop :=
  Machine.IsPPTFamily ρ (WordInterface.net subParty) (WordInterface.protocol party net)

private theorem certifiedStep_hybridWrapWithEquiv
    {n : ℕ} {In Out NetQ NetR CompNetQ NQ NR : Type}
    {ιI ιO : Type} {I : ιI → Type} {O : ιO → Type}
    {M : ℕ → Finset (Fin n) → Machine I (protocolSpec n In Out NetQ NetR)}
    {iI : WordInterface I} {iO : WordInterface O}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR} {nq : WordPort NQ NR}
    (compNet : WordPort CompNetQ (NetR ⊕ NR))
    (lift : ∀ {α : Type}, ProbOracleComp I α → ProbOracleComp O α)
    (splitNet : CompNetQ → NetQ ⊕ NQ)
    (subQuery : NQ → ProbOracleComp O NR)
    (hsplit : ∀ w, splitNet (compNet.queryDecoder.decode w) =
      (WordPort.sum net nq).queryDecoder.decode w)
    (hreply : ∀ r, compNet.reply r = (WordPort.sum net nq).reply r)
    (m : WordInterface.PortMap iI iO)
    (hm_reply : ∀ c w, m.replyMap c w = w)
    (hlift : ∀ {α : Type} (prog : ProbOracleComp I α), m.adapt prog = lift prog)
    (fwdCh : iO.Channel)
    (hsub : ∀ (limit : ℕ) (w : List Bool),
      nq.reply <$> ProbOracleComp.lowerWith iO limit (subQuery (nq.queryDecoder.decode w)) =
        iO.reply (iO.decodeQuery fwdCh w) <$>
          ProbOracleComp.lowerWith iO limit (ProbOracleComp.query (iO.decodeQuery fwdCh w)))
    (cert : PPTCertificate M iI (WordInterface.protocol party net)) :
    CertifiedStep cert iO
      (chOut := (WordInterface.protocol party compNet).Channel)
      (fun p w => cert.growth p w + cert.growth p w.tail)
      (fun p ch w state =>
        wordHandle
          (fun κ C => UC.hybridWrapWith lift splitNet subQuery (M κ C))
          iO (WordInterface.protocol party compNet) cert.codec p (ch, w) state) := by
  have hfit : ∀ (p : PPTParam n) c w,
      (m.replyMap c (List.take p.replyBound w)).length ≤ p.replyBound :=
    fun p c w => by rw [hm_reply]; exact List.length_take_le p.replyBound w
  have hlift_map : ∀ {α β : Type} (f : α → β) (prog : ProbOracleComp I α),
      lift (f <$> prog) = f <$> lift prog := fun f prog => by
    rw [← hlift, ← hlift]
    exact ProbOracleComp.simulate_map _ f prog
  refine CertifiedStep.byChannel fun ch => ?_
  rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · refine (CertifiedStep.adapt cert m id ComputableInPolyTime.id' (fun _ => rfl) (fun _ => rfl)
        hfit (.inl ()) id ComputableInPolyTime.id'
        (fun _ _ => Nat.le_add_right _ _)).congr fun p _ w state => ?_
    rw [hlift]; rfl
  · refine (CertifiedStep.condHead
        ((CertifiedStep.forward cert iO fwdCh List.tail
          ComputableInPolyTime.bitsTail).tagReply true)
        ((CertifiedStep.adapt cert m id ComputableInPolyTime.id' (fun _ => rfl) (fun _ => rfl)
          hfit (.inr ()) List.tail ComputableInPolyTime.bitsTail
          (fun _ _ => Nat.le_add_left _ _)).tagReply false)).congr
      fun p _ w state => ?_
    rw [hlift]
    simp only [Functor.map_map]
    dsimp only [wordHandle, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      UC.hybridWrapWith]
    rw [hsplit]
    dsimp only [WordPort.sum, Decoder.sum]
    cases w.headD false
    · rw [ite_eq_right Bool.false_ne_true]
      simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_map, hlift_map]
      simp only [StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map,
        Functor.map_map, hreply, WordPort.sum, encSum_inl]
      rfl
    · rw [ite_eq_left rfl]
      simp only [↓reduceIte, StateT.run_lift, bind_pure_comp, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_map, Functor.map_map, hreply, WordPort.sum, encSum_inr]
      have hs := hsub p.replyBound w.tail
      simp only [ProbOracleComp.lowerWith] at hs
      let encSt := (cert.codec p.secParam p.corrupted).enc
        ((cert.codec p.secParam p.corrupted).decode state)
      change (fun r => (true :: nq.reply r, encSt)) <$> _ =
        (fun r => (true :: iO.reply (iO.decodeQuery fwdCh w.tail) r, encSt)) <$> _
      have h1 : (fun r => (true :: nq.reply r, encSt)) =
          (fun u => (true :: u, encSt)) ∘ nq.reply := rfl
      have h2 : (fun r => (true :: iO.reply (iO.decodeQuery fwdCh w.tail) r, encSt)) =
          (fun u => (true :: u, encSt)) ∘ iO.reply (iO.decodeQuery fwdCh w.tail) := rfl
      rw [h1, h2, comp_map, comp_map, hs]

/-- Library construction (no cited definition): lift a `PPTCertificate` through `UC.hybridWrapWith`
for any composed network port `compNet` whose query decoder splits via `splitNet` and whose reply
encoding matches `WordPort.sum net nq`. -/
@[expose] def PPTCertificate.hybridWrapWithEquiv
    {n : ℕ} {In Out NetQ NetR CompNetQ NQ NR : Type}
    {ιI ιO : Type} {I : ιI → Type} {O : ιO → Type}
    {M : ℕ → Finset (Fin n) → Machine I (protocolSpec n In Out NetQ NetR)}
    {iI : WordInterface I} {iO : WordInterface O}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR} {nq : WordPort NQ NR}
    (compNet : WordPort CompNetQ (NetR ⊕ NR))
    (lift : ∀ {α : Type}, ProbOracleComp I α → ProbOracleComp O α)
    (splitNet : CompNetQ → NetQ ⊕ NQ)
    (subQuery : NQ → ProbOracleComp O NR)
    (hsplit : ∀ w, splitNet (compNet.queryDecoder.decode w) =
      (WordPort.sum net nq).queryDecoder.decode w)
    (hreply : ∀ r, compNet.reply r = (WordPort.sum net nq).reply r)
    (m : WordInterface.PortMap iI iO)
    (hm_reply : ∀ c w, m.replyMap c w = w)
    (hlift : ∀ {α : Type} (prog : ProbOracleComp I α), m.adapt prog = lift prog)
    (fwdCh : iO.Channel)
    (hsub : ∀ (limit : ℕ) (w : List Bool),
      nq.reply <$> ProbOracleComp.lowerWith iO limit (subQuery (nq.queryDecoder.decode w)) =
        iO.reply (iO.decodeQuery fwdCh w) <$>
          ProbOracleComp.lowerWith iO limit (ProbOracleComp.query (iO.decodeQuery fwdCh w)))
    (cert : PPTCertificate M iI (WordInterface.protocol party net)) :
    PPTCertificate
      (fun κ C => UC.hybridWrapWith lift splitNet subQuery (M κ C))
      iO (WordInterface.protocol party compNet) where
  codec := cert.codec
  init := cert.init
  normalize := cert.normalize
  growth p w := cert.growth p w + cert.growth p w.tail
  growth_poly := by exact polyBounded_add_tail cert.growth_poly
  handle := by exact (certifiedStep_hybridWrapWithEquiv compNet lift splitNet subQuery hsplit
    hreply m hm_reply hlift fwdCh hsub cert).ppt
  preserve p req := by exact (certifiedStep_hybridWrapWithEquiv compNet lift splitNet subQuery
    hsplit hreply m hm_reply hlift fwdCh hsub cert).preserve p req.1 req.2

/-- Library construction (no cited definition): lift a `PPTCertificate` through `UC.hybridWrapWith`
(for `splitNet = id`), preserving the state codec when `lift` agrees with an identity-reply
`PortMap` and `subQuery` forwards directly to channel `fwdCh` of `iO`. -/
@[expose] def PPTCertificate.hybridWrapWith
    {n : ℕ} {In Out NetQ NetR NQ NR : Type}
    {ιI ιO : Type} {I : ιI → Type} {O : ιO → Type}
    {M : ℕ → Finset (Fin n) → Machine I (protocolSpec n In Out NetQ NetR)}
    {iI : WordInterface I} {iO : WordInterface O}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR} {nq : WordPort NQ NR}
    (lift : ∀ {α : Type}, ProbOracleComp I α → ProbOracleComp O α)
    (subQuery : NQ → ProbOracleComp O NR)
    (m : WordInterface.PortMap iI iO)
    (hm_reply : ∀ c w, m.replyMap c w = w)
    (hlift : ∀ {α : Type} (prog : ProbOracleComp I α), m.adapt prog = lift prog)
    (fwdCh : iO.Channel)
    (hsub : ∀ (limit : ℕ) (w : List Bool),
      nq.reply <$> ProbOracleComp.lowerWith iO limit (subQuery (nq.queryDecoder.decode w)) =
        iO.reply (iO.decodeQuery fwdCh w) <$>
          ProbOracleComp.lowerWith iO limit (ProbOracleComp.query (iO.decodeQuery fwdCh w)))
    (cert : PPTCertificate M iI (WordInterface.protocol party net)) :
    PPTCertificate
      (fun κ C => UC.hybridWrapWith (CompNetQ := NetQ ⊕ NQ) lift (fun x => x) subQuery (M κ C))
      iO (WordInterface.protocol party (WordPort.sum net nq)) :=
  cert.hybridWrapWithEquiv (WordPort.sum net nq) lift (fun x => x) subQuery
    (fun _ => rfl) (fun _ => rfl) m hm_reply hlift fwdCh hsub

/-- Library construction (no cited definition): lift a hybrid protocol's `PPTCertificate` through
`hybridWrap`, preserving the state codec; subroutine-network requests are forwarded and leave the
state word normalized. -/
@[expose] def PPTCertificate.hybridWrap
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    (cert : PPTCertificate ρ (WordInterface.net subParty) (WordInterface.protocol party net)) :
    PPTCertificate (fun κ C => UC.hybridWrap (NQ := NQ) (NR := NR) (ρ κ C))
      (WordInterface.protocol subParty nq)
      (WordInterface.protocol party (WordPort.sum net nq)) :=
  cert.hybridWrapWith liftParty queryAdv
    (WordInterface.PortMap.inl (WordInterface.net subParty) (WordInterface.net nq))
    (fun _ _ => rfl) (fun prog => by exact adapt_portMap_inl subParty nq prog)
    (.inr ()) (fun _ _ => rfl)

/-- Library infrastructure (no cited result), toward #6043: `hybridWrap` preserves strict PPT. -/
theorem HybridProtocol.IsPPT.hybridWrap
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : HybridProtocol n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
    (h : ρ.IsPPT party net subParty) :
    Machine.IsPPTFamily (fun κ C => UC.hybridWrap (NQ := NQ) (NR := NR) (ρ κ C))
      (WordInterface.protocol subParty nq) (WordInterface.protocol party (WordPort.sum net nq)) :=
  let ⟨cert⟩ := h
  ⟨cert.hybridWrap⟩

/-! ### Machine lifting (`liftRight` and `liftAdversary`) -/

/-- Library infrastructure (no cited result): lowering a right-lifted program through `iL.sum iR`
has the same `OracleComp.support` as lowering the underlying program through `iR`. -/
theorem support_lowerWith_liftRightProgram {ιL ιR α : Type}
    {L : ιL → Type} {R : ιR → Type}
    (iL : WordInterface L) (iR : WordInterface R) (limit : ℕ) (program : ProbOracleComp R α) :
    OracleComp.support
        (ProbOracleComp.lowerWith (iL.sum iR) limit (Machine.liftRightProgram L program)) =
      OracleComp.support (ProbOracleComp.lowerWith iR limit program) :=
  adapt_portMap_inr iL iR program ▸
    (WordInterface.PortMap.inr iL iR).support_lowerWith_adapt (fun _ _ => rfl) limit program

private theorem certifiedStep_liftRight {n : ℕ} {ιL ιR ιE : Type}
    {L : ιL → Type} {R : ιR → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine R E}
    {iR : WordInterface R} {iE : WordInterface E}
    (iL : WordInterface L) (cert : PPTCertificate M iR iE) :
    CertifiedStep cert (iL.sum iR) (chOut := (iL.sum iE).Channel) cert.growth
      (fun p ch w state =>
        wordHandle (fun κ C => Machine.liftRight L (M κ C)) (iL.sum iR) (iL.sum iE) cert.codec
          p (ch, w) state) := by
  refine CertifiedStep.byChannel fun ch => ?_
  rcases ch with cL | cE
  · refine (CertifiedStep.forward cert (iL.sum iR) (.inl cL) id
        ComputableInPolyTime.id').congr fun p _ w state => ?_
    simp only [wordHandle, WordInterface.sum, Machine.liftRight, StateT.run, StateT.lift,
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_query, bind_pure_comp]
    rfl
  · refine (CertifiedStep.adapt cert (WordInterface.PortMap.inr iL iR) id ComputableInPolyTime.id'
        (fun _ => rfl) (fun _ => rfl) (fun p _ w => List.length_take_le p.replyBound w) cE id
        ComputableInPolyTime.id' (fun _ _ => le_rfl)).congr fun p _ w state => ?_
    rw [adapt_portMap_inr iL iR]
    rfl

/-- Library construction (no cited definition): lift a `PPTCertificate` through
`Machine.liftRight`, preserving the state codec and additive growth bound. -/
@[expose] def PPTCertificate.liftRight {n : ℕ} {ιL ιR ιE : Type}
    {L : ιL → Type} {R : ιR → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine R E}
    {iR : WordInterface R} {iE : WordInterface E}
    (iL : WordInterface L) (cert : PPTCertificate M iR iE) :
    PPTCertificate (fun κ C => Machine.liftRight L (M κ C)) (iL.sum iR) (iL.sum iE) where
  codec := cert.codec
  init := cert.init
  normalize := cert.normalize
  growth := cert.growth
  growth_poly := cert.growth_poly
  handle := by exact (certifiedStep_liftRight iL cert).ppt
  preserve p req := by exact (certifiedStep_liftRight iL cert).preserve p req.1 req.2

/-- Library infrastructure (no cited result): lifting a strict-PPT machine family past an
arbitrary left word interface preserves `Machine.IsPPTFamily`. -/
theorem Machine.IsPPTFamily.liftRight {n : ℕ} {ιL ιR ιE : Type}
    {L : ιL → Type} {R : ιR → Type} {E : ιE → Type}
    {M : ℕ → Finset (Fin n) → Machine R E}
    {iL : WordInterface L} {iR : WordInterface R} {iE : WordInterface E}
    (h : Machine.IsPPTFamily M iR iE) :
    Machine.IsPPTFamily (fun κ C => Machine.liftRight L (M κ C))
      (iL.sum iR) (iL.sum iE) :=
  let ⟨cert⟩ := h
  ⟨cert.liftRight iL⟩

/-- Library construction (no cited definition): lift an adversary's `PPTCertificate` through
`liftAdversary`. -/
@[expose] def PPTCertificate.liftAdversary {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {A : Adversary n AdvQ AdvR NetQ NetR}
    {netPort : WordPort NetQ NetR} {adv : WordPort AdvQ AdvR}
    (party : WordPort (Fin n × In) (Option Out))
    (cert : PPTCertificate A (WordInterface.net netPort) (WordInterface.net adv)) :
    PPTCertificate (fun κ C => UC.liftAdversary (In := In) (Out := Out) (A κ C))
      (WordInterface.protocol party netPort) (WordInterface.exec party adv) :=
  cert.liftRight (WordInterface.net party)

/-- Library infrastructure (no cited result): lifting a strict-PPT adversary past the party port
(`liftAdversary`) preserves strict PPT. -/
theorem Adversary.IsPPT.liftAdversary {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    {A : Adversary n AdvQ AdvR NetQ NetR}
    {party : WordPort (Fin n × In) (Option Out)}
    {netPort : WordPort NetQ NetR} {adv : WordPort AdvQ AdvR}
    (h : A.IsPPT netPort adv) :
    Machine.IsPPTFamily (fun κ C => UC.liftAdversary (In := In) (Out := Out) (A κ C))
      (WordInterface.protocol party netPort) (WordInterface.exec party adv) :=
  h.liftRight (iL := WordInterface.net party)

/-! ### Composed simulator (`hybridSim`) -/

section HybridSim

private def passQueryWord {n : ℕ} {In Out NetQ NetR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (w : List Bool) : List Bool :=
  if w.headD false then true :: false :: raw.query (raw.queryDecoder.decode w.tail.tail)
  else false :: party.query (party.queryDecoder.decode w.tail)

private theorem computable_passQueryWord {n : ℕ} {In Out NetQ NetR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR) :
    ComputableInPolyTime (passQueryWord party raw) encBits encBits := by
  have := raw.queryDecoder.computableInPolyTime
  have := party.queryDecoder.computableInPolyTime
  polytime [passQueryWord]

private def outerReplyWord {n : ℕ} {In Out NetQ NetR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (u : List Bool) : List Bool :=
  if u.headD false then
    if u.tail.headD false then false :: party.reply none
    else true :: false :: raw.reply (raw.replyDecoder.decode u.tail.tail)
  else false :: party.reply (party.replyDecoder.decode u.tail)

private theorem computable_outerReplyWord {n : ℕ} {In Out NetQ NetR : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR) :
    ComputableInPolyTime (outerReplyWord party raw) encBits encBits := by
  have := raw.replyDecoder.computableInPolyTime
  have := party.replyDecoder.computableInPolyTime
  polytime [outerReplyWord]

private theorem outerReplyWord_eq {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂) (u : List Bool) :
    outerReplyWord party raw u =
      (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₁))).reply
        (outerReply
          ((WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₂))).replyDecoder.decode
            u)) := by
  rcases u with _ | ⟨_ | _, _ | ⟨_ | _, t⟩⟩ <;> rfl

private theorem hybridSim_pass_congr
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (cert : PPTCertificate S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁)))
    (p : PPTParam n) (w' state : List Bool)
    {q₁ : RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₁)}
    {q₂ : RoutedNetQ n In (NetQ ⊕ RoutedNetQ n SubIn NQ₂)}
    (hqd : (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₁))).queryDecoder.decode
      w' = q₁)
    (hqw : (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₂))).query q₂ =
      passQueryWord party raw w')
    (hh : ((UC.hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
        S p.secParam p.corrupted).handle q₁).run
          ((cert.codec p.secParam p.corrupted).decode state) =
      (fun r => (outerReply r, (cert.codec p.secParam p.corrupted).decode state)) <$>
        queryNet q₂) :
    let net₁ := WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₁))
    let net₂ := WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₂))
    wordHandle (UC.hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
      (WordInterface.net net₂) (WordInterface.net net₁) cert.codec p ((), w') state =
    (fun out : List Bool × List Bool => (outerReplyWord party raw out.1, out.2)) <$>
      ((fun r => (r, (cert.codec p.secParam p.corrupted).enc
          ((cert.codec p.secParam p.corrupted).decode state))) <$>
        ((WordInterface.net net₂).reply
          ((WordInterface.net net₂).decodeQuery () (passQueryWord party raw w')) <$>
          ProbOracleComp.lowerWith (WordInterface.net net₂) p.replyBound
            (ProbOracleComp.query ((WordInterface.net net₂).decodeQuery ()
              (passQueryWord party raw w'))))) := by
  intro net₁ net₂
  dsimp only [wordHandle]
  have hqdec : (WordInterface.net net₁).decodeQuery () w' = net₁.queryDecoder.decode w' := rfl
  rw [hqdec, hqd, hh]
  have hq₂ : (WordInterface.net net₂).decodeQuery () (passQueryWord party raw w') = q₂ := by
    dsimp only [WordInterface.net]; rw [← hqw, net₂.queryDecoder.decode_enc]
  rw [hq₂]
  dsimp only [ProbOracleComp.lowerWith, queryNet]
  erw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, Functor.map_map]
  rw [Functor.map_map, Functor.map_map]
  refine congrArg (fun f => f <$> (WordInterface.net net₂).lowerQuery p.replyBound q₂)
    (funext fun u => ?_)
  dsimp only [WordInterface.net]
  rw [outerReplyWord_eq party raw sub subNet₁ subNet₂, net₂.replyDecoder.decode_enc]
  rfl

private theorem certifiedStep_hybridSim
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (cert : PPTCertificate S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁))) :
    let subPort₁ := WordPort.sum sub subNet₁
    let subPort₂ := WordPort.sum sub subNet₂
    let net₁ := WordPort.sum party (WordPort.sum raw subPort₁)
    let net₂ := WordPort.sum party (WordPort.sum raw subPort₂)
    let c₀ := (subPort₂.reply (.inl none)).length
    CertifiedStep cert (WordInterface.net net₂) (chOut := Unit)
      (fun p w => cert.growth ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ w.tail.tail)
      (fun p ch w state =>
        wordHandle (UC.hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
          (WordInterface.net net₂) (WordInterface.net net₁) cert.codec p (ch, w) state) := by
  intro subPort₁ subPort₂ net₁ net₂ c₀
  let pm := subNetPortMap party raw sub subNet₂
  let paramShift : PPTParam n → PPTParam n :=
    fun p => ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩
  have hshift : ComputableInPolyTime paramShift (encPPTParam n) (encPPTParam n) := by
    dsimp only [paramShift]; fun_prop
  let passStep :=
    (CertifiedStep.forward cert (WordInterface.net net₂) (chOut := Unit)
      (g := fun p w => cert.growth (paramShift p) w.tail.tail) ()
      (passQueryWord party raw) (computable_passQueryWord party raw)).mapReply
      (outerReplyWord party raw) (computable_outerReplyWord party raw)
  let subStep :=
    ((CertifiedStep.adapt cert pm paramShift hshift (fun _ => rfl) (fun _ => rfl)
        (fun p => subNetPortMap_reply_fit party raw sub subNet₂ p.replyBound)
        (chOut := Unit) () (fun w => w.tail.tail) (by polytime)
        (fun _ _ => le_rfl)).tagReply true).tagReply true
  refine (CertifiedStep.condHead
    (CertifiedStep.cond (fun _ w => w.tail.headD false) (by polytime)
      subStep passStep)
    passStep).congr fun p _ w state => ?_
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, u⟩⟩
  case cons.true.cons.true =>
    simp only [List.headD, List.tail, ↓reduceIte]
    dsimp only [subStep, wordHandle]
    have hqdec : (WordInterface.net net₁).decodeQuery () (true :: true :: u) =
        .inr (.inr (subPort₁.queryDecoder.decode u)) := rfl
    have hqsub : (WordInterface.net subPort₁).decodeQuery () u = subPort₁.queryDecoder.decode u :=
      rfl
    have hhandle :
        ((UC.hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR)
          S p.secParam p.corrupted).handle (.inr (.inr (subPort₁.queryDecoder.decode u)))).run
          ((cert.codec p.secParam p.corrupted).decode state) =
        Prod.map (fun r => (.inr (.inr r) : RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))) id <$>
          pm.adapt (((S p.secParam p.corrupted).handle (subPort₁.queryDecoder.decode u)).run
            ((cert.codec p.secParam p.corrupted).decode state)) :=
      (OracleComp.interpret_bind _ _ _).trans
        ((bind_congr fun _ => OracleComp.interpret_pure _ _).trans
          ((map_eq_bind_pure_comp _
            (Prod.map (fun r => (.inr (.inr r) : RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
              id) _).symm.trans (congrArg _ (OracleComp.substitute_eq_interpret _ _).symm)))
    rw [hqdec, hqsub, hhandle]
    dsimp only [ProbOracleComp.lowerWith]
    erw [ProbOracleComp.simulate_map, Functor.map_map]
    rw [Functor.map_map, Functor.map_map]
    rfl
  all_goals
    simp only [List.headD, List.tail, Bool.false_eq_true, ↓reduceIte]
    exact hybridSim_pass_congr party raw sub subNet₁ subNet₂ cert p _ state rfl rfl
      (StateT.run_lift_map _ _ _)

/-- Library construction (no cited definition): lift a subroutine simulator's `PPTCertificate`
through `hybridSim` to the composed outer routed network port, preserving the state codec and
evaluating the subroutine's additive growth bound at `replyBound + c₀` on stripped subroutine
requests. -/
@[expose] def PPTCertificate.hybridSim
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    (sub : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet₁ : WordPort NQ₁ NR₁) (subNet₂ : WordPort NQ₂ NR₂)
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (cert : PPTCertificate S (WordInterface.net (WordPort.sum sub subNet₂))
      (WordInterface.net (WordPort.sum sub subNet₁))) :
    PPTCertificate (UC.hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
      (WordInterface.net (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₂))))
      (WordInterface.net (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₁)))) where
  codec := cert.codec
  init := cert.init
  normalize := cert.normalize
  growth p w :=
    let c₀ := ((WordPort.sum sub subNet₂).reply (.inl none)).length
    cert.growth ⟨p.secParam, p.replyBound + c₀, p.corrupted⟩ w.tail.tail
  growth_poly := by
    growth_poly [cert.growth_poly, List.length_tail]
  handle := by exact (certifiedStep_hybridSim party raw sub subNet₁ subNet₂ cert).ppt
  preserve p req := by
    exact (certifiedStep_hybridSim party raw sub subNet₁ subNet₂ cert).preserve p req.1 req.2

/-- Library infrastructure (no cited result), toward #6043: `hybridSim` preserves
`Adversary.IsPPT` for any subroutine simulator and outer port family. -/
theorem Adversary.IsPPT.hybridSim
    {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}
    (party : WordPort (Fin n × In) (Option Out)) (raw : WordPort NetQ NetR)
    {sub : WordPort (Fin n × SubIn) (Option SubOut)}
    {subNet₁ : WordPort NQ₁ NR₁} {subNet₂ : WordPort NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    (hS : S.IsPPT (WordPort.sum sub subNet₂) (WordPort.sum sub subNet₁)) :
    (UC.hybridSim (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S).IsPPT
      (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₂)))
      (WordPort.sum party (WordPort.sum raw (WordPort.sum sub subNet₁))) :=
  let ⟨cert⟩ := hS
  ⟨cert.hybridSim party raw sub subNet₁ subNet₂⟩

end HybridSim

end Cslib.Crypto.Protocols.UC
