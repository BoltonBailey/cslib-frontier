/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Codec
import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Growth
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict polynomial-time certificate of the joint-state signature simulator

The simulator `jucSigSim m` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Defs.lean`
translates the network of the joint-state signature protocol into the backdoors of the
multi-session signature functionality, after [CanettiRabin2003]. It is strict polynomial time in
the word model of `CslibFrontier/Crypto/Protocols/UC/PPT.lean`, between the ports
`jucIdealNetPort` and `jucRealNetPort`, for every number `m ≥ 1` of sessions, with no assumption.

An activation makes at most two calls to the multi-session functionality and applies one
transition of the shared copy of `fsig`. The certificate presents the state with
`jucSigSimCodec` and bounds the growth of the state word by the request word and a polynomial of
the parameter. Replies to network queries repeat stored words, so they are bounded relative to
the state word only; `jucSigSim_activation_le` records this for compositions. The model is that
of the library: a fixed number of sessions, static corruption and pulled messages (#8377), and
polynomial time on word interfaces (#5293), not on the machines of [Canetti2020], Section 3.2.

## Main definitions

* `Cslib.Crypto.Protocols.UC.jucSigSimCertificate`: the certificate.

## Main results

* `Cslib.Crypto.Protocols.UC.isPPT_jucSigSim`: the simulator is strict polynomial time.
* `Cslib.Crypto.Protocols.UC.jucSigSim_activation_le`: what an activation returns and stores
  exceeds the state word by at most a polynomial of the parameter times the request length.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003]
* [R. Canetti, *Universally Composable Security*][Canetti2020]
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

variable {α : Type} {encIn : α ↪ List Bool}

/-! ### Replies of the multi-session functionality -/

/-- Whether a reply reports that key generation is requested. -/
private def reportsKeyGen : RoutedNetR SigOutput SigBackR → Bool
  | .inr (.keyGenPending pending) => pending
  | _ => false

private theorem reportsKeyGen_eq (r : RoutedNetR SigOutput SigBackR) :
    reportsKeyGen r = decide (r = .inr (.keyGenPending true)) := by
  rcases r with _ | (b | _ | _ | _) <;> simp [reportsKeyGen]

/-- The output in a reply to an input of a corrupted party. -/
private def partyReply : RoutedNetR SigOutput SigBackR → Option SigOutput :=
  Sum.elim id fun _ => none

@[local fun_prop]
private theorem computable_reportsKeyGen {r : α → RoutedNetR SigOutput SigBackR}
    (hr : ComputableInPolyTime r encIn sigIdealNetPort.reply) :
    ComputableInPolyTime (fun a => reportsKeyGen (r a)) encIn encBool := by
  simp only [reportsKeyGen_eq]
  realize_ppt

@[local fun_prop]
private theorem computable_partyReply {r : α → RoutedNetR SigOutput SigBackR}
    (hr : ComputableInPolyTime r encIn sigIdealNetPort.reply) :
    ComputableInPolyTime (fun a => partyReply (r a)) encIn (encSilentOption sigIOPort.reply) := by
  unfold sigIdealNetPort WordPort.sum at hr
  realize_ppt [partyReply]

attribute [local fun_prop] computable_signRequest computable_verifyRequest

/-! ### Inputs and queries as words -/

/-- Polynomial-time computability of session prefix tagging `tagSession j`. -/
@[fun_prop]
theorem computable_tagSession {m : ℕ} (j : Fin m) {w : α → List Bool}
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => tagSession j (w a)) encIn encBits := by
  realize_ppt [tagSession]

@[local fun_prop]
private theorem computable_routedCall (C : Finset (Fin 2)) (i : Fin 2) {x : α → SigInput}
    {e : α → SigState} (hx : ComputableInPolyTime x encIn encSigInput)
    (he : ComputableInPolyTime e encIn jucSigSimCodec.enc) :
    ComputableInPolyTime (fun a => sigRoutedCall C i (x a) (e a)) encIn
      (encProd (encSilentOption sigIOPort.reply) jucSigSimCodec.enc) :=
  (computable_sigRoutedCall C i).comp (he.prod hx)

@[local fun_prop]
private theorem computable_sigRoutedNet_comp (C : Finset (Fin 2))
    {q : α → RoutedNetQ 2 SigInput SigBackQ} {e : α → SigState}
    (hq : ComputableInPolyTime q encIn sigIdealNetPort.query)
    (he : ComputableInPolyTime e encIn jucSigSimCodec.enc) :
    ComputableInPolyTime (fun a => sigRoutedNet C (q a) (e a)) encIn
      (encProd sigIdealNetPort.reply jucSigSimCodec.enc) :=
  (computable_sigRoutedNet C).comp (he.prod hq)

@[local fun_prop]
private theorem computable_jucForward_comp (m : ℕ) [NeZero m] (C : Finset (Fin 2))
    {e : α → SigState} {q : α → RoutedNetQ 2 SigInput SigBackQ}
    (he : ComputableInPolyTime e encIn jucSigSimCodec.enc)
    (hq : ComputableInPolyTime q encIn sigIdealNetPort.query) :
    ComputableInPolyTime (fun a => jucForward (m := m) C (e a) (q a)) encIn
      (encSilentOption (jucBackPort m).query) :=
  (computable_jucForward m C).comp (he.prod hq)

@[local fun_prop]
private theorem computable_jucSigSimCodec_decode_comp {w : α → List Bool}
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => jucSigSimCodec.decode (w a)) encIn jucSigSimCodec.enc :=
  computable_jucSigSimCodec_decode.comp hw

@[local fun_prop]
private theorem computable_unanswered_isSome_comp (i : Fin 2) {e : α → SigState}
    (he : ComputableInPolyTime e encIn jucSigSimCodec.enc) :
    ComputableInPolyTime (fun a => ((e a).unanswered i).isSome) encIn encBool :=
  (computable_unanswered_isSome i).comp he

@[local fun_prop]
private theorem computable_idealParty {m : ℕ} [NeZero m]
    {p : α → Fin 2 × SubSessionInput (Fin m) SigInput}
    (hp : ComputableInPolyTime p encIn (jucPartyPort m).query) :
    ComputableInPolyTime (fun a => (Sum.inl (p a) : JucIdealQ m)) encIn
      (jucIdealNetPort m).query :=
  (ComputableInPolyTime.sumInl (jucPartyPort m).query (jucBackPort m).query).comp hp

@[local fun_prop]
private theorem computable_idealBack {m : ℕ} [NeZero m]
    {b : α → SubSessionBackdoor (Fin m) SigBackQ}
    (hb : ComputableInPolyTime b encIn (jucBackPort m).query) :
    ComputableInPolyTime (fun a => (Sum.inr (b a) : JucIdealQ m)) encIn
      (jucIdealNetPort m).query :=
  (ComputableInPolyTime.sumInr (jucPartyPort m).query (jucBackPort m).query).comp hb

@[local fun_prop]
private theorem computable_idealBackMk {m : ℕ} [NeZero m] (j : Fin m) {b : α → SigBackQ}
    (hb : ComputableInPolyTime b encIn encSigBackQ) :
    ComputableInPolyTime (fun a => (Sum.inr ⟨j, b a⟩ : JucIdealQ m)) encIn
      (jucIdealNetPort m).query :=
  computable_idealBack <|
    ((ComputableInPolyTime.const (encIn := encIn) (encOut := encFinEnum (Fin m)) j).prod
      hb).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_realPartyR {m : ℕ} [NeZero m] {o : α → Option SigOutput}
    (ho : ComputableInPolyTime o encIn (encSilentOption sigIOPort.reply)) :
    ComputableInPolyTime (fun a => (Sum.inl (o a) : JucRoutedR)) encIn
      (jucRealNetPort m).reply :=
  (ComputableInPolyTime.sumInl (jucPartyPort m).reply
    (encSum encUnit sigIdealNetPort.reply)).comp ho

@[local fun_prop]
private theorem computable_realNetR {m : ℕ} [NeZero m] {r : α → RoutedNetR SigOutput SigBackR}
    (hr : ComputableInPolyTime r encIn sigIdealNetPort.reply) :
    ComputableInPolyTime (fun a => (Sum.inr (Sum.inr (r a)) : JucRoutedR)) encIn
      (jucRealNetPort m).reply := by
  unfold jucRealNetPort WordPort.sum
  realize_ppt

/-! ### The state after a scheduling query -/

/-- The state of the simulator after it registered the request for a key. -/
private def keyState (C : Finset (Fin 2)) (e : SigState) : SigState :=
  (sigRoutedCall C 0 .keyGen e).2

/-- The key that the shared copy reports once the request for a key is registered. -/
private def keyOf (C : Finset (Fin 2)) (e : SigState) : Option (List Bool) :=
  sigKeyOf (sigRoutedCall C 0 .pollKey (keyState C e)).1

@[local fun_prop]
private theorem computable_keyState (C : Finset (Fin 2)) {e : α → SigState}
    (he : ComputableInPolyTime e encIn jucSigSimCodec.enc) :
    ComputableInPolyTime (fun a => keyState C (e a)) encIn jucSigSimCodec.enc := by
  realize_ppt [keyState]

@[local fun_prop]
private theorem computable_keyOf (C : Finset (Fin 2)) {e : α → SigState}
    (he : ComputableInPolyTime e encIn jucSigSimCodec.enc) :
    ComputableInPolyTime (fun a => keyOf C (e a)) encIn (encSilentOption encBits) :=
  (computable_jucSimKey C).comp he

/-- The state of the simulator after the poll for the request of party `i` in session `j`
returned `r`. -/
private def submitState {m : ℕ} (C : Finset (Fin 2)) (i : Fin 2) (j : Fin m) (e : SigState)
    (r : RoutedNetR SigOutput SigBackR) : SigState :=
  ((jucReported r).map (tagInput j)).elim e fun x => (sigRoutedCall C i x e).2

private theorem submitState_eq {m : ℕ} (C : Finset (Fin 2)) (i : Fin 2) (j : Fin m)
    (e : SigState) (r : RoutedNetR SigOutput SigBackR) :
    submitState C i j e r =
      let sr := signRequest r
      if sr.isSome then
        (sigRoutedCall C i (.sign (tagSession j (sr.getD []))) e).2
      else
        let vr := verifyRequest r
        if vr.isSome then
          let t := vr.getD ([], [], [])
          (sigRoutedCall C i (.verify t.1 (tagSession j t.2.1) t.2.2) e).2
        else e := by
  rcases r with _ | (_ | (_ | msg) | (_ | ⟨pk, msg, sig⟩) | _) <;> rfl

@[local fun_prop]
private theorem computable_submitState {m : ℕ} (C : Finset (Fin 2)) (i : Fin 2) (j : Fin m)
    {e : α → SigState} {r : α → RoutedNetR SigOutput SigBackR}
    (he : ComputableInPolyTime e encIn jucSigSimCodec.enc)
    (hr : ComputableInPolyTime r encIn sigIdealNetPort.reply) :
    ComputableInPolyTime (fun a => submitState C i j (e a) (r a)) encIn jucSigSimCodec.enc := by
  simp only [submitState_eq]
  realize_ppt

/-! ### An activation of the simulator at the word level -/

/-- One call to the multi-session functionality, lowered to words with the reply cut at `limit`
bits. -/
private def idealCall (m : ℕ) [NeZero m] (limit : ℕ) (q : JucIdealQ m) :
    FunctionOracleComp Unit (RoutedNetR SigOutput SigBackR) :=
  ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) limit (queryNet q)

@[local fun_prop]
private theorem isOraclePPTOn_idealCall (m : ℕ) [NeZero m] {q : α → JucIdealQ m} {limit : α → ℕ}
    (hq : ComputableInPolyTime q encIn (jucIdealNetPort m).query)
    (hlimit : ComputableInPolyTime limit encIn encUnary) :
    IsOraclePPTOn (Operation := Unit) encIn sigIdealNetPort.reply
      (fun a => idealCall m (limit a) (q a)) :=
  (jucIdealNetPort m).isOraclePPTOn_netCall hq hlimit

/-- An activation of `jucSigSim m` for the corrupted parties `C` in the state `e`, at the word
level, with replies cut at `limit` bits: the reply and the next state. -/
private def simWord (m : ℕ) [NeZero m] (C : Finset (Fin 2)) (limit : ℕ) (e : SigState) :
    JucRoutedQ m → FunctionOracleComp Unit (JucRoutedR × SigState)
  | .inl p => (fun r => (Sum.inl (partyReply r), e)) <$> idealCall m limit (Sum.inl p)
  | .inr (.inl (.key j)) => do
    let r ← idealCall m limit (Sum.inr ⟨j, .pollKeyGen⟩)
    if reportsKeyGen r then
      (keyOf C e).elim
        (pure (Sum.inr (Sum.inl ()), keyState C e))
        fun pk => (fun _ => (Sum.inr (Sum.inl ()), keyState C e)) <$>
          idealCall m limit (Sum.inr ⟨j, .deliverKeyGen pk⟩)
    else pure (Sum.inr (Sum.inl ()), e)
  | .inr (.inl (.submit i j)) =>
    if (e.unanswered i).isSome then pure (Sum.inr (Sum.inl ()), e)
    else (fun r => (Sum.inr (Sum.inl ()), submitState C i j e r)) <$>
      idealCall m limit (Sum.inr ⟨j, sigBackPoll i⟩)
  | .inr (.inr q) =>
    let res := sigRoutedNet C q e
    let out : JucRoutedR × SigState := (Sum.inr (Sum.inr res.1), res.2)
    (jucForward (m := m) C e q).elim (pure out) fun b =>
      (fun _ => out) <$> idealCall m limit (Sum.inr b)

/-- An activation of `jucSigSim m`, lowered to words, is its word-level activation. -/
private theorem lowerWith_jucSigSim_handle (m : ℕ) [NeZero m] (κ : ℕ) (C : Finset (Fin 2))
    (limit : ℕ) (q : JucRoutedQ m) (e : SigState) :
    ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m)) limit
        (((jucSigSim m κ C).handle q).run e) = simWord m C limit e q := by
  rcases q with p | ((j | ⟨i, j⟩) | q)
  · simp only [jucSigSim, simWord, idealCall, partyReply, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure]
    rfl
  · simp only [jucSigSim, ProbOracleComp.lowerWith, StateT.run, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, simWord, idealCall]
    refine bind_congr fun r => ?_
    by_cases hr : r = Sum.inr (SigBackR.keyGenPending true)
    · subst hr
      cases hk : sigKeyOf
          (sigRoutedCall C 0 SigInput.pollKey (sigRoutedCall C 0 SigInput.keyGen e).2).1 with
      | none =>
        simp only [↓reduceIte, Fin.isValue, bind_pure_comp, map_pure,
          ProbOracleComp.simulate_pure, reportsKeyGen, keyOf, keyState, hk, Option.elim_none]
        rfl
      | some pk =>
        simp only [↓reduceIte, bind_pure_comp, map_eq_bind_pure_comp, Fin.isValue, bind_assoc,
          Function.comp_apply, pure_bind, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure, reportsKeyGen, keyOf,
          keyState, hk, Option.elim_some]
        rfl
    · have h1 : reportsKeyGen r = false := by rw [reportsKeyGen_eq]; exact decide_eq_false hr
      simp only [hr, ↓reduceIte, ProbOracleComp.simulate_pure, h1, Bool.false_eq_true]
      rfl
  · by_cases hu : (e.unanswered i).isSome = true
    · simp only [jucSigSim, Fin.isValue, ProbOracleComp.lowerWith, StateT.run, hu, ↓reduceIte,
        ProbOracleComp.simulate_pure, simWord]
      rfl
    · simp only [jucSigSim, Fin.isValue, ProbOracleComp.lowerWith, StateT.run, hu,
        Bool.false_eq_true, ↓reduceIte, Option.elim_map, bind_pure_comp, map_eq_bind_pure_comp,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, Function.comp_apply,
        ProbOracleComp.simulate_pure, simWord, idealCall, submitState]
      rfl
  · cases hf : jucForward (m := m) C e q with
    | none =>
      simp only [jucSigSim, Fin.isValue, ProbOracleComp.lowerWith, StateT.run, hf, bind_pure_comp,
        map_eq_bind_pure_comp, pure_bind, Function.comp_apply, ProbOracleComp.simulate_pure,
        simWord, Option.elim_none]
      rfl
    | some _ =>
      simp only [jucSigSim, Fin.isValue, ProbOracleComp.lowerWith, StateT.run, hf, bind_pure_comp,
        map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind,
        ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
        ProbOracleComp.simulate_pure, simWord, idealCall, Option.elim_some]
      rfl

/-! ### The word-level activation is strict oracle polynomial time -/

/-- The argument of a word activation: the parameter, the request and the state word. -/
private abbrev CallArg : Type := PPTParam 2 × (Unit × List Bool) × List Bool

private noncomputable abbrev encCall : CallArg ↪ List Bool :=
  encHandlerCall (encPPTParam 2) (encFinite Unit) encBits

/-- The request of a word activation. -/
private abbrev callReq (m : ℕ) [NeZero m] (x : CallArg) : JucRoutedQ m :=
  (jucRealNetPort m).queryDecoder.decode x.2.1.2

/-- The state of a word activation. -/
private abbrev callState (x : CallArg) : SigState := jucSigSimCodec.decode x.2.2

private abbrev encSimOut (m : ℕ) [NeZero m] : (JucRoutedR × SigState) ↪ List Bool :=
  encProd (jucRealNetPort m).reply jucSigSimCodec.enc

private theorem isOraclePPTOn_simWord_of (m : ℕ) [NeZero m] (C : Finset (Fin 2)) :
    IsOraclePPTOn encCall (encSimOut m)
      (fun x : CallArg => simWord m C x.1.replyBound (callState x) (callReq m x)) := by
  have : Finite (JucNetQ m) :=
    Finite.of_surjective
      (fun s : Fin m ⊕ Fin 2 × Fin m => s.elim JucNetQ.key fun p => JucNetQ.submit p.1 p.2)
      fun | .key j => ⟨.inl j, rfl⟩ | .submit i j => ⟨.inr (i, j), rfl⟩
  refine (IsOraclePPTOn.sumElim
    (encL := (jucPartyPort m).query)
    (encR := encSum (jucTickPort m).query sigIdealNetPort.query)
    (s := callReq m)
    (onLeft := fun z : CallArg × (Fin 2 × SubSessionInput (Fin m) SigInput) =>
      simWord m C z.1.1.replyBound (callState z.1) (Sum.inl z.2))
    (onRight := fun z : CallArg × (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigBackQ) =>
      simWord m C z.1.1.replyBound (callState z.1) (Sum.inr z.2))
    ?_ ?_ (IsOraclePPTOn.of_sum_snd ?_ ?_)).of_eq fun x => by
    rcases callReq m x with _ | _ <;> rfl
  · change ComputableInPolyTime (callReq m) encCall (jucRealNetPort m).query
    unfold callReq encCall encHandlerCall
    realize_ppt
  · simp only [simWord]
    unfold encSimOut encCall encHandlerCall
    realize_ppt
  · exact IsOraclePPTOn.finite_cases (tagEncoding := (jucTickPort m).query)
      (branch := fun t (z : CallArg × JucNetQ m) =>
        simWord m C z.1.1.replyBound (callState z.1) (Sum.inr (Sum.inl t)))
      (by realize_ppt) fun t => by
        cases t with
        | key j =>
          simp only [simWord]
          unfold encSimOut encCall encHandlerCall
          realize_ppt
        | submit i j =>
          simp only [simWord]
          unfold encSimOut encCall encHandlerCall
          realize_ppt
  · simp only [simWord]
    unfold encSimOut encCall encHandlerCall
    realize_ppt

/-- The word-level activation of `jucSigSim m`, with the reply and the state re-encoded, is strict
oracle polynomial time in the parameter, the request word and the state word. -/
private theorem isOraclePPTOn_simWord (m : ℕ) [NeZero m] :
    IsOraclePPTOn encCall (encProd encBits encBits)
      (fun x : CallArg =>
        (fun y : JucRoutedR × SigState =>
          ((jucRealNetPort m).reply y.1, jucSigSimCodec.enc y.2)) <$>
          simWord m x.1.corrupted x.1.replyBound (callState x) (callReq m x)) :=
  IsOraclePPTOn.finite_cases (tagEncoding := encFinite (Finset (Fin 2)))
    (branch := fun C (x : CallArg) =>
      (fun y : JucRoutedR × SigState =>
        ((jucRealNetPort m).reply y.1, jucSigSimCodec.enc y.2)) <$>
        simWord m C x.1.replyBound (callState x) (callReq m x))
    (by unfold encCall encHandlerCall; realize_ppt) fun C => by
      have hsim := isOraclePPTOn_simWord_of m C
      unfold encSimOut at hsim
      realize_ppt

/-- A word activation of `jucSigSim m` under `jucSigSimCodec` is its word-level activation, with
the reply and the state re-encoded. -/
private theorem wordHandle_jucSigSim (m : ℕ) [NeZero m] (p : PPTParam 2)
    (request : Unit × List Bool) (state : List Bool) :
    wordHandle (jucSigSim m) (WordInterface.net (jucIdealNetPort m))
        (WordInterface.net (jucRealNetPort m)) (fun _ _ => jucSigSimCodec) p request state =
      (fun y : JucRoutedR × SigState =>
        ((jucRealNetPort m).reply y.1, jucSigSimCodec.enc y.2)) <$>
        simWord m p.corrupted p.replyBound (jucSigSimCodec.decode state)
          ((jucRealNetPort m).queryDecoder.decode request.2) :=
  congrArg (Functor.map fun y : JucRoutedR × SigState =>
      ((jucRealNetPort m).reply y.1, jucSigSimCodec.enc y.2))
    (lowerWith_jucSigSim_handle m p.secParam p.corrupted p.replyBound
      ((jucRealNetPort m).queryDecoder.decode request.2) (jucSigSimCodec.decode state))

/-! ### The certificate -/

private theorem exists_replyCap (m : ℕ) [NeZero m] :
    ∃ L : PPTParam 2 → ℕ, ComputableInPolyTime L (encPPTParam 2) encUnary ∧
      ∀ (p : PPTParam 2) (w : List Bool),
        (sigIdealNetPort.reply
          ((jucIdealNetPort m).replyDecoder.decode (List.take p.replyBound w))).length ≤ L p := by
  obtain ⟨bound, poly, fits⟩ :=
    WordInterface.exists_polyBounded_reply_take (n := 2) (WordInterface.net (jucIdealNetPort m))
  obtain ⟨c, k, majorizes⟩ := poly.exists_le
  refine ⟨fun p => c * ((encPPTParam 2 p).length + 1) ^ k, ?_,
    fun p w => (fits p (Sum.inr ⟨0, .pollKeyGen⟩) w).trans (majorizes p)⟩
  have hlen := ComputableInPolyTime.encoding_length (encPPTParam 2)
  realize_ppt

/-- A polynomial-time bound on the replies of the multi-session functionality, re-encoded after
the cut at `p.replyBound` bits. -/
private noncomputable def replyCap (m : ℕ) [NeZero m] : PPTParam 2 → ℕ :=
  Classical.choose (exists_replyCap m)

@[local fun_prop]
private theorem computable_replyCap (m : ℕ) [NeZero m] :
    ComputableInPolyTime (replyCap m) (encPPTParam 2) encUnary :=
  (Classical.choose_spec (exists_replyCap m)).1

private theorem length_reply_idealCall_le (m : ℕ) [NeZero m] (p : PPTParam 2) (q : JucIdealQ m)
    {r : RoutedNetR SigOutput SigBackR}
    (hr : r ∈ OracleComp.support (idealCall m p.replyBound q)) :
    (sigIdealNetPort.reply r).length ≤ replyCap m p := by
  supp_cases hr [idealCall, queryNet, ProbOracleComp.lowerWith, ProbOracleComp.simulate_query,
    WordInterface.lowerQuery, WordInterface.net] with ⟨_, ⟨w, -, rfl⟩, rfl⟩
  exact (Classical.choose_spec (exists_replyCap m)).2 p w

/-- The two bounds of `simWord_bounds` for the reply to a scheduling query, which has two bits,
from a bound on the next state word. -/
private theorem tick_bounds (m : ℕ) [NeZero m] (s' : SigState) {a b u : ℕ}
    (h : (jucSigSimCodec.enc s').length ≤ u) :
    ((jucRealNetPort m).reply (Sum.inr (Sum.inl ()))).length ≤ a + b + 3 ∧
      (jucSigSimCodec.enc s').length ≤ u :=
  ⟨by simp only [juc_simps]; omega, h⟩

/-- Every supported word-level activation: the reply is not longer than the state word plus the
bound on the replies read, and the state word grows by at most twelve times the request word,
eight times the bound on the replies read, and eight times the number of sessions. -/
private theorem simWord_bounds (m : ℕ) [NeZero m] (p : PPTParam 2) (q : JucRoutedQ m)
    (s : SigState) {y : JucRoutedR × SigState}
    (hy : y ∈ OracleComp.support (simWord m p.corrupted p.replyBound s q)) :
    ((jucRealNetPort m).reply y.1).length ≤ (jucSigSimCodec.enc s).length + replyCap m p + 3 ∧
      (jucSigSimCodec.enc y.2).length ≤ (jucSigSimCodec.enc s).length +
        12 * ((jucRealNetPort m).query q).length + 8 * replyCap m p + 8 * m + 12 := by
  rcases q with pq | ((j | ⟨i, j⟩) | nq)
  · supp_cases hy [simWord] with ⟨r, hr, rfl⟩
    have h := length_reply_idealCall_le m p _ hr
    have h2 := length_reply_jucParty_le m r
    dsimp only [partyReply]
    exact ⟨by omega, by omega⟩
  · supp_cases hy [simWord] with ⟨r, -, ⟨_, hy⟩ | ⟨-, rfl⟩⟩
    · cases hk : keyOf p.corrupted s <;> supp_cases hy [hk, Option.elim_none, Option.elim_some]
      all_goals exact tick_bounds m _ (by dsimp only [keyState]; grind)
    · exact tick_bounds m s (by omega)
  · simp only [simWord] at hy
    split_ifs at hy with hu
    · supp_cases hy
      exact tick_bounds m s (by omega)
    · supp_cases hy with ⟨r, hr, rfl⟩
      have h := length_reply_idealCall_le m p _ hr
      have h2 : (jucSigSimCodec.enc (submitState p.corrupted i j s r)).length ≤
          (jucSigSimCodec.enc s).length + 8 * (sigIdealNetPort.reply r).length + 8 * m + 12 := by
        unfold submitState
        cases hx : jucReported r with
        | none => simp only [Option.map_none, Option.elim_none]; omega
        | some x => exact length_enc_sigRoutedCall_tagInput_le p.corrupted i j s r x hx
      exact tick_bounds m (submitState p.corrupted i j s r) (by omega)
  · obtain ⟨h1, h2⟩ := length_sigRoutedNet_le m p.corrupted nq s
    cases hf : jucForward (m := m) p.corrupted s nq <;>
      supp_cases hy [simWord, hf, Option.elim_none, Option.elim_some] <;>
      exact ⟨by dsimp only; omega, by dsimp only; omega⟩

private noncomputable abbrev jucSigSimGrowth (m : ℕ) [NeZero m] (p : PPTParam 2)
    (w : List Bool) : ℕ :=
  12 * ((jucRealNetPort m).query ((jucRealNetPort m).queryDecoder.decode w)).length +
    8 * replyCap m p + 8 * m + 12

private theorem jucSigSimCertificate_growth_poly (m : ℕ) [NeZero m] :
    PolyBounded
      (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
      (fun pair => jucSigSimGrowth m pair.1 pair.2) := by
  have h : ComputableInPolyTime
      (fun pair : PPTParam 2 × List Bool => jucSigSimGrowth m pair.1 pair.2)
      (encProd (encPPTParam 2) encBits) encUnary := by
    unfold jucSigSimGrowth
    realize_ppt
  simpa only [encUnary_apply, List.length_replicate] using h.polyBounded_length

private theorem jucSigSimCertificate_preserve (m : ℕ) [NeZero m]
    (p : PPTParam 2) (request : (WordInterface.net (jucRealNetPort m)).Channel × List Bool)
    (s : (jucSigSim m p.secParam p.corrupted).State) (result : List Bool × List Bool)
    (hresult : result ∈ OracleComp.support
      (wordHandle (jucSigSim m) (WordInterface.net (jucIdealNetPort m))
        (WordInterface.net (jucRealNetPort m)) (fun _ _ => jucSigSimCodec) p request
        (jucSigSimCodec.enc s))) :
    result.2.length ≤ (jucSigSimCodec.enc s).length + jucSigSimGrowth m p request.2 := by
  supp_cases hresult [wordHandle] with ⟨y, hy, rfl⟩
  have h1 : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (jucIdealNetPort m)) p.replyBound
      (((jucSigSim m p.secParam p.corrupted).handle
        ((jucRealNetPort m).queryDecoder.decode request.2)).run s)) :=
    (congrArg (fun st => y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (jucIdealNetPort m)) p.replyBound
      (((jucSigSim m p.secParam p.corrupted).handle
        ((jucRealNetPort m).queryDecoder.decode request.2)).run st)))
      (jucSigSimCodec.decode_enc s)).mp hy
  have h2 : (jucSigSimCodec.enc y.2).length ≤ (jucSigSimCodec.enc s).length +
      12 * ((jucRealNetPort m).query
        ((jucRealNetPort m).queryDecoder.decode request.2)).length +
      8 * replyCap m p + 8 * m + 12 :=
    (simWord_bounds m p ((jucRealNetPort m).queryDecoder.decode request.2) s
      ((congrArg (fun prog => y ∈ OracleComp.support prog)
        (lowerWith_jucSigSim_handle m p.secParam p.corrupted p.replyBound
          ((jucRealNetPort m).queryDecoder.decode request.2) s)).mp h1)).2
  change (jucSigSimCodec.enc y.2).length ≤ (jucSigSimCodec.enc s).length +
    jucSigSimGrowth m p request.2
  dsimp only [jucSigSimGrowth]
  omega

/-- Library construction (no cited definition): the strict polynomial-time certificate of the
simulator `jucSigSim m`, importing the network port of the multi-session signature functionality
behind static-corruption routing (`jucIdealNetPort`) and exporting that of `jucSigProtocol m`
(`jucRealNetPort`). The state is the state of the shared copy of `fsig` under `jucSigSimCodec`.
An activation lengthens the state word by at most twelve times the request word plus a term that
is polynomial in the parameter: what a poll reads from the multi-session functionality, cut at
the reply bound, and a session tag. -/
noncomputable def jucSigSimCertificate (m : ℕ) [NeZero m] :
    PPTCertificate (jucSigSim m) (WordInterface.net (jucIdealNetPort m))
      (WordInterface.net (jucRealNetPort m)) where
  codec _ _ := jucSigSimCodec
  init := by
    change IsPPTOn (encPPTParam 2) encBits (fun p =>
      pure (jucSigSimCodec.enc { signerCorrupt := decide ((0 : Fin 2) ∈ p.corrupted) }))
    realize_ppt
  handle := (isOraclePPTOn_simWord m).of_eq fun x => (wordHandle_jucSigSim m x.1 x.2.1 x.2.2).symm
  normalize := by realize_ppt
  growth := jucSigSimGrowth m
  growth_poly := jucSigSimCertificate_growth_poly m
  preserve := jucSigSimCertificate_preserve m

/-- Library infrastructure (no cited result): the simulator `jucSigSim m` of the joint-state
signature protocol is strict polynomial time in the word model of this library, for every number
`m ≥ 1` of sessions and with no assumption. -/
theorem isPPT_jucSigSim (m : ℕ) [NeZero m] :
    (jucSigSim m).IsPPT (jucIdealNetPort m) (jucRealNetPort m) :=
  ⟨jucSigSimCertificate m⟩

/-- Library infrastructure (no cited result): what one activation of `jucSigSim m` returns and
stores. For a polynomial-time `K` of the parameter alone, every reply is at most
`K p * (request length + 1)` bits longer than the state word, and so is the next state word. The
reply bound is not uniform in the state, because a network query to the shared copy of `fsig`
returns stored words; this is the form in which a composition with a calling machine uses it. -/
theorem jucSigSim_activation_le (m : ℕ) [NeZero m] :
    ∃ K : PPTParam 2 → ℕ, ComputableInPolyTime K (encPPTParam 2) encUnary ∧
      ∀ (p : PPTParam 2) (q : JucRoutedQ m) (s : SigState) (y : JucRoutedR × SigState),
        y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net (jucIdealNetPort m))
          p.replyBound (((jucSigSim m p.secParam p.corrupted).handle q).run s)) →
        ((jucRealNetPort m).reply y.1).length ≤
            (((jucSigSimCertificate m).codec p.secParam p.corrupted).enc s).length +
              K p * (((jucRealNetPort m).query q).length + 1) ∧
          (((jucSigSimCertificate m).codec p.secParam p.corrupted).enc y.2).length ≤
            (((jucSigSimCertificate m).codec p.secParam p.corrupted).enc s).length +
              K p * (((jucRealNetPort m).query q).length + 1) := by
  refine ⟨fun p => 8 * replyCap m p + 8 * m + 12, ?_, fun p q s y hy => ?_⟩
  · realize_ppt
  · obtain ⟨h1, h2⟩ := simWord_bounds m p q s ((congrArg (fun prog => y ∈ OracleComp.support prog)
      (lowerWith_jucSigSim_handle m p.secParam p.corrupted p.replyBound q s)).mp hy)
    have hmul : 12 * ((jucRealNetPort m).query q).length ≤
        (8 * replyCap m p + 8 * m + 12) * ((jucRealNetPort m).query q).length :=
      Nat.mul_le_mul_right _ (by omega)
    have hexp := Nat.mul_add_one (8 * replyCap m p + 8 * m + 12)
      ((jucRealNetPort m).query q).length
    change ((jucRealNetPort m).reply y.1).length ≤ (jucSigSimCodec.enc s).length +
        (8 * replyCap m p + 8 * m + 12) * (((jucRealNetPort m).query q).length + 1) ∧
      (jucSigSimCodec.enc y.2).length ≤ (jucSigSimCodec.enc s).length +
        (8 * replyCap m p + 8 * m + 12) * (((jucRealNetPort m).query q).length + 1)
    exact ⟨by omega, by omega⟩

end Cslib.Crypto.Protocols.UC
