/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Security
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.PPT
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT simulator and exact computational emulation for the one-time-pad channel

Certifies the one-time-pad channel simulator in the uniform strict-PPT model, exports pointwise
exact `PMF Bool` output-law equality (`eval_exec_padProtocol_eq_padSimClean`) for every adversary,
and derives uniform strict-PPT `Computational.EmulatesOn` (`pad_emulatesOn_exact`,
`xorPad_emulatesOn`) via `Computational.Close.of_eval_eq`. Scope (#8377, #5293): two fixed parties
(`Fin 2`), static corruption, pull-based backdoors, fixed per-`κ` word domains, and uniform
strict-PPT per-activation certificates. Generic `P` relies on the information-theoretic pad law
(`PadScheme.secrecy`), not a computational hardness assumption; `pad_emulatesOn_exact` does not
certify `P.keyGen` or the honest protocol. Original statements; no equivalence to the interactive
Turing machine formulation of [Canetti2020] is claimed.

In `CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel`, `padSimWith` omits
activation-entry sanitization, so universal `Machine.IsReplyBounded` fails on off-invariant states
(`not_isReplyBounded_padSimWith`). We record this boundary failure and define `padSimCleanWith`,
which applies `PadSimState.clean` at each activation.

## Main results

* `Cslib.Crypto.Protocols.UC.PadScheme.Efficient`: minimal polytime simulator bundle.
* `Cslib.Crypto.Protocols.UC.PadSimState.clean`, `Cslib.Crypto.Protocols.UC.padSimCleanWith`,
  `Cslib.Crypto.Protocols.UC.padSimClean`: activation-entry state sanitization.
* `Cslib.Crypto.Protocols.UC.not_isReplyBounded_padSimWith`: off-invariant reply-bound failure of
  the unsanitized simulator `padSimWith`.
* `Cslib.Crypto.Protocols.UC.padSimCleanCertificate`,
  `Cslib.Crypto.Protocols.UC.padSimCleanWith_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.padSimCleanWith_boundedState`: sanitized certificate and global bounds.
* `Cslib.Crypto.Protocols.UC.eval_exec_padSimCleanWith_eq`,
  `Cslib.Crypto.Protocols.UC.eval_exec_padProtocol_eq_padSimClean`: pointwise exact output-law
  equalities (zero advantage).
* `Cslib.Crypto.Protocols.UC.padSource`, `Cslib.Crypto.Protocols.UC.padTarget`: profiles with no
  restrictions beyond the framework's PPT conditions.
* `Cslib.Crypto.Protocols.UC.pad_emulatesOn_exact`, `Cslib.Crypto.Protocols.UC.xorPad_efficient`,
  `Cslib.Crypto.Protocols.UC.xorPad_emulatesOn`: uniform strict-PPT `Computational.EmulatesOn`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020].
* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Efficiency data and sanitized simulator -/

/-- Minimal polynomial-time simulator data of `PadScheme` paired with a ciphertext sampler `gen`
(uniform strict-PPT model; see module header for scope). -/
structure PadScheme.Efficient (P : PadScheme) (gen : ℕ → ProbComp (List Bool)) : Prop where
  /-- Key-domain membership is polytime in unary `κ` and the word. -/
  keyDom_poly : ComputableInPolyTime (fun x : ℕ × List Bool => P.keyDom x.1 x.2)
    (encProd encUnary encBits) encBool
  /-- Ciphertext-domain membership is polytime in unary `κ` and the word. -/
  ctDom_poly : ComputableInPolyTime (fun x : ℕ × List Bool => P.ctDom x.1 x.2)
    (encProd encUnary encBits) encBool
  /-- Masking is polytime in unary `κ`, key, and message. -/
  mask_poly : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => P.mask x.1 x.2.1 x.2.2)
    (encProd encUnary (encProd encBits encBits)) encBits
  /-- Unmasking is polytime in unary `κ`, key, and ciphertext. -/
  unmask_poly : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool =>
    P.unmask x.1 x.2.1 x.2.2) (encProd encUnary (encProd encBits encBits)) encBits
  /-- Every valid key or ciphertext at `κ` has length at most `ℓ.eval κ`. -/
  dom_length : ∃ ℓ : Polynomial ℕ, ∀ κ w, P.keyDom κ w ∨ P.ctDom κ w → w.length ≤ ℓ.eval κ
  /-- The ciphertext sampler `gen` is uniform strict PPT in unary `κ`. -/
  gen_ppt : IsPPTOn encUnary encBits gen

/-- Normal form of `PadSimState` at `(κ, C)`: resets both security parameters to `κ`, resets
`ke.external` to `decide (C ≠ ∅)`, clears the slot unless its word lies in `P.ctDom κ`, and resets
`ke.key` to `some []` when `C = ∅` or filters it by `P.keyDom κ` otherwise. -/
@[expose] def PadSimState.clean (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2)) (s : PadSimState) :
    PadSimState where
  auth := { secParam := κ, slot := if s.auth.slot.msg.all (P.ctDom κ) then s.auth.slot else {} }
  ke := { s.ke with secParam := κ, external := decide (C ≠ ∅)
                    key := if C = ∅ then some [] else s.ke.key.filter (P.keyDom κ) }

/-- Sanitized variant of `padSimWith` normalizing `PadSimState` with `PadSimState.clean` at each
activation. Matches `padSimWith` on every run (`eval_exec_padSimCleanWith_eq`). -/
@[expose] def padSimCleanWith (P : PadScheme) (gen : ℕ → ProbComp (List Bool)) :
    Adversary 2 PadRealQ PadRealR (RoutedNetQ 2 SmtInput SmtBackdoor)
      (RoutedNetR (List Bool) SmtStatus) := fun κ C =>
  { State := PadSimState, init := pure (PadSimState.initial κ C)
    handle q s := ((padSimWith P gen κ C).handle q).run (s.clean P κ C) }

/-- Sanitized simulator for `padProtocol` drawing ciphertexts from `P.ctGen`. -/
abbrev padSimClean (P : PadScheme) : Adversary 2 PadRealQ PadRealR
    (RoutedNetQ 2 SmtInput SmtBackdoor) (RoutedNetR (List Bool) SmtStatus) :=
  padSimCleanWith P P.ctGen

/-! ### Private state encoding, combinators, and step proofs -/

section Helpers
private dec_structure encKeState decKeState : KeState where
  secParam : Decoder.unary, external : Decoder.bool, key : (Decoder.option Decoder.bits),
  req0 : Decoder.bool, req1 : Decoder.bool, out0 : Decoder.bool, out1 : Decoder.bool
private dec_structure encPadSimState decPadSimState : PadSimState where
  auth : authStateDecoder, ke : decKeState
private abbrev padSimWordCodec : WordCodec PadSimState := WordCodec.ofDecoder decPadSimState
private abbrev PTime {α β : Type} (f : α → β) (ea : α ↪ List Bool) (eb : β ↪ List Bool) :=
  ComputableInPolyTime f ea eb
private abbrev F2 := Finset (Fin 2)
private abbrev KeQ := RoutedNetQ 2 Unit KeBackdoor
private abbrev KeR := RoutedNetR (List Bool) (Bool × Bool)
private abbrev SubQ := KeQ ⊕ PadNetQ
private abbrev SubR := KeR ⊕ PadNetR
private noncomputable abbrev encF2 : F2 ↪ List Bool := encFinite F2
private noncomputable abbrev encP : PPTParam 2 ↪ List Bool := encPPTParam 2
private abbrev encOB : Option (List Bool) ↪ List Bool := encSilentOption encBits
private abbrev padSubPort := WordPort.sum keNet authIdealNetPort
private abbrev smtIf := WordInterface.net smtNet

/-- Routed query context for `keRouted`. -/
private structure KeRoutedIn where
  /-- Corrupted party set. -/
  corrupted : F2
  /-- Current key-exchange state. -/
  state : KeState
  /-- Incoming routed network query. -/
  query : KeQ

/-- Routed sub-functionality step context for `stepSubPSum`. -/
private structure StepSubIn where
  /-- Corrupted party set. -/
  corrupted : F2
  /-- Combined simulator state. -/
  state : PadSimState
  /-- Sub-functionality query. -/
  query : SubQ

/-- Simulator context `(param, query, state)` for `isOraclePPTOn_simNet`. -/
private structure SimCtx where
  /-- Uniform PPT parameter bundle. -/
  param : PPTParam 2
  /-- Sub-functionality network query. -/
  query : SubQ
  /-- Current simulator state. -/
  state : PadSimState

/-- Full input to `PadSimState.materialise`. -/
private structure MatIn where
  /-- Uniform PPT parameter bundle. -/
  param : PPTParam 2
  /-- Whether a ciphertext must be materialized. -/
  needs : Bool
  /-- Fetched plaintext message, if any. -/
  got : Option (List Bool)
  /-- Sampled dummy ciphertext word. -/
  ct : List Bool
  /-- Current simulator state. -/
  state : PadSimState

/-- Observation context `(corrupted, state, status)` for `observe` and `needsCt`. -/
private structure ObserveIn where
  /-- Corrupted party set. -/
  corrupted : F2
  /-- Current simulator state. -/
  state : PadSimState
  /-- Observed SMT channel status. -/
  status : SmtStatus

/-- Fetch context `(param, state, status)` for `isOraclePPTOn_fetch`. -/
private structure FetchIn where
  /-- Uniform PPT parameter bundle. -/
  param : PPTParam 2
  /-- Current simulator state. -/
  state : PadSimState
  /-- Observed SMT channel status. -/
  status : SmtStatus

noncomputable section

private enc_structure encKeRoutedIn : KeRoutedIn where
  corrupted : encF2,
  state : encKeState,
  query : keNet.query

private enc_structure encStepSubIn : StepSubIn where
  corrupted : encF2,
  state : encPadSimState,
  query : padSubPort.query

private enc_structure encSimCtx : SimCtx where
  param : encP,
  query : padSubPort.query,
  state : encPadSimState

private enc_structure encMatIn : MatIn where
  param : encP,
  needs : encBool,
  got : encOB,
  ct : encBits,
  state : encPadSimState

private enc_structure encObserveIn : ObserveIn where
  corrupted : encF2,
  state : encPadSimState,
  status : smtBack.reply

private enc_structure encFetchIn : FetchIn where
  param : encP,
  state : encPadSimState,
  status : smtBack.reply

end

attribute [local fun_prop]
  encKeRoutedIn_corrupted_polyTime encKeRoutedIn_state_polyTime
  encKeRoutedIn_query_polyTime encKeRoutedIn_mk_polyTime
  encStepSubIn_corrupted_polyTime encStepSubIn_state_polyTime
  encStepSubIn_query_polyTime encStepSubIn_mk_polyTime
  encSimCtx_param_polyTime encSimCtx_query_polyTime
  encSimCtx_state_polyTime encSimCtx_mk_polyTime
  encMatIn_param_polyTime encMatIn_needs_polyTime encMatIn_got_polyTime
  encMatIn_ct_polyTime encMatIn_state_polyTime encMatIn_mk_polyTime
  encObserveIn_corrupted_polyTime encObserveIn_state_polyTime
  encObserveIn_status_polyTime encObserveIn_mk_polyTime
  encFetchIn_param_polyTime encFetchIn_state_polyTime
  encFetchIn_status_polyTime encFetchIn_mk_polyTime

private def subQToHet : SubQ → PadHetNetQ | .inl q => .sub 0 q | .inr q => .sub 1 q
private def subRToHet : SubR → PadHetNetR | .inl r => .inr ⟨0, r⟩ | .inr r => .inr ⟨1, r⟩
private def stepSubPSum (P : PadScheme) (C : F2) (s : PadSimState) : SubQ → SubR × PadSimState
  | .inl b => (.inl (keRouted P.keyDom C b s.ke).1, { s with ke := (keRouted P.keyDom C b s.ke).2 })
  | .inr a => (.inr (authRouted P.ctDom C a s.auth).1,
      { s with auth := (authRouted P.ctDom C a s.auth).2 })
private def optWordLen : Option (List Bool) → ℕ | none => 0 | some w => w.length + 1
private theorem length_encOption_bits (o : Option (List Bool)) :
    (encSilentOption encBits o).length = optWordLen o := by cases o <;> rfl
private theorem length_encPadSimState (s : PadSimState) :
    (encPadSimState s).length = 4 * s.auth.secParam + 4 * optWordLen s.auth.slot.msg +
      2 * s.ke.secParam + 2 * optWordLen s.ke.key + 22 := by
  rcases s with ⟨⟨_, ⟨_, _⟩⟩, ⟨_, _, _, _, _, _, _⟩⟩
  enc_len [encPadSimState_apply, encPadSimStateFields, encAuthState_apply, encAuthStateFields,
    encAuthSlot_apply, encAuthSlotFields, encKeState_apply, encKeStateFields, length_encOption_bits]
private theorem poly_equiv {α β : Type} (e : α ≃ β) (enc : β ↪ List Bool) :
    PTime e (e.toEmbedding.trans enc) enc := ComputableInPolyTime.of_eq fun _ => rfl
private theorem poly_clean (P : PadScheme) {gen : ℕ → ProbComp (List Bool)} (h : P.Efficient gen) :
    PTime (fun x : PPTParam 2 × PadSimState => x.2.clean P x.1.secParam x.1.corrupted)
      (encProd encP encPadSimState) encPadSimState := by
  refine (by realize_ppt : PTime (fun x : PPTParam 2 × PadSimState =>
      PadSimState.mk
        { secParam := x.1.secParam,
          slot := if x.2.auth.slot.msg.elim true (P.ctDom x.1.secParam) then x.2.auth.slot else {} }
        ⟨x.1.secParam, decide (x.1.corrupted ≠ ∅),
          if x.1.corrupted = ∅ then some []
            else x.2.ke.key.elim none fun k => if P.keyDom x.1.secParam k then some k else none,
          x.2.ke.req0, x.2.ke.req1, x.2.ke.out0, x.2.ke.out1⟩)
      (encProd encP encPadSimState) encPadSimState).of_enc_eq fun x => ?_
  dsimp only [PadSimState.clean]
  apply congrArg encPadSimState
  refine congrArg₂ PadSimState.mk ?_ ?_
  · cases x.2.auth.slot.msg <;> rfl
  · cases x.2.ke.key with
    | none => rfl
    | some k =>
      cases hk : P.keyDom x.1.secParam k <;>
        simp only [Option.elim_some, Option.filter_some, hk, ↓reduceIte, Bool.false_eq_true]
private theorem poly_keRouted (P : PadScheme) {gen : ℕ → ProbComp (List Bool)}
    (h : P.Efficient gen) :
    PTime (fun x : KeRoutedIn => keRouted P.keyDom x.corrupted x.query x.state)
      encKeRoutedIn (encProd keNet.reply encKeState) := by
  have _ := poly_equiv KeBackdoor.equivOptionSum (encSilentOption (encSum encBool encBits))
  refine (by realize_ppt [keNet, WordPort.sum, keParty, WordPort.party, keIn, keBack] :
      PTime (fun x : KeRoutedIn =>
        x.query.elim
          (fun q => if q.1 ∈ x.corrupted then
            if q.1 = 0 then (Sum.inl (if x.state.out0 then x.state.key else none),
              { x.state with req0 := true })
            else (Sum.inl (if x.state.out1 then x.state.key else none),
              { x.state with req1 := true })
            else (Sum.inl none, x.state))
          (fun b =>
            let st := (KeBackdoor.equivOptionSum b).elim x.state
              (Sum.elim
                (fun i => if x.state.key.isSome then
                  if i then { x.state with out1 := true } else { x.state with out0 := true }
                  else x.state)
                (fun k => if x.state.external && x.state.key.isNone && P.keyDom x.state.secParam k
                  then { x.state with key := some k } else x.state))
            (Sum.inr (st.req0, st.req1), st)))
        encKeRoutedIn (encProd keNet.reply encKeState)).of_enc_eq fun x => by
    rcases x with ⟨_, _, ⟨i, _⟩ | (_ | i | _)⟩
    · fin_cases i <;> simp only [Sum.elim_inl, keRouted, routedPure_inl] <;> rfl
    · rfl
    · fin_cases i <;> rfl
    · rfl

private theorem poly_stepP (P : PadScheme) {gen : ℕ → ProbComp (List Bool)} (h : P.Efficient gen) :
    PTime (fun x : StepSubIn => stepSubPSum P x.corrupted x.state x.query)
      encStepSubIn (encProd padSubPort.reply encPadSimState) := by
  have hke : ∀ {γ : Type} {enc : γ ↪ List Bool} {C : γ → F2} {st : γ → KeState} {q : γ → KeQ},
      PTime C enc encF2 → PTime st enc encKeState → PTime q enc keNet.query →
      PTime (fun a => keRouted P.keyDom (C a) (q a) (st a)) enc
        (encProd keNet.reply encKeState) := fun hC hst hq =>
    (poly_keRouted P h).comp (encKeRoutedIn_mk_polyTime hC hst hq)
  have hauth : ∀ {γ : Type} {enc : γ ↪ List Bool} {C : γ → F2} {st : γ → AuthState}
      {q : γ → PadNetQ},
      PTime C enc encF2 → PTime st enc encAuthState → PTime q enc authIdealNetPort.query →
      PTime (fun a => authRouted P.ctDom (C a) (q a) (st a)) enc
        (encProd authIdealNetPort.reply encAuthState) := fun hC hst hq =>
    (computable_authRouted h.ctDom_poly).comp ((hC.prod hst).prod hq)
  refine (by realize_ppt [padSubPort, WordPort.sum] :
      PTime (fun x : StepSubIn =>
        x.query.elim
          (fun q => let r := keRouted P.keyDom x.corrupted q x.state.ke
            (Sum.inl r.1, ({ auth := x.state.auth, ke := r.2 } : PadSimState)))
          (fun q => let r := authRouted P.ctDom x.corrupted q x.state.auth
            (Sum.inr r.1, ({ auth := r.2, ke := x.state.ke } : PadSimState))))
        encStepSubIn (encProd padSubPort.reply encPadSimState)).of_enc_eq fun x => by
    rcases x with ⟨_, _, _ | _⟩ <;> rfl

private theorem poly_materialise (P : PadScheme) {gen : ℕ → ProbComp (List Bool)}
    (h : P.Efficient gen) : PTime (fun x : MatIn => x.state.materialise P x.param.secParam
      x.param.corrupted x.needs x.got x.ct) encMatIn encPadSimState := by
  have _ := computable_authSlot_submit h.ctDom_poly
  refine (by realize_ppt [PadSimState.putCt] : PTime (fun x : MatIn =>
      if x.needs then
        if (1 : Fin 2) ∈ x.param.corrupted then
          x.got.elim x.state fun m => x.state.ke.key.elim x.state fun k =>
            x.state.putCt P x.param.secParam (P.mask x.param.secParam k m)
        else x.state.putCt P x.param.secParam x.ct
      else x.state) encMatIn encPadSimState).of_enc_eq fun x => by
    dsimp only [PadSimState.materialise]
    split_ifs <;> try rfl
    cases x.got <;> cases x.state.ke.key <;> rfl

private theorem poly_observe_struct : ComputableInPolyTime (fun z : ObserveIn =>
    z.state.observe z.corrupted z.status) encObserveIn encPadSimState := by
  have hst := poly_equiv SmtStatus.equivProd (encProd encBool (encProd encBool encBool))
  have _ : PTime SmtStatus.submitted smtBack.reply encBool := hst.fst'
  have _ : PTime SmtStatus.receiverActive smtBack.reply encBool := hst.snd'.snd'
  realize_ppt [PadSimState.observe]

@[local fun_prop]
private theorem poly_observe {γ : Type} {enc : γ ↪ List Bool}
    {C : γ → F2} {s : γ → PadSimState} {st : γ → SmtStatus}
    (hC : PTime C enc encF2) (hs : PTime s enc encPadSimState) (hst : PTime st enc smtBack.reply) :
    PTime (fun a => (s a).observe (C a) (st a)) enc encPadSimState :=
  poly_observe_struct.comp (encObserveIn_mk_polyTime hC hs hst)

private theorem poly_needsCt_struct : ComputableInPolyTime (fun z : ObserveIn =>
    (z.state.observe z.corrupted z.status).needsCt z.corrupted z.status) encObserveIn encBool := by
  have _ : PTime SmtStatus.live smtBack.reply encBool :=
    (poly_equiv SmtStatus.equivProd (encProd encBool (encProd encBool encBool))).snd'.fst'
  realize_ppt [PadSimState.needsCt]

@[local fun_prop]
private theorem poly_needsCt {γ : Type} {enc : γ ↪ List Bool}
    {C : γ → F2} {s : γ → PadSimState} {st : γ → SmtStatus}
    (hC : PTime C enc encF2) (hs : PTime s enc encPadSimState) (hst : PTime st enc smtBack.reply) :
    PTime (fun a => ((s a).observe (C a) (st a)).needsCt (C a) (st a)) enc encBool :=
  poly_needsCt_struct.comp (encObserveIn_mk_polyTime hC hs hst)

/-! ### Lowered oracle helpers and PPT certificate builder -/

private abbrev netCall (p : PPTParam 2) (q : RoutedNetQ 2 SmtInput SmtBackdoor) :
    FunctionOracleComp Unit (RoutedNetR (List Bool) SmtStatus) :=
  ProbOracleComp.lowerWith smtIf p.replyBound (queryNet q)
private theorem isOraclePPTOn_flush (P : PadScheme) {gen : ℕ → ProbComp (List Bool)}
    (h : P.Efficient gen) : IsOraclePPTOn (encProd encP encPadSimState) encUnit (fun x =>
      ProbOracleComp.lowerWith smtIf x.1.replyBound
        (queryNetAll (x.2.flush P x.1.secParam x.1.corrupted))) := by
  have _ : PTime SmtInput.send encBits smtIn.query :=
    (ComputableInPolyTime.optionSome encBits).of_enc_eq fun _ => rfl
  let callU (p : PPTParam 2) (q : RoutedNetQ 2 SmtInput SmtBackdoor) :=
    (fun _ => ()) <$> netCall p q
  have _ : IsOraclePPTOn (encProd encP smtNet.query) encUnit (fun a => callU a.1 a.2) :=
    (smtNet.isOraclePPTOn_netCall (by realize_ppt) (by realize_ppt)).map (by realize_ppt)
  refine (by realize_ppt :
      IsOraclePPTOn (encProd encP encPadSimState) encUnit fun x => do
        let _ ← if decide ((0 : Fin 2) ∉ x.1.corrupted) && x.2.ke.out0 then
            callU x.1 (.inr .arm) else pure ()
        if decide ((1 : Fin 2) ∉ x.1.corrupted) && (x.2.ke.out1 && x.2.auth.slot.released) then
          if decide ((0 : Fin 2) ∉ x.1.corrupted) then callU x.1 (.inr .deliver)
          else if x.2.ke.key.isSome && x.2.auth.slot.msg.isSome then do
            let _ ← callU x.1 (.inr .arm)
            let _ ← callU x.1 (.inl (0, .send
              (P.unmask x.1.secParam (x.2.ke.key.getD []) (x.2.auth.slot.msg.getD []))))
            callU x.1 (.inr .deliver)
          else pure ()
        else pure ()).of_eq fun ⟨p, s⟩ => ?_
  rcases s with ⟨⟨_, ⟨am, ar⟩⟩, ⟨_, _, key, _, _, o0, o1⟩⟩; unfold PadSimState.flush
  rw [queryNetAll_append, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]
  dsimp only [Function.comp_apply, callU, PadSimState.due]
  by_cases h0 : (0 : Fin 2) ∈ p.corrupted <;> by_cases h1 : (1 : Fin 2) ∈ p.corrupted <;>
    cases o0 <;> cases o1 <;> cases ar <;> cases key <;> cases am <;> simp only [h0, h1,
      not_true_eq_false, not_false_eq_true, decide_true, decide_false, Bool.true_and,
      Bool.false_and, false_and, ↓reduceIte, Bool.false_eq_true, Option.isSome_none,
      Option.isSome_some, Option.getD_some, queryNetAll, List.foldlM_nil,
      ProbOracleComp.simulate_pure] <;> rfl
private theorem isOraclePPTOn_fetch_struct :
    IsOraclePPTOn encFetchIn encOB
    (fun z : FetchIn => ProbOracleComp.lowerWith smtIf
      z.param.replyBound (padFetch ((z.state.observe z.param.corrupted z.status).needsCt
        z.param.corrupted z.status && decide ((1 : Fin 2) ∈ z.param.corrupted)))) := by
  have _ : PTime padOutput smtNet.reply encOB :=
    (by realize_ppt [smtNet, WordPort.sum] : PTime (Sum.elim id fun _ => none)
      smtNet.reply encOB).of_enc_eq fun r => by cases r <;> rfl
  refine (by realize_ppt : IsOraclePPTOn encFetchIn encOB fun z =>
      if (z.state.observe z.param.corrupted z.status).needsCt z.param.corrupted z.status &&
          decide ((1 : Fin 2) ∈ z.param.corrupted) then do
        let _ ← netCall z.param (.inr .deliver)
        padOutput <$> netCall z.param (.inl (1, .recv))
      else pure none).of_eq fun _ => by
    dsimp only [padFetch, Function.comp_apply]; split_ifs <;>
      [simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_map]; skip] <;> rfl

@[local fun_prop]
private theorem isOraclePPTOn_fetch {γ : Type} {enc : γ ↪ List Bool}
    {p : γ → PPTParam 2} {s : γ → PadSimState} {st : γ → SmtStatus}
    (hp : PTime p enc encP) (hs : PTime s enc encPadSimState) (hst : PTime st enc smtBack.reply) :
    IsOraclePPTOn enc encOB (fun a => ProbOracleComp.lowerWith smtIf (p a).replyBound
      (padFetch (((s a).observe (p a).corrupted (st a)).needsCt (p a).corrupted (st a) &&
        decide ((1 : Fin 2) ∈ (p a).corrupted)))) :=
  isOraclePPTOn_fetch_struct.preprocess (encFetchIn_mk_polyTime hp hs hst)

private theorem isOraclePPTOn_simNet (P : PadScheme) {gen : ℕ → ProbComp (List Bool)}
    (h : P.Efficient gen) : IsOraclePPTOn encSimCtx (encProd encBits encBits) (fun c : SimCtx =>
      (fun res => (padRealPort.reply res.1, encPadSimState res.2)) <$>
        ProbOracleComp.lowerWith smtIf c.param.replyBound
          (((padSimWith P gen c.param.secParam c.param.corrupted).handle
            (.inr (subQToHet c.query))).run c.state)) := by
  have hmat : ∀ {γ : Type} {enc : γ ↪ List Bool} {p : γ → PPTParam 2} {needs : γ → Bool}
      {got : γ → Option (List Bool)} {ct : γ → List Bool} {s : γ → PadSimState},
      PTime p enc encP → PTime needs enc encBool → PTime got enc encOB →
      PTime ct enc encBits → PTime s enc encPadSimState →
      PTime (fun a => (s a).materialise P (p a).secParam (p a).corrupted
        (needs a) (got a) (ct a)) enc encPadSimState := fun hp hn hg hct hs =>
    (poly_materialise P h).comp (encMatIn_mk_polyTime hp hn hg hct hs)
  have hstep : ∀ {γ : Type} {enc : γ ↪ List Bool} {C : γ → F2} {s : γ → PadSimState}
      {q : γ → SubQ},
      PTime C enc encF2 → PTime s enc encPadSimState → PTime q enc padSubPort.query →
      PTime (fun a => stepSubPSum P (C a) (s a) (q a)) enc
        (encProd padSubPort.reply encPadSimState) := fun hC hs hq =>
    (poly_stepP P h).comp (encStepSubIn_mk_polyTime hC hs hq)
  have _ := isOraclePPTOn_flush P h
  have _ : PTime padStatus smtNet.reply smtBack.reply :=
    (by realize_ppt [smtNet, WordPort.sum] : PTime (Sum.elim (fun _ => ⟨false, false, false⟩) id)
      smtNet.reply smtBack.reply).of_enc_eq fun r => by cases r <;> rfl
  have _ : PTime subRToHet padSubPort.reply padHetNetPort.reply :=
    (ComputableInPolyTime.sumInr encUnit padSubPort.reply).of_enc_eq fun r => by cases r <;> rfl
  refine (by realize_ppt [padRealPort, WordPort.sum] :
      IsOraclePPTOn encSimCtx (encProd encBits encBits) fun c => do
        let st ← padStatus <$> netCall c.param (.inr .status)
        let got ← ProbOracleComp.lowerWith smtIf c.param.replyBound (padFetch
          ((c.state.observe c.param.corrupted st).needsCt c.param.corrupted st &&
            decide ((1 : Fin 2) ∈ c.param.corrupted)))
        let ct ← ProbOracleComp.sample (if (c.state.observe c.param.corrupted st).needsCt
            c.param.corrupted st && decide ((1 : Fin 2) ∉ c.param.corrupted) then
            gen c.param.secParam else pure [])
        let s₁ := c.state.observe c.param.corrupted st
        let y := stepSubPSum P c.param.corrupted
          (s₁.materialise P c.param.secParam c.param.corrupted
            (s₁.needsCt c.param.corrupted st) got ct)
          c.query
        let _ ← ProbOracleComp.lowerWith smtIf c.param.replyBound
          (queryNetAll (y.2.flush P c.param.secParam c.param.corrupted))
        pure (padRealPort.reply (.inr (subRToHet y.1)), encPadSimState y.2)).of_eq fun c => ?_
  rcases c with ⟨p, q, s⟩
  rcases q with b | a <;>
    uc_norm [subQToHet, subRToHet, padSimWith, StateT.run, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_map, ProbOracleComp.simulate_sample,
      ProbOracleComp.simulate_pure, PadSimState.stepSub_eq_pure, stepSubPSum, PadSimState.stepSubP]

private theorem isOraclePPTOn_cleanHandle (P : PadScheme) {gen : ℕ → ProbComp (List Bool)}
    (h : P.Efficient gen) : IsOraclePPTOn
      (encHandlerCall encP (encFinite Unit) encBits) (encProd encBits encBits) (fun x =>
        (fun res => (padRealPort.reply res.1, encPadSimState res.2)) <$> ProbOracleComp.lowerWith
          smtIf x.1.replyBound (((padSimWith P gen x.1.secParam x.1.corrupted).handle
            (padRealPort.queryDecoder.decode x.2.1.2)).run
              ((decPadSimState.decode x.2.2).clean P x.1.secParam x.1.corrupted))) := by
  have _ := poly_clean P h
  have _ := poly_equiv PadHetNetQ.equivSum (encSum encUnit padSubPort.query)
  let encSub := encProd (encProd (encProd encP
    (encProd (encProd (encFinite Unit) encBits) encBits)) padHetNetPort.query) padSubPort.query
  have hclean : PTime (fun p :
      ((PPTParam 2 × (Unit × List Bool) × List Bool) × PadHetNetQ) × SubQ =>
        (p.1.1.1, decPadSimState.decode p.1.1.2.2)) encSub (encProd encP encPadSimState) := by
    realize_ppt
  have hprep : PTime (fun p :
      ((PPTParam 2 × (Unit × List Bool) × List Bool) × PadHetNetQ) × SubQ =>
        SimCtx.mk p.1.1.1 p.2
          ((decPadSimState.decode p.1.1.2.2).clean P p.1.1.1.secParam p.1.1.1.corrupted))
      encSub encSimCtx :=
    encSimCtx_mk_polyTime (by realize_ppt : PTime _ encSub encP)
      (by realize_ppt : PTime _ encSub padSubPort.query) ((poly_clean P h).comp hclean)
  have _ : IsOraclePPTOn encSub (encProd encBits encBits) fun p =>
      (fun res => (padRealPort.reply res.1, encPadSimState res.2)) <$>
        ProbOracleComp.lowerWith smtIf p.1.1.1.replyBound
          (((padSimWith P gen p.1.1.1.secParam p.1.1.1.corrupted).handle
            (.inr (subQToHet p.2))).run
              ((decPadSimState.decode p.1.1.2.2).clean P p.1.1.1.secParam p.1.1.1.corrupted)) :=
    (isOraclePPTOn_simNet P h).preprocess hprep
  refine (by realize_ppt [encHandlerCall] :
      IsOraclePPTOn (encHandlerCall encP (encFinite Unit) encBits) (encProd encBits encBits)
        fun x =>
        let s := (decPadSimState.decode x.2.2).clean P x.1.secParam x.1.corrupted
        (padRealPort.queryDecoder.decode x.2.1.2).elim
          (fun _ => pure (padRealPort.reply (.inl none), encPadSimState s))
          (fun q => (PadHetNetQ.equivSum q).elim
            (fun _ => pure (padRealPort.reply (.inr (.inl ())), encPadSimState s))
            (fun sub => (fun res => (padRealPort.reply res.1, encPadSimState res.2)) <$>
              ProbOracleComp.lowerWith smtIf x.1.replyBound
                (((padSimWith P gen x.1.secParam x.1.corrupted).handle
                  (.inr (subQToHet sub))).run s)))).of_eq fun x => ?_
  rcases padRealPort.queryDecoder.decode x.2.1.2 with _ | q
  · uc_norm [padSimWith, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
  · rcases q with ⟨⟩ | ⟨j, a⟩
    · uc_norm [PadHetNetQ.equivSum, padSimWith, StateT.run, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_pure]
    · fin_cases j <;> rfl
private theorem poly_initial : IsPPTOn encP encBits (fun p => encPadSimState <$>
    (pure (PadSimState.initial p.secParam p.corrupted) : ProbComp PadSimState)) := by
  realize_ppt [PadSimState.initial]

/-! ### Support extraction, clean invariant, and length bounds -/

private theorem support_padSimWith_handle {P : PadScheme} {gen : ℕ → ProbComp (List Bool)}
    {p : PPTParam 2} {q : PadRealQ} {s : PadSimState} {y : PadRealR × PadSimState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith smtIf p.replyBound
      (((padSimWith P gen p.secParam p.corrupted).handle q).run s))) :
    (y = (.inl none, s)) ∨ (y = (.inr (.inl ()), s)) ∨
    ∃ (j : Fin 2) (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) (st : SmtStatus)
      (got : Option (List Bool)) (c : List Bool),
      let s₁ := s.observe p.corrupted st
      let r := (s₁.materialise P p.secParam p.corrupted (s₁.needsCt p.corrupted st) got c).stepSubP
        P p.corrupted j a; y = (.inr (.inr ⟨j, r.1⟩), r.2) := by
  rcases q with _ | ⟨⟩ | ⟨j, a⟩
  · exact .inl (OracleComp.eq_of_mem_supportWith_pure hy)
  · exact .inr (.inl (OracleComp.eq_of_mem_supportWith_pure hy))
  uc_norm [padSimWith, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_sample, PadSimState.stepSub_eq_pure] at hy
  obtain ⟨st, _, h1⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  obtain ⟨got, _, h2⟩ := OracleComp.mem_supportWith_bind_iff.mp h1
  obtain ⟨c, _, h3⟩ := OracleComp.mem_supportWith_bind_iff.mp h2
  obtain ⟨_, _, h4⟩ := OracleComp.mem_supportWith_bind_iff.mp h3
  exact .inr (.inr ⟨j, a, st, got, c, OracleComp.eq_of_mem_supportWith_pure h4⟩)
private theorem clean_eq_iff {P : PadScheme} {κ : ℕ} {C : F2} {s : PadSimState} :
    s.clean P κ C = s ↔ s.auth.secParam = κ ∧ s.auth.slot.msg.all (P.ctDom κ) = true ∧
      s.ke.secParam = κ ∧ s.ke.external = decide (C ≠ ∅) ∧
      (if C = ∅ then some [] else s.ke.key.filter (P.keyDom κ)) = s.ke.key := by
  refine ⟨fun hs => ⟨(congrArg (·.auth.secParam) hs).symm, ?_, (congrArg (·.ke.secParam) hs).symm,
      (congrArg (·.ke.external) hs).symm, congrArg (·.ke.key) hs⟩, fun ⟨h1, h2, h3, h4, h5⟩ => by
    rcases s with ⟨⟨_, _⟩, ⟨_, _, _, _, _, _, _⟩⟩; dsimp only at h1 h2 h3 h4 h5
    subst h1; subst h3; subst h4; simp only [PadSimState.clean, h2, ↓reduceIte, h5]⟩
  have h := congrArg (fun u => u.auth.slot.msg.all (P.ctDom κ)) hs
  dsimp only [PadSimState.clean] at h; cases hm : s.auth.slot.msg.all (P.ctDom κ)
  · simp only [hm, Bool.false_eq_true, ↓reduceIte, Option.all_none] at h; cases h
  · rfl
private theorem clean_idem (P : PadScheme) (κ : ℕ) (C : F2) (s : PadSimState) :
    (s.clean P κ C).clean P κ C = s.clean P κ C := by
  refine clean_eq_iff.mpr ⟨rfl, by dsimp only [PadSimState.clean]; split_ifs with h <;>
    [exact h; rfl], rfl, rfl, ?_⟩
  dsimp only [PadSimState.clean]; by_cases hC : C = ∅ <;> simp only [hC, ↓reduceIte]
  cases s.ke.key with
  | none => rfl
  | some k => cases hd : P.keyDom κ k <;>
      simp only [Option.filter_some, hd, ↓reduceIte, Bool.false_eq_true, Option.filter_none]
private theorem clean_initial (P : PadScheme) (κ : ℕ) (C : F2) :
    (PadSimState.initial κ C).clean P κ C = PadSimState.initial κ C := by
  by_cases hC : C = ∅ <;> simp only [PadSimState.clean, PadSimState.initial, hC, ↓reduceIte, ne_eq,
    not_true_eq_false, not_false_eq_true, decide_false, decide_true, Option.all_none,
    Option.filter_none]
private theorem clean_submit {valid : List Bool → Bool} {w : List Bool} {t : AuthSlot}
    (ht : t.msg.all valid = true) : (t.submit valid w).msg.all valid = true := by
  unfold AuthSlot.submit; split_ifs with h <;> [exact ((Bool.and_eq_true _ _).mp h).2; exact ht]
private theorem clean_materialise {P : PadScheme} {κ : ℕ} {C : F2} {s : PadSimState}
    (hs : s.clean P κ C = s) (st : SmtStatus) (got : Option (List Bool)) (c : List Bool) :
    let s₁ := s.observe C st; let s₂ := s₁.materialise P κ C (s₁.needsCt C st) got c
    s₂.clean P κ C = s₂ := by
  have h1 : (s.observe C st).clean P κ C = s.observe C st :=
    clean_eq_iff.mpr (by dsimp only [PadSimState.observe]; exact clean_eq_iff.mp hs)
  have hput : ∀ w, ((s.observe C st).putCt P κ w).clean P κ C = (s.observe C st).putCt P κ w :=
    fun w => by obtain ⟨a, b, c, d, e⟩ := clean_eq_iff.mp h1
                exact clean_eq_iff.mpr ⟨a, clean_submit b, c, d, e⟩
  dsimp only [PadSimState.materialise]; cases (s.observe C st).needsCt C st
  · exact h1
  · by_cases hc : (1 : Fin 2) ∈ C <;> simp only [hc, ↓reduceIte] <;> try exact hput c
    cases got <;> [exact h1; (cases (s.observe C st).ke.key <;> [exact h1; exact hput _])]
private theorem clean_stepSubP {P : PadScheme} {κ : ℕ} {C : F2} {s : PadSimState}
    (hs : s.clean P κ C = s) (j : Fin 2) (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) :
    (s.stepSubP P C j a).2.clean P κ C = (s.stepSubP P C j a).2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := clean_eq_iff.mp hs
  fin_cases j
  · rcases a with ⟨i, _⟩ | (_ | i | k)
    · by_cases hi : i ∈ C <;> simp only [PadSimState.stepSubP, keRouted, routedPure_inl, hi,
        ↓reduceIte] <;> [(fin_cases i <;> exact clean_eq_iff.mpr ⟨h1, h2, h3, h4, h5⟩); exact hs]
    · exact hs
    · dsimp only [PadSimState.stepSubP, keRouted, routedPure_inr, KeState.backdoor, KeState.setOut]
      cases s.ke.key.isSome <;>
        [exact hs; (fin_cases i <;> exact clean_eq_iff.mpr ⟨h1, h2, h3, h4, h5⟩)]
    · dsimp only [PadSimState.stepSubP, keRouted, routedPure_inr, KeState.backdoor]
      cases hset : (s.ke.external && s.ke.key.isNone && P.keyDom s.ke.secParam k)
      · exact hs
      · simp only [↓reduceIte]; simp only [Bool.and_eq_true, h4, h3, decide_eq_true_eq] at hset
        exact clean_eq_iff.mpr ⟨h1, h2, h3, h4,
          by simp only [hset.1.1, ↓reduceIte, Option.filter_some, hset.2]⟩
  · rcases a with ⟨i, w | _⟩ | (_ | _)
    · by_cases hi : i ∈ C <;> simp only [PadSimState.stepSubP, authRouted, routedPure_inl, hi,
        ↓reduceIte] <;> try exact hs
      by_cases hi0 : i = 0 <;> simp only [AuthState.input, hi0, ↓reduceIte] <;>
        [exact clean_eq_iff.mpr ⟨h1, by rw [h1]; exact clean_submit h2, h3, h4, h5⟩; exact hs]
    · by_cases hi : i ∈ C <;> simp only [PadSimState.stepSubP, authRouted, routedPure_inl, hi,
        ↓reduceIte, AuthState.input] <;> exact hs
    · exact hs
    · refine clean_eq_iff.mpr ⟨h1, ?_, h3, h4, h5⟩
      dsimp only [PadSimState.stepSubP, authRouted, routedPure_inr, AuthState.backdoor,
        AuthSlot.release]
      split_ifs <;> exact h2
private theorem clean_after_cleanHandle {P : PadScheme} {gen : ℕ → ProbComp (List Bool)}
    {p : PPTParam 2} {q : PadRealQ} {s : PadSimState} {y : PadRealR × PadSimState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith smtIf p.replyBound
      (((padSimCleanWith P gen p.secParam p.corrupted).handle q).run s))) :
    y.2.clean P p.secParam p.corrupted = y.2 := by
  rcases support_padSimWith_handle hy with rfl | rfl | ⟨j, a, st, got, c, rfl⟩ <;>
    first | exact clean_idem P p.secParam p.corrupted s |
      exact clean_stepSubP (clean_materialise (clean_idem P p.secParam p.corrupted s) st got c) j a
private theorem optWordLen_le {o : Option (List Bool)} {b : ℕ}
    (ho : ∀ w, o = some w → w.length ≤ b) : optWordLen o ≤ b + 1 := by
  cases o <;> [exact Nat.zero_le _; exact Nat.succ_le_succ (ho _ rfl)]
private theorem polyBounded_polyEval_secParam (ℓ : Polynomial ℕ) :
    PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length) (fun p => ℓ.eval p.secParam) :=
  PolyBounded.of_polynomiallyBounded_comp (Cslib.PolynomiallyBounded.polynomial_eval ℓ)
    (by growth_poly)
private theorem clean_words_le {P : PadScheme} {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, P.keyDom κ w ∨ P.ctDom κ w → w.length ≤ ℓ.eval κ)
    {κ : ℕ} {C : F2} {s : PadSimState} (hs : s.clean P κ C = s) :
    (∀ c, s.auth.slot.msg = some c → c.length ≤ ℓ.eval κ) ∧
    (∀ k, s.ke.key = some k → k.length ≤ ℓ.eval κ) := by
  obtain ⟨-, h2, -, -, h5⟩ := clean_eq_iff.mp hs
  refine ⟨fun c hc => hℓ κ c (.inr (by rw [hc] at h2; exact h2)), fun k hk => ?_⟩
  rw [hk] at h5; by_cases hC : C = ∅ <;> simp only [hC, ↓reduceIte] at h5
  · rw [← Option.some.inj h5]; exact Nat.zero_le _
  · rw [Option.filter_some] at h5; split_ifs at h5 with hd; exact hℓ κ k (.inl hd)
private theorem clean_length_le {P : PadScheme} {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, P.keyDom κ w ∨ P.ctDom κ w → w.length ≤ ℓ.eval κ)
    {κ : ℕ} {C : F2} {s : PadSimState} (hs : s.clean P κ C = s) :
    (encPadSimState s).length ≤ 6 * κ + 6 * ℓ.eval κ + 28 := by
  obtain ⟨h1, -, h3, -, -⟩ := clean_eq_iff.mp hs; obtain ⟨hc, hk⟩ := clean_words_le hℓ hs
  have := optWordLen_le hc; have := optWordLen_le hk; rw [length_encPadSimState, h1, h3]; omega
private theorem clean_reply_length_le {P : PadScheme} {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, P.keyDom κ w ∨ P.ctDom κ w → w.length ≤ ℓ.eval κ)
    {κ : ℕ} {C : F2} {s : PadSimState} (hs : s.clean P κ C = s)
    (j : Fin 2) (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) :
    (padRealPort.reply (.inr (.inr ⟨j, (s.stepSubP P C j a).1⟩))).length ≤ ℓ.eval κ + 9 := by
  obtain ⟨hc, hk⟩ := clean_words_le hℓ hs
  have hR := optWordLen_le (o := if s.auth.slot.released then s.auth.slot.msg else none) fun w hw =>
    by split_ifs at hw; exact hc w hw
  have hM := optWordLen_le hc
  have hnone : optWordLen none = 0 := rfl
  fin_cases j
  · rcases a with ⟨i, _⟩ | b
    · have := optWordLen_le (o := (KeState.input i s.ke).1) fun w hw => by
        dsimp only [KeState.input, KeState.setReq] at hw; split_ifs at hw <;> exact hk w hw
      by_cases hi : i ∈ C <;> enc_len [PadSimState.stepSubP, keRouted, routedPure_inl, hi,
        ↓reduceIte, padRealPort, padHetNetPort, WordPort.ofEquiv, PadHetNetR.equivSum,
        Equiv.coe_fn_mk, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, WordPort.sum,
        keNet, keParty, WordPort.party, keIn, length_encOption_bits]
    · cases b <;> enc_len [PadSimState.stepSubP, keRouted, routedPure_inr, KeState.backdoor,
        padRealPort, padHetNetPort, WordPort.ofEquiv, PadHetNetR.equivSum, Equiv.coe_fn_mk,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding, WordPort.sum, keNet, keBack]
  · have hrep := length_authIdealNetPort_reply_authRouted_le P.ctDom C a s.auth hc
    have hpad : ∀ r : PadNetR,
        (padRealPort.reply (.inr (.inr ⟨(1 : Fin 2), r⟩))).length =
          (authIdealNetPort.reply r).length + 3 := fun _ => rfl
    change (padRealPort.reply (.inr (.inr ⟨(1 : Fin 2),
      (authRouted P.ctDom C a s.auth).1⟩))).length ≤ ℓ.eval κ + 9
    rw [hpad]
    exact (Nat.add_le_add_right hrep 3).trans (by omega)
end Helpers

/-! ### Strict-PPT certificate and global bounds -/

/-- Universal-state `Machine.IsReplyBounded` fails for the unsanitized `padSimWith P gen` for every
`P` and `gen`: querying `.inr (.sub 1 (.inr .leak))` from an off-invariant state storing an
arbitrarily long word in `auth.slot.msg` returns it verbatim. -/
theorem not_isReplyBounded_padSimWith (P : PadScheme) (gen : ℕ → ProbComp (List Bool)) :
    ¬ Machine.IsReplyBounded (padSimWith P gen) (WordInterface.net smtNet)
        (WordInterface.net padRealPort) := by
  rintro ⟨bound, -, hle⟩; let p : PPTParam 2 := ⟨0, 0, ∅⟩
  let w : List Bool := List.replicate (bound p + 1) true
  let s : PadSimState := ⟨⟨0, ⟨some w, false⟩⟩, ⟨0, false, some [], false, false, false, false⟩⟩
  let st : SmtStatus := padStatus (smtNet.replyDecoder.decode [])
  have hmem : ((.inr (.inr ⟨(1 : Fin 2), .inr (some w)⟩) : PadRealR), s.observe ∅ st) ∈
      OracleComp.support (ProbOracleComp.lowerWith smtIf 0
        (((padSimWith P gen 0 ∅).handle (.inr (.sub 1 (.inr .leak)))).run s)) := by
    uc_norm [padSimWith, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, ProbOracleComp.simulate_sample,
      WordInterface.lowerQuery, smtIf, WordInterface.net, queryNet, PadSimState.stepSub_eq_pure]
    refine OracleComp.mem_supportWith_bind_iff.mpr ⟨[],
      by simp only [ProbOracleComp.query, OracleComp.supportWith_query, Set.mem_univ], ?_⟩
    uc_norm [List.take_nil, show padStatus (smtNet.replyDecoder.decode []) = st from rfl,
      show (s.observe ∅ st).needsCt ∅ st = false from rfl, Bool.false_and,
      ↓reduceIte, Bool.false_eq_true, padFetch, PadSimState.materialise, PadSimState.stepSubP,
      authRouted, routedPure_inr, AuthState.backdoor,
      show (s.observe ∅ st).flush P 0 ∅ = [] from rfl, queryNetAll, List.foldlM_nil,
      ProbOracleComp.simulate_pure, OracleComp.supportWith_pure, Set.mem_singleton_iff]
  have hlen := hle p (.inr (.sub 1 (.inr .leak))) s _ hmem
  enc_len [WordInterface.net, padRealPort, padHetNetPort, WordPort.ofEquiv, PadHetNetR.equivSum,
    Equiv.coe_fn_mk, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, authIdealNetPort,
    WordPort.sum, authBack, length_encOption_bits, optWordLen, w] at hlen
/-- Uniform strict-PPT certificate for the sanitized simulator `padSimCleanWith P gen`. -/
noncomputable def padSimCleanCertificate (P : PadScheme) {gen : ℕ → ProbComp (List Bool)}
    (h : P.Efficient gen) : PPTCertificate (padSimCleanWith P gen) (WordInterface.net smtNet)
      (WordInterface.net padRealPort) where
  codec := fun _ _ => padSimWordCodec; init := poly_initial
  normalize := WordCodec.computable_normalize_ofDecoder decPadSimState
  handle := isOraclePPTOn_cleanHandle P h
  growth p _ := 6 * p.secParam + 6 * (Classical.choose h.dom_length).eval p.secParam + 28
  growth_poly := by growth_poly [polyBounded_polyEval_secParam _]
  preserve p _ s result hresult := by
    dsimp only [wordHandle, padSimWordCodec] at hresult; erw [decPadSimState.decode_enc] at hresult
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    exact (clean_length_le (Classical.choose_spec h.dom_length)
      (clean_after_cleanHandle hy)).trans (Nat.le_add_left _ _)
/-- Global reply-length bound (`Machine.IsReplyBounded`) for `padSimCleanWith P gen` from every
state. -/
theorem padSimCleanWith_isReplyBounded (P : PadScheme) {gen : ℕ → ProbComp (List Bool)}
    (h : P.Efficient gen) : Machine.IsReplyBounded (padSimCleanWith P gen) (WordInterface.net
      smtNet) (WordInterface.net padRealPort) := by
  obtain ⟨ℓ, hℓ⟩ := h.dom_length
  refine ⟨fun p => ℓ.eval p.secParam + 9,
    by growth_poly [polyBounded_polyEval_secParam ℓ], fun p q s y hy => ?_⟩
  rcases support_padSimWith_handle hy with rfl | rfl | ⟨j, a, st, got, c, rfl⟩
  · enc_len [WordInterface.net, padRealPort, WordPort.sum, smtParty, WordPort.party]
  · change 2 ≤ ℓ.eval p.secParam + 9; omega
  · exact clean_reply_length_le hℓ (clean_materialise (clean_idem P p.secParam p.corrupted s) st
      got c) j a
/-- Global polynomial encoded-state capacity bound for `padSimCleanWith P gen` under
`padSimCleanCertificate`, matching `PPTCertificate.isPPT_comp_of_replyBounded_boundedState`. -/
theorem padSimCleanWith_boundedState (P : PadScheme) {gen : ℕ → ProbComp (List Bool)}
    (h : P.Efficient gen) : ∃ B : PPTParam 2 → ℕ, PolyBounded (fun p => (encPPTParam 2 p).length)
      B ∧ ∀ (p : PPTParam 2) (q : PadRealQ) (s : PadSimState) (y : PadRealR × PadSimState),
        y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net smtNet) p.replyBound
          (((padSimCleanWith P gen p.secParam p.corrupted).handle q).run s)) →
        (((padSimCleanCertificate P h).codec p.secParam p.corrupted).enc y.2).length ≤
          max (B p) (((padSimCleanCertificate P h).codec p.secParam p.corrupted).enc s).length := by
  obtain ⟨ℓ, hℓ⟩ := h.dom_length
  exact ⟨fun p => 6 * p.secParam + 6 * ℓ.eval p.secParam + 28,
    by growth_poly [polyBounded_polyEval_secParam ℓ],
    fun _ _ _ _ hy => (clean_length_le hℓ (clean_after_cleanHandle hy)).trans (le_max_left _ _)⟩

/-! ### Exact equivalence, computational UC profiles, and XOR instantiation -/

/-- Pointwise exact output-law agreement between `padSimCleanWith P gen` and `padSimWith P gen`
against `fsmt`, for every pad scheme, sampler, static corruption set, environment, `κ`, and
auxiliary word. -/
theorem eval_exec_padSimCleanWith_eq (P : PadScheme) (gen : ℕ → ProbComp (List Bool))
    (C : Finset (Fin 2)) (Z : Environment 2 SmtInput (List Bool) PadRealQ PadRealR)
    (κ : ℕ) (z : List Bool) :
    (exec (fsmt P.msgDom).toProtocol (padSimCleanWith P gen) C Z κ z).eval =
      (exec (fsmt P.msgDom).toProtocol (padSimWith P gen) C Z κ z).eval := by
  refine Machine.eval_run_eq_of_kernel
    (execMachine (fsmt P.msgDom).toProtocol (padSimCleanWith P gen) κ C)
    (padIdealMachine P gen κ C) (fun x => x.1.clean P κ C = x.1) PMF.pure
    ?_ ?_ (PMF.bind_pure _).symm ?_ (Z κ z)
  · rintro q ⟨s, f⟩ hs
    have heq : ((execMachine (fsmt P.msgDom).toProtocol (padSimCleanWith P gen) κ C).handle
        q).run (s, f) = ((padIdealMachine P gen κ C).handle q).run (s, f) := by
      rcases q with _ | q; · rfl
      erw [execMachine_handle_inr, execMachine_handle_inr]
      exact congrArg (fun prog => Equiv.prodAssoc _ _ _ <$> (corruptRouter C
        ((fsmt P.msgDom).toProtocol κ C)).runFrom (liftNet prog) f)
        (by change ((padSimWith P gen κ C).handle q).run (s.clean P κ C) = _; rw [hs])
    uc_norm
    erw [heq]
    exact (PMF.bind_pure _).symm
  · rintro q ⟨s, f⟩ hs y hy; rcases q with ⟨i, x⟩ | qL | ⟨⟩ | ⟨j, a⟩
    · by_cases hi : i ∈ C <;> [rw [padIdealMachine_handle_inl_of_mem P gen κ C hi x s f] at hy;
        rw [padIdealMachine_handle_inl_of_notMem P gen κ C hi x s f] at hy] <;>
        (obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy; exact hs)
    · rw [padIdealMachine_handle_inr_inl P gen κ C qL s f] at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy; exact hs
    · rw [padIdealMachine_handle_outer P gen κ C s f] at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy; exact hs
    · rw [padIdealMachine_handle_net P gen κ C j a s f] at hy
      obtain ⟨c, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
      exact clean_stepSubP (clean_materialise hs _ _ c) j a
  · intro x hx
    uc_norm [padIdealMachine, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      IdealFunctionality.toProtocol, corruptRouter, fsmt, padSimWith] at hx
    exact (PMF.mem_support_pure_iff _ _).mp hx ▸ clean_initial P κ C

/-- **Pointwise exact output-law equality for every adversary.** For every `P`, arbitrary adversary
`A`, static corruption set `C`, environment `Z`, security parameter `κ`, and auxiliary word `z`,
the real execution of `padHybridProtocol P` (in the `(fke, fauth)`-hybrid model) with `A` and the
ideal execution of `fsmt` with `compSim (padSimClean P) A` yield the exact same `PMF Bool`
distribution (zero distinguishing advantage, using `PadScheme.secrecy` with no efficiency or
hardness assumption). -/
theorem eval_exec_padProtocol_eq_padSimClean (P : PadScheme) {Q R : Type}
    (A : ExecAdversary 2 SmtInput (List Bool) PadHetNetQ PadHetNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 SmtInput (List Bool) Q R) (κ : ℕ) (z : List Bool) :
    (exec (padHybridProtocol P) A C Z κ z).eval =
      (exec (fsmt P.msgDom).toProtocol (compSim (padSimClean P) A) C Z κ z).eval :=
  (congrArg ProbComp.eval (exec_eq_exec_dummy _ A C Z κ z)).trans
    ((eval_exec_pad_eq P C (absorbAdversary C A Z) κ z).trans
      ((eval_exec_padSimCleanWith_eq P P.ctGen C (absorbAdversary C A Z) κ z).symm.trans
        (congrArg ProbComp.eval (exec_compSim _ (padSimClean P) A C Z κ z)).symm))
/-- Real-side profile for `padHybridProtocol P` with no extra restrictions beyond the framework's
PPT conditions. -/
@[expose] def padSource (Q R : Type) : Computational.Profile 2 SmtInput (List Bool)
    PadHetNetQ PadHetNetR Q R :=
  Computational.Profile.all padRealPort
/-- Ideal-side profile for `(fsmt P.msgDom).toProtocol` with no extra restrictions beyond the
framework's PPT conditions. -/
@[expose] def padTarget (Q R : Type) :
    Computational.Profile 2 SmtInput (List Bool) SmtBackdoor SmtStatus Q R :=
  Computational.Profile.all smtNet
/-- **Uniform strict-PPT computational UC emulation for the one-time-pad channel.** For every `P`
with `P.Efficient P.ctGen`, exports ordinary `Computational.EmulatesOn` for `padHybridProtocol P`
(discharged from `eval_exec_padProtocol_eq_padSimClean` via `Computational.Close.of_eval_eq`),
with no profile restrictions beyond the framework's PPT conditions and no computational hardness
assumption (relying on `PadScheme.secrecy`). Does not certify `P.keyGen` or the honest protocol;
no equivalence to ITM UC [Canetti2020] is claimed. -/
theorem pad_emulatesOn_exact (P : PadScheme) (h : P.Efficient P.ctGen) {Q R : Type}
    (ctl : WordPort Q R) : Computational.EmulatesOn smtParty ctl (padSource Q R) (padTarget Q R)
      (padHybridProtocol P) (fsmt P.msgDom).toProtocol := by
  intro A ha; obtain ⟨certA⟩ := ha.1; obtain ⟨B, hB, hbound⟩ := padSimCleanWith_boundedState P h
  exact ⟨compSim (padSimClean P) A, ⟨⟨certA.isPPT_comp_of_replyBounded_boundedState
      (padSimCleanCertificate P h) (padSimCleanWith_isReplyBounded P h) B hB hbound, trivial⟩,
    fun _ _ hz => ⟨hz.1, trivial⟩,
    fun C Z _ => Computational.Close.of_eval_eq (eval_exec_padProtocol_eq_padSimClean P A C Z)⟩⟩
/-- `PadScheme.xor` satisfies `PadScheme.Efficient` with `PadScheme.xor.ctGen`
(`BitString.sampleList`) for all `κ`. -/
theorem xorPad_efficient : PadScheme.xor.Efficient PadScheme.xor.ctGen :=
  { keyDom_poly := by realize_ppt [PadScheme.xor]
    ctDom_poly := by realize_ppt [PadScheme.xor]
    mask_poly := by realize_ppt [PadScheme.xor]
    unmask_poly := by realize_ppt [PadScheme.xor]
    gen_ppt := isPPTOn_sampleList
    dom_length := ⟨Polynomial.X, fun κ w hw => by rcases hw with h | h <;>
      (simp only [PadScheme.xor, decide_eq_true_eq] at h; rw [Polynomial.eval_X, h])⟩ }
/-- **Concrete computational UC emulation for the XOR one-time-pad channel** in the
`(fke, fauth)`-hybrid model for all `κ`. -/
theorem xorPad_emulatesOn {Q R : Type} (ctl : WordPort Q R) :
    Computational.EmulatesOn smtParty ctl (padSource Q R) (padTarget Q R)
      (padHybridProtocol .xor) (fsmt PadScheme.xor.msgDom).toProtocol :=
  pad_emulatesOn_exact .xor xorPad_efficient ctl

end Cslib.Crypto.Protocols.UC

end
