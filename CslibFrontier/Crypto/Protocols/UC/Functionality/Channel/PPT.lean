/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.Ports
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.Routed
public import CslibFrontier.Crypto.Protocols.UC.PPT
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared binary codecs, polytime transitions, and strict-PPT certificate for `fauth`

Exports the shared binary state encodings and total decoders (`encAuthSlot`, `authSlotDecoder`,
`encAuthState`, `authStateDecoder`) for `AuthSlot` and `AuthState`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/Channel.lean`), polynomial-time computability
lemmas for `AuthSlot.{submit,release,read}`, `AuthState.input`, and `AuthState.backdoor`,
encoded-length lemmas, and the uniform strict-PPT theorem `fauth_isPPT` on
`(WordPort.party authIn, authBack)` in the word model of
`CslibFrontier/Crypto/Protocols/UC/PPT.lean` (#5293, #8377; no equivalence to the interactive
Turing machine formulation of [Canetti2020] is claimed).

Shared across `fauth_isPPT`,
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTPSecureChannel/Certificates.lean`,
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/Certificates.lean`,
`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/SimBounds.lean`, and
`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/SimStep.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encAuthSlot`, `Cslib.Crypto.Protocols.UC.authSlotDecoder`: framed
  tuple encoding and total decoder for `AuthSlot` `(msg, released)`.
* `Cslib.Crypto.Protocols.UC.encAuthState`, `Cslib.Crypto.Protocols.UC.authStateDecoder`: framed
  tuple encoding and total decoder for `AuthState` `(secParam, slot)`.

## Main results

* `Cslib.Crypto.Protocols.UC.length_encAuthSlot`,
  `Cslib.Crypto.Protocols.UC.length_encAuthState`,
  `Cslib.Crypto.Protocols.UC.length_encAuthState_input_le`,
  `Cslib.Crypto.Protocols.UC.length_encAuthState_backdoor`: exact encoded lengths and transition
  length bounds.
* `Cslib.Crypto.Protocols.UC.length_authIdealNetPort_reply_authRouted_le`: reply length bound for a
  routed `fauth dom` step.
* `Cslib.Crypto.Protocols.UC.computable_authSlot_submit`,
  `Cslib.Crypto.Protocols.UC.computable_authSlot_release`,
  `Cslib.Crypto.Protocols.UC.computable_authSlot_read`,
  `Cslib.Crypto.Protocols.UC.computable_authState_input`,
  `Cslib.Crypto.Protocols.UC.computable_authState_backdoor`,
  `Cslib.Crypto.Protocols.UC.computable_authRouted`: polynomial-time transition lemmas.
* `Cslib.Crypto.Protocols.UC.fauth_isPPT`: uniform strict-PPT certificate for `fauth dom`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: Section 3.2 (polynomial time) and
  the message authentication functionality. The word-port strict-PPT model here is a library
  construction.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Shared binary codecs and length lemmas for `AuthSlot` and `AuthState` -/

/-- Binary encoding and total decoder for `AuthSlot` in declaration field order `(msg, released)`
via `encProd (encSilentOption encBits) encBool`. Because `(encBool b).length = 1` for both `b`,
toggling `released` preserves encoded length
`2 * (encSilentOption encBits t.msg).length + 2`. -/
dec_structure encAuthSlot authSlotDecoder : AuthSlot where
  msg : (Decoder.option Decoder.bits),
  released : Decoder.bool

/-- Binary encoding and total decoder for `AuthState` in declaration field order `(secParam, slot)`
via `encProd encUnary encAuthSlot`. -/
dec_structure encAuthState authStateDecoder : AuthState where
  secParam : Decoder.unary,
  slot : authSlotDecoder

/-- Exact encoded length of `AuthSlot` under `encAuthSlot`. -/
theorem length_encAuthSlot (t : AuthSlot) :
    (encAuthSlot t).length = 2 * (encSilentOption encBits t.msg).length + 2 := by
  simp only [encAuthSlot_apply, encAuthSlotFields, length_encProd, encBool_apply,
    List.length_singleton]

/-- Exact encoded length of `AuthState` under `encAuthState`. -/
theorem length_encAuthState (s : AuthState) :
    (encAuthState s).length =
      2 * s.secParam + 2 * (encSilentOption encBits s.slot.msg).length + 3 := by
  enc_len [encAuthState_apply, encAuthStateFields, length_encAuthSlot]

/-- Encoded-state growth bound for `AuthState.input`. -/
theorem length_encAuthState_input_le (dom : ℕ → List Bool → Bool) (i : Fin 2)
    (x : AuthInput) (s : AuthState) :
    (encAuthState (AuthState.input dom i x s).2).length ≤
      (encAuthState s).length + 2 * (match x with | .recv => 0 | .send w => w.length + 1) := by
  cases x with
  | recv => exact Nat.le_add_right _ _
  | send w =>
    simp only [AuthState.input, AuthSlot.submit]
    split_ifs
    · enc_len [length_encAuthState]
    · exact Nat.le_add_right _ _
    · omega

/-- `AuthState.backdoor` preserves encoded state length under `encAuthState`. -/
theorem length_encAuthState_backdoor (q : AuthBackdoor) (s : AuthState) :
    (encAuthState (AuthState.backdoor q s).2).length = (encAuthState s).length := by
  cases q with
  | leak => rfl
  | release =>
    simp only [AuthState.backdoor, AuthSlot.release]
    split_ifs <;> simp only [length_encAuthState]

/-! ### Polynomial-time computability for `AuthSlot` and `AuthState` transitions -/

/-- `AuthSlot.submit (dom κ)` is computable in polynomial time in `((κ, w), t)`. -/
theorem computable_authSlot_submit {dom : ℕ → List Bool → Bool}
    (hdom : ComputableInPolyTime (fun x : ℕ × List Bool => dom x.1 x.2)
      (encProd encUnary encBits) encBool) :
    ComputableInPolyTime
      (fun x : (ℕ × List Bool) × AuthSlot => x.2.submit (dom x.1.1) x.1.2)
      (encProd (encProd encUnary encBits) encAuthSlot) encAuthSlot := by
  realize_ppt [AuthSlot.submit]

/-- `AuthSlot.release` is computable in polynomial time under `encAuthSlot`. -/
theorem computable_authSlot_release :
    ComputableInPolyTime AuthSlot.release encAuthSlot encAuthSlot :=
  ((encAuthSlot_msg_polyTime .id').optionIsSome.ite'
    (encAuthSlot_mk_polyTime (encAuthSlot_msg_polyTime .id') (.const true))
    .id').of_enc_eq fun ⟨m, _⟩ => by cases m <;> rfl

/-- `AuthSlot.read` is computable in polynomial time under `encAuthSlot`. -/
theorem computable_authSlot_read :
    ComputableInPolyTime AuthSlot.read encAuthSlot (encSilentOption encBits) := by
  realize_ppt [AuthSlot.read]

/-- `AuthState.input dom` is computable in polynomial time over `authPartyPort.query` and
`encAuthState`. -/
theorem computable_authState_input {dom : ℕ → List Bool → Bool}
    (hdom : ComputableInPolyTime (fun x : ℕ × List Bool => dom x.1 x.2)
      (encProd encUnary encBits) encBool) :
    ComputableInPolyTime
      (fun x : (Fin 2 × AuthInput) × AuthState => AuthState.input dom x.1.1 x.1.2 x.2)
      (encProd authPartyPort.query encAuthState)
      (encProd authPartyPort.reply encAuthState) := by
  have _ : ComputableInPolyTime AuthInput.equivOption authIn.query (encSilentOption encBits) :=
    .of_eq fun _ => rfl
  have _ := computable_authSlot_read
  have _ := computable_authSlot_submit hdom
  have helim : ComputableInPolyTime
      (fun x : (Fin 2 × AuthInput) × AuthState =>
        (AuthInput.equivOption x.1.2).elim
          (if x.1.1 = 1 then x.2.slot.read else none, x.2)
          fun w =>
            (none, if x.1.1 = 0 then { x.2 with slot := x.2.slot.submit (dom x.2.secParam) w }
              else x.2))
      (encProd authPartyPort.query encAuthState)
      (encProd authPartyPort.reply encAuthState) := by
    realize_ppt
  refine helim.of_enc_eq fun x => congrArg (encProd authPartyPort.reply encAuthState) ?_
  cases x.1.2 with
  | recv => by_cases h1 : x.1.1 = 1 <;> simp [AuthState.input, AuthInput.equivOption, h1]
  | send w => by_cases h0 : x.1.1 = 0 <;> simp [AuthState.input, AuthInput.equivOption, h0]

/-- `AuthState.backdoor` is computable in polynomial time over `authBack.query` and
`encAuthState`. -/
theorem computable_authState_backdoor :
    ComputableInPolyTime
      (fun x : AuthBackdoor × AuthState => AuthState.backdoor x.1 x.2)
      (encProd authBack.query encAuthState)
      (encProd authBack.reply encAuthState) := by
  have _ : ComputableInPolyTime AuthBackdoor.equivBool authBack.query encBool :=
    .of_eq fun _ => rfl
  have _ := computable_authSlot_release
  have h : ComputableInPolyTime
      (fun x : AuthBackdoor × AuthState =>
        if AuthBackdoor.equivBool x.1 then
          ((none : Option (List Bool)), { x.2 with slot := x.2.slot.release })
        else (x.2.slot.msg, x.2))
      (encProd authBack.query encAuthState) (encProd authBack.reply encAuthState) := by
    realize_ppt
  exact h.of_enc_eq fun x => by cases x.1 <;> rfl

/-! ### Uniform strict-PPT theorem for `fauth` -/

open Cslib.Probability in
/-- `fauth dom` is uniform strict PPT on `(WordPort.party authIn, authBack)` in this library's
word-port UC model whenever `dom` is decidable in polynomial time in the unary security parameter
and the message word. -/
theorem fauth_isPPT {dom : ℕ → List Bool → Bool}
    (hdom : ComputableInPolyTime (fun x : ℕ × List Bool => dom x.1 x.2)
      (encProd encUnary encBits) encBool) :
    (fauth dom).IsPPT (WordPort.party authIn) authBack := by
  have hdec := authStateDecoder.computableInPolyTime
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin 2) => ({ secParam := p.1 } : AuthState))
      (encProd encUnary (encFinite (Finset (Fin 2)))) encAuthState := by realize_ppt
  refine ⟨{
    stateCodec := WordCodec.ofDecoder authStateDecoder
    init := isPPTOn_iff_encoded.mp hinit.isPPTOn
    onInput := IdealFunctionality.wordStep_isPPTOn authStateDecoder
      (fun p : (Fin 2 × AuthInput) × AuthState => AuthState.input dom p.1.1 p.1.2 p.2)
      (fun q => (fauth dom).onInput q.1 q.2) (fun _ _ => rfl)
      (computable_authState_input hdom)
    onBackdoor := IdealFunctionality.wordStep_isPPTOn authStateDecoder
      (fun p : AuthBackdoor × AuthState => AuthState.backdoor p.1 p.2)
      (fauth dom).onBackdoor (fun _ _ => rfl)
      computable_authState_backdoor
    normalize := hdec.encoding_comp
    growth := fun req =>
      2 * ((authPartyPort.query (authPartyPort.queryDecoder.decode req)).length + 1)
    growth_poly := (PolyBounded.const 2).mul
      (authPartyPort.queryDecoder.computableInPolyTime.polyBounded_length.add (.const 1))
    preserve_onInput := fun req (s : AuthState) result hres => by
      simp only [fauth, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := result)).mp hres
      change (encAuthState _).length ≤ (encAuthState s).length +
        2 * ((authPartyPort.query (authPartyPort.queryDecoder.decode req)).length + 1)
      refine (length_encAuthState_input_le dom _ _ s).trans ?_
      cases hq : (authPartyPort.queryDecoder.decode req).2 with
      | recv => dsimp only; omega
      | send w =>
        have hlen : w.length + 2 ≤
            (authPartyPort.query (authPartyPort.queryDecoder.decode req)).length := by
          change w.length + 2 ≤ (encProd (encFinEnum (Fin 2)) authIn.query
            (authPartyPort.queryDecoder.decode req)).length
          have hw : (authIn.query (.send w)).length = w.length + 1 := rfl
          enc_len [hq, hw]
        dsimp only; omega
    preserve_onBackdoor := fun req (s : AuthState) result hres => by
      simp only [fauth, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := result)).mp hres
      exact (length_encAuthState_backdoor _ s).le.trans (Nat.le_add_right _ _) }⟩

/-- Every statically routed `fauth dom` transition `authRouted` is computable in polynomial time
under `encAuthState` and `authIdealNetPort`. -/
theorem computable_authRouted {dom : ℕ → List Bool → Bool}
    (hdom : ComputableInPolyTime (fun x : ℕ × List Bool => dom x.1 x.2)
      (encProd encUnary encBits) encBool) :
    ComputableInPolyTime
      (fun x : (Finset (Fin 2) × AuthState) × RoutedNetQ 2 AuthInput AuthBackdoor =>
        authRouted dom x.1.1 x.2 x.1.2)
      (encProd (encProd (encFinite (Finset (Fin 2))) encAuthState) authIdealNetPort.query)
      (encProd authIdealNetPort.reply encAuthState) := by
  have _ := computable_authState_input hdom
  have _ := computable_authState_backdoor
  have _ : ComputableInPolyTime
      (fun p : (Finset (Fin 2) × AuthState) × (Fin 2 × AuthInput) =>
        if p.2.1 ∈ p.1.1 then
          (Sum.inl (AuthState.input dom p.2.1 p.2.2 p.1.2).1,
            (AuthState.input dom p.2.1 p.2.2 p.1.2).2)
        else (Sum.inl none, p.1.2))
      (encProd (encProd (encFinite (Finset (Fin 2))) encAuthState) authPartyPort.query)
      (encProd authIdealNetPort.reply encAuthState) := by
    unfold authIdealNetPort WordPort.sum
    realize_ppt
  refine (by realize_ppt [authIdealNetPort, WordPort.sum] :
      ComputableInPolyTime
        (fun x : (Finset (Fin 2) × AuthState) × RoutedNetQ 2 AuthInput AuthBackdoor =>
          x.2.elim
            (fun q => if q.1 ∈ x.1.1 then
              (Sum.inl (AuthState.input dom q.1 q.2 x.1.2).1,
                (AuthState.input dom q.1 q.2 x.1.2).2)
              else (Sum.inl none, x.1.2))
            (fun b => (Sum.inr (AuthState.backdoor b x.1.2).1,
              (AuthState.backdoor b x.1.2).2)))
        (encProd (encProd (encFinite (Finset (Fin 2))) encAuthState) authIdealNetPort.query)
        (encProd authIdealNetPort.reply encAuthState)).of_enc_eq fun ⟨⟨C, s⟩, q⟩ => by
    rcases q with ⟨i, inp⟩ | b
    · simp only [Sum.elim_inl, authRouted, routedPure_inl]
    · rfl

/-- Every routed `fauth dom` step produces an `authIdealNetPort` reply of length at most `B + 4`
whenever any stored word in `r.slot.msg` has length at most `B`. -/
theorem length_authIdealNetPort_reply_authRouted_le {B : ℕ} (dom : ℕ → List Bool → Bool)
    (C : Finset (Fin 2)) (q : RoutedNetQ 2 AuthInput AuthBackdoor) (r : AuthState)
    (hr : ∀ pk, r.slot.msg = some pk → pk.length ≤ B) :
    (authIdealNetPort.reply (authRouted dom C q r).1).length ≤ B + 4 := by
  rcases q with ⟨i, x⟩ | b
  · cases x with
    | send w =>
      by_cases hi : i ∈ C <;>
        enc_len [authRouted, routedPure_inl, hi, ↓reduceIte, AuthState.input, authIdealNetPort,
          WordPort.sum, WordPort.party, authIn]
    | recv =>
      by_cases hi : i ∈ C
      · simp only [authRouted, routedPure_inl, hi, ↓reduceIte, AuthState.input, AuthSlot.read]
        by_cases hi1 : i = 1
        · simp only [hi1, ↓reduceIte]
          split_ifs
          · cases hm : r.slot.msg with
            | none => enc_len [authIdealNetPort, WordPort.sum, WordPort.party, authIn]
            | some pk =>
              have hpk := hr pk hm
              enc_len [authIdealNetPort, WordPort.sum, WordPort.party, authIn]
          · enc_len [authIdealNetPort, WordPort.sum, WordPort.party, authIn]
        · enc_len [hi1, ↓reduceIte, authIdealNetPort, WordPort.sum, WordPort.party, authIn]
      · enc_len [authRouted, routedPure_inl, hi, ↓reduceIte, authIdealNetPort, WordPort.sum,
          WordPort.party, authIn]
  · cases b with
    | release =>
      enc_len [authRouted, routedPure_inr, AuthState.backdoor, authIdealNetPort, WordPort.sum,
        authBack, WordPort.ofDecoder]
    | leak =>
      cases hm : r.slot.msg with
      | none =>
        enc_len [authRouted, routedPure_inr, AuthState.backdoor, hm, authIdealNetPort,
          WordPort.sum, authBack, WordPort.ofDecoder]
      | some pk =>
        have hpk := hr pk hm
        enc_len [authRouted, routedPure_inr, AuthState.backdoor, hm, authIdealNetPort,
          WordPort.sum, authBack, WordPort.ofDecoder]

end Cslib.Crypto.Protocols.UC
