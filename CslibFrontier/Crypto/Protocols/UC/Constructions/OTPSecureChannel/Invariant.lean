/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Handlers

/-!
# The invariant of the one-time-pad simulation

This module relates the states of the two executions that the realization statement for
`padProtocol` compares: the execution of the protocol over the key exchange `fke`, and the
execution of `fsmt` with the simulator `padSim`.

A state of the ideal execution is a pair of the simulator's copies and the state of `fsmt`.
`PadInv` is the invariant such states satisfy between activations. `padReal` assigns to an ideal
state and a key the state of the protocol execution it stands for: honest parties are read off
the state of `fsmt`, everything a corrupted party or the adversary controls is read off the
copies, and the key is a parameter because, without corruption, the simulator never learns it.
The main result, `padIdealNet_spec`, states that a network activation of the simulator keeps the
invariant and has, on the corresponding protocol states, the effect of the same network
activation of the protocol, for every key consistent with the state.

The invariant and the correspondence are constructions of this library for its execution model
and are not taken from the literature.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PadInv`: the invariant of the ideal execution.
* `Cslib.Crypto.Protocols.UC.padReal`: the protocol state behind an ideal state and a key.
* `Cslib.Crypto.Protocols.UC.PadKey`: the keys consistent with an ideal state.

## Main results

* `Cslib.Crypto.Protocols.UC.padIdealNet_spec`: a network activation of the simulator keeps the
  invariant and matches the network activation of the protocol.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: the framework.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

section Definitions

variable (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2))

/-- The invariant of the simulator's copies of the embedded channel and of the key exchange. -/
structure PadCopyInv (s : PadSimState) : Prop where
  /-- The channel copy stores the security parameter. -/
  authParam : s.auth.secParam = κ
  /-- The key exchange copy stores the security parameter. -/
  keParam : s.ke.secParam = κ
  /-- The adversary chooses the key exactly when some party is corrupted. -/
  external : s.ke.external = decide (C ≠ ∅)
  /-- Without corruption the key is fixed from the start. -/
  keyFixed : C = ∅ → s.ke.key.isSome = true
  /-- A key chosen by the adversary is valid. -/
  keyDom : C ≠ ∅ → ∀ k, s.ke.key = some k → P.keyDom κ k = true
  /-- A key is delivered only once it is fixed. -/
  outKey : s.ke.out0 = true ∨ s.ke.out1 = true → s.ke.key.isSome = true
  /-- The word in the channel copy is a valid ciphertext. -/
  wordDom : ∀ c, s.auth.slot.msg = some c → P.ctDom κ c = true
  /-- Only a recorded word is released. -/
  releasedWord : s.auth.slot.released = true → s.auth.slot.msg.isSome = true

/-- The invariant of the state of `fsmt`. -/
structure PadSmtInv (f : SmtState) : Prop where
  /-- The functionality stores the security parameter. -/
  param : f.secParam = κ
  /-- The recorded message is valid. -/
  msgDom : ∀ m, f.msg = some m → P.msgDom κ m = true
  /-- A live message is recorded and armed. -/
  live : f.live = true → f.armed = true ∧ f.msg.isSome = true

/-- How the simulator's copies and the state of `fsmt` are linked between activations. -/
structure PadLink (s : PadSimState) (f : SmtState) : Prop where
  /-- With an honest sender, the transmission is armed exactly when the sender's key is out. -/
  armed : (0 : Fin 2) ∉ C → f.armed = s.ke.out0
  /-- With an honest sender, the channel copy holds a word only once the message is live. -/
  wordLive : (0 : Fin 2) ∉ C → s.auth.slot.msg.isSome = true → f.live = true
  /-- With an honest sender and a corrupted receiver, the word is the masked message. -/
  masked : (0 : Fin 2) ∉ C → (1 : Fin 2) ∈ C → ∀ c m k, s.auth.slot.msg = some c →
    f.msg = some m → s.ke.key = some k → c = P.mask κ k m
  /-- With an honest receiver, the message is delivered exactly when the receiver can read. -/
  delivered : (1 : Fin 2) ∉ C → f.delivered = (s.ke.out1 && s.auth.slot.released)
  /-- With a corrupted sender and an honest receiver, `fsmt` holds what the receiver computes. -/
  forged : (0 : Fin 2) ∈ C → (1 : Fin 2) ∉ C → f.armed = f.delivered ∧ f.live = f.delivered ∧
    f.msg = if f.delivered = true then
      s.ke.key.bind fun k => s.auth.slot.msg.map (P.unmask κ k) else none

/-- The invariant of the ideal execution between activations: the invariants of the simulator's
copies and of `fsmt`, and the link between them. -/
structure PadInv (s : PadSimState) (f : SmtState) : Prop where
  /-- The invariant of the copies. -/
  copy : PadCopyInv P κ C s
  /-- The invariant of `fsmt`. -/
  smt : PadSmtInv P κ f
  /-- The link between the copies and `fsmt`. -/
  link : PadLink P κ C s f

/-- The copies are up to date with `fsmt`: this holds after the simulator has read the status and
filled its copies, and until the next activation of an honest party. -/
private structure PadSynced (s : PadSimState) (f : SmtState) : Prop where
  /-- An honest sender has asked for the key exactly when it holds a message. -/
  req0 : (0 : Fin 2) ∉ C → s.ke.req0 = f.msg.isSome
  /-- With an honest sender, a live message has its ciphertext in the channel copy. -/
  word : (0 : Fin 2) ∉ C → f.live = true → s.auth.slot.msg.isSome = true
  /-- An honest receiver has asked for the key exactly when it has been activated. -/
  req1 : (1 : Fin 2) ∉ C → s.ke.req1 = f.receiverActive

/-- The key held by the key exchange of the protocol: the key `k` of the kernel when no party is
corrupted, and the key of the simulator's copy otherwise. -/
def padRealKey (k : List Bool) (s : PadSimState) : Option (List Bool) :=
  if C = ∅ then some k else s.ke.key

/-- The state of the protocol execution that corresponds to a state of the ideal execution, given
the key `k` that the key exchange drew when no party is corrupted. An honest sender has recorded
the message of `fsmt`, has asked for the key once it holds a message, and has submitted the masked
message once the message is live; an honest receiver has asked for the key once it was activated;
everything a corrupted party or the adversary controls is read from the simulator's copies. -/
def padReal (k : List Bool) : PadSimState × SmtState → PadState × KeState
  | (s, f) =>
    ( { auth :=
          { secParam := κ
            slot :=
              if (0 : Fin 2) ∈ C then s.auth.slot
              else
                { msg :=
                    if f.live then (padRealKey C k s).bind fun k' => f.msg.map (P.mask κ k')
                    else none
                  released := s.auth.slot.released } }
        pending := if (0 : Fin 2) ∈ C then none else f.msg
        sent := if (0 : Fin 2) ∈ C then false else f.live },
      { secParam := κ
        external := decide (C ≠ ∅)
        key := padRealKey C k s
        req0 := if (0 : Fin 2) ∈ C then s.ke.req0 else f.msg.isSome
        req1 := if (1 : Fin 2) ∈ C then s.ke.req1 else f.receiverActive
        out0 := s.ke.out0
        out1 := s.ke.out1 })

/-- The state of the protocol execution whose channel and key exchange are the simulator's
copies, with the key `k` when no party is corrupted. It is `padReal` on synchronised states. -/
private def padEmbed (k : List Bool) : PadSimState × SmtState → PadState × KeState
  | (s, f) =>
    ({ auth := s.auth
       pending := if (0 : Fin 2) ∈ C then none else f.msg
       sent := if (0 : Fin 2) ∈ C then false else f.live },
      { s.ke with key := padRealKey C k s })

/-- The key `k` is consistent with an ideal state: when no party is corrupted it is a valid key
under which the recorded message masks to the word of the channel copy. -/
def PadKey (k : List Bool) (s : PadSimState) (f : SmtState) : Prop :=
  C = ∅ → P.keyDom κ k = true ∧
    ∀ c m, s.auth.slot.msg = some c → f.msg = some m → c = P.mask κ k m

/-- The first part of a network activation of the simulator, given the ciphertext `c` it draws:
it reads the status of `fsmt`, records the requests of honest parties and fills the channel
copy. -/
private def padSync (c : List Bool) : PadSimState × SmtState → PadSimState × SmtState
  | (s, f) =>
    let st := (SmtState.backdoor .status f).1
    let s₁ := s.observe C st
    let g := padFetchP P.msgDom C (s₁.needsCt C st && decide ((1 : Fin 2) ∈ C)) f
    (s₁.materialise P κ C (s₁.needsCt C st) g.1 c, g.2)

/-- The last part of a network activation of the simulator: the state of `fsmt` after the calls
`PadSimState.flush` of the copies `s`. -/
private def padPush (s : PadSimState) (f : SmtState) : SmtState :=
  (s.flush P κ C).foldl (fun f q => (smtRouted P.msgDom C q f).2) f

end Definitions

section Lemmas

variable {P : PadScheme} {κ : ℕ} {C : Finset (Fin 2)}

private theorem finTwo_eq_empty_iff (C : Finset (Fin 2)) :
    C = ∅ ↔ (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C := by
  rw [Finset.eq_empty_iff_forall_notMem, Fin.forall_fin_two]

private theorem padRealKey_of_empty (hC : C = ∅) (k : List Bool) (s : PadSimState) :
    padRealKey C k s = some k := by
  simp [padRealKey, hC]

/-- With a corrupted party, the key of the protocol's key exchange is the key of the
simulator's copy. -/
theorem padRealKey_of_ne (hC : C ≠ ∅) (k : List Bool) (s : PadSimState) :
    padRealKey C k s = s.ke.key := by
  simp [padRealKey, hC]

private theorem padIdealNet_eq (c : List Bool) (a : PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor)
    (s : PadSimState) (f : SmtState) :
    padIdealNet P κ C c a (s, f) =
      (((padSync P κ C c (s, f)).1.stepP P C a).1,
        ((padSync P κ C c (s, f)).1.stepP P C a).2,
        padPush P κ C ((padSync P κ C c (s, f)).1.stepP P C a).2 (padSync P κ C c (s, f)).2) :=
  rfl

private theorem padDraws_iff (s : PadSimState) (f : SmtState) :
    padDraws C (s, f) = true ↔
      (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C ∧ f.live = true ∧ s.auth.slot.msg = none := by
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;> cases hl : f.live <;>
    cases hw : s.auth.slot.msg <;>
    simp [padDraws, PadSimState.needsCt, PadSimState.observe, SmtState.backdoor, h0, h1, hl, hw]

/-- The simulator draws a ciphertext exactly when no party is corrupted, the message of the
transmission functionality is live and the channel copy holds no word. -/
theorem padDraws_eq_true_iff (s : PadSimState) (f : SmtState) :
    padDraws C (s, f) = true ↔ C = ∅ ∧ f.live = true ∧ s.auth.slot.msg = none := by
  rw [padDraws_iff, finTwo_eq_empty_iff C, and_assoc]

/-! ### Moves of the copies -/

/-- The effects a routed step of `fauth` or `fke` can have on the simulator's copies. -/
private inductive PadMove (P : PadScheme) (C : Finset (Fin 2)) (s : PadSimState) :
    PadSimState → Prop
  | stay : PadMove P C s s
  | submit (h0 : (0 : Fin 2) ∈ C) (w : List Bool) (hw : P.ctDom s.auth.secParam w = true)
      (hn : s.auth.slot.msg = none) :
      PadMove P C s
        { s with auth := { s.auth with slot := { s.auth.slot with msg := some w } } }
  | release (c : List Bool) (hc : s.auth.slot.msg = some c) :
      PadMove P C s
        { s with auth := { s.auth with slot := { s.auth.slot with released := true } } }
  | req0 (h0 : (0 : Fin 2) ∈ C) : PadMove P C s { s with ke := { s.ke with req0 := true } }
  | req1 (h1 : (1 : Fin 2) ∈ C) : PadMove P C s { s with ke := { s.ke with req1 := true } }
  | out0 (k : List Bool) (hk : s.ke.key = some k) :
      PadMove P C s { s with ke := { s.ke with out0 := true } }
  | out1 (k : List Bool) (hk : s.ke.key = some k) :
      PadMove P C s { s with ke := { s.ke with out1 := true } }
  | key (k : List Bool) (hx : s.ke.external = true) (hn : s.ke.key = none)
      (hd : P.keyDom s.ke.secParam k = true) :
      PadMove P C s { s with ke := { s.ke with key := some k } }

private theorem PadSimState.stepP_move (s : PadSimState)
    (a : PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor) : PadMove P C s (s.stepP P C a).2 := by
  have hstay : PadMove P C s s := PadMove.stay
  rcases a with (⟨i, x⟩ | q) | (⟨i, u⟩ | q)
  · revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · by_cases h0 : (0 : Fin 2) ∈ C
      · cases x with
        | send w =>
          cases hb : (s.auth.slot.msg.isNone && P.ctDom s.auth.secParam w) with
          | false =>
            simpa [PadSimState.stepP, authRouted, routedPure, AuthState.input, AuthSlot.submit, h0,
              -Bool.and_eq_true, hb] using hstay
          | true =>
            simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hb
            have h := PadMove.submit (P := P) (C := C) (s := s) h0 w hb.2 hb.1
            simpa [PadSimState.stepP, authRouted, routedPure, AuthState.input, AuthSlot.submit, h0,
              hb.1, hb.2] using h
        | recv =>
          simpa [PadSimState.stepP, authRouted, routedPure, AuthState.input, h0] using hstay
      · simpa [PadSimState.stepP, authRouted, routedPure, h0] using hstay
    · by_cases h1 : (1 : Fin 2) ∈ C
      · cases x with
        | send w =>
          simpa [PadSimState.stepP, authRouted, routedPure, AuthState.input, h1] using hstay
        | recv =>
          simpa [PadSimState.stepP, authRouted, routedPure, AuthState.input, h1] using hstay
      · simpa [PadSimState.stepP, authRouted, routedPure, h1] using hstay
  · cases q with
    | leak => exact hstay
    | release =>
      cases hm : s.auth.slot.msg with
      | none =>
        simpa [PadSimState.stepP, authRouted, routedPure, AuthState.backdoor, AuthSlot.release,
          hm] using hstay
      | some c =>
        have h := PadMove.release (P := P) (C := C) (s := s) c hm
        simpa [PadSimState.stepP, authRouted, routedPure, AuthState.backdoor, AuthSlot.release,
          hm] using h
  · revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · by_cases h0 : (0 : Fin 2) ∈ C
      · have h := PadMove.req0 (P := P) (C := C) (s := s) h0
        simpa [PadSimState.stepP, keRouted, routedPure, KeState.input, KeState.setReq, h0] using h
      · simpa [PadSimState.stepP, keRouted, routedPure, h0] using hstay
    · by_cases h1 : (1 : Fin 2) ∈ C
      · have h := PadMove.req1 (P := P) (C := C) (s := s) h1
        simpa [PadSimState.stepP, keRouted, routedPure, KeState.input, KeState.setReq, h1] using h
      · simpa [PadSimState.stepP, keRouted, routedPure, h1] using hstay
  · cases q with
    | status => exact hstay
    | deliver i =>
      cases hk : s.ke.key with
      | none =>
        simpa [PadSimState.stepP, keRouted, routedPure, KeState.backdoor, hk] using hstay
      | some k =>
        revert i
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · have h := PadMove.out0 (P := P) (C := C) (s := s) k hk
          simpa [PadSimState.stepP, keRouted, routedPure, KeState.backdoor, KeState.setOut,
            hk] using h
        · have h := PadMove.out1 (P := P) (C := C) (s := s) k hk
          simpa [PadSimState.stepP, keRouted, routedPure, KeState.backdoor, KeState.setOut,
            hk] using h
    | setKey k =>
      cases hb : (s.ke.external && s.ke.key.isNone && P.keyDom s.ke.secParam k) with
      | false =>
        simpa [PadSimState.stepP, keRouted, routedPure, KeState.backdoor,
          -Bool.and_eq_true, hb] using hstay
      | true =>
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hb
        have h := PadMove.key (P := P) (C := C) (s := s) k hb.1.1 hb.1.2 hb.2
        simpa [PadSimState.stepP, keRouted, routedPure, KeState.backdoor, hb.1.1, hb.1.2,
          hb.2] using h

/-- What every move preserves. -/
private structure PadMoveFacts (C : Finset (Fin 2)) (s s' : PadSimState) : Prop where
  out0 : s.ke.out0 = true → s'.ke.out0 = true
  out1 : s.ke.out1 = true → s'.ke.out1 = true
  released : s.auth.slot.released = true → s'.auth.slot.released = true
  word : ∀ c, s.auth.slot.msg = some c → s'.auth.slot.msg = some c
  key : ∀ k, s.ke.key = some k → s'.ke.key = some k
  honestWord : (0 : Fin 2) ∉ C → s'.auth.slot.msg = s.auth.slot.msg
  req0 : (0 : Fin 2) ∉ C → s'.ke.req0 = s.ke.req0
  req1 : (1 : Fin 2) ∉ C → s'.ke.req1 = s.ke.req1

private theorem PadMove.facts {s s' : PadSimState} (h : PadMove P C s s') :
    PadMoveFacts C s s' := by
  cases h with
  | stay => exact ⟨id, id, id, fun _ h => h, fun _ h => h, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | submit h0 w hw hn =>
    exact ⟨id, id, id, fun c hc => by simp [hn] at hc, fun _ h => h, fun h => absurd h0 h,
      fun _ => rfl, fun _ => rfl⟩
  | release c hc =>
    exact ⟨id, id, fun _ => rfl, fun _ h => h, fun _ h => h, fun _ => rfl, fun _ => rfl,
      fun _ => rfl⟩
  | req0 h0 =>
    exact ⟨id, id, id, fun _ h => h, fun _ h => h, fun _ => rfl, fun h => absurd h0 h,
      fun _ => rfl⟩
  | req1 h1 =>
    exact ⟨id, id, id, fun _ h => h, fun _ h => h, fun _ => rfl, fun _ => rfl,
      fun h => absurd h1 h⟩
  | out0 k hk =>
    exact ⟨fun _ => rfl, id, id, fun _ h => h, fun _ h => h, fun _ => rfl, fun _ => rfl,
      fun _ => rfl⟩
  | out1 k hk =>
    exact ⟨id, fun _ => rfl, id, fun _ h => h, fun _ h => h, fun _ => rfl, fun _ => rfl,
      fun _ => rfl⟩
  | key k hx hn hd =>
    exact ⟨id, id, id, fun _ h => h, fun k' hk' => by simp [hn] at hk', fun _ => rfl,
      fun _ => rfl, fun _ => rfl⟩

private theorem PadMove.copyInv {s s' : PadSimState} (h : PadMove P C s s')
    (hs : PadCopyInv P κ C s) : PadCopyInv P κ C s' := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hs
  cases h with
  | stay => exact ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩
  | submit h0 w hw hn =>
    refine ⟨c1, c2, c3, c4, c5, c6, fun c hc => ?_, fun _ => rfl⟩
    obtain rfl : w = c := Option.some.inj hc
    rw [← c1]
    exact hw
  | release c hc => exact ⟨c1, c2, c3, c4, c5, c6, c7, fun _ => by simp [hc]⟩
  | req0 h0 => exact ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩
  | req1 h1 => exact ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩
  | out0 k hk => exact ⟨c1, c2, c3, c4, c5, fun _ => by simp [hk], c7, c8⟩
  | out1 k hk => exact ⟨c1, c2, c3, c4, c5, fun _ => by simp [hk], c7, c8⟩
  | key k hx hn hd =>
    refine ⟨c1, c2, c3, fun _ => rfl, fun _ k' hk' => ?_, fun _ => rfl, c7, c8⟩
    obtain rfl : k = k' := Option.some.inj hk'
    rw [← c2]
    exact hd

/-! ### The invariant of `fsmt` -/

/-- A party step of the transmission functionality keeps its invariant. -/
theorem PadSmtInv.input {f : SmtState} (hf : PadSmtInv P κ f) (i : Fin 2)
    (x : SmtInput) : PadSmtInv P κ (SmtState.input P.msgDom i x f).2 := by
  obtain ⟨κf, fm, fa, fl, fr, fd⟩ := f
  obtain ⟨h1, h2, h3⟩ := hf
  by_cases hi : i = 0
  · rcases x with m | _
    · cases fm <;> cases fa <;> by_cases hm : P.msgDom κf m = true <;>
        refine ⟨?_, ?_, ?_⟩ <;> simp_all [SmtState.input]
    · cases fm <;> cases fa <;> refine ⟨?_, ?_, ?_⟩ <;> simp_all [SmtState.input]
  · refine ⟨?_, ?_, ?_⟩ <;> simp_all [SmtState.input]

private theorem PadSmtInv.backdoor {f : SmtState} (hf : PadSmtInv P κ f) (q : SmtBackdoor) :
    PadSmtInv P κ (SmtState.backdoor q f).2 := by
  obtain ⟨κf, fm, fa, fl, fr, fd⟩ := f
  obtain ⟨h1, h2, h3⟩ := hf
  cases q <;> cases fl <;> refine ⟨?_, ?_, ?_⟩ <;> simp_all [SmtState.backdoor]

private theorem PadSmtInv.routed {f : SmtState} (hf : PadSmtInv P κ f) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 SmtInput SmtBackdoor) : PadSmtInv P κ (smtRouted P.msgDom C q f).2 := by
  rcases q with ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · simpa [smtRouted, routedPure, hi] using hf.input i x
    · simpa [smtRouted, routedPure, hi] using hf
  · simpa [smtRouted, routedPure] using hf.backdoor q

private theorem PadSmtInv.push (s : PadSimState) {f : SmtState} (hf : PadSmtInv P κ f) :
    PadSmtInv P κ (padPush P κ C s f) := by
  unfold padPush
  generalize s.flush P κ C = qs
  induction qs generalizing f with
  | nil => exact hf
  | cons q qs ih => exact ih (hf.routed C q)

/-! ### The closing calls -/

private theorem padPush_honest (h0 : (0 : Fin 2) ∉ C) (s : PadSimState) (f : SmtState) :
    ∃ d : Bool, padPush P κ C s f = { f with armed := f.armed || s.ke.out0, delivered := d } ∧
      ((1 : Fin 2) ∉ C →
        d = (f.delivered || (s.ke.out1 && s.auth.slot.released && f.live))) := by
  obtain ⟨⟨κa, ⟨am, ar⟩⟩, ⟨κe, ext, key, r0, r1, o0, o1⟩⟩ := s
  obtain ⟨κf, fm, fa, fl, fr, fd⟩ := f
  by_cases h1 : (1 : Fin 2) ∈ C
  · refine ⟨fd, ?_, fun h => absurd h1 h⟩
    cases o0 <;>
      simp [padPush, PadSimState.flush, smtRouted, routedPure, SmtState.backdoor, h0, h1]
  · refine ⟨fd || (o1 && ar && fl), ?_, fun _ => rfl⟩
    cases o0 <;> cases o1 <;> cases ar <;> cases fl <;>
      simp [padPush, PadSimState.flush, PadSimState.due, smtRouted, routedPure,
        SmtState.backdoor, h0, h1]

private theorem padPush_corrupt (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (s : PadSimState) (f : SmtState) : padPush P κ C s f = f := by
  simp [padPush, PadSimState.flush, h0, h1]

private theorem padPush_forge_idle (h0 : (0 : Fin 2) ∈ C) (s : PadSimState) (f : SmtState)
    (hd : s.due = false) : padPush P κ C s f = f := by
  simp [padPush, PadSimState.flush, h0, hd]

private theorem padPush_forge_due (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    (s : PadSimState) {f : SmtState} (hf : PadSmtInv P κ f) (hd : s.due = true)
    {k c : List Bool} (hk : s.ke.key = some k) (hc : s.auth.slot.msg = some c)
    (hm : P.msgDom κ (P.unmask κ k c) = true) :
    padPush P κ C s f =
      { f with
        armed := true
        msg := some (f.msg.getD (P.unmask κ k c))
        live := true
        delivered := true } := by
  obtain ⟨κf, fm, fa, fl, fr, fd⟩ := f
  have hκ : κf = κ := hf.param
  subst hκ
  cases fm <;>
    simp [padPush, PadSimState.flush, smtRouted, routedPure, SmtState.backdoor, SmtState.input,
      h0, h1, hd, hk, hc, hm]

private theorem padLink_of_corrupt (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (s : PadSimState) (f : SmtState) : PadLink P κ C s f :=
  ⟨fun h => absurd h0 h, fun h => absurd h0 h, fun h => absurd h0 h, fun h => absurd h1 h,
    fun _ h => absurd h1 h⟩

private theorem padSynced_of_corrupt (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (s : PadSimState) (f : SmtState) : PadSynced C s f :=
  ⟨fun h => absurd h0 h, fun h => absurd h0 h, fun h => absurd h1 h⟩

private theorem bool_delivered : ∀ a b a' b' l : Bool, (a = true → a' = true) →
    (b = true → b' = true) → (b' = true → l = true) →
    ((a && b) || (a' && b' && l)) = (a' && b') := by
  decide

/-- A move followed by the closing calls keeps the link, with an honest sender. -/
private theorem padLink_push_honest (h0 : (0 : Fin 2) ∉ C) {s s' : PadSimState} {f : SmtState}
    (hx : PadInv P κ C s f) (hy : PadSynced C s f) (hm : PadMove P C s s') :
    PadLink P κ C s' (padPush P κ C s' f) ∧ PadSynced C s' (padPush P κ C s' f) ∧
      (padPush P κ C s' f).msg = f.msg ∧ (padPush P κ C s' f).live = f.live ∧
      (padPush P κ C s' f).receiverActive = f.receiverActive := by
  have hc' := hm.copyInv hx.copy
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hm.facts
  obtain ⟨d, hpush, hd⟩ := padPush_honest (P := P) (κ := κ) h0 s' f
  rw [hpush]
  obtain ⟨hcopy, ⟨f1, f2, f3⟩, ⟨l1, l2, l3, l4, l5⟩⟩ := hx
  obtain ⟨y1, y2, y3⟩ := hy
  refine ⟨⟨fun _ => ?_, fun _ hw => ?_, fun _ h1 c m k hc hm hk => ?_, fun h1 => ?_,
    fun h => absurd h h0⟩, ⟨fun _ => ?_, fun _ hl => ?_, fun h1 => ?_⟩, rfl, rfl, rfl⟩
  · change (f.armed || s'.ke.out0) = s'.ke.out0
    rw [l1 h0]
    cases h : s.ke.out0
    · simp
    · simp [m1 h]
  · rw [m6 h0] at hw
    exact l2 h0 hw
  · rw [m6 h0] at hc
    have hlive : f.live = true := l2 h0 (by simp [hc])
    have ho : s.ke.out0 = true := by
      rw [← l1 h0]
      exact (f3 hlive).1
    obtain ⟨k₀, hk₀⟩ := Option.isSome_iff_exists.mp (hcopy.outKey (Or.inl ho))
    rw [m5 k₀ hk₀] at hk
    obtain rfl : k₀ = k := Option.some.inj hk
    exact l3 h0 h1 c m k₀ hc hm hk₀
  · change d = (s'.ke.out1 && s'.auth.slot.released)
    rw [hd h1, l4 h1]
    refine bool_delivered _ _ _ _ _ m2 m3 fun hr => l2 h0 ?_
    rw [← m6 h0]
    exact hc'.releasedWord hr
  · rw [m7 h0]
    exact y1 h0
  · rw [m6 h0]
    exact y2 h0 hl
  · rw [m8 h1]
    exact y3 h1

/-- A move followed by the closing calls keeps the link, with a corrupted sender and an honest
receiver. -/
private theorem padLink_push_forge (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    {s s' : PadSimState} {f : SmtState} (hx : PadInv P κ C s f) (hy : PadSynced C s f)
    (hm : PadMove P C s s') :
    PadLink P κ C s' (padPush P κ C s' f) ∧ PadSynced C s' (padPush P κ C s' f) := by
  have hc' := hm.copyInv hx.copy
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hm.facts
  obtain ⟨hcopy, hsmt, ⟨l1, l2, l3, l4, l5⟩⟩ := hx
  obtain ⟨e1, e2, e3⟩ := l5 h0 h1
  have hC : C ≠ ∅ := Finset.ne_empty_of_mem h0
  cases hd : s'.due with
  | false =>
    rw [padPush_forge_idle h0 s' f hd]
    have hfd : f.delivered = false := by
      rw [l4 h1]
      cases ho : s.ke.out1 with
      | false => rfl
      | true =>
        cases hr : s.auth.slot.released with
        | false => rfl
        | true =>
          have hdue : s'.due = true := by simp [PadSimState.due, m2 ho, m3 hr]
          simp [hd] at hdue
    have hmsg : f.msg = none := by simp [e3, hfd]
    refine ⟨⟨fun h => absurd h0 h, fun h => absurd h0 h, fun h => absurd h0 h, fun _ => ?_,
      fun _ _ => ⟨e1, e2, ?_⟩⟩, ⟨fun h => absurd h0 h, fun h => absurd h0 h, fun _ => ?_⟩⟩
    · rw [hfd]
      exact hd.symm
    · simp [hmsg, hfd]
    · rw [m8 h1]
      exact hy.req1 h1
  | true =>
    have hd' : s'.ke.out1 = true ∧ s'.auth.slot.released = true := by
      simpa [PadSimState.due] using hd
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (hc'.outKey (Or.inr hd'.1))
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hc'.releasedWord hd'.2)
    have hdom := P.unmask_dom κ k c (hc'.keyDom hC k hk) (hc'.wordDom c hc)
    rw [padPush_forge_due h0 h1 s' hsmt hd hk hc hdom]
    refine ⟨⟨fun h => absurd h0 h, fun h => absurd h0 h, fun h => absurd h0 h, fun _ => hd.symm,
      fun _ _ => ⟨rfl, rfl, ?_⟩⟩, ⟨fun h => absurd h0 h, fun h => absurd h0 h, fun _ => ?_⟩⟩
    · change some (f.msg.getD (P.unmask κ k c)) = _
      rw [hk, hc]
      cases hmsg : f.msg with
      | none => simp
      | some m =>
        have hfd : f.delivered = true := by
          cases hfd : f.delivered with
          | true => rfl
          | false => simp [hfd, hmsg] at e3
        have hdue : s.ke.out1 = true ∧ s.auth.slot.released = true := by
          have h := l4 h1
          rw [hfd] at h
          simpa using h.symm
        obtain ⟨k₀, hk₀⟩ := Option.isSome_iff_exists.mp (hcopy.outKey (Or.inr hdue.1))
        obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp (hcopy.releasedWord hdue.2)
        have hkk : k₀ = k := Option.some.inj ((m5 k₀ hk₀).symm.trans hk)
        have hcc : c₀ = c := Option.some.inj ((m4 c₀ hc₀).symm.trans hc)
        subst hkk hcc
        have hm : m = P.unmask κ k₀ c₀ := by simpa [hfd, hk₀, hc₀, hmsg] using e3
        simp [hm]
    · rw [m8 h1]
      exact hy.req1 h1

/-- A move of the copies followed by the closing calls keeps the invariant and the
synchronisation. -/
private theorem padInv_push {s s' : PadSimState} {f : SmtState} (hx : PadInv P κ C s f)
    (hy : PadSynced C s f) (hm : PadMove P C s s') :
    PadInv P κ C s' (padPush P κ C s' f) ∧ PadSynced C s' (padPush P κ C s' f) ∧
      ((0 : Fin 2) ∉ C → (padPush P κ C s' f).msg = f.msg ∧ (padPush P κ C s' f).live = f.live) ∧
      ((1 : Fin 2) ∉ C → (padPush P κ C s' f).receiverActive = f.receiverActive) := by
  have hc' := hm.copyInv hx.copy
  have hs' : PadSmtInv P κ (padPush P κ C s' f) := hx.smt.push s'
  by_cases h0 : (0 : Fin 2) ∈ C
  · by_cases h1 : (1 : Fin 2) ∈ C
    · exact ⟨⟨hc', hs', padLink_of_corrupt h0 h1 _ _⟩, padSynced_of_corrupt h0 h1 _ _,
        fun h => absurd h0 h, fun h => absurd h1 h⟩
    · obtain ⟨hl, hsy⟩ := padLink_push_forge h0 h1 hx hy hm
      refine ⟨⟨hc', hs', hl⟩, hsy, fun h => absurd h0 h, fun _ => ?_⟩
      rw [← hsy.req1 h1, (hm.facts).req1 h1]
      exact hy.req1 h1
  · obtain ⟨hl, hsy, e1, e2, e3⟩ := padLink_push_honest h0 hx hy hm
    exact ⟨⟨hc', hs', hl⟩, hsy, fun _ => ⟨e1, e2⟩, fun _ => e3⟩

/-! ### Synchronisation -/

private theorem PadInv.observe {s : PadSimState} {f : SmtState} (hx : PadInv P κ C s f)
    (st : SmtStatus) : PadInv P κ C (s.observe C st) f :=
  ⟨⟨hx.copy.authParam, hx.copy.keParam, hx.copy.external, hx.copy.keyFixed, hx.copy.keyDom,
      hx.copy.outKey, hx.copy.wordDom, hx.copy.releasedWord⟩, hx.smt,
    ⟨hx.link.armed, hx.link.wordLive, hx.link.masked, hx.link.delivered, hx.link.forged⟩⟩

private theorem observe_req0 (h0 : (0 : Fin 2) ∉ C) (s : PadSimState) (f : SmtState) :
    (s.observe C (SmtState.backdoor .status f).1).ke.req0 = f.msg.isSome := by
  simp [PadSimState.observe, SmtState.backdoor, h0]

private theorem observe_req1 (h1 : (1 : Fin 2) ∉ C) (s : PadSimState) (f : SmtState) :
    (s.observe C (SmtState.backdoor .status f).1).ke.req1 = f.receiverActive := by
  simp [PadSimState.observe, SmtState.backdoor, h1]

private theorem padReal_observe (k : List Bool) (s : PadSimState) (f : SmtState)
    (st : SmtStatus) : padReal P κ C k (s.observe C st, f) = padReal P κ C k (s, f) := by
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
    simp [padReal, padRealKey, PadSimState.observe, h0, h1]

private theorem padReal_word (h0 : (0 : Fin 2) ∉ C) (k : List Bool) (s : PadSimState)
    (f : SmtState) (w : Option (List Bool)) :
    padReal P κ C k
        ({ s with auth := { s.auth with slot := { s.auth.slot with msg := w } } }, f) =
      padReal P κ C k (s, f) := by
  simp [padReal, padRealKey, h0]

private theorem padReal_fetch (h1 : (1 : Fin 2) ∈ C) (k : List Bool) (s : PadSimState)
    (f : SmtState) :
    padReal P κ C k (s, { f with delivered := true, receiverActive := true }) =
      padReal P κ C k (s, f) := by
  simp [padReal, h1]

private theorem putCt_of_none {s : PadSimState} (hw : s.auth.slot.msg = none) {c : List Bool}
    (hc : P.ctDom κ c = true) :
    s.putCt P κ c =
      { s with auth := { s.auth with slot := { s.auth.slot with msg := some c } } } := by
  simp [PadSimState.putCt, AuthSlot.submit, hw, hc]

private theorem padSync_idle (c : List Bool) (s : PadSimState) (f : SmtState)
    (h : (0 : Fin 2) ∈ C ∨ f.live = false ∨ ∃ c₀, s.auth.slot.msg = some c₀) :
    padSync P κ C c (s, f) = (s.observe C (SmtState.backdoor .status f).1, f) := by
  rcases h with h | h | ⟨c₀, h⟩ <;>
    simp [padSync, PadSimState.needsCt, PadSimState.observe, SmtState.backdoor, padFetchP,
      PadSimState.materialise, h]

private theorem padSync_draw (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (c : List Bool)
    (s : PadSimState) (f : SmtState) (hl : f.live = true) (hw : s.auth.slot.msg = none) :
    padSync P κ C c (s, f) =
      ((s.observe C (SmtState.backdoor .status f).1).putCt P κ c, f) := by
  simp [padSync, PadSimState.needsCt, PadSimState.observe, SmtState.backdoor, padFetchP,
    PadSimState.materialise, h0, h1, hl, hw]

private theorem padSync_fetch (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (c : List Bool)
    (s : PadSimState) (f : SmtState) (hl : f.live = true) (hw : s.auth.slot.msg = none)
    {m k : List Bool} (hm : f.msg = some m) (hk : s.ke.key = some k) :
    padSync P κ C c (s, f) =
      ((s.observe C (SmtState.backdoor .status f).1).putCt P κ (P.mask κ k m),
        { f with delivered := true, receiverActive := true }) := by
  simp [padSync, PadSimState.needsCt, PadSimState.observe, SmtState.backdoor, padFetchP,
    padOutput, PadSimState.materialise, smtRouted, routedPure, SmtState.input, h0, h1, hl, hw,
    hm, hk]

/-- What the first part of a network activation of the simulator achieves: from the state
`(s, f)` and the drawn ciphertext `c` it reaches `(s₂, f₁)`. -/
private structure PadSyncSpec (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2)) (c : List Bool)
    (s : PadSimState) (f : SmtState) (s₂ : PadSimState) (f₁ : SmtState) : Prop where
  inv : PadInv P κ C s₂ f₁
  synced : PadSynced C s₂ f₁
  real : ∀ k, PadKey P κ C k s f →
    (padDraws C (s, f) = true → ∀ m, f.msg = some m → c = P.mask κ k m) →
      PadKey P κ C k s₂ f₁ ∧ padReal P κ C k (s₂, f₁) = padReal P κ C k (s, f)
  word : C = ∅ →
    s₂.auth.slot.msg = if padDraws C (s, f) = true then some c else s.auth.slot.msg
  msg : C = ∅ → f₁.msg = f.msg

private theorem padSyncSpec_idle (c : List Bool) {s : PadSimState} {f : SmtState}
    (hx : PadInv P κ C s f) (hd : ¬padDraws C (s, f) = true)
    (h : (0 : Fin 2) ∈ C ∨ f.live = false ∨ ∃ c₀, s.auth.slot.msg = some c₀) :
    PadSyncSpec P κ C c s f (s.observe C (SmtState.backdoor .status f).1) f := by
  refine ⟨hx.observe _, ⟨fun h0 => observe_req0 h0 s f, fun h0 hl => ?_,
    fun h1 => observe_req1 h1 s f⟩, fun k hk _ => ⟨hk, padReal_observe k s f _⟩, fun _ => ?_,
    fun _ => rfl⟩
  · rcases h with h | h | ⟨c₀, h⟩
    · exact absurd h h0
    · simp [h] at hl
    · change s.auth.slot.msg.isSome = true
      simp [h]
  · change s.auth.slot.msg = _
    simp [hd]

private theorem padSyncSpec_draw (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {c : List Bool}
    {s : PadSimState} {f : SmtState} (hx : PadInv P κ C s f) (hd : padDraws C (s, f) = true)
    (hl : f.live = true) (hw : s.auth.slot.msg = none) (hc : P.ctDom κ c = true) :
    PadSyncSpec P κ C c s f ((s.observe C (SmtState.backdoor .status f).1).putCt P κ c) f := by
  rw [putCt_of_none (s := s.observe C (SmtState.backdoor .status f).1) hw hc]
  have ho := hx.observe (C := C) (SmtState.backdoor .status f).1
  refine ⟨⟨⟨ho.copy.authParam, ho.copy.keParam, ho.copy.external, ho.copy.keyFixed,
      ho.copy.keyDom, ho.copy.outKey, fun c' hc' => ?_, fun _ => rfl⟩, hx.smt,
      ⟨hx.link.armed, fun _ _ => hl, fun _ h => absurd h h1, hx.link.delivered,
        fun h => absurd h h0⟩⟩,
    ⟨fun h => observe_req0 h s f, fun _ _ => rfl, fun h => observe_req1 h s f⟩,
    fun k hk hdraw => ⟨fun hC => ⟨(hk hC).1, fun c' m' hc' hm' => ?_⟩, ?_⟩, fun _ => ?_,
    fun _ => rfl⟩
  · obtain rfl : c = c' := Option.some.inj hc'
    exact hc
  · obtain rfl : c = c' := Option.some.inj hc'
    exact hdraw hd m' hm'
  · exact (padReal_word h0 k _ f (some c)).trans (padReal_observe k s f _)
  · change some c = _
    simp [hd]

private theorem padSyncSpec_fetch (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (c : List Bool)
    {s : PadSimState} {f : SmtState} (hx : PadInv P κ C s f) (hl : f.live = true)
    (hw : s.auth.slot.msg = none) :
    ∃ s₂ f₁, padSync P κ C c (s, f) = (s₂, f₁) ∧ PadSyncSpec P κ C c s f s₂ f₁ := by
  have hC : C ≠ ∅ := Finset.ne_empty_of_mem h1
  obtain ⟨ha, hms⟩ := hx.smt.live hl
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hms
  have ho0 : s.ke.out0 = true := by
    rw [← hx.link.armed h0]
    exact ha
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (hx.copy.outKey (Or.inl ho0))
  have hct := P.mask_dom κ k m (hx.copy.keyDom hC k hk) (hx.smt.msgDom m hm)
  have ho := hx.observe (C := C) (SmtState.backdoor .status f).1
  refine ⟨_, _, padSync_fetch h0 h1 c s f hl hw hm hk, ?_⟩
  rw [putCt_of_none (s := s.observe C (SmtState.backdoor .status f).1) hw hct]
  refine ⟨⟨⟨ho.copy.authParam, ho.copy.keParam, ho.copy.external, ho.copy.keyFixed,
      ho.copy.keyDom, ho.copy.outKey, fun c' hc' => ?_, fun _ => rfl⟩,
      ⟨hx.smt.param, hx.smt.msgDom, hx.smt.live⟩,
      ⟨hx.link.armed, fun _ _ => hl, fun _ _ c' m' k' hc' hm' hk' => ?_, fun h => absurd h1 h,
        fun h => absurd h h0⟩⟩,
    ⟨fun h => observe_req0 h s f, fun _ _ => rfl, fun h => absurd h1 h⟩,
    fun k₀ _ _ => ⟨fun h => absurd h hC, ?_⟩, fun h => absurd h hC, fun _ => rfl⟩
  · obtain rfl : P.mask κ k m = c' := Option.some.inj hc'
    exact hct
  · obtain rfl : P.mask κ k m = c' := Option.some.inj hc'
    obtain rfl : m = m' := Option.some.inj (hm.symm.trans hm')
    obtain rfl : k = k' := Option.some.inj (hk.symm.trans hk')
    rfl
  · exact (padReal_fetch h1 k₀ _ f).trans
      ((padReal_word h0 k₀ _ f _).trans (padReal_observe k₀ s f _))

/-- The first part of a network activation of the simulator keeps the invariant, synchronises
the copies and does not change the corresponding state of the protocol. -/
private theorem padSync_spec (c : List Bool) {s : PadSimState} {f : SmtState}
    (hx : PadInv P κ C s f) (hc : padDraws C (s, f) = true → P.ctDom κ c = true) :
    ∃ s₂ f₁, padSync P κ C c (s, f) = (s₂, f₁) ∧ PadSyncSpec P κ C c s f s₂ f₁ := by
  by_cases hd : padDraws C (s, f) = true
  · obtain ⟨h0, h1, hl, hw⟩ := (padDraws_iff s f).mp hd
    exact ⟨_, _, padSync_draw h0 h1 c s f hl hw, padSyncSpec_draw h0 h1 hx hd hl hw (hc hd)⟩
  · have hidle : ∀ _ : (0 : Fin 2) ∈ C ∨ f.live = false ∨ ∃ c₀, s.auth.slot.msg = some c₀,
        ∃ s₂ f₁, padSync P κ C c (s, f) = (s₂, f₁) ∧ PadSyncSpec P κ C c s f s₂ f₁ :=
      fun h => ⟨_, _, padSync_idle c s f h, padSyncSpec_idle c hx hd h⟩
    by_cases h0 : (0 : Fin 2) ∈ C
    · exact hidle (Or.inl h0)
    · cases hl : f.live with
      | false => exact hidle (Or.inr (Or.inl hl))
      | true =>
        cases hw : s.auth.slot.msg with
        | some c₀ => exact hidle (Or.inr (Or.inr ⟨c₀, hw⟩))
        | none =>
          have h1 : (1 : Fin 2) ∈ C := by
            by_contra h1
            exact hd ((padDraws_iff s f).mpr ⟨h0, h1, hl, hw⟩)
          exact padSyncSpec_fetch h0 h1 c hx hl hw

/-! ### The protocol state behind synchronised copies -/

/-- The key of the protocol's key exchange is a valid key, for every key consistent with the
state. -/
theorem padRealKey_dom {s : PadSimState} {f : SmtState} (hx : PadInv P κ C s f)
    {k : List Bool} (hk : PadKey P κ C k s f) (k' : List Bool)
    (h : padRealKey C k s = some k') : P.keyDom κ k' = true := by
  by_cases hC : C = ∅
  · rw [padRealKey_of_empty hC] at h
    obtain rfl : k = k' := Option.some.inj h
    exact (hk hC).1
  · rw [padRealKey_of_ne hC] at h
    exact hx.copy.keyDom hC k' h

/-- The key exchange of the protocol holds a key once the copy has delivered one. -/
theorem padRealKey_isSome {s : PadSimState} (hs : PadCopyInv P κ C s) (k : List Bool)
    (h : s.ke.out0 = true ∨ s.ke.out1 = true) : (padRealKey C k s).isSome = true := by
  by_cases hC : C = ∅
  · rw [padRealKey_of_empty hC]
    rfl
  · rw [padRealKey_of_ne hC]
    exact hs.outKey h

private theorem padSlot_eq {s : PadSimState} {f : SmtState} (hx : PadInv P κ C s f)
    (hy : PadSynced C s f) {k : List Bool} (hk : PadKey P κ C k s f) (h0 : (0 : Fin 2) ∉ C) :
    s.auth.slot.msg =
      if f.live = true then (padRealKey C k s).bind fun k' => f.msg.map (P.mask κ k')
      else none := by
  cases hl : f.live with
  | false =>
    cases hw : s.auth.slot.msg with
    | none => simp
    | some c =>
      have h := hx.link.wordLive h0 (by simp [hw])
      simp [hl] at h
  | true =>
    obtain ⟨ha, hms⟩ := hx.smt.live hl
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hms
    obtain ⟨c, hw⟩ := Option.isSome_iff_exists.mp (hy.word h0 hl)
    by_cases hC : C = ∅
    · rw [padRealKey_of_empty hC, hw, hm]
      simp [(hk hC).2 c m hw hm]
    · have ho : s.ke.out0 = true := by
        rw [← hx.link.armed h0]
        exact ha
      obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp (hx.copy.outKey (Or.inl ho))
      have h1 : (1 : Fin 2) ∈ C := by
        by_contra h1
        exact hC ((finTwo_eq_empty_iff C).mpr ⟨h0, h1⟩)
      rw [padRealKey_of_ne hC, hw, hm, hk']
      simp [hx.link.masked h0 h1 c m k' hw hm hk']

/-- On synchronised states the corresponding protocol state holds the simulator's copies. -/
private theorem padReal_eq_padEmbed {s : PadSimState} {f : SmtState} (hx : PadInv P κ C s f)
    (hy : PadSynced C s f) {k : List Bool} (hk : PadKey P κ C k s f) :
    padReal P κ C k (s, f) = padEmbed C k (s, f) := by
  have hM := padSlot_eq hx hy hk
  obtain ⟨⟨c1, c2, c3, -, -, -, -, -⟩, -, -⟩ := hx
  obtain ⟨y1, -, y3⟩ := hy
  simp only [padReal, padEmbed]
  generalize padRealKey C k s = K at hM ⊢
  obtain ⟨⟨κa, ⟨am, ar⟩⟩, ⟨κe, ext, key, r0, r1, o0, o1⟩⟩ := s
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;> simp_all

private theorem padEmbed_congr (k : List Bool) (s : PadSimState) {f f' : SmtState}
    (h : (0 : Fin 2) ∉ C → f'.msg = f.msg ∧ f'.live = f.live) :
    padEmbed C k (s, f') = padEmbed C k (s, f) := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp [padEmbed, h0]
  · simp [padEmbed, h0, (h h0).1, (h h0).2]

private theorem padEmbed_clean {s : PadSimState} {f : SmtState} (hx : PadInv P κ C s f)
    (k : List Bool) : (padEmbed C k (s, f)).1.clean P κ = (padEmbed C k (s, f)).1 := by
  obtain ⟨⟨c1, -, -, -, -, -, c7, -⟩, ⟨-, f2, -⟩, -⟩ := hx
  obtain ⟨⟨κa, ⟨am, ar⟩⟩, e⟩ := s
  obtain ⟨κf, fm, fa, fl, fr, fd⟩ := f
  by_cases h0 : (0 : Fin 2) ∈ C <;> cases am <;> cases fm <;>
    simp_all [padEmbed, PadState.clean]

private theorem padRealNet_auth (q : PadNetQ) (pe : PadState × KeState)
    (h : pe.1.clean P κ = pe.1) :
    padRealNet P κ C (.inl q) pe =
      (.inl (authRouted P.ctDom C q pe.1.auth).1,
        ({ pe.1 with auth := (authRouted P.ctDom C q pe.1.auth).2 }, pe.2)) := by
  obtain ⟨p, e⟩ := pe
  have h' : p.clean P κ = p := h
  simp only [padRealNet, h']

private theorem keRouted_padRealKey {s : PadSimState} (hs : PadCopyInv P κ C s) (k : List Bool)
    (b : RoutedNetQ 2 Unit KeBackdoor) :
    keRouted P.keyDom C b { s.ke with key := padRealKey C k s } =
      ((keRouted P.keyDom C b s.ke).1,
        { (keRouted P.keyDom C b s.ke).2 with
          key := padRealKey C k { s with ke := (keRouted P.keyDom C b s.ke).2 } }) := by
  by_cases hC : C = ∅
  · have hext : s.ke.external = false := by
      rw [hs.external]
      simp [hC]
    obtain ⟨k₀, hk₀⟩ := Option.isSome_iff_exists.mp (hs.keyFixed hC)
    subst hC
    rcases b with ⟨i, u⟩ | (_ | i | k₁)
    · simp [keRouted, routedPure, padRealKey]
    · simp [keRouted, routedPure, padRealKey, KeState.backdoor]
    · revert i
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
        simp [keRouted, routedPure, padRealKey, KeState.backdoor, KeState.setOut, hk₀]
    · simp [keRouted, routedPure, padRealKey, KeState.backdoor, hext, hk₀]
  · rw [padRealKey_of_ne hC, padRealKey_of_ne hC]

/-- A network activation of the protocol on a state that holds the simulator's copies is the
simulator's step on the copies. -/
private theorem padRealNet_padEmbed {s : PadSimState} {f : SmtState} (hx : PadInv P κ C s f)
    (k : List Bool) (a : PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor) :
    padRealNet P κ C a (padEmbed C k (s, f)) =
      ((s.stepP P C a).1, padEmbed C k ((s.stepP P C a).2, f)) := by
  rcases a with q | b
  · exact (padRealNet_auth q _ (padEmbed_clean hx k)).trans rfl
  · simp only [padRealNet, padEmbed, PadSimState.stepP, keRouted_padRealKey hx.copy k b]

/-! ### Network activations -/

/-- **A network activation of the simulator.** From a state satisfying the invariant, with a
valid ciphertext `c` when the simulator draws, the next state `(s', f')` satisfies the invariant,
and for every key `k` consistent with the state (and with `c`, when the simulator draws) the
network activation of the protocol from the corresponding state gives the same reply and the
state corresponding to `(s', f')`. Without corruption the word of the channel copy becomes `c`
exactly when the simulator draws, and the message of `fsmt` does not change. -/
theorem padIdealNet_spec (c : List Bool) (a : PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor)
    {s : PadSimState} {f : SmtState} (hx : PadInv P κ C s f)
    (hc : padDraws C (s, f) = true → P.ctDom κ c = true) :
    ∃ s' f', (padIdealNet P κ C c a (s, f)).2 = (s', f') ∧ PadInv P κ C s' f' ∧
      (∀ k, PadKey P κ C k s f →
        (padDraws C (s, f) = true → ∀ m, f.msg = some m → c = P.mask κ k m) →
          padRealNet P κ C a (padReal P κ C k (s, f)) =
            ((padIdealNet P κ C c a (s, f)).1, padReal P κ C k (s', f'))) ∧
      (C = ∅ →
        s'.auth.slot.msg = (if padDraws C (s, f) = true then some c else s.auth.slot.msg) ∧
          f'.msg = f.msg) := by
  obtain ⟨s₂, f₁, hsync, hspec⟩ := padSync_spec c hx hc
  have hm : PadMove P C s₂ (s₂.stepP P C a).2 := s₂.stepP_move a
  obtain ⟨hinv', hsyn', hfr0, -⟩ := padInv_push hspec.inv hspec.synced hm
  have hnet : padIdealNet P κ C c a (s, f) =
      ((s₂.stepP P C a).1, (s₂.stepP P C a).2, padPush P κ C (s₂.stepP P C a).2 f₁) := by
    rw [padIdealNet_eq, hsync]
  refine ⟨_, _, congrArg Prod.snd hnet, hinv', fun k hk hdraw => ?_, fun hC => ?_⟩
  · obtain ⟨hk₂, hreal⟩ := hspec.real k hk hdraw
    have hk' : PadKey P κ C k (s₂.stepP P C a).2 (padPush P κ C (s₂.stepP P C a).2 f₁) := by
      intro hC
      have h0 : (0 : Fin 2) ∉ C := ((finTwo_eq_empty_iff C).mp hC).1
      refine ⟨(hk₂ hC).1, fun c' m' hc' hm' => (hk₂ hC).2 c' m' ?_ ?_⟩
      · rw [← hm.facts.honestWord h0]
        exact hc'
      · rw [← (hfr0 h0).1]
        exact hm'
    have e1 : padReal P κ C k (s, f) = padEmbed C k (s₂, f₁) :=
      hreal.symm.trans (padReal_eq_padEmbed hspec.inv hspec.synced hk₂)
    have e2 : padReal P κ C k
          ((s₂.stepP P C a).2, padPush P κ C (s₂.stepP P C a).2 f₁) =
        padEmbed C k ((s₂.stepP P C a).2, f₁) :=
      (padReal_eq_padEmbed hinv' hsyn' hk').trans (padEmbed_congr k _ hfr0)
    rw [e1, e2, hnet]
    exact padRealNet_padEmbed hspec.inv k a
  · have h0 : (0 : Fin 2) ∉ C := ((finTwo_eq_empty_iff C).mp hC).1
    refine ⟨?_, ?_⟩
    · rw [hm.facts.honestWord h0]
      exact hspec.word hC
    · rw [(hfr0 h0).1]
      exact hspec.msg hC

end Lemmas

end Cslib.Crypto.Protocols.UC
