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
`padProtocol` compares: the execution of the `(fke, fauth)`-hybrid protocol `padHybridProtocol`
and the execution of `fsmt` with the simulator `padSim`.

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

open scoped Cslib.Crypto.Protocols.UC

attribute [otp_channel_simps]
  PadSimState.observe PadSimState.needsCt PadSimState.putCt PadSimState.materialise
  PadSimState.stepSubP PadSimState.flush
  padFetchP padDraws padIdealNet padOutput
  keRouted authRouted smtRouted routedPure_inl routedPure_inr
  KeState.input KeState.setReq KeState.out KeState.setOut KeState.backdoor
  AuthState.input AuthState.backdoor AuthSlot.submit AuthSlot.release AuthSlot.read
  SmtState.backdoor

section Definitions

variable (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2))

/-- The invariant of the simulator's copies of the authenticated channel `fauth` and of the key
exchange `fke`. -/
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

scoped grind_pattern PadCopyInv.releasedWord => PadCopyInv P κ C s, s.auth.slot.released
scoped grind_pattern PadLink.armed => PadLink P κ C s f, f.armed
scoped grind_pattern PadLink.wordLive => PadLink P κ C s f, s.auth.slot.msg
scoped grind_pattern PadLink.delivered => PadLink P κ C s f, f.delivered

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
def padReal (k : List Bool) : PadSimState × SmtState → PadState × AuthState × KeState
  | (s, f) =>
    ( { pending := if (0 : Fin 2) ∈ C then none else f.msg
        sent := if (0 : Fin 2) ∈ C then false else f.live },
      { secParam := κ
        slot :=
          if (0 : Fin 2) ∈ C then s.auth.slot
          else
            { msg :=
                if f.live then (padRealKey C k s).bind fun k' => f.msg.map (P.mask κ k')
                else none
              released := s.auth.slot.released } },
      { secParam := κ
        external := decide (C ≠ ∅)
        key := padRealKey C k s
        req0 := if (0 : Fin 2) ∈ C then s.ke.req0 else f.msg.isSome
        req1 := if (1 : Fin 2) ∈ C then s.ke.req1 else f.receiverActive
        out0 := s.ke.out0
        out1 := s.ke.out1 })

/-- The state of the protocol execution whose channel and key exchange are the simulator's
copies, with the key `k` when no party is corrupted. It is `padReal` on synchronised states. -/
private def padEmbed (k : List Bool) : PadSimState × SmtState → PadState × AuthState × KeState
  | (s, f) =>
    ({ pending := if (0 : Fin 2) ∈ C then none else f.msg
       sent := if (0 : Fin 2) ∈ C then false else f.live },
     s.auth,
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

/-- Without corruption, the key of the protocol's key exchange is the kernel key `k`. -/
@[simp, scoped grind =]
theorem padRealKey_empty (k : List Bool) (s : PadSimState) :
    padRealKey ∅ k s = some k := by
  simp [padRealKey]

/-- With a corrupted party, the key of the protocol's key exchange is the key of the
simulator's copy. -/
@[simp, scoped grind =]
theorem padRealKey_of_ne (hC : C ≠ ∅) (k : List Bool) (s : PadSimState) :
    padRealKey C k s = s.ke.key := by
  simp [padRealKey, hC]

private theorem padDraws_iff (s : PadSimState) (f : SmtState) :
    padDraws C (s, f) = true ↔
      (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C ∧ f.live = true ∧ s.auth.slot.msg = none := by
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;> cases hl : f.live <;>
    cases hw : s.auth.slot.msg <;> simp [otp_channel_simps, h0, h1, hl, hw]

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

private theorem PadSimState.stepSubP_move (s : PadSimState) (j : Fin 2)
    (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) : PadMove P C s (s.stepSubP P C j a).2 := by
  have hstay : PadMove P C s s := PadMove.stay
  fin_cases j
  · rcases a with ⟨i, _⟩ | q
    · fin_cases i
      · by_cases h0 : (0 : Fin 2) ∈ C
        · simpa [otp_channel_simps, h0] using PadMove.req0 (P := P) (C := C) (s := s) h0
        · simpa [otp_channel_simps, h0] using hstay
      · by_cases h1 : (1 : Fin 2) ∈ C
        · simpa [otp_channel_simps, h1] using PadMove.req1 (P := P) (C := C) (s := s) h1
        · simpa [otp_channel_simps, h1] using hstay
    · cases q with
      | status => exact hstay
      | deliver i =>
        cases hk : s.ke.key with
        | none => simpa [otp_channel_simps, hk] using hstay
        | some k =>
          fin_cases i
          · simpa [otp_channel_simps, hk] using PadMove.out0 (P := P) (C := C) (s := s) k hk
          · simpa [otp_channel_simps, hk] using PadMove.out1 (P := P) (C := C) (s := s) k hk
      | setKey k =>
        cases hb : (s.ke.external && s.ke.key.isNone && P.keyDom s.ke.secParam k) with
        | false => simpa [otp_channel_simps, -Bool.and_eq_true, hb] using hstay
        | true =>
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hb
          simpa [otp_channel_simps, hb.1.1, hb.1.2, hb.2] using
            PadMove.key (P := P) (C := C) (s := s) k hb.1.1 hb.1.2 hb.2
  · rcases a with ⟨i, x⟩ | q
    · fin_cases i
      · by_cases h0 : (0 : Fin 2) ∈ C <;> cases x
        case pos.send w =>
          cases hb : (s.auth.slot.msg.isNone && P.ctDom s.auth.secParam w) with
          | false => simpa [otp_channel_simps, h0, -Bool.and_eq_true, hb] using hstay
          | true =>
            simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hb
            simpa [otp_channel_simps, h0, hb.1, hb.2] using
              PadMove.submit (P := P) (C := C) (s := s) h0 w hb.2 hb.1
        all_goals simpa [otp_channel_simps, h0] using hstay
      · by_cases h1 : (1 : Fin 2) ∈ C <;> cases x <;> simpa [otp_channel_simps, h1] using hstay
    · cases q with
      | leak => exact hstay
      | release =>
        cases hm : s.auth.slot.msg with
        | none => simpa [otp_channel_simps, hm] using hstay
        | some c =>
          simpa [otp_channel_simps, hm] using PadMove.release (P := P) (C := C) (s := s) c hm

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
  cases h <;> constructor <;> grind

private theorem PadMove.copyInv {s s' : PadSimState} (h : PadMove P C s s')
    (hs : PadCopyInv P κ C s) : PadCopyInv P κ C s' := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hs
  cases h <;> constructor <;> grind

/-! ### The invariant of `fsmt` -/

/-- A party step of the transmission functionality keeps its invariant. -/
theorem PadSmtInv.input {f : SmtState} (hf : PadSmtInv P κ f) (i : Fin 2)
    (x : SmtInput) : PadSmtInv P κ (SmtState.input P.msgDom i x f).2 := by
  obtain ⟨κf, fm, fa, fl, fr, fd⟩ := f
  obtain ⟨h1, h2, h3⟩ := hf
  by_cases hi : i = 0
  · rcases x with m | _
    · cases fm <;> cases fa <;> by_cases hm : P.msgDom κf m = true <;>
        constructor <;> simp_all [SmtState.input]
    · cases fm <;> cases fa <;> constructor <;> simp_all [SmtState.input]
  · constructor <;> simp_all [SmtState.input]

private theorem PadSmtInv.backdoor {f : SmtState} (hf : PadSmtInv P κ f) (q : SmtBackdoor) :
    PadSmtInv P κ (SmtState.backdoor q f).2 := by
  obtain ⟨κf, fm, fa, fl, fr, fd⟩ := f
  obtain ⟨h1, h2, h3⟩ := hf
  cases q <;> cases fl <;> constructor <;> simp_all [SmtState.backdoor]

private theorem PadSmtInv.routed {f : SmtState} (hf : PadSmtInv P κ f) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 SmtInput SmtBackdoor) : PadSmtInv P κ (smtRouted P.msgDom C q f).2 := by
  rcases q with ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · simpa [otp_channel_simps, hi] using hf.input i x
    · simpa [otp_channel_simps, hi] using hf
  · simpa [otp_channel_simps] using hf.backdoor q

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
    cases o0 <;> simp [padPush, otp_channel_simps, h0, h1]
  · refine ⟨fd || (o1 && ar && fl), ?_, fun _ => rfl⟩
    cases o0 <;> cases o1 <;> cases ar <;> cases fl <;>
      simp [padPush, otp_channel_simps, PadSimState.due, h0, h1]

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
  cases fm <;> simp [padPush, otp_channel_simps, SmtState.input, h0, h1, hd, hk, hc, hm]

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
  obtain ⟨hcopy, ⟨f1, f2, f3⟩, hlink⟩ := hx
  obtain ⟨y1, y2, y3⟩ := hy
  refine ⟨⟨by grind, by grind, fun _ h1 c m k hc hm hk => ?_,
    fun h1 => by
      rw [hd h1, hlink.delivered h1]
      grind,
    by grind⟩, ⟨by grind, by grind, by grind⟩, rfl, rfl, rfl⟩
  rw [m6 h0] at hc
  have ho : s.ke.out0 = true := by grind
  obtain ⟨k₀, hk₀⟩ := Option.isSome_iff_exists.mp (hcopy.outKey (Or.inl ho))
  grind [hlink.masked]

/-- A move followed by the closing calls keeps the link, with a corrupted sender and an honest
receiver. -/
private theorem padLink_push_forge (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∉ C)
    {s s' : PadSimState} {f : SmtState} (hx : PadInv P κ C s f) (hy : PadSynced C s f)
    (hm : PadMove P C s s') :
    PadLink P κ C s' (padPush P κ C s' f) ∧ PadSynced C s' (padPush P κ C s' f) := by
  have hc' := hm.copyInv hx.copy
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hm.facts
  obtain ⟨hcopy, hsmt, hlink⟩ := hx
  obtain ⟨e1, e2, e3⟩ := hlink.forged h0 h1
  have hreq1 := hy.req1 h1
  have hm8 := m8 h1
  have hC : C ≠ ∅ := Finset.ne_empty_of_mem h0
  cases hd : s'.due with
  | false =>
    rw [padPush_forge_idle h0 s' f hd]
    refine ⟨⟨by grind, by grind, by grind, by grind, by grind⟩, ⟨by grind, by grind, by grind⟩⟩
  | true =>
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (hc'.outKey (Or.inr (by grind)))
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hc'.releasedWord (by grind))
    have hdom := P.unmask_dom κ k c (hc'.keyDom hC k hk) (hc'.wordDom c hc)
    rw [padPush_forge_due h0 h1 s' hsmt hd hk hc hdom]
    refine ⟨⟨by grind, by grind, by grind, by grind, fun _ _ => ⟨rfl, rfl, ?_⟩⟩,
      ⟨by grind, by grind, by grind⟩⟩
    change some (f.msg.getD (P.unmask κ k c)) = _
    rw [hk, hc]
    cases hmsg : f.msg with
    | none => simp
    | some m =>
      have hfd : f.delivered = true := by grind
      obtain ⟨k₀, hk₀⟩ := Option.isSome_iff_exists.mp (hcopy.outKey (Or.inr (by grind)))
      obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp (hcopy.releasedWord (by grind))
      simp [hfd, hk₀, hc₀, hmsg] at e3
      grind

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
    · exact ⟨⟨hc', hs', by constructor <;> grind⟩, by constructor <;> grind,
        fun h => absurd h0 h, fun h => absurd h1 h⟩
    · obtain ⟨hl, hsy⟩ := padLink_push_forge h0 h1 hx hy hm
      exact ⟨⟨hc', hs', hl⟩, hsy, fun h => absurd h0 h,
        fun _ => by grind [hsy.req1 h1, hy.req1 h1, hm.facts.req1 h1]⟩
  · obtain ⟨hl, hsy, e1, e2, e3⟩ := padLink_push_honest h0 hx hy hm
    exact ⟨⟨hc', hs', hl⟩, hsy, fun _ => ⟨e1, e2⟩, fun _ => e3⟩

/-! ### Synchronisation -/

private theorem PadInv.observe {s : PadSimState} {f : SmtState} (hx : PadInv P κ C s f)
    (st : SmtStatus) : PadInv P κ C (s.observe C st) f :=
  ⟨⟨hx.copy.authParam, hx.copy.keParam, hx.copy.external, hx.copy.keyFixed, hx.copy.keyDom,
      hx.copy.outKey, hx.copy.wordDom, hx.copy.releasedWord⟩, hx.smt,
    ⟨hx.link.armed, hx.link.wordLive, hx.link.masked, hx.link.delivered, hx.link.forged⟩⟩

private theorem PadCopyInv.with_msg {s : PadSimState} (hs : PadCopyInv P κ C s) {c : List Bool}
    (hc : P.ctDom κ c = true) :
    PadCopyInv P κ C
      { s with auth := { s.auth with slot := { s.auth.slot with msg := some c } } } :=
  ⟨hs.authParam, hs.keParam, hs.external, hs.keyFixed, hs.keyDom, hs.outKey,
    fun _ hc' => Option.some.inj hc' ▸ hc, fun _ => rfl⟩

private theorem observe_req0 (h0 : (0 : Fin 2) ∉ C) (s : PadSimState) (f : SmtState) :
    (s.observe C (SmtState.backdoor .status f).1).ke.req0 = f.msg.isSome := by
  simp [otp_channel_simps, h0]

private theorem observe_req1 (h1 : (1 : Fin 2) ∉ C) (s : PadSimState) (f : SmtState) :
    (s.observe C (SmtState.backdoor .status f).1).ke.req1 = f.receiverActive := by
  simp [otp_channel_simps, h1]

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
  simp [otp_channel_simps, hw, hc]

private theorem padSync_idle (c : List Bool) (s : PadSimState) (f : SmtState)
    (h : (0 : Fin 2) ∈ C ∨ f.live = false ∨ ∃ c₀, s.auth.slot.msg = some c₀) :
    padSync P κ C c (s, f) = (s.observe C (SmtState.backdoor .status f).1, f) := by
  rcases h with h | h | ⟨c₀, h⟩ <;> simp [padSync, otp_channel_simps, h]

private theorem padSync_draw (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (c : List Bool)
    (s : PadSimState) (f : SmtState) (hl : f.live = true) (hw : s.auth.slot.msg = none) :
    padSync P κ C c (s, f) =
      ((s.observe C (SmtState.backdoor .status f).1).putCt P κ c, f) := by
  simp [padSync, otp_channel_simps, h0, h1, hl, hw]

private theorem padSync_fetch (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (c : List Bool)
    (s : PadSimState) (f : SmtState) (hl : f.live = true) (hw : s.auth.slot.msg = none)
    {m k : List Bool} (hm : f.msg = some m) (hk : s.ke.key = some k) :
    padSync P κ C c (s, f) =
      ((s.observe C (SmtState.backdoor .status f).1).putCt P κ (P.mask κ k m),
        { f with delivered := true, receiverActive := true }) := by
  simp [padSync, otp_channel_simps, SmtState.input, h0, h1, hl, hw, hm, hk]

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
  refine ⟨hx.observe _, ⟨fun h0 => observe_req0 h0 s f, by grind, fun h1 => observe_req1 h1 s f⟩,
    fun k hk _ => ⟨hk, padReal_observe k s f _⟩, by grind, fun _ => rfl⟩

private theorem padSyncSpec_draw (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {c : List Bool}
    {s : PadSimState} {f : SmtState} (hx : PadInv P κ C s f) (hd : padDraws C (s, f) = true)
    (hl : f.live = true) (hw : s.auth.slot.msg = none) (hc : P.ctDom κ c = true) :
    PadSyncSpec P κ C c s f ((s.observe C (SmtState.backdoor .status f).1).putCt P κ c) f := by
  rw [putCt_of_none (s := s.observe C (SmtState.backdoor .status f).1) hw hc]
  have ho := hx.observe (C := C) (SmtState.backdoor .status f).1
  refine ⟨⟨ho.copy.with_msg hc, hx.smt,
      ⟨hx.link.armed, fun _ _ => hl, fun _ h => absurd h h1, hx.link.delivered,
        fun h => absurd h h0⟩⟩,
    ⟨fun h => observe_req0 h s f, fun _ _ => rfl, fun h => observe_req1 h s f⟩,
    fun k hk hdraw => ⟨fun hC => ⟨(hk hC).1, by grind⟩,
      (padReal_word h0 k _ f (some c)).trans (padReal_observe k s f _)⟩,
    by simp [hd], fun _ => rfl⟩

private theorem padSyncSpec_fetch (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (c : List Bool)
    {s : PadSimState} {f : SmtState} (hx : PadInv P κ C s f) (hl : f.live = true)
    (hw : s.auth.slot.msg = none) :
    ∃ s₂ f₁, padSync P κ C c (s, f) = (s₂, f₁) ∧ PadSyncSpec P κ C c s f s₂ f₁ := by
  have hC : C ≠ ∅ := Finset.ne_empty_of_mem h1
  obtain ⟨ha, hms⟩ := hx.smt.live hl
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hms
  have hlink := hx.link
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (hx.copy.outKey (Or.inl (by grind)))
  have hct := P.mask_dom κ k m (hx.copy.keyDom hC k hk) (hx.smt.msgDom m hm)
  have ho := hx.observe (C := C) (SmtState.backdoor .status f).1
  refine ⟨_, _, padSync_fetch h0 h1 c s f hl hw hm hk, ?_⟩
  rw [putCt_of_none (s := s.observe C (SmtState.backdoor .status f).1) hw hct]
  refine ⟨⟨ho.copy.with_msg hct, ⟨hx.smt.param, hx.smt.msgDom, hx.smt.live⟩,
      ⟨hx.link.armed, fun _ _ => hl, by grind, fun h => absurd h1 h, fun h => absurd h h0⟩⟩,
    ⟨fun h => observe_req0 h s f, fun _ _ => rfl, fun h => absurd h1 h⟩,
    fun k₀ _ _ => ⟨fun h => absurd h hC,
      (padReal_fetch h1 k₀ _ f).trans
        ((padReal_word h0 k₀ _ f _).trans (padReal_observe k₀ s f _))⟩,
    fun h => absurd h hC, fun _ => rfl⟩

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
    cases h0 : decide ((0 : Fin 2) ∈ C)
    · cases hl : f.live with
      | false => exact hidle (Or.inr (Or.inl hl))
      | true =>
        cases hw : s.auth.slot.msg with
        | some c₀ => exact hidle (Or.inr (Or.inr ⟨c₀, hw⟩))
        | none =>
          have h0' : (0 : Fin 2) ∉ C := by grind
          exact padSyncSpec_fetch h0' (by grind [padDraws_iff]) c hx hl hw
    · exact hidle (Or.inl (by grind))

/-! ### The protocol state behind synchronised copies -/

/-- The key of the protocol's key exchange is a valid key, for every key consistent with the
state. -/
theorem padRealKey_dom {s : PadSimState} {f : SmtState} (hx : PadInv P κ C s f)
    {k : List Bool} (hk : PadKey P κ C k s f) (k' : List Bool)
    (h : padRealKey C k s = some k') : P.keyDom κ k' = true := by
  by_cases hC : C = ∅
  · subst hC
    grind [hk rfl]
  · grind [hx.copy.keyDom hC]

/-- The key exchange of the protocol holds a key once the copy has delivered one. -/
theorem padRealKey_isSome {s : PadSimState} (hs : PadCopyInv P κ C s) (k : List Bool)
    (h : s.ke.out0 = true ∨ s.ke.out1 = true) : (padRealKey C k s).isSome = true := by
  by_cases hC : C = ∅
  · subst hC
    simp
  · grind [hs.outKey h]

private theorem padSlot_eq {s : PadSimState} {f : SmtState} (hx : PadInv P κ C s f)
    (hy : PadSynced C s f) {k : List Bool} (hk : PadKey P κ C k s f) (h0 : (0 : Fin 2) ∉ C) :
    s.auth.slot.msg =
      if f.live = true then (padRealKey C k s).bind fun k' => f.msg.map (P.mask κ k')
      else none := by
  have hlink := hx.link
  cases hl : f.live with
  | false => cases hw : s.auth.slot.msg <;> grind
  | true =>
    obtain ⟨ha, hms⟩ := hx.smt.live hl
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hms
    obtain ⟨c, hw⟩ := Option.isSome_iff_exists.mp (hy.word h0 hl)
    by_cases hC : C = ∅
    · subst hC
      simp [hw, hm, (hk rfl).2 c m hw hm]
    · obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp (hx.copy.outKey (Or.inl (by grind)))
      have h1 : (1 : Fin 2) ∈ C := by grind [finTwo_eq_empty_iff]
      simp [hC, hw, hm, hk', hlink.masked h0 h1 c m k' hw hm hk']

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

private theorem keRouted_padRealKey {s : PadSimState} (hs : PadCopyInv P κ C s) (k : List Bool)
    (b : RoutedNetQ 2 Unit KeBackdoor) :
    keRouted P.keyDom C b { s.ke with key := padRealKey C k s } =
      ((keRouted P.keyDom C b s.ke).1,
        { (keRouted P.keyDom C b s.ke).2 with
          key := padRealKey C k { s with ke := (keRouted P.keyDom C b s.ke).2 } }) := by
  by_cases hC : C = ∅
  · have hext : s.ke.external = false := by simp [hs.external, hC]
    obtain ⟨k₀, hk₀⟩ := Option.isSome_iff_exists.mp (hs.keyFixed hC)
    subst hC
    rcases b with ⟨i, _⟩ | (_ | i | k₁)
    · simp [otp_channel_simps]
    · simp [otp_channel_simps]
    · fin_cases i <;> simp [otp_channel_simps, hk₀]
    · simp [otp_channel_simps, hext, hk₀]
  · simp [hC]

private theorem padRealNet_padEmbed {s : PadSimState} {f : SmtState} (hx : PadInv P κ C s f)
    (k : List Bool) (j : Fin 2) (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) :
    padRealNet P C j a (padEmbed C k (s, f)) =
      ((s.stepSubP P C j a).1, padEmbed C k ((s.stepSubP P C j a).2, f)) := by
  fin_cases j
  · simp only [padRealNet, padEmbed, PadSimState.stepSubP, keRouted_padRealKey hx.copy k a]
  · rfl

/-! ### Network activations -/

/-- **A network activation of the simulator.** From a state satisfying the invariant, with a
valid ciphertext `c` when the simulator draws, the next state `(s', f')` satisfies the invariant,
and for every key `k` consistent with the state (and with `c`, when the simulator draws) the
network activation of the protocol from the corresponding state gives the same reply and the
state corresponding to `(s', f')`. Without corruption the word of the channel copy becomes `c`
exactly when the simulator draws, and the message of `fsmt` does not change. -/
theorem padIdealNet_spec (c : List Bool) (j : Fin 2)
    (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j))
    {s : PadSimState} {f : SmtState} (hx : PadInv P κ C s f)
    (hc : padDraws C (s, f) = true → P.ctDom κ c = true) :
    ∃ s' f', (padIdealNet P κ C c j a (s, f)).2 = (s', f') ∧ PadInv P κ C s' f' ∧
      (∀ k, PadKey P κ C k s f →
        (padDraws C (s, f) = true → ∀ m, f.msg = some m → c = P.mask κ k m) →
          padRealNet P C j a (padReal P κ C k (s, f)) =
            ((padIdealNet P κ C c j a (s, f)).1, padReal P κ C k (s', f'))) ∧
      (C = ∅ →
        s'.auth.slot.msg = (if padDraws C (s, f) = true then some c else s.auth.slot.msg) ∧
          f'.msg = f.msg) := by
  obtain ⟨s₂, f₁, hsync, hspec⟩ := padSync_spec c hx hc
  have hm : PadMove P C s₂ (s₂.stepSubP P C j a).2 := s₂.stepSubP_move j a
  obtain ⟨hinv', hsyn', hfr0, -⟩ := padInv_push hspec.inv hspec.synced hm
  have hnet : padIdealNet P κ C c j a (s, f) =
      ((s₂.stepSubP P C j a).1, (s₂.stepSubP P C j a).2,
        padPush P κ C (s₂.stepSubP P C j a).2 f₁) := by
    change (((padSync P κ C c (s, f)).1.stepSubP P C j a).1,
      ((padSync P κ C c (s, f)).1.stepSubP P C j a).2,
      padPush P κ C ((padSync P κ C c (s, f)).1.stepSubP P C j a).2
        (padSync P κ C c (s, f)).2) = _
    rw [hsync]
  refine ⟨_, _, congrArg Prod.snd hnet, hinv', fun k hk hdraw => ?_, fun hC => ?_⟩
  · obtain ⟨hk₂, hreal⟩ := hspec.real k hk hdraw
    have hk' : PadKey P κ C k (s₂.stepSubP P C j a).2
        (padPush P κ C (s₂.stepSubP P C j a).2 f₁) := fun hC => by
      have h0 : (0 : Fin 2) ∉ C := ((finTwo_eq_empty_iff C).mp hC).1
      exact ⟨(hk₂ hC).1, by grind [hk₂ hC, hm.facts.honestWord h0, hfr0 h0]⟩
    have e1 : padReal P κ C k (s, f) = padEmbed C k (s₂, f₁) :=
      hreal.symm.trans (padReal_eq_padEmbed hspec.inv hspec.synced hk₂)
    have e2 : padReal P κ C k
          ((s₂.stepSubP P C j a).2, padPush P κ C (s₂.stepSubP P C j a).2 f₁) =
        padEmbed C k ((s₂.stepSubP P C j a).2, f₁) :=
      (padReal_eq_padEmbed hinv' hsyn' hk').trans (padEmbed_congr k _ hfr0)
    rw [e1, e2, hnet]
    exact padRealNet_padEmbed hspec.inv k j a
  · have h0 : (0 : Fin 2) ∉ C := ((finTwo_eq_empty_iff C).mp hC).1
    exact ⟨by grind [hm.facts.honestWord h0, hspec.word hC],
      by grind [hfr0 h0, hspec.msg hC]⟩

end Lemmas

end Cslib.Crypto.Protocols.UC
