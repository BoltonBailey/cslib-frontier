/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Invariant
public import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Bind

/-!
# The one-time-pad channel realizes secure message transmission

This module proves that the protocol `padProtocol` over the ideal key exchange `fke` realizes the
secure message transmission functionality `fsmt`, with the simulator `padSim`, for every set of
corrupted parties.

The proof compares the two executions state by state. A simulation kernel gives, for a state of
the ideal execution, the law of the state of the protocol execution: the key of the key exchange
is drawn from a key law and mapped through `padReal`. Without corruption the key is fresh until
the ciphertext appears, and is determined by the ciphertext and the message from then on; this is
where perfect secrecy of the pad (`PadScheme.secrecy`) enters. Every activation commutes with the
kernel, so `Machine.eval_run_eq_of_kernel` gives equal output laws for every environment
(`eval_exec_pad_eq`). The realization statements follow with error zero.

The statements are about this library's execution model and its constructions; they are not
results of the literature. Replacing `fke` by a computational key exchange is outside this module
(see #6043); multi-message, multi-session, and adaptive-corruption secure channels are tracked in
#8377.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_pad_eq`: equal output laws, for every set of corrupted
  parties and every environment.
* `Cslib.Crypto.Protocols.UC.padProtocol_realizes`: `padProtocol` over `fke` realizes `fsmt`.
* `Cslib.Crypto.Protocols.UC.pad_close`: the same for every adversary, as closeness of runs.
* `Cslib.Crypto.Protocols.UC.xorPad_realizes`: the instance for the XOR pad.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: the framework and the notion of
  realization.
* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002: secure channels from key exchange.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

section Lemmas

variable {P : PadScheme} {κ : ℕ} {C : Finset (Fin 2)}

/-! ### Activations of honest parties -/

private theorem smtInput_sender (dom : ℕ → List Bool → Bool) (x : SmtInput) (f : SmtState) :
    (SmtState.input dom 0 x f).1 = none ∧
      (SmtState.input dom 0 x f).2.armed = f.armed ∧
      (SmtState.input dom 0 x f).2.delivered = f.delivered ∧
      (f.live = true → (SmtState.input dom 0 x f).2.live = true) ∧
      ∀ m, f.msg = some m → (SmtState.input dom 0 x f).2.msg = some m := by
  obtain ⟨κf, fm, fa, fl, fr, fd⟩ := f
  rcases x with m' | _
  · cases fm <;> cases fa <;> by_cases hm : dom κf m' = true <;> simp [SmtState.input, hm]
  · cases fm <;> cases fa <;> simp [SmtState.input]

private theorem smtInput_receiver (dom : ℕ → List Bool → Bool) (x : SmtInput) (f : SmtState) :
    SmtState.input dom 1 x f =
      (if f.delivered = true then f.msg else none, { f with receiverActive := true }) := by
  simp [SmtState.input]

/-- An activation of the honest sender keeps the invariant, and does not change the message
once the channel copy holds a word. -/
private theorem padInv_sender (h0 : (0 : Fin 2) ∉ C) {s : PadSimState} {f : SmtState}
    (hx : PadInv P κ C s f) (x : SmtInput) :
    PadInv P κ C s (SmtState.input P.msgDom 0 x f).2 ∧
      ∀ c, s.auth.slot.msg = some c → (SmtState.input P.msgDom 0 x f).2.msg = f.msg := by
  obtain ⟨-, e1, e2, e3, e4⟩ := smtInput_sender P.msgDom x f
  have hword : ∀ c, s.auth.slot.msg = some c → ∃ m, f.msg = some m := fun c hc =>
    Option.isSome_iff_exists.mp (hx.smt.live (hx.link.wordLive h0 (by simp [hc]))).2
  refine ⟨⟨hx.copy, hx.smt.input 0 x, ⟨fun _ => ?_, fun _ hw => e3 (hx.link.wordLive h0 hw),
    fun _ h1 c m k hc hm hk => ?_, fun h1 => ?_, fun h => absurd h h0⟩⟩, fun c hc => ?_⟩
  · rw [e1]
    exact hx.link.armed h0
  · obtain ⟨m₀, hm₀⟩ := hword c hc
    rw [e4 m₀ hm₀] at hm
    obtain rfl : m₀ = m := Option.some.inj hm
    exact hx.link.masked h0 h1 c m₀ k hc hm₀ hk
  · rw [e2]
    exact hx.link.delivered h1
  · obtain ⟨m₀, hm₀⟩ := hword c hc
    rw [e4 m₀ hm₀, hm₀]

private theorem smtInput_receiver_msg (dom : ℕ → List Bool → Bool) (x : SmtInput)
    (f : SmtState) : (SmtState.input dom 1 x f).2.msg = f.msg :=
  congrArg (fun y => y.2.msg) (smtInput_receiver dom x f)

/-- An activation of the honest receiver keeps the invariant. -/
private theorem padInv_receiver {s : PadSimState} {f : SmtState} (hx : PadInv P κ C s f)
    (x : SmtInput) : PadInv P κ C s (SmtState.input P.msgDom 1 x f).2 := by
  rw [smtInput_receiver]
  exact ⟨hx.copy, ⟨hx.smt.param, hx.smt.msgDom, hx.smt.live⟩,
    ⟨hx.link.armed, hx.link.wordLive, hx.link.masked, hx.link.delivered, hx.link.forged⟩⟩

/-- An activation of an honest party keeps the invariant. -/
private theorem padInv_input {s : PadSimState} {f : SmtState} (hx : PadInv P κ C s f) (i : Fin 2)
    (hi : i ∉ C) (x : SmtInput) : PadInv P κ C s (SmtState.input P.msgDom i x f).2 := by
  revert i
  exact Fin.forall_fin_two.2 ⟨fun h0 => (padInv_sender h0 hx x).1, fun _ => padInv_receiver hx x⟩

/-- **The honest sender.** An activation of the sender in the protocol, from the state that
corresponds to an ideal state, leads to the state that corresponds to the ideal state after the
sender's input to `fsmt`. -/
private theorem padReal_sender (h0 : (0 : Fin 2) ∉ C) {s : PadSimState} {f : SmtState}
    (hx : PadInv P κ C s f) {k : List Bool} (hk : PadKey P κ C k s f) (x : SmtInput) :
    padRealSender P κ x (padReal P κ C k (s, f)) =
      padReal P κ C k (s, (SmtState.input P.msgDom 0 x f).2) := by
  have hK1 : ∀ k', padRealKey C k s = some k' → P.keyDom κ k' = true := padRealKey_dom hx hk
  have hK2 : s.ke.out0 = true → (padRealKey C k s).isSome = true :=
    fun h => padRealKey_isSome hx.copy k (Or.inl h)
  obtain ⟨-, ⟨f1, f2, f3⟩, ⟨l1, -, -, -, -⟩⟩ := hx
  have l1 := l1 h0
  simp only [padReal, padRealSender, h0, ↓reduceIte]
  generalize padRealKey C k s = K at hK1 hK2 ⊢
  obtain ⟨κf, fm, fa, fl, fr, fd⟩ := f
  obtain ⟨⟨κa, ⟨am, ar⟩⟩, ⟨κe, ext, key, r0, r1, o0, o1⟩⟩ := s
  have f1' : κf = κ := f1
  cases fm with
  | some m₀ =>
    have hm₀ := f2 m₀ rfl
    have hct : ∀ k', K = some k' → P.ctDom κ (P.mask κ k' m₀) = true :=
      fun k' h => P.mask_dom κ k' m₀ (hK1 k' h) hm₀
    rcases x with m' | _ <;> cases fl <;> cases fa <;> cases K <;>
      simp_all [PadState.clean, PadState.record, PadState.transmit, KeState.input,
        KeState.setReq, KeState.out, SmtState.input, AuthSlot.submit, Option.filter]
  | none =>
    cases fl with
    | true => simp at f3
    | false =>
      rcases x with m' | _
      · by_cases hm : P.msgDom κ m' = true
        · have hct : ∀ k', K = some k' → P.ctDom κ (P.mask κ k' m') = true :=
            fun k' h => P.mask_dom κ k' m' (hK1 k' h) hm
          cases fa <;> cases K <;>
            simp_all [PadState.clean, PadState.record, PadState.transmit, KeState.input,
              KeState.setReq, KeState.out, SmtState.input, AuthSlot.submit]
        · simp_all [PadState.clean, PadState.record, SmtState.input]
      · simp_all [PadState.clean, PadState.record, SmtState.input]

/-- **The honest receiver.** An activation of the receiver in the protocol, from the state that
corresponds to an ideal state, gives the output of `fsmt` and leads to the state that corresponds
to the ideal state after the receiver's input to `fsmt`. -/
private theorem padReal_receiver (h1 : (1 : Fin 2) ∉ C) {s : PadSimState} {f : SmtState}
    (hx : PadInv P κ C s f) {k : List Bool} (hk : PadKey P κ C k s f) (x : SmtInput) :
    padRealReceiver P κ (padReal P κ C k (s, f)) =
      ((SmtState.input P.msgDom 1 x f).1,
        padReal P κ C k (s, (SmtState.input P.msgDom 1 x f).2)) := by
  rw [smtInput_receiver]
  by_cases h0 : (0 : Fin 2) ∈ C
  · have hC : C ≠ ∅ := Finset.ne_empty_of_mem h0
    obtain ⟨⟨c1, -, -, -, -, -, c7, -⟩, -, ⟨-, -, -, l4, l5⟩⟩ := hx
    have l4 := l4 h1
    obtain ⟨-, -, e3⟩ := l5 h0 h1
    simp only [padReal, padRealReceiver, padRealKey_of_ne hC, h0, h1, ↓reduceIte]
    obtain ⟨κf, fm, fa, fl, fr, fd⟩ := f
    obtain ⟨⟨κa, ⟨am, ar⟩⟩, ⟨κe, ext, key, r0, r1, o0, o1⟩⟩ := s
    cases am <;> cases o1 <;> cases ar <;> cases key <;>
      simp_all [PadState.clean, PadState.output, KeState.input, KeState.setReq, KeState.out,
        AuthSlot.read]
  · have hK1 : ∀ k', padRealKey C k s = some k' → P.keyDom κ k' = true := padRealKey_dom hx hk
    have hK2 : s.ke.out1 = true → (padRealKey C k s).isSome = true :=
      fun h => padRealKey_isSome hx.copy k (Or.inr h)
    obtain ⟨⟨-, -, -, -, -, -, -, c8⟩, ⟨f1, f2, f3⟩, ⟨-, l2, -, l4, -⟩⟩ := hx
    have har : s.auth.slot.released = true → f.live = true := fun h => l2 h0 (c8 h)
    have l4 := l4 h1
    simp only [padReal, padRealReceiver, h0, h1, ↓reduceIte]
    generalize padRealKey C k s = K at hK1 hK2 ⊢
    obtain ⟨κf, fm, fa, fl, fr, fd⟩ := f
    obtain ⟨⟨κa, ⟨am, ar⟩⟩, ⟨κe, ext, key, r0, r1, o0, o1⟩⟩ := s
    have f1' : κf = κ := f1
    have hum : ∀ k' m₀, K = some k' → fm = some m₀ →
        P.unmask κ k' (P.mask κ k' m₀) = m₀ ∧ P.ctDom κ (P.mask κ k' m₀) = true :=
      fun k' m₀ hk' hm₀ => ⟨P.unmask_mask κ k' m₀ (hK1 k' hk') (f2 m₀ hm₀),
        P.mask_dom κ k' m₀ (hK1 k' hk') (f2 m₀ hm₀)⟩
    cases fm <;> cases fl <;> cases K <;> cases o1 <;> cases ar <;>
      simp_all [PadState.clean, PadState.output, KeState.input, KeState.setReq, KeState.out,
        AuthSlot.read]

end Lemmas

/-! ### The kernel -/

/-- The law of the key of the protocol's key exchange given a state of the ideal execution. With
a corrupted party the adversary chooses the key and the law is irrelevant. Without corruption
the key is the one under which the recorded message masks to the word of the channel copy, once
both are there, and a fresh key before that. -/
private noncomputable def padKeyLaw (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2)) :
    PadSimState × SmtState → PMF (List Bool)
  | (s, f) =>
    if C = ∅ then
      match s.auth.slot.msg with
      | some c =>
        match f.msg with
        | some m => PMF.pure (P.unkey κ c m)
        | none => (P.keyGen κ).eval
      | none => (P.keyGen κ).eval
    else PMF.pure []

/-- The kernel of the simulation: the law of the state of the protocol execution given a state
of the ideal execution. It draws the key from `padKeyLaw` and takes the corresponding state
`padReal`. -/
private noncomputable def padKernel (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2))
    (x : PadSimState × SmtState) : PMF (PadState × KeState) :=
  (padKeyLaw P κ C x).map fun k => padReal P κ C k x

section Kernel

variable {P : PadScheme} {κ : ℕ} {C : Finset (Fin 2)}

private theorem padKeyLaw_of_ne (hC : C ≠ ∅) (s : PadSimState) (f : SmtState) :
    padKeyLaw P κ C (s, f) = PMF.pure [] := by
  simp [padKeyLaw, hC]

private theorem padKeyLaw_none (hC : C = ∅) {s : PadSimState} (f : SmtState)
    (hw : s.auth.slot.msg = none) : padKeyLaw P κ C (s, f) = (P.keyGen κ).eval := by
  simp [padKeyLaw, hC, hw]

private theorem padKeyLaw_some_none (hC : C = ∅) {s : PadSimState} {f : SmtState}
    {c : List Bool} (hw : s.auth.slot.msg = some c) (hm : f.msg = none) :
    padKeyLaw P κ C (s, f) = (P.keyGen κ).eval := by
  simp [padKeyLaw, hC, hw, hm]

private theorem padKeyLaw_some (hC : C = ∅) {s : PadSimState} {f : SmtState}
    {c m : List Bool} (hw : s.auth.slot.msg = some c) (hm : f.msg = some m) :
    padKeyLaw P κ C (s, f) = PMF.pure (P.unkey κ c m) := by
  simp [padKeyLaw, hC, hw, hm]

private theorem padKeyLaw_congr {s s' : PadSimState} {f f' : SmtState}
    (hw : C = ∅ → s'.auth.slot.msg = s.auth.slot.msg)
    (hm : C = ∅ → ∀ c, s.auth.slot.msg = some c → f'.msg = f.msg) :
    padKeyLaw P κ C (s', f') = padKeyLaw P κ C (s, f) := by
  by_cases hC : C = ∅
  · cases h : s.auth.slot.msg with
    | none => rw [padKeyLaw_none hC f h, padKeyLaw_none hC f' ((hw hC).trans h)]
    | some c =>
      have h' := (hw hC).trans h
      have hm' := hm hC c h
      cases hf : f.msg with
      | none => rw [padKeyLaw_some_none hC h hf, padKeyLaw_some_none hC h' (hm'.trans hf)]
      | some m => rw [padKeyLaw_some hC h hf, padKeyLaw_some hC h' (hm'.trans hf)]
  · rw [padKeyLaw_of_ne hC, padKeyLaw_of_ne hC]

/-- Every key in the support of `padKeyLaw` is consistent with the state. -/
private theorem padKey_of_mem_support {s : PadSimState} {f : SmtState} (hx : PadInv P κ C s f)
    {k : List Bool} (hk : k ∈ (padKeyLaw P κ C (s, f)).support) : PadKey P κ C k s f := by
  intro hC
  cases hw : s.auth.slot.msg with
  | none =>
    rw [padKeyLaw_none hC f hw] at hk
    exact ⟨P.keyGen_dom κ k hk, fun c m hc _ => by simp at hc⟩
  | some c =>
    cases hm : f.msg with
    | none =>
      rw [padKeyLaw_some_none hC hw hm] at hk
      exact ⟨P.keyGen_dom κ k hk, fun c' m' _ hm' => by simp at hm'⟩
    | some m =>
      rw [padKeyLaw_some hC hw hm] at hk
      have hc := hx.copy.wordDom c hw
      have hmd := hx.smt.msgDom m hm
      obtain rfl : k = P.unkey κ c m := (PMF.mem_support_pure_iff _ _).mp hk
      refine ⟨P.unkey_dom κ c m hc hmd, fun c' m' hc' hm' => ?_⟩
      obtain rfl : c = c' := Option.some.inj hc'
      obtain rfl : m = m' := Option.some.inj hm'
      exact (P.mask_unkey κ c m hc hmd).symm

/-- The kernel equation for an activation that is a function of the state on the protocol side
and deterministic on the ideal side. -/
private theorem kernel_step_det {K S₁ S₂ R : Type} (law : S₂ → PMF K) (img : K → S₂ → S₁)
    (x x' : S₂) (r : R) (act : S₁ → PMF (R × S₁)) (ideal : PMF (R × S₂))
    (hideal : ideal = PMF.pure (r, x'))
    (hact : ∀ k ∈ (law x).support, act (img k x) = PMF.pure (r, img k x'))
    (hlaw : law x' = law x) :
    ((law x).map fun k => img k x).bind act =
      ideal.bind fun y => ((law y.2).map fun k => img k y.2).map fun s₁ => (y.1, s₁) := by
  rw [hideal, PMF.pure_bind]
  change ((law x).map fun k => img k x).bind act =
    ((law x').map fun k => img k x').map fun s₁ => (r, s₁)
  rw [hlaw, PMF.bind_map, PMF.map_comp]
  exact Probability.PMF.bind_congr_on_support _ _ _ hact

/-- The kernel equation for an activation that is a function of the state on the protocol side
and a function of one draw on the ideal side. -/
private theorem kernel_step_draw {K S₁ S₂ R D : Type} (law : S₂ → PMF K) (img : K → S₂ → S₁)
    (x : S₂) (act : S₁ → PMF (R × S₁)) (real : S₁ → R × S₁) (ideal : PMF (R × S₂))
    (draw : PMF D) (next : D → R × S₂) (hideal : ideal = draw.map next)
    (hact : ∀ k ∈ (law x).support, act (img k x) = PMF.pure (real (img k x)))
    (hstep : (law x).map (fun k => real (img k x)) =
      draw.bind fun c => (law (next c).2).map fun k => ((next c).1, img k (next c).2)) :
    ((law x).map fun k => img k x).bind act =
      ideal.bind fun y => ((law y.2).map fun k => img k y.2).map fun s₁ => (y.1, s₁) := by
  rw [hideal, PMF.bind_map, PMF.bind_map]
  refine (Probability.PMF.bind_congr_on_support _ _ _ hact).trans (hstep.trans ?_)
  refine congrArg (PMF.bind draw) (funext fun c => ?_)
  exact (PMF.map_comp (fun k => img k (next c).2) (law (next c).2)
    (fun s₁ => ((next c).1, s₁))).symm

/-- The kernel equation behind a network activation, stated without the machines. -/
private theorem padKernel_net {s : PadSimState} {f : SmtState} (hx : PadInv P κ C s f)
    (a : PadNetQ ⊕ RoutedNetQ 2 Unit KeBackdoor) :
    (padKeyLaw P κ C (s, f)).map
        (fun k => ((Sum.inr (padRealNet P κ C a (padReal P κ C k (s, f))).1 : PadRealR),
          (padRealNet P κ C a (padReal P κ C k (s, f))).2)) =
      (if padDraws C (s, f) = true then P.ctGen κ else pure []).eval.bind fun c =>
        (padKeyLaw P κ C (padIdealNet P κ C c a (s, f)).2).map fun k =>
          ((Sum.inr (padIdealNet P κ C c a (s, f)).1 : PadRealR),
            padReal P κ C k (padIdealNet P κ C c a (s, f)).2) := by
  by_cases hd : padDraws C (s, f) = true
  · have hdr : (if padDraws C (s, f) = true then P.ctGen κ else pure []) = P.ctGen κ := by
      simp [hd]
    obtain ⟨hC, hl, hw⟩ := (padDraws_eq_true_iff s f).mp hd
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hx.smt.live hl).2
    have hmd := hx.smt.msgDom m hm
    have hR : ∀ c ∈ (P.ctGen κ).eval.support,
        ((padKeyLaw P κ C (padIdealNet P κ C c a (s, f)).2).map fun k =>
          ((Sum.inr (padIdealNet P κ C c a (s, f)).1 : PadRealR),
            padReal P κ C k (padIdealNet P κ C c a (s, f)).2)) =
        PMF.pure ((Sum.inr (padIdealNet P κ C c a (s, f)).1 : PadRealR),
          padReal P κ C (P.unkey κ c m) (padIdealNet P κ C c a (s, f)).2) := by
      intro c hc
      obtain ⟨s', f', hst, -, -, hlaw⟩ := padIdealNet_spec c a hx (fun _ => P.ctGen_dom κ c hc)
      have hw' : s'.auth.slot.msg = some c := by
        rw [(hlaw hC).1]
        simp [hd]
      rw [hst, padKeyLaw_some hC hw' ((hlaw hC).2.trans hm), PMF.pure_map]
    have hL : ∀ k ∈ (P.keyGen κ).eval.support,
        ((Sum.inr (padRealNet P κ C a (padReal P κ C k (s, f))).1 : PadRealR),
          (padRealNet P κ C a (padReal P κ C k (s, f))).2) =
        ((Sum.inr (padIdealNet P κ C (P.mask κ k m) a (s, f)).1 : PadRealR),
          padReal P κ C k (padIdealNet P κ C (P.mask κ k m) a (s, f)).2) := by
      intro k hk
      have hkd := P.keyGen_dom κ k hk
      obtain ⟨s', f', hst, -, heq, -⟩ :=
        padIdealNet_spec (P.mask κ k m) a hx (fun _ => P.mask_dom κ k m hkd hmd)
      have hkey : PadKey P κ C k s f :=
        fun _ => ⟨hkd, fun c' m' hc' _ => by simp [hw] at hc'⟩
      rw [heq k hkey (fun _ m' hm' => by rw [Option.some.inj (hm.symm.trans hm')]), hst]
    have e1 : (P.keyGen κ).eval.map
          (fun k => ((Sum.inr (padRealNet P κ C a (padReal P κ C k (s, f))).1 : PadRealR),
            (padRealNet P κ C a (padReal P κ C k (s, f))).2)) =
        ((P.keyGen κ).eval.map fun k => (k, P.mask κ k m)).map
          fun kc : List Bool × List Bool =>
            ((Sum.inr (padIdealNet P κ C kc.2 a (s, f)).1 : PadRealR),
              padReal P κ C kc.1 (padIdealNet P κ C kc.2 a (s, f)).2) := by
      rw [PMF.map_comp]
      exact Probability.PMF.bind_congr_on_support _ _ _
        fun k hk => congrArg PMF.pure (hL k hk)
    have e2 : ((P.ctGen κ).eval.bind fun c =>
          (padKeyLaw P κ C (padIdealNet P κ C c a (s, f)).2).map fun k =>
            ((Sum.inr (padIdealNet P κ C c a (s, f)).1 : PadRealR),
              padReal P κ C k (padIdealNet P κ C c a (s, f)).2)) =
        ((P.ctGen κ).eval.map fun c => (P.unkey κ c m, c)).map
          fun kc : List Bool × List Bool =>
            ((Sum.inr (padIdealNet P κ C kc.2 a (s, f)).1 : PadRealR),
              padReal P κ C kc.1 (padIdealNet P κ C kc.2 a (s, f)).2) := by
      rw [PMF.map_comp]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun c hc => hR c hc
    rw [hdr, padKeyLaw_none hC f hw]
    exact e1.trans ((congrArg (PMF.map _) (P.secrecy κ m hmd)).trans e2.symm)
  · have hdr : (if padDraws C (s, f) = true then P.ctGen κ else pure []) = pure [] := by
      simp [hd]
    obtain ⟨s', f', hst, -, heq, hlaw⟩ := padIdealNet_spec [] a hx (fun h => absurd h hd)
    have hkl : padKeyLaw P κ C (s', f') = padKeyLaw P κ C (s, f) :=
      padKeyLaw_congr
        (fun hC => by
          rw [(hlaw hC).1]
          simp [hd])
        (fun hC _ _ => (hlaw hC).2)
    have hpt : ∀ k ∈ (padKeyLaw P κ C (s, f)).support,
        ((Sum.inr (padRealNet P κ C a (padReal P κ C k (s, f))).1 : PadRealR),
          (padRealNet P κ C a (padReal P κ C k (s, f))).2) =
        ((Sum.inr (padIdealNet P κ C [] a (s, f)).1 : PadRealR), padReal P κ C k (s', f')) := by
      intro k hk
      rw [heq k (padKey_of_mem_support hx hk) (fun h => absurd h hd)]
    rw [hdr, ProbComp.eval_pure, PMF.pure_bind, hst, hkl]
    exact Probability.PMF.bind_congr_on_support _ _ _
      fun k hk => congrArg PMF.pure (hpt k hk)

/-- The kernel equation for every activation of the two execution machines. -/
private theorem padKernel_step (q : (Fin 2 × SmtInput) ⊕ PadRealQ) {s : PadSimState}
    {f : SmtState} (hx : PadInv P κ C s f) :
    (padKernel P κ C (s, f)).bind
        (fun s₁ => Machine.closeEval (((padRealMachine P κ C).handle q).run s₁)) =
      (Machine.closeEval (((padIdealMachine P P.ctGen κ C).handle q).run (s, f))).bind
        fun y => (padKernel P κ C y.2).map fun s₁ => (y.1, s₁) := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | a
  · by_cases hi : i ∈ C
    · exact kernel_step_det (padKeyLaw P κ C) (padReal P κ C) (s, f) (s, f) none _ _
        (congrArg Machine.closeEval (padIdealMachine_handle_inl_of_mem P P.ctGen κ C hi x s f))
        (fun k _ => congrArg Machine.closeEval
          (padRealMachine_handle_inl_of_mem P κ C hi x (padReal P κ C k (s, f)))) rfl
    · revert i
      refine Fin.forall_fin_two.2 ⟨fun h0 => ?_, fun h1 => ?_⟩
      · obtain ⟨-, hmsg⟩ := padInv_sender h0 hx x
        refine kernel_step_det (padKeyLaw P κ C) (padReal P κ C) (s, f)
          (s, (SmtState.input P.msgDom 0 x f).2) (SmtState.input P.msgDom 0 x f).1 _ _
          (congrArg Machine.closeEval
            (padIdealMachine_handle_inl_of_notMem P P.ctGen κ C h0 x s f))
          (fun k hk => ?_) (padKeyLaw_congr (fun _ => rfl) (fun _ => hmsg))
        rw [(smtInput_sender P.msgDom x f).1,
          ← padReal_sender h0 hx (padKey_of_mem_support hx hk) x]
        exact congrArg Machine.closeEval (padRealMachine_handle_sender P κ C h0 x
          (padReal P κ C k (s, f)).1 (padReal P κ C k (s, f)).2)
      · refine kernel_step_det (padKeyLaw P κ C) (padReal P κ C) (s, f)
          (s, (SmtState.input P.msgDom 1 x f).2) (SmtState.input P.msgDom 1 x f).1 _ _
          (congrArg Machine.closeEval
            (padIdealMachine_handle_inl_of_notMem P P.ctGen κ C h1 x s f))
          (fun k hk => ?_)
          (padKeyLaw_congr (fun _ => rfl) (fun _ _ _ => smtInput_receiver_msg P.msgDom x f))
        exact (congrArg Machine.closeEval (padRealMachine_handle_receiver P κ C h1 x
          (padReal P κ C k (s, f)).1 (padReal P κ C k (s, f)).2)).trans
          (congrArg PMF.pure (padReal_receiver h1 hx (padKey_of_mem_support hx hk) x))
  · exact kernel_step_det (padKeyLaw P κ C) (padReal P κ C) (s, f) (s, f)
      (Sum.inl none : PadRealR) _ _
      (congrArg Machine.closeEval (padIdealMachine_handle_inr_inl P P.ctGen κ C (i, x) s f))
      (fun k _ => congrArg Machine.closeEval (padRealMachine_handle_inr_inl P κ C i x
        (padReal P κ C k (s, f)).1 (padReal P κ C k (s, f)).2)) rfl
  · exact kernel_step_draw (padKeyLaw P κ C) (padReal P κ C) (s, f) _
      (fun pe => ((Sum.inr (padRealNet P κ C a pe).1 : PadRealR), (padRealNet P κ C a pe).2))
      _ _
      (fun c => ((Sum.inr (padIdealNet P κ C c a (s, f)).1 : PadRealR),
        (padIdealNet P κ C c a (s, f)).2))
      (padIdealMachine_handle_net P P.ctGen κ C a s f)
      (fun k _ => congrArg Machine.closeEval (padRealMachine_handle_net P κ C a
        (padReal P κ C k (s, f)).1 (padReal P κ C k (s, f)).2))
      (padKernel_net hx a)

private theorem mem_support_closeEval_pure {α : Type}
    {m : ProbOracleComp OracleSpec.empty α} {a y : α} (h : m = pure a)
    (hy : y ∈ (Machine.closeEval m).support) : y = a := by
  subst h
  exact (PMF.mem_support_pure_iff a y).mp hy

private theorem mem_support_of_eq {α : Type} {p q : PMF α} (h : p = q) {y : α}
    (hy : y ∈ p.support) : y ∈ q.support :=
  h ▸ hy

/-- Every activation of the ideal execution keeps the invariant. -/
private theorem padInv_keep (q : (Fin 2 × SmtInput) ⊕ PadRealQ) {s : PadSimState}
    {f : SmtState} (hx : PadInv P κ C s f) :
    ∀ y ∈ (Machine.closeEval
      (((padIdealMachine P P.ctGen κ C).handle q).run (s, f))).support,
      PadInv P κ C y.2.1 y.2.2 := by
  intro y hy
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | a
  · by_cases hi : i ∈ C
    · obtain rfl := mem_support_closeEval_pure
        (padIdealMachine_handle_inl_of_mem P P.ctGen κ C hi x s f) hy
      exact hx
    · obtain rfl := mem_support_closeEval_pure
        (padIdealMachine_handle_inl_of_notMem P P.ctGen κ C hi x s f) hy
      exact padInv_input hx i hi x
  · obtain rfl := mem_support_closeEval_pure
      (padIdealMachine_handle_inr_inl P P.ctGen κ C (i, x) s f) hy
    exact hx
  · obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp
      (mem_support_of_eq (padIdealMachine_handle_net P P.ctGen κ C a s f) hy)
    have hcd : padDraws C (s, f) = true → P.ctDom κ c = true :=
      fun hd => P.ctGen_dom κ c (by simpa [hd] using hc)
    obtain ⟨s', f', hst, hinv, -, -⟩ := padIdealNet_spec c a hx hcd
    change PadInv P κ C (padIdealNet P κ C c a (s, f)).2.1 (padIdealNet P κ C c a (s, f)).2.2
    rw [hst]
    exact hinv

private theorem padIdealMachine_init :
    (padIdealMachine P P.ctGen κ C).init.eval =
      PMF.pure (PadSimState.initial κ C, ({ secParam := κ } : SmtState)) := by
  change ProbComp.eval ((pure ({ secParam := κ } : SmtState) : ProbComp SmtState) >>= fun sP =>
    (pure (PadSimState.initial κ C) : ProbComp PadSimState) >>= fun sA => pure (sA, sP)) = _
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]

private theorem padRealMachine_init :
    (padRealMachine P κ C).init.eval =
      ((fke P.keyGen P.keyDom).init κ C).eval.map
        fun e => (({ auth := { secParam := κ } } : PadState), e) := by
  change ProbComp.eval ((fke P.keyGen P.keyDom).init κ C >>= fun sP =>
    (pure ({ auth := { secParam := κ } } : PadState) : ProbComp PadState) >>= fun sA =>
      pure (sA, sP)) = _
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  rfl

private theorem padInv_init : PadInv P κ C (PadSimState.initial κ C) { secParam := κ } := by
  by_cases hC : C = ∅ <;>
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp [PadSimState.initial, hC]

private theorem padKernel_init :
    (padRealMachine P κ C).init.eval =
      (padIdealMachine P P.ctGen κ C).init.eval.bind (padKernel P κ C) := by
  rw [padIdealMachine_init, padRealMachine_init]
  refine Eq.trans ?_ (PMF.pure_bind _ _).symm
  by_cases hC : C = ∅
  · subst hC
    have hI : ((fke P.keyGen P.keyDom).init κ ∅).eval =
        (P.keyGen κ).eval.map
          fun k => ({ secParam := κ, external := false, key := some k } : KeState) := by
      have h : (fke P.keyGen P.keyDom).init κ ∅ =
          (fun k => ({ secParam := κ, external := false, key := some k } : KeState)) <$>
            P.keyGen κ := by
        simp [fke]
      exact (congrArg ProbComp.eval h).trans (ProbComp.eval_map _ _)
    have hL : padKeyLaw P κ ∅ (PadSimState.initial κ ∅, ({ secParam := κ } : SmtState)) =
        (P.keyGen κ).eval := padKeyLaw_none rfl _ rfl
    have hK : padKernel P κ ∅ (PadSimState.initial κ ∅, ({ secParam := κ } : SmtState)) =
        (P.keyGen κ).eval.map
          fun k => padReal P κ ∅ k (PadSimState.initial κ ∅, ({ secParam := κ } : SmtState)) := by
      rw [padKernel, hL]
    refine Eq.trans ?_ hK.symm
    refine (congrArg (PMF.map fun e => (({ auth := { secParam := κ } } : PadState), e))
      hI).trans ((PMF.map_comp _ _ _).trans ?_)
    refine congrArg (fun g => PMF.map g (P.keyGen κ).eval) (funext fun k => ?_)
    change (({ auth := { secParam := κ } } : PadState),
      ({ secParam := κ, external := false, key := some k } : KeState)) = _
    simp [padReal, padRealKey, PadSimState.initial]
  · have hI : ((fke P.keyGen P.keyDom).init κ C).eval =
        PMF.pure ({ secParam := κ, external := true, key := none } : KeState) := by
      have h : (fke P.keyGen P.keyDom).init κ C =
          pure ({ secParam := κ, external := true, key := none } : KeState) := by
        simp [fke, hC]
      exact (congrArg ProbComp.eval h).trans (ProbComp.eval_pure _)
    have hK : padKernel P κ C (PadSimState.initial κ C, ({ secParam := κ } : SmtState)) =
        PMF.pure (padReal P κ C [] (PadSimState.initial κ C, ({ secParam := κ } : SmtState))) := by
      rw [padKernel, padKeyLaw_of_ne hC, PMF.pure_map]
    refine Eq.trans ?_ hK.symm
    refine (congrArg (PMF.map fun e => (({ auth := { secParam := κ } } : PadState), e))
      hI).trans ((PMF.pure_map _ _).trans (congrArg PMF.pure ?_))
    change (({ auth := { secParam := κ } } : PadState),
      ({ secParam := κ, external := true, key := none } : KeState)) = _
    by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
      simp [padReal, padRealKey, PadSimState.initial, hC, h0, h1]

end Kernel

/-- **The one-time-pad channel and its simulation have the same output law.** For every pad,
every set of corrupted parties and every environment, the environment's output has the same law
in the execution of `padProtocol` over the ideal key exchange `fke` with the dummy adversary and
in the execution of `fsmt` with the simulator `padSim`. Library construction; the statement is
not a result of the literature. -/
theorem eval_exec_pad_eq (P : PadScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SmtInput (List Bool) PadRealQ PadRealR) (κ : ℕ) (z : List Bool) :
    (exec (compose (padProtocol P) (fke P.keyGen P.keyDom).toProtocol) (dummyAdversary 2 _ _) C Z
        κ z).eval =
      (exec (fsmt P.msgDom).toProtocol (padSim P) C Z κ z).eval := by
  rw [exec_dummyAdversary]
  exact Machine.eval_run_eq_of_kernel (padRealMachine P κ C) (padIdealMachine P P.ctGen κ C)
    (fun x => PadInv P κ C x.1 x.2) (padKernel P κ C)
    (fun q _ hx => padKernel_step q hx) (fun q _ hx y hy => padInv_keep q hx y hy)
    padKernel_init
    (fun x hx => by
      rw [padIdealMachine_init] at hx
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hx
      exact padInv_init)
    (Z κ z)

/-- **The one-time-pad channel realizes secure message transmission.** For every pad whose
ciphertext sampler makes polynomially many calls, the protocol `padProtocol` over the ideal key
exchange `fke` realizes `fsmt`: the simulator is `padSim`, and the error is zero by
`eval_exec_pad_eq`. Library construction; the statement is about this library's protocol and
functionalities and is not a result of the literature. -/
theorem padProtocol_realizes (P : PadScheme) (p : Polynomial ℕ)
    (hct : ∀ κ, (P.ctGen κ).IsQueryBounded (p.eval κ)) :
    Realizes (compose (padProtocol P) (fke P.keyGen P.keyDom).toProtocol) (fsmt P.msgDom) := by
  have h : EmulatesDummyWithin (compose (padProtocol P) (fke P.keyGen P.keyDom).toProtocol)
      (fsmt P.msgDom).toProtocol (p + 6) (fun _ _ => 0) :=
    ⟨padSim P, padSim_polyBounded P p hct, fun C Z pZ _ κ z =>
      le_of_eq ((congrArg
        (fun d => Game.advantage d (exec (fsmt P.msgDom).toProtocol (padSim P) C Z κ z).eval)
        (eval_exec_pad_eq P C Z κ z)).trans (Game.advantage_self _))⟩
  exact h.emulatesWithin.emulates fun _ _ => negligible_zero

/-- **Closeness for every adversary.** For every adversary `A`, every set of corrupted parties
and every environment, the execution of `padProtocol` over `fke` with `A` and the execution of
`fsmt` with the simulator `compSim (padSim P) A` are close as runs: their output laws are equal
at every security parameter and every input. No polynomial bound is assumed. -/
theorem pad_close (P : PadScheme) {Q R : Type}
    (A : ExecAdversary 2 SmtInput (List Bool) _ _ Q R) (C : Finset (Fin 2))
    (Z : Environment 2 SmtInput (List Bool) Q R) :
    Computational.Close
      (exec (compose (padProtocol P) (fke P.keyGen P.keyDom).toProtocol) A C Z)
      (exec (fsmt P.msgDom).toProtocol (compSim (padSim P) A) C Z) :=
  Computational.Close.of_eval_eq fun κ z =>
    (congrArg ProbComp.eval (exec_eq_exec_dummy _ A C Z κ z)).trans
      ((eval_exec_pad_eq P C (absorbAdversary C A Z) κ z).trans
        (congrArg ProbComp.eval (exec_compSim _ (padSim P) A C Z κ z)).symm)

/-- Library infrastructure (no cited result): sampling a word of `n` bits makes `n` calls. -/
private theorem isQueryBounded_sampleList (n : ℕ) :
    (BitString.sampleList n).IsQueryBounded n := by
  induction n with
  | zero => exact OracleComp.IsCostBounded.pure _ _
  | succ n ih =>
    have hbit : (ProbComp.uniform Bool).IsQueryBounded 1 :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbComp.isQueryBounded_unifFin _)
    rw [BitString.sampleList, Nat.add_comm n 1]
    exact hbit.bind fun bit => ih.bind fun rest => OracleComp.IsCostBounded.pure _ 0

/-- **The XOR pad gives a secure channel.** The one-time pad of exclusive or on `κ`-bit words,
`PadScheme.xor`, over the ideal key exchange realizes secure message transmission of `κ`-bit
messages. -/
theorem xorPad_realizes :
    Realizes
      (compose (padProtocol .xor) (fke PadScheme.xor.keyGen PadScheme.xor.keyDom).toProtocol)
      (fsmt PadScheme.xor.msgDom) :=
  padProtocol_realizes .xor Polynomial.X fun κ => by
    rw [Polynomial.eval_X]
    exact isQueryBounded_sampleList κ

end Cslib.Crypto.Protocols.UC
