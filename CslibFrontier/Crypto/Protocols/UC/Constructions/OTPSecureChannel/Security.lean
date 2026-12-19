/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Invariant
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString

/-!
# The one-time-pad channel realizes secure message transmission

This module proves that the protocol `padProtocol` in the `(fke, fauth)`-hybrid model
(`padHybridProtocol P = composeHetFamily (padProtocol P) (padSubProtocols P)`) realizes the
secure message transmission functionality `fsmt`, with the simulator `padSim`, for every set of
corrupted parties.

The proof compares the two executions state by state. A simulation kernel gives, for a state of
the ideal execution, the law of the state of the protocol execution: the key of the key exchange
is drawn from a key law and mapped through `padReal`. Without corruption the key is fresh until
the ciphertext appears, and is determined by the ciphertext and the message from then on; this is
where perfect secrecy of the pad (`PadScheme.secrecy`) enters. Every activation commutes with the
kernel, so `Machine.eval_run_eq_of_kernel` gives equal output laws for every environment
(`eval_exec_pad_eq`). The realization statements follow with error zero, and heterogeneous
multi-session composition (`Realizes.composeHetFamily_trans`) yields modular replacement of `fke`
and `fauth` (`padProtocol_realizes_compose`).

The statements are about this library's execution model and its constructions; they are not
results of the literature. Multi-message, multi-session, and adaptive-corruption secure channels are
tracked in #8377.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_pad_eq`: equal output laws, for every set of corrupted
  parties and every environment.
* `Cslib.Crypto.Protocols.UC.padProtocol_realizes`: `padHybridProtocol P` in the `(fke, fauth)`
  model realizes `fsmt`.
* `Cslib.Crypto.Protocols.UC.padProtocol_realizes_compose`: modular replacement of `fke` and
  `fauth` by arbitrary call-bounded realizations.
* `Cslib.Crypto.Protocols.UC.pad_close`: the same for every adversary, as closeness of runs.
* `Cslib.Crypto.Protocols.UC.xorPad_realizes`: the instance for the XOR pad.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: the framework and the notion of
  realization.
* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002: secure channels from key exchange and authenticated channels.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped Cslib.Crypto.Protocols.UC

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
  have hlink := hx.link
  have hword : ∀ c, s.auth.slot.msg = some c → ∃ m, f.msg = some m := fun c hc =>
    Option.isSome_iff_exists.mp (hx.smt.live (hlink.wordLive h0 (by simp [hc]))).2
  refine ⟨⟨hx.copy, hx.smt.input 0 x, ⟨by grind, fun _ hw => e3 (hlink.wordLive h0 hw),
    fun _ h1 c m k hc hm hk => ?_, by grind, fun h => absurd h h0⟩⟩, fun c hc => ?_⟩
  · obtain ⟨m₀, hm₀⟩ := hword c hc
    have : m₀ = m := by grind
    subst this
    exact hlink.masked h0 h1 c m₀ k hc hm₀ hk
  · obtain ⟨m₀, hm₀⟩ := hword c hc
    grind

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
  subst f1
  cases fm with
  | some m₀ =>
    have hct : ∀ k', K = some k' → P.ctDom κf (P.mask κf k' m₀) = true :=
      fun k' h => P.mask_dom κf k' m₀ (hK1 k' h) (f2 m₀ rfl)
    rcases x with m' | _ <;> cases fl <;> cases fa <;> cases K <;>
      simp_all [PadState.clean, PadState.record, otp_channel_simps, SmtState.input, Option.filter]
  | none =>
    cases fl with
    | true => simp at f3
    | false =>
      rcases x with m' | _
      · by_cases hm : P.msgDom κf m' = true
        · have hct : ∀ k', K = some k' → P.ctDom κf (P.mask κf k' m') = true :=
            fun k' h => P.mask_dom κf k' m' (hK1 k' h) hm
          cases fa <;> cases K <;>
            simp_all [PadState.clean, PadState.record, otp_channel_simps, SmtState.input]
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
      simp_all [PadState.clean, otp_channel_simps]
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
      simp_all [PadState.clean, otp_channel_simps]

private theorem padReal_fst_clean {s : PadSimState} {f : SmtState} (hx : PadInv P κ C s f)
    (k : List Bool) : (padReal P κ C k (s, f)).1.clean P κ = (padReal P κ C k (s, f)).1 := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp [padReal, PadState.clean, h0]
  · cases hm : f.msg with
    | none => simp [padReal, PadState.clean, h0, hm]
    | some m => simp [padReal, PadState.clean, h0, hm, hx.smt.msgDom m hm]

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
    (x : PadSimState × SmtState) : PMF (PadState × PadSubState P κ C) :=
  (padKeyLaw P κ C x).map fun k => padRealPack P κ C (padReal P κ C k x)

section Kernel

variable {P : PadScheme} {κ : ℕ} {C : Finset (Fin 2)}

@[local simp]
private theorem padKeyLaw_of_ne (hC : C ≠ ∅) (s : PadSimState) (f : SmtState) :
    padKeyLaw P κ C (s, f) = PMF.pure [] := by
  simp [padKeyLaw, hC]

@[local simp]
private theorem padKeyLaw_none (hC : C = ∅) {s : PadSimState} (f : SmtState)
    (hw : s.auth.slot.msg = none) : padKeyLaw P κ C (s, f) = (P.keyGen κ).eval := by
  simp [padKeyLaw, hC, hw]

@[local simp]
private theorem padKeyLaw_some_none (hC : C = ∅) {s : PadSimState} {f : SmtState}
    {c : List Bool} (hw : s.auth.slot.msg = some c) (hm : f.msg = none) :
    padKeyLaw P κ C (s, f) = (P.keyGen κ).eval := by
  simp [padKeyLaw, hC, hw, hm]

@[local simp]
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
    | none => simp [hC, h, (hw hC).trans h]
    | some c =>
      cases hf : f.msg <;> simp [hC, h, (hw hC).trans h, hf, (hm hC c h).trans hf]
  · simp [hC]

/-- Every key in the support of `padKeyLaw` is consistent with the state. -/
private theorem padKey_of_mem_support {s : PadSimState} {f : SmtState} (hx : PadInv P κ C s f)
    {k : List Bool} (hk : k ∈ (padKeyLaw P κ C (s, f)).support) : PadKey P κ C k s f := by
  intro hC
  cases hw : s.auth.slot.msg with
  | none =>
    rw [padKeyLaw_none hC f hw] at hk
    exact ⟨P.keyGen_dom κ k hk, by grind⟩
  | some c =>
    cases hm : f.msg with
    | none =>
      rw [padKeyLaw_some_none hC hw hm] at hk
      exact ⟨P.keyGen_dom κ k hk, by grind⟩
    | some m =>
      rw [padKeyLaw_some hC hw hm, PMF.mem_support_pure_iff] at hk
      subst hk
      have hc := hx.copy.wordDom c hw
      have hmd := hx.smt.msgDom m hm
      exact ⟨P.unkey_dom κ c m hc hmd, by grind [P.mask_unkey κ c m hc hmd]⟩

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
    (j : Fin 2) (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) :
    (padKeyLaw P κ C (s, f)).map
        (fun k => ((Sum.inr (Sum.inr ⟨j, (padRealNet P C j a (padReal P κ C k (s, f))).1⟩) :
            PadRealR),
          padRealPack P κ C (padRealNet P C j a (padReal P κ C k (s, f))).2)) =
      (if padDraws C (s, f) = true then P.ctGen κ else pure []).eval.bind fun c =>
        (padKeyLaw P κ C (padIdealNet P κ C c j a (s, f)).2).map fun k =>
          ((Sum.inr (Sum.inr ⟨j, (padIdealNet P κ C c j a (s, f)).1⟩) : PadRealR),
            padRealPack P κ C (padReal P κ C k (padIdealNet P κ C c j a (s, f)).2)) := by
  let wrap (r : RoutedNetR (padSubOut j) (padSubBackR j))
      (st : PadState × AuthState × KeState) : PadRealR × (PadState × PadSubState P κ C) :=
    ((Sum.inr (Sum.inr ⟨j, r⟩) : PadRealR), padRealPack P κ C st)
  let idealImg (kc : List Bool × List Bool) :=
    wrap (padIdealNet P κ C kc.2 j a (s, f)).1
      (padReal P κ C kc.1 (padIdealNet P κ C kc.2 j a (s, f)).2)
  by_cases hd : padDraws C (s, f) = true
  · obtain ⟨hC, hl, hw⟩ := (padDraws_eq_true_iff s f).mp hd
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hx.smt.live hl).2
    have hmd := hx.smt.msgDom m hm
    have e1 : (P.keyGen κ).eval.map (fun k =>
          wrap (padRealNet P C j a (padReal P κ C k (s, f))).1
            (padRealNet P C j a (padReal P κ C k (s, f))).2) =
        ((P.keyGen κ).eval.map fun k => (k, P.mask κ k m)).map idealImg := by
      rw [PMF.map_comp]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk => congrArg PMF.pure ?_
      have hkd := P.keyGen_dom κ k hk
      obtain ⟨s', f', hst, -, heq, -⟩ :=
        padIdealNet_spec (P.mask κ k m) j a hx (fun _ => P.mask_dom κ k m hkd hmd)
      have hkey : PadKey P κ C k s f := fun _ => ⟨hkd, by grind⟩
      dsimp only [idealImg, Function.comp_apply]
      rw [heq k hkey (by grind), hst]
    have e2 : ((P.ctGen κ).eval.bind fun c =>
          (padKeyLaw P κ C (padIdealNet P κ C c j a (s, f)).2).map fun k => idealImg (k, c)) =
        ((P.ctGen κ).eval.map fun c => (P.unkey κ c m, c)).map idealImg := by
      rw [PMF.map_comp]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun c hc => ?_
      obtain ⟨s', f', hst, -, -, hlaw⟩ :=
        padIdealNet_spec c j a hx (fun _ => P.ctGen_dom κ c hc)
      have hw' : s'.auth.slot.msg = some c := by
        rw [(hlaw hC).1]
        simp [hd]
      rw [hst, padKeyLaw_some hC hw' ((hlaw hC).2.trans hm), PMF.pure_map]
      rfl
    simp only [hd, ↓reduceIte, padKeyLaw_none hC f hw]
    exact e1.trans ((congrArg (PMF.map idealImg) (P.secrecy κ m hmd)).trans e2.symm)
  · obtain ⟨s', f', hst, -, heq, hlaw⟩ := padIdealNet_spec [] j a hx (fun h => absurd h hd)
    have hkl : padKeyLaw P κ C (s', f') = padKeyLaw P κ C (s, f) :=
      padKeyLaw_congr (fun hC => by grind [hlaw hC]) (fun hC _ _ => (hlaw hC).2)
    rw [ite_eq_right hd, ProbComp.eval_pure, PMF.pure_bind, hst, hkl]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk => congrArg PMF.pure ?_
    change wrap _ _ = wrap _ _
    rw [heq k (padKey_of_mem_support hx hk) (fun h => absurd h hd)]

private theorem padKernel_step_det (q : (Fin 2 × SmtInput) ⊕ PadRealQ) {s s' : PadSimState}
    {f f' : SmtState} {r : protocolSpec 2 SmtInput (List Bool) PadRealQ PadRealR q}
    (hideal : ((padIdealMachine P P.ctGen κ C).handle q).run (s, f) = pure (r, (s', f')))
    (hreal : ∀ k ∈ (padKeyLaw P κ C (s, f)).support,
      ((padRealMachine P κ C).handle q).run (padRealPack P κ C (padReal P κ C k (s, f))) =
        pure (r, padRealPack P κ C (padReal P κ C k (s', f'))))
    (hlaw : padKeyLaw P κ C (s', f') = padKeyLaw P κ C (s, f)) :
    (padKernel P κ C (s, f)).bind
        (fun s₁ => Machine.closeEval (((padRealMachine P κ C).handle q).run s₁)) =
      (Machine.closeEval (((padIdealMachine P P.ctGen κ C).handle q).run (s, f))).bind
        fun y => (padKernel P κ C y.2).map fun s₁ => (y.1, s₁) :=
  kernel_step_det (padKeyLaw P κ C) (fun k x => padRealPack P κ C (padReal P κ C k x))
    (s, f) (s', f') r _ _ (congrArg Machine.closeEval hideal)
    (fun k hk => congrArg Machine.closeEval (hreal k hk)) hlaw

/-- The kernel equation for every activation of the two execution machines. -/
private theorem padKernel_step (q : (Fin 2 × SmtInput) ⊕ PadRealQ) {s : PadSimState}
    {f : SmtState} (hx : PadInv P κ C s f) :
    (padKernel P κ C (s, f)).bind
        (fun s₁ => Machine.closeEval (((padRealMachine P κ C).handle q).run s₁)) =
      (Machine.closeEval (((padIdealMachine P P.ctGen κ C).handle q).run (s, f))).bind
        fun y => (padKernel P κ C y.2).map fun s₁ => (y.1, s₁) := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | ⟨⟩ | ⟨j, a⟩
  · by_cases hi : i ∈ C
    · exact padKernel_step_det _ (padIdealMachine_handle_inl_of_mem P P.ctGen κ C hi x s f)
        (fun k _ => padRealMachine_handle_inl_of_mem P κ C hi x _) rfl
    · revert i
      refine Fin.forall_fin_two.2 ⟨fun h0 => ?_, fun h1 => ?_⟩
      · exact padKernel_step_det _ (padIdealMachine_handle_inl_of_notMem P P.ctGen κ C h0 x s f)
          (fun k hk => by
            let r := padReal P κ C k (s, f)
            refine (padRealMachine_handle_sender P κ C h0 x r.1 r.2.1 r.2.2).trans ?_
            rw [(smtInput_sender P.msgDom x f).1,
              padReal_sender h0 hx (padKey_of_mem_support hx hk) x])
          (padKeyLaw_congr (fun _ => rfl) fun _ => (padInv_sender h0 hx x).2)
      · exact padKernel_step_det _ (padIdealMachine_handle_inl_of_notMem P P.ctGen κ C h1 x s f)
          (fun k hk => by
            let r := padReal P κ C k (s, f)
            refine (padRealMachine_handle_receiver P κ C h1 x r.1 r.2.1 r.2.2).trans ?_
            rw [padReal_receiver h1 hx (padKey_of_mem_support hx hk) x])
          (padKeyLaw_congr (fun _ => rfl) fun _ _ _ => smtInput_receiver_msg P.msgDom x f)
  · exact padKernel_step_det _ (padIdealMachine_handle_inr_inl P P.ctGen κ C (i, x) s f)
      (fun k _ => padRealMachine_handle_inr_inl P κ C i x _ _) rfl
  · exact padKernel_step_det _ (padIdealMachine_handle_outer P P.ctGen κ C s f)
      (fun k _ => by
        let r := padReal P κ C k (s, f)
        refine (padRealMachine_handle_outer P κ C r.1 r.2.1 r.2.2).trans ?_
        rw [padReal_fst_clean hx k]) rfl
  · exact kernel_step_draw (padKeyLaw P κ C) (fun k x => padRealPack P κ C (padReal P κ C k x))
      (s, f) _
      (fun x => ((Sum.inr (Sum.inr ⟨j, (padRealNet P C j a (x.1, x.2 1, x.2 0)).1⟩) : PadRealR),
        padRealPack P κ C (padRealNet P C j a (x.1, x.2 1, x.2 0)).2))
      _ _
      (fun c => ((Sum.inr (Sum.inr ⟨j, (padIdealNet P κ C c j a (s, f)).1⟩) : PadRealR),
        (padIdealNet P κ C c j a (s, f)).2))
      (padIdealMachine_handle_net P P.ctGen κ C j a s f)
      (fun k _ => congrArg Machine.closeEval (padRealMachine_handle_net P κ C j a
        (padReal P κ C k (s, f)).1 (padReal P κ C k (s, f)).2.1 (padReal P κ C k (s, f)).2.2))
      (padKernel_net hx j a)

private theorem mem_support_closeEval_pure {α : Type}
    {m : ProbOracleComp OracleSpec.empty α} {a y : α} (h : m = pure a)
    (hy : y ∈ (Machine.closeEval m).support) : y = a := by
  subst h
  exact (PMF.mem_support_pure_iff a y).mp hy

/-- Every activation of the ideal execution keeps the invariant. -/
private theorem padInv_keep (q : (Fin 2 × SmtInput) ⊕ PadRealQ) {s : PadSimState}
    {f : SmtState} (hx : PadInv P κ C s f) :
    ∀ y ∈ (Machine.closeEval
      (((padIdealMachine P P.ctGen κ C).handle q).run (s, f))).support,
      PadInv P κ C y.2.1 y.2.2 := by
  intro y hy
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | ⟨⟩ | ⟨j, a⟩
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
  · obtain rfl := mem_support_closeEval_pure
      (padIdealMachine_handle_outer P P.ctGen κ C s f) hy
    exact hx
  · rw [padIdealMachine_handle_net P P.ctGen κ C j a s f] at hy
    obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    obtain ⟨s', f', hst, hinv, -, -⟩ :=
      padIdealNet_spec c j a hx fun hd => P.ctGen_dom κ c (by simpa [hd] using hc)
    change PadInv P κ C (padIdealNet P κ C c j a (s, f)).2.1
      (padIdealNet P κ C c j a (s, f)).2.2
    rw [hst]
    exact hinv

/-- Library infrastructure (no cited result): the ideal machine starts from the initial simulator
state and the empty `fsmt` state. -/
theorem padIdealMachine_init :
    (padIdealMachine P P.ctGen κ C).init.eval =
      PMF.pure (PadSimState.initial κ C, ({ secParam := κ } : SmtState)) := by
  change ProbComp.eval ((pure ({ secParam := κ } : SmtState) : ProbComp SmtState) >>= fun sP =>
    (pure (PadSimState.initial κ C) : ProbComp PadSimState) >>= fun sA => pure (sA, sP)) = _
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]

private theorem padRealMachine_init :
    (padRealMachine P κ C).init.eval =
      ((fke P.keyGen P.keyDom).init κ C).eval.map
        fun e => padRealPack P κ C ({}, { secParam := κ }, e) := by
  change ProbComp.eval
    ((OracleComp.pi fun j : Fin 2 => (padSubProtocols P j κ C).init) >>= fun sP =>
      (pure ({} : PadState) : ProbComp PadState) >>= fun sA => pure (sA, sP)) = _
  let a0 : (padSubProtocols P 1 κ C).State := ({ secParam := κ } : AuthState)
  have h1 : ProbComp.eval (padSubProtocols P 1 κ C).init = PMF.pure a0 := ProbComp.eval_pure a0
  rw [OracleComp.pi_succ, OracleComp.pi_succ, OracleComp.pi_zero]
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, Fin.succ_zero_eq_one, h1,
    PMF.pure_bind, PMF.pure_map, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_)
  exact Prod.ext rfl (funext fun j => by fin_cases j <;> rfl)

private theorem padInv_init : PadInv P κ C (PadSimState.initial κ C) { secParam := κ } := by
  by_cases hC : C = ∅ <;>
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    simp [PadSimState.initial, hC]

private theorem padKernel_init :
    (padRealMachine P κ C).init.eval =
      (padIdealMachine P P.ctGen κ C).init.eval.bind (padKernel P κ C) := by
  rw [padIdealMachine_init, padRealMachine_init]
  refine Eq.trans ?_ (PMF.pure_bind _ _).symm
  rw [padKernel]
  by_cases hC : C = ∅
  · subst hC
    simp only [fke, ↓reduceIte, ProbComp.eval_map, PMF.map_comp, padKeyLaw, padReal,
      PadSimState.initial, Finset.notMem_empty, ne_eq, not_true_eq_false, decide_false,
      padRealKey_empty, Option.isSome_none, Bool.false_eq_true]
    rfl
  · by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
      simp only [fke, hC, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, padKeyLaw_of_ne hC,
        padReal, PadSimState.initial, ne_eq, not_false_eq_true, decide_true, padRealKey_of_ne hC,
        h0, h1, Option.isSome_none, Bool.false_eq_true] <;> rfl

end Kernel

/-- **The one-time-pad channel and its simulation have the same output law.** For every pad,
every set of corrupted parties and every environment, the environment's output has the same law
in the execution of `padHybridProtocol P` (in the `(fke, fauth)`-hybrid model) with the dummy
adversary and in the execution of `fsmt` with the simulator `padSim`. -/
theorem eval_exec_pad_eq (P : PadScheme) (C : Finset (Fin 2))
    (Z : Environment 2 SmtInput (List Bool) PadRealQ PadRealR) (κ : ℕ) (z : List Bool) :
    (exec (padHybridProtocol P) (dummyAdversary 2 _ _) C Z κ z).eval =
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

/-- **The one-time-pad channel realizes secure message transmission in the `(fke, fauth)`-hybrid
model.** -/
theorem padProtocol_realizes (P : PadScheme) (p : Polynomial ℕ)
    (hct : ∀ κ, (P.ctGen κ).IsQueryBounded (p.eval κ)) :
    Realizes (padHybridProtocol P) (fsmt P.msgDom) := by
  have h : EmulatesDummyWithin (padHybridProtocol P)
      (fsmt P.msgDom).toProtocol (p + 6) (fun _ _ => 0) :=
    ⟨padSim P, padSim_polyBounded P p hct, fun C Z pZ _ κ z =>
      le_of_eq ((congrArg
        (fun d => Game.advantage d (exec (fsmt P.msgDom).toProtocol (padSim P) C Z κ z).eval)
        (eval_exec_pad_eq P C Z κ z)).trans (Game.advantage_self _))⟩
  exact h.emulatesWithin.emulates fun _ _ => negligible_zero

/-- Library infrastructure (no cited result): pointwise call budget of the ideal `(fke, fauth)`
subroutine family, `qKey` for session `0` (`fke`) and `0` for session `1` (`fauth`). -/
theorem padSubProtocols_isBounded (P : PadScheme) {κ qKey : ℕ}
    (hkey : (P.keyGen κ).IsQueryBounded qKey) (C : Finset (Fin 2)) (j : Fin 2) :
    (padSubProtocols P j κ C).IsBounded (if j = 0 then qKey else 0) := by
  fin_cases j
  · refine ⟨?_, fun q _ => by rcases q with ⟨i, _⟩ | q <;> exact OracleComp.IsCostBounded.pure _ _⟩
    by_cases hC : C = ∅ <;>
      simp only [padSubProtocols, padSubFuncs, IdealFunctionality.toProtocol, fke, hC, ↓reduceIte]
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr hkey
    · exact OracleComp.IsCostBounded.pure _ _
  · exact ⟨OracleComp.IsCostBounded.pure _ _,
      fun q _ => by rcases q with ⟨i, x⟩ | q <;> exact OracleComp.IsCostBounded.pure _ _⟩

/-- Modular `(fke, fauth)` UC composition step for `padProtocol`: replacing both `fke` (session `0`)
and `fauth` (session `1`) by any call-bounded protocols `π 0` realizing `fke` and `π 1` realizing
`fauth` yields a protocol realizing `fsmt`. -/
theorem padProtocol_realizes_compose (P : PadScheme) {NQ NR : Fin 2 → Type}
    {π : (j : Fin 2) → Protocol 2 (padSubIn j) (padSubOut j) (NQ j) (NR j)}
    {pπ : Fin 2 → Polynomial ℕ} {pKey pCt : Polynomial ℕ}
    (hπ : ∀ j, (π j).PolyBounded (pπ j))
    (hkey : ∀ κ, (P.keyGen κ).IsQueryBounded (pKey.eval κ))
    (hct : ∀ κ, (P.ctGen κ).IsQueryBounded (pCt.eval κ))
    (hReal : ∀ j, Realizes (π j) (padSubFuncs P j)) :
    Realizes (composeHetFamily (padProtocol P) π) (fsmt P.msgDom) := by
  have hF : ∀ j, (padSubFuncs P j).toProtocol.PolyBounded (if j = 0 then pKey else 0) :=
    fun j κ C => by
      simpa only [apply_ite (Polynomial.eval κ), Polynomial.eval_zero] using
        padSubProtocols_isBounded P (hkey κ) C j
  exact Realizes.composeHetFamily_trans (padProtocol_polyBounded P) hπ hF hReal
    (padProtocol_realizes P pCt hct)

/-- **Closeness for every adversary.** For every adversary `A`, every set of corrupted parties
and every environment, the execution of `padHybridProtocol P` with `A` and the execution of `fsmt`
with `compSim (padSim P) A` are close as runs: their output laws are equal at every security
parameter and every input. -/
theorem pad_close (P : PadScheme) {Q R : Type}
    (A : ExecAdversary 2 SmtInput (List Bool) PadHetNetQ PadHetNetR Q R) (C : Finset (Fin 2))
    (Z : Environment 2 SmtInput (List Bool) Q R) :
    Computational.Close
      (exec (padHybridProtocol P) A C Z)
      (exec (fsmt P.msgDom).toProtocol (compSim (padSim P) A) C Z) :=
  Computational.Close.of_eval_eq fun κ z =>
    (congrArg ProbComp.eval (exec_eq_exec_dummy _ A C Z κ z)).trans
      ((eval_exec_pad_eq P C (absorbAdversary C A Z) κ z).trans
        (congrArg ProbComp.eval (exec_compSim _ (padSim P) A C Z κ z)).symm)

/-- **The XOR pad gives a secure channel.** The one-time pad of exclusive or on `κ`-bit words,
`PadScheme.xor`, in the `(fke, fauth)`-hybrid model realizes secure message transmission of
`κ`-bit messages. -/
theorem xorPad_realizes :
    Realizes (padHybridProtocol .xor) (fsmt PadScheme.xor.msgDom) :=
  padProtocol_realizes .xor Polynomial.X fun κ => by
    rw [Polynomial.eval_X]
    change (BitString.sampleList κ).IsQueryBounded κ
    simpa only [Nat.mul_one] using BitString.isCostBounded_sampleList (fun _ => 1) κ

end Cslib.Crypto.Protocols.UC
