/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases

/-!
# Pre-Padded State Codec and Single-Step Bounds for `sigmaZKSim`

Internal building blocks (`Cslib.Crypto.Protocols.UC.SigmaZKInternal`) for
`CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK/Certificates.lean`: defines the
pre-padded binary `WordCodec` for `SigmaZKSimState`, the polynomial bound record `SimBounds`,
the reflexive-transitive step invariant `SimRel`, and the single-step state/reply bound
`simStep_bounds` shared by `sigmaZKSim_isPPT` and `isPPT_compSim_sigmaZKSim` (#8377 / #5293;
static-corruption, pull-based word model, not Definition 6 of [Canetti2020]).

When `s.simTranscript = none` and `s.fcom = .active e ph`, running `simComp κ x e` may output up
to `padK * |encE e|^ds` bits alongside a term depending only on `κ` and `PPTParam.replyBound`.
Storing `padK * |encE e|^ds` unary padding bits in the unframed tail while `simTranscript = none`
pays that polynomial cost when `e` enters `fcom` and cancels it verbatim when `simTranscript` is
populated, yielding additive encoded-state growth over arbitrary unbounded carriers.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.encRawState`,
  `Cslib.Crypto.Protocols.UC.SigmaZKInternal.encSimState`,
  `Cslib.Crypto.Protocols.UC.SigmaZKInternal.simStateWordCodec`: unpadded and pre-padded binary
  state representations and `WordCodec` for `SigmaZKSimState`.
* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.SimBounds`,
  `Cslib.Crypto.Protocols.UC.SigmaZKInternal.SimRel`: polynomial parameter caps and transitive
  multi-step state relation for `sigmaZKSim`.

## Main results

* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.length_encSimState_of_rel`: additive encoded-state
  growth implied by `SimRel`.
* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.simStep_bounds`: single-step state relation and
  reply-length bound `|reply| ≤ |encSimState nextState|` for every lowered activation of
  `sigmaZKSim`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.SigmaZKInternal

open Cslib.Probability Turing.MultiTapeTM

/-- Real routed network query type of `sigmaZKProtocol`. -/
abbrev SigmaZKRealQ (W X T E Z : Type) : Type :=
  RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z)

/-- Real routed network reply type of `sigmaZKProtocol`. -/
abbrev SigmaZKRealR (X T E Z : Type) : Type :=
  RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)

/-! ### Component encodings and pre-padded state codec -/

/-- Fixed-length (`7`-bit) binary encoding of `CommitmentPhase` in declaration field order
`(opened, recDelivered, openDelivered)`. -/
enc_structure encPhase : CommitmentPhase where
  opened : encBool, recDelivered : encBool, openDelivered : encBool

private def decPhase : Decoder encPhase :=
  (Decoder.pair Decoder.bool (Decoder.pair Decoder.bool Decoder.bool)).map
    (fun (op, rd, od) => ⟨op, rd, od⟩)
    (fun ph => (ph.opened, ph.recDelivered, ph.openDelivered))
    (fun _ => rfl) (fun _ => rfl)

/-- Bijective representation of `ValComState E` as `Option (E × CommitmentPhase)`. -/
@[expose] def fcomEquiv {E : Type} : ValComState E ≃ Option (E × CommitmentPhase) where
  toFun | .idle => none | .active e ph => some (e, ph)
  invFun | none => .idle | some (e, ph) => .active e ph
  left_inv := by rintro (_ | ⟨_, _⟩) <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩) <;> rfl

/-- Binary encoding of `ValComState E` with constant phase overhead. -/
@[expose] def encFcom {E : Type} (encE : E ↪ List Bool) : ValComState E ↪ List Bool :=
  fcomEquiv.toEmbedding.trans (encSilentOption (encProd encE encPhase))

private def decFcom {E : Type} {encE : E ↪ List Bool} (decE : Decoder encE) :
    Decoder (encFcom encE) :=
  (Decoder.option (Decoder.pair decE decPhase)).mapEquiv fcomEquiv

@[local grind =]
private theorem length_encFcom {E : Type} (encE : E ↪ List Bool) (fc : ValComState E) :
    (encFcom encE fc).length = match fc with
      | .idle => 0
      | .active e _ => 2 * (encE e).length + 9 := by
  cases fc with
  | idle => rfl
  | active _ _ => simp [encFcom, fcomEquiv]

/-- Bijective representation of `ZKVerifierState X T E` keeping `e` identically framed in
`committed` and `opened`. -/
@[expose] def verEquiv {X T E : Type} :
    ZKVerifierState X T E ≃ Option (Option X ⊕ (E × Option (X × T))) where
  toFun
    | .idle => none
    | .done ox => some (.inl ox)
    | .committed e => some (.inr (e, none))
    | .opened e x t => some (.inr (e, some (x, t)))
  invFun
    | none => .idle
    | some (.inl ox) => .done ox
    | some (.inr (e, none)) => .committed e
    | some (.inr (e, some (x, t))) => .opened e x t
  left_inv := by rintro (_ | _ | ⟨_, _, _⟩ | _) <;> rfl
  right_inv := by rintro (_ | (_ | ⟨_, _ | ⟨_, _⟩⟩)) <;> rfl

/-- Binary encoding of `ZKVerifierState X T E`. -/
@[expose] def encVer {X T E : Type} (encX : X ↪ List Bool) (encT : T ↪ List Bool)
    (encE : E ↪ List Bool) : ZKVerifierState X T E ↪ List Bool :=
  verEquiv.toEmbedding.trans
    (encSilentOption (encSum (encSilentOption encX)
      (encProd encE (encSilentOption (encProd encX encT)))))

private def decVer {X T E : Type} {encX : X ↪ List Bool} {encT : T ↪ List Bool}
    {encE : E ↪ List Bool} (decX : Decoder encX) (decT : Decoder encT) (decE : Decoder encE) :
    Decoder (encVer encX encT encE) :=
  (Decoder.option (Decoder.sum (Decoder.option decX)
    (Decoder.pair decE (Decoder.option (Decoder.pair decX decT))))).mapEquiv verEquiv

@[local grind =]
private theorem length_encVer {X T E : Type} (encX : X ↪ List Bool) (encT : T ↪ List Bool)
    (encE : E ↪ List Bool) (v : ZKVerifierState X T E) :
    (encVer encX encT encE v).length = match v with
      | .idle => 0
      | .done none => 2
      | .done (some x) => (encX x).length + 3
      | .committed e => 2 * (encE e).length + 3
      | .opened e x t => 2 * (encE e).length + 2 * (encX x).length + (encT t).length + 5 := by
  rcases v with _ | _ | ⟨_, _, _⟩ | (_ | _) <;> simp [encVer, verEquiv]
  omega

/-- Bijective unpadded representation of `SigmaZKSimState`, reordering `respSent` first so
`simTranscript` occupies the unframed tail slot shared with `encSimState`. -/
@[expose] def rawEquiv {X T E Z : Type} :
    SigmaZKSimState X T E Z ≃
      Bool × ValComState E × ZKVerifierState X T E × Option (X × T × Z) where
  toFun s := (s.respSent, s.fcom, s.verifier, s.simTranscript)
  invFun := fun (rs, fc, v, tr) => ⟨fc, v, tr, rs⟩
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

/-- Unpadded binary encoding of `SigmaZKSimState` used during polynomial-time step dispatch.
Fields are ordered `(respSent, fcom, verifier, simTranscript)` rather than declaration order so
that `simTranscript` sits in the unframed tail position matching `encSimState` (allowing reserve
padding and the cached transcript to swap without doubling the length of earlier fields). -/
@[expose] def encRawState {X T E Z : Type} (encX : X ↪ List Bool) (encT : T ↪ List Bool)
    (encE : E ↪ List Bool) (encZ : Z ↪ List Bool) : SigmaZKSimState X T E Z ↪ List Bool :=
  rawEquiv.toEmbedding.trans
    (encProd encBool (encProd (encFcom encE)
      (encProd (encVer encX encT encE) (encSilentOption (encProd encX (encProd encT encZ))))))

/-- Unary reserve padding length attached to an active commitment before `simTranscript` is set. -/
@[expose] def padLen {E : Type} (padK ds : ℕ) (encE : E ↪ List Bool) (e : E) : ℕ :=
  padK * (encE e).length ^ ds

/-- Unframed tail payload: either reserve unary padding (when `simTranscript = none`) or the
cached simulated transcript `(x, t, z)`. -/
@[expose] def stateTail {X T E Z : Type} (padK ds : ℕ) (encE : E ↪ List Bool)
    (s : SigmaZKSimState X T E Z) : ℕ ⊕ (X × T × Z) :=
  match s.simTranscript with
  | some xtz => .inr xtz
  | none => match s.fcom with
    | .idle => .inl 0
    | .active e _ => .inl (padLen padK ds encE e)

/-- Padded tuple encoding underlying `encSimState`. -/
abbrev encPaddedRep {X T E Z : Type} (encX : X ↪ List Bool) (encT : T ↪ List Bool)
    (encE : E ↪ List Bool) (encZ : Z ↪ List Bool) :
    Bool × ValComState E × ZKVerifierState X T E × (ℕ ⊕ (X × T × Z)) ↪ List Bool :=
  encProd encBool (encProd (encFcom encE)
    (encProd (encVer encX encT encE) (encSum encUnary (encProd encX (encProd encT encZ)))))

/-- Total decoder for `encPaddedRep`. -/
def decPaddedRep {X T E Z : Type} {encX : X ↪ List Bool} {encT : T ↪ List Bool}
    {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}
    (decX : Decoder encX) (decT : Decoder encT) (decE : Decoder encE) (decZ : Decoder encZ) :
    Decoder (encPaddedRep encX encT encE encZ) :=
  Decoder.pair Decoder.bool (Decoder.pair (decFcom decE)
    (Decoder.pair (decVer decX decT decE)
      (Decoder.sum Decoder.unary (Decoder.pair decX (Decoder.pair decT decZ)))))

/-- Pre-padded injective binary encoding of `SigmaZKSimState`. -/
@[expose] def encSimState {X T E Z : Type} (padK ds : ℕ) (encX : X ↪ List Bool)
    (encT : T ↪ List Bool) (encE : E ↪ List Bool) (encZ : Z ↪ List Bool) :
    SigmaZKSimState X T E Z ↪ List Bool where
  toFun s := encPaddedRep encX encT encE encZ
    (s.respSent, s.fcom, s.verifier, stateTail padK ds encE s)
  inj' s₁ s₂ h := by
    have hp := (encPaddedRep encX encT encE encZ).injective h
    simp only [Prod.mk.injEq] at hp
    rcases s₁ with ⟨fc₁, _, tr₁, _⟩
    rcases s₂ with ⟨_, _, tr₂, _⟩
    rcases hp with ⟨rfl, rfl, rfl, htl⟩
    congr
    cases fc₁ <;> cases tr₁ <;> cases tr₂ <;>
      simp only [stateTail, reduceCtorEq, Sum.inr.injEq, Option.some.injEq] at htl ⊢ <;> exact htl

/-- Pre-padded `WordCodec` for `SigmaZKSimState`. On off-image words (for example, an active
commitment encoded with an empty unary pad), `enc (decode w)` can be polynomially longer than `w`
because re-encoding restores the `padK * |encE e|^ds` reserve bits; `PPTCertificate.normalize`
requires only polynomial time and `preserve` quantifies over image states. -/
@[expose] def simStateWordCodec {X T E Z : Type} (padK ds : ℕ)
    {encX : X ↪ List Bool} {encT : T ↪ List Bool} {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}
    (decX : Decoder encX) (decT : Decoder encT) (decE : Decoder encE) (decZ : Decoder encZ) :
    WordCodec (SigmaZKSimState X T E Z) where
  enc := encSimState padK ds encX encT encE encZ
  decode w :=
    match (decPaddedRep decX decT decE decZ).decode w with
    | (rs, fc, v, tail) => ⟨fc, v, tail.getRight?, rs⟩
  decode_enc s := by
    have hd : (decPaddedRep decX decT decE decZ).decode
        (encSimState padK ds encX encT encE encZ s) =
        (s.respSent, s.fcom, s.verifier, stateTail padK ds encE s) :=
      (decPaddedRep decX decT decE decZ).decode_enc _
    rw [hd]
    rcases s with ⟨_ | ⟨_, _⟩, _, _ | ⟨_, _, _⟩, _⟩ <;> rfl

@[local grind =]
private theorem length_encSimState {X T E Z : Type} (padK ds : ℕ)
    (encX : X ↪ List Bool) (encT : T ↪ List Bool) (encE : E ↪ List Bool) (encZ : Z ↪ List Bool)
    (s : SigmaZKSimState X T E Z) :
    (encSimState padK ds encX encT encE encZ s).length =
      2 * (encFcom encE s.fcom).length + 2 * (encVer encX encT encE s.verifier).length +
        (match s.simTranscript with
          | some (x, t, z) => 2 * (encX x).length + (encProd encT encZ (t, z)).length + 2
          | none => match s.fcom with
            | .idle => 1
            | .active e _ => padLen padK ds encE e + 1) + 5 := by
  change (encPaddedRep encX encT encE encZ _).length = _
  rcases s with ⟨fc, _, _ | ⟨_, _, _⟩, _⟩
  · cases fc <;> enc_len [encPaddedRep, stateTail]
  · enc_len [encPaddedRep, stateTail]

/-! ### Polynomial bounds and transitive multi-step invariant -/

/-- Query payload predicate bounding only `deliverCommit` and `commit` payloads by `mw`. -/
@[expose] def queryPayloadPred {W X T E Z : Type}
    (encX : X ↪ List Bool) (encT : T ↪ List Bool) (encE : E ↪ List Bool)
    (mw : ℕ) : SigmaZKRealQ W X T E Z → Prop
  | .inr (.inl (.deliverCommit x t)) => (encX x).length ≤ mw ∧ (encT t).length ≤ mw
  | .inr (.inr (.inl (_, .commit e))) => (encE e).length ≤ mw
  | _ => True

section Bounds

variable {W X T E Z : Type}
  {encX : X ↪ List Bool} {encW : W ↪ List Bool} {encT : T ↪ List Bool}
  {encE : E ↪ List Bool} {encZ : Z ↪ List Bool}

/-- Polynomial output-length constants extracted from `sampleChallenge`, `simComp`, and the
ideal backdoor reply decoder. -/
structure SimBounds (cfg : SigmaZKParams W X T E Z) (simComp : ℕ → X → E → ProbComp (T × Z))
    (decX : Decoder encX) (decW : Decoder encW) (encT : T ↪ List Bool) (encE : E ↪ List Bool)
    (encZ : Z ↪ List Bool) : Type where
  /-- Leading coefficient for the challenge output-length polynomial. -/
  cc : ℕ
  /-- Degree for the challenge output-length polynomial. -/
  dc : ℕ
  /-- Every sampled challenge satisfies `|encE e| ≤ cc * (κ + 1) ^ dc`. -/
  hc : ∀ κ e, e ∈ (cfg.sampleChallenge κ).eval.support → (encE e).length ≤ cc * (κ + 1) ^ dc
  /-- Leading coefficient for the HVZK simulator output-length polynomial. -/
  cs : ℕ
  /-- Degree for the HVZK simulator output-length polynomial. -/
  ds : ℕ
  /-- Every simulated `(t, z)` satisfies the polynomial output-length bound in `(κ, x, e)`. -/
  hs : ∀ κ x e tz, tz ∈ (simComp κ x e).eval.support →
    (encProd encT encZ tz).length ≤
      cs * ((encProd encUnary (encProd encX encE) (κ, x, e)).length + 1) ^ ds
  /-- Leading coefficient for the ideal-reply re-encoding length polynomial. -/
  cx : ℕ
  /-- Degree for the ideal-reply re-encoding length polynomial. -/
  dx : ℕ
  /-- Every decoded-and-reencoded ideal reply fits in `cx * (|w| + 1) ^ dx` bits. -/
  hx : ∀ w : List Bool,
    ((zkIdealNetPort decX decW).reply ((zkIdealNetPort decX decW).replyDecoder.decode w)).length ≤
      cx * (w.length + 1) ^ dx

variable {cfg : SigmaZKParams W X T E Z} {simComp : ℕ → X → E → ProbComp (T × Z)}
  {decX : Decoder encX} {decW : Decoder encW}

/-- Padding multiplier `cs * 2 ^ ds`. -/
def SimBounds.padK (B : SimBounds cfg simComp decX decW encT encE encZ) : ℕ := B.cs * 2 ^ B.ds

/-- Challenge encoding length cap at security parameter `κ`. -/
def SimBounds.chCap (B : SimBounds cfg simComp decX decW encT encE encZ) (κ : ℕ) : ℕ :=
  B.cc * (κ + 1) ^ B.dc

/-- Decoded statement encoding length cap at reply bound `b`. -/
def SimBounds.xCap (B : SimBounds cfg simComp decX decW encT encE encZ) (b : ℕ) : ℕ :=
  B.cx * (b + 1) ^ B.dx

/-- `e`-independent term of the `simComp` output-length bound. -/
def SimBounds.simBase (B : SimBounds cfg simComp decX decW encT encE encZ) (κ b : ℕ) : ℕ :=
  B.padK * (2 * κ + 2 * B.xCap b + 3) ^ B.ds

/-- Additive encoded-state growth cap for parameter `p` and query payload cap `mw`. -/
def SimBounds.growth (B : SimBounds cfg simComp decX decW encT encE encZ)
    (p : PPTParam 2) (mw : ℕ) : ℕ :=
  4 * (B.chCap p.secParam + mw) + 18 + 2 * (2 * B.chCap p.secParam + 3 * mw + 5) +
    (2 * B.xCap p.replyBound + B.simBase p.secParam p.replyBound +
      B.padK * (B.chCap p.secParam + mw) ^ B.ds + 2)

private theorem SimBounds.sim_split (B : SimBounds cfg simComp decX decW encT encE encZ)
    {κ b : ℕ} {x : X} (hx : (encX x).length ≤ B.xCap b) (e : E) {tz : T × Z}
    (htz : tz ∈ (simComp κ x e).eval.support) :
    (encProd encT encZ tz).length ≤ B.simBase κ b + padLen B.padK B.ds encE e := by
  have h1 := B.hs κ x e tz htz
  have hlen : (encProd encUnary (encProd encX encE) (κ, x, e)).length + 1 =
      (2 * κ + 2 * (encX x).length + 3) + (encE e).length := by
    enc_len
  rw [hlen] at h1
  have h2 : (2 * κ + 2 * (encX x).length + 3 + (encE e).length) ^ B.ds ≤
      2 ^ B.ds * ((2 * κ + 2 * (encX x).length + 3) ^ B.ds + (encE e).length ^ B.ds) :=
    (add_pow_le (Nat.zero_le _) (Nat.zero_le _) B.ds).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
  have h3 : (2 * κ + 2 * (encX x).length + 3) ^ B.ds ≤ (2 * κ + 2 * B.xCap b + 3) ^ B.ds :=
    Nat.pow_le_pow_left (by omega) B.ds
  calc (encProd encT encZ tz).length
      ≤ B.cs * (2 ^ B.ds * ((2 * κ + 2 * (encX x).length + 3) ^ B.ds + (encE e).length ^ B.ds)) :=
        h1.trans (Nat.mul_le_mul_left _ h2)
    _ = B.padK * (2 * κ + 2 * (encX x).length + 3) ^ B.ds + padLen B.padK B.ds encE e := by
        simp [SimBounds.padK, padLen, mul_add, mul_assoc]
    _ ≤ B.simBase κ b + padLen B.padK B.ds encE e :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ h3) _

/-- `SimBounds.growth` is polynomial-time computable in unary from `fp` and `fmw`. -/
theorem computable_simBounds_growth (B : SimBounds cfg simComp decX decW encT encE encZ)
    {α : Type} {enc : α ↪ List Bool} {fp : α → PPTParam 2} {fmw : α → ℕ}
    (hfp : ComputableInPolyTime fp enc (encPPTParam 2))
    (hfmw : ComputableInPolyTime fmw enc encUnary) :
    ComputableInPolyTime (fun a => B.growth (fp a) (fmw a)) enc encUnary := by
  unfold SimBounds.growth SimBounds.simBase SimBounds.chCap SimBounds.xCap
  fun_prop

/-- Reflexive-transitive write-once relation between pre- and post-states of `sigmaZKSim`. -/
structure SimRel (B : SimBounds cfg simComp decX decW encT encE encZ)
    (p : PPTParam 2) (mw : ℕ) (s0 s : SigmaZKSimState X T E Z) : Prop where
  /-- `fcom` stays equal (up to phase flags) or transitions once from `idle` within `chCap + mw`. -/
  fcom : match s.fcom with
    | .idle => s0.fcom = .idle
    | .active e _ => (∃ ph0, s0.fcom = .active e ph0) ∨
        (s0.fcom = .idle ∧ (encE e).length ≤ B.chCap p.secParam + mw)
  /-- `verifier` advances monotonically with new payloads bounded by `chCap` and `mw`. -/
  ver : match s.verifier with
    | .idle | .done none => True
    | .done (some x) =>
        (∃ e t, s0.verifier = .opened e x t) ∨ s0.verifier = .done (some x) ∨ (encX x).length ≤ mw
    | .committed e => s0.verifier = .committed e ∨ (encE e).length ≤ B.chCap p.secParam
    | .opened e x t => s0.verifier = .opened e x t ∨
        ((s0.verifier = .committed e ∨ (encE e).length ≤ B.chCap p.secParam) ∧
          (encX x).length ≤ mw ∧ (encT t).length ≤ mw)
  /-- `simTranscript` stays unchanged or populates once from `none`, bounded by `simBase + pad`. -/
  simTr : match s.simTranscript with
    | none => s0.simTranscript = none
    | some (x, t, z) => s0.simTranscript = some (x, t, z) ∨
        (s0.simTranscript = none ∧ (encX x).length ≤ B.xCap p.replyBound ∧
          ∃ e ph, s.fcom = .active e ph ∧
            (encProd encT encZ (t, z)).length ≤
              B.simBase p.secParam p.replyBound + padLen B.padK B.ds encE e)

/-- Reflexivity of `SimRel`. -/
theorem SimRel.refl (B : SimBounds cfg simComp decX decW encT encE encZ)
    (p : PPTParam 2) (mw : ℕ) (s : SigmaZKSimState X T E Z) : SimRel B p mw s s where
  fcom := by cases s.fcom with | idle => rfl | active _ ph => exact .inl ⟨ph, rfl⟩
  ver := by rcases s.verifier with _ | _ | ⟨_, _, _⟩ | (_ | _) <;> simp
  simTr := by rcases s.simTranscript with _ | ⟨_, _, _⟩ <;> simp

/-- Transitivity of `SimRel`. -/
theorem SimRel.trans {B : SimBounds cfg simComp decX decW encT encE encZ}
    {p : PPTParam 2} {mw : ℕ} {s0 s1 s2 : SigmaZKSimState X T E Z}
    (h01 : SimRel B p mw s0 s1) (h12 : SimRel B p mw s1 s2) : SimRel B p mw s0 s2 where
  fcom := by
    have hf1 := h01.fcom
    have hf2 := h12.fcom
    cases h2 : s2.fcom <;> rw [h2] at hf2
    · rwa [hf2] at hf1
    · rcases hf2 with ⟨_, h1⟩ | ⟨h1, hle⟩ <;> rw [h1] at hf1
      · exact hf1
      · exact .inr ⟨hf1, hle⟩
  ver := by
    have hv1 := h01.ver
    have hv2 := h12.ver
    rcases h2 : s2.verifier with _ | _ | ⟨_, _, _⟩ | (_ | _) <;> rw [h2] at hv2 <;> try trivial
    · rcases hv2 with h1 | hle
      · rwa [h1] at hv1
      · exact .inr hle
    · rcases hv2 with h1 | ⟨h1 | hle, hx, ht⟩
      · rwa [h1] at hv1
      · rw [h1] at hv1
        exact .inr ⟨hv1, hx, ht⟩
      · exact .inr ⟨.inr hle, hx, ht⟩
    · rcases hv2 with ⟨e, t, h1⟩ | h1 | hle
      · rw [h1] at hv1
        exact hv1.elim (fun h0 => .inl ⟨e, t, h0⟩) fun ⟨_, hx, _⟩ => .inr (.inr hx)
      · rwa [h1] at hv1
      · exact .inr (.inr hle)
  simTr := by
    have ht1 := h01.simTr
    have ht2 := h12.simTr
    rcases h2 : s2.simTranscript with _ | ⟨_, _, _⟩ <;> rw [h2] at ht2
    · rwa [ht2] at ht1
    · rcases ht2 with h1 | ⟨h1, hx, e, ph, hfc, hbd⟩ <;> rw [h1] at ht1
      · rcases ht1 with h0 | ⟨h0, hx, e, ph, hfc1, hbd⟩
        · exact .inl h0
        · have hf2 := h12.fcom
          cases hf : s2.fcom <;> rw [hf] at hf2
          · simp [hfc1] at hf2
          · rcases hf2 with ⟨_, heq⟩ | ⟨heq, _⟩
            · rw [hfc1] at heq
              cases heq
              exact .inr ⟨h0, hx, e, _, rfl, hbd⟩
            · simp [hfc1] at heq
      · exact .inr ⟨ht1, hx, e, ph, hfc, hbd⟩

/-- `SimRel` implies additive growth of the pre-padded encoded state by at most `B.growth p mw`. -/
theorem length_encSimState_of_rel {B : SimBounds cfg simComp decX decW encT encE encZ}
    {p : PPTParam 2} {mw : ℕ} {s0 s : SigmaZKSimState X T E Z} (h : SimRel B p mw s0 s) :
    (encSimState B.padK B.ds encX encT encE encZ s).length ≤
      (encSimState B.padK B.ds encX encT encE encZ s0).length + B.growth p mw := by
  have hfc : (encFcom encE s.fcom).length ≤
      (encFcom encE s0.fcom).length + 2 * (B.chCap p.secParam + mw) + 9 := by
    have hf := h.fcom
    cases hs : s.fcom <;> rw [hs] at hf
    · grind
    · rcases hf with ⟨_, h0⟩ | ⟨h0, hle⟩ <;> grind
  have hv : (encVer encX encT encE s.verifier).length ≤
      (encVer encX encT encE s0.verifier).length + 2 * B.chCap p.secParam + 3 * mw + 5 := by
    have hvr := h.ver
    rcases hs : s.verifier with _ | _ | ⟨_, _, _⟩ | (_ | _) <;> rw [hs] at hvr
    · grind
    · rcases hvr with h0 | hle <;> grind
    · rcases hvr with h0 | ⟨h0 | hle, hx, ht⟩ <;> grind
    · grind
    · rcases hvr with ⟨_, _, h0⟩ | h0 | hx <;> grind
  have hpad {e} (hle : (encE e).length ≤ B.chCap p.secParam + mw) :
      padLen B.padK B.ds encE e ≤ B.padK * (B.chCap p.secParam + mw) ^ B.ds :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)
  have htl : (match s.simTranscript with
        | some (x, t, z) => 2 * (encX x).length + (encProd encT encZ (t, z)).length + 2
        | none => match s.fcom with | .idle => 1 | .active e _ => padLen B.padK B.ds encE e + 1) ≤
      (match s0.simTranscript with
        | some (x, t, z) => 2 * (encX x).length + (encProd encT encZ (t, z)).length + 2
        | none => match s0.fcom with | .idle => 1 | .active e _ => padLen B.padK B.ds encE e + 1) +
        (2 * B.xCap p.replyBound + B.simBase p.secParam p.replyBound +
          B.padK * (B.chCap p.secParam + mw) ^ B.ds + 2) := by
    have ht := h.simTr
    have hf := h.fcom
    rcases hst : s.simTranscript with _ | ⟨_, _, _⟩ <;> rw [hst] at ht
    · rcases hsf : s.fcom with _ | ⟨e, _⟩
      · cases s0.fcom <;> grind
      · rw [hsf] at hf
        rcases hf with ⟨_, h0⟩ | ⟨h0, hle⟩
        · grind
        · have := hpad hle
          grind
    · rcases ht with h0 | ⟨h0, hx, e, _, hsf, hbd⟩
      · grind
      · rw [hsf] at hf
        rcases hf with ⟨_, hfc0⟩ | ⟨hfc0, hle⟩
        · grind
        · have := hpad hle
          grind
  unfold SimBounds.growth
  grind

private theorem length_encSimState_ge_six (padK ds : ℕ)
    (encX : X ↪ List Bool) (encT : T ↪ List Bool) (encE : E ↪ List Bool) (encZ : Z ↪ List Bool)
    (s : SigmaZKSimState X T E Z) :
    6 ≤ (encSimState padK ds encX encT encE encZ s).length := by
  rcases s.simTranscript with _ | ⟨_, _, _⟩
  · cases s.fcom <;> grind
  · grind

local grind_pattern length_encSimState_ge_six => (encSimState padK ds encX encT encE encZ s).length

private theorem simEnsureTranscript_rel (B : SimBounds cfg simComp decX decW encT encE encZ)
    (p : PPTParam 2) (mw : ℕ) (s : SigmaZKSimState X T E Z)
    {ms : Option (X × T) × SigmaZKSimState X T E Z}
    (hms : ms ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW)) p.replyBound
        (simEnsureTranscript (W := W) simComp p.secParam s))) :
    SimRel B p mw s ms.2 ∧ ms.2.verifier = s.verifier ∧
      (∀ x t, ms.1 = some (x, t) → ∃ z, ms.2.simTranscript = some (x, t, z)) := by
  have hnoop : SimRel B p mw s s ∧ s.verifier = s.verifier ∧
      (∀ x t, (none : Option (X × T)) = some (x, t) → ∃ z, s.simTranscript = some (x, t, z)) :=
    ⟨SimRel.refl B p mw s, rfl, fun _ _ h => by cases h⟩
  dsimp only [simEnsureTranscript] at hms
  cases htr : s.simTranscript with
  | some xtz =>
    rcases xtz with ⟨_, _, z⟩
    supp_cases hms [htr, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
    exact ⟨SimRel.refl B p mw s, rfl, fun _ _ h => by cases h; exact ⟨z, htr⟩⟩
  | none =>
    rw [htr] at hms
    cases hfc : s.fcom with
    | idle =>
      supp_cases hms [hfc, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
      exact hnoop
    | active e ph =>
      simp only [hfc] at hms
      split_ifs at hms with hrd
      · supp_cases hms [pollFzkMembership, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_query, WordInterface.lowerQuery, WordInterface.net]
          with ⟨ox, ⟨r, ⟨_, ⟨u, -, rfl⟩, rfl⟩, hox'⟩, hcont⟩
        rcases hr' : (zkIdealNetPort decX decW).replyDecoder.decode (List.take p.replyBound u)
          with _ | (_ | x)
        case inr.some =>
          supp_cases hox' [hr', ProbOracleComp.simulate_pure]
          supp_cases hcont [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
            ProbOracleComp.simulate_pure, ProbOracleComp.support_sample] with ⟨tz, htz', rfl⟩
          have hx : (encX x).length ≤ B.xCap p.replyBound := by
            have h1 := length_encX_le_zkIdealNetPort_reply decX decW x
            have h2 := B.hx (List.take p.replyBound u)
            rw [hr'] at h2
            have h3 : (List.take p.replyBound u).length ≤ p.replyBound := List.length_take_le _ _
            exact h1.trans (h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
          refine ⟨⟨by rw [hfc]; exact .inl ⟨ph, rfl⟩, (SimRel.refl B p mw s).ver,
            .inr ⟨htr, hx, e, ph, rfl, B.sim_split hx e htz'⟩⟩, rfl,
            fun _ _ h => by cases h; exact ⟨tz.2, rfl⟩⟩
        all_goals
          supp_cases hox' [hr', ProbOracleComp.simulate_pure]
          supp_cases hcont [ProbOracleComp.simulate_pure]
          exact hnoop
      · supp_cases hms [ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
        exact hnoop

private theorem simEnsureResp_rel (B : SimBounds cfg simComp decX decW encT encE encZ)
    (p : PPTParam 2) (mw : ℕ) (s : SigmaZKSimState X T E Z) :
    SimRel B p mw s (simEnsureResp s).2 ∧ (simEnsureResp s).2.verifier = s.verifier ∧
      (∀ z, (simEnsureResp s).1 = some z →
        ∃ x t, (simEnsureResp s).2.simTranscript = some (x, t, z)) := by
  dsimp only [simEnsureResp]
  split_ifs
  · refine ⟨SimRel.refl B p mw s, rfl, fun z hz => ?_⟩
    rcases htr : s.simTranscript with _ | ⟨x, t, _⟩ <;> rw [htr] at hz
    · cases hz
    · cases hz
      exact ⟨x, t, rfl⟩
  · rcases htr : s.simTranscript with _ | ⟨x, t, _⟩
    · exact ⟨SimRel.refl B p mw s, rfl, fun _ h => by cases h⟩
    · rcases hfc : s.fcom with _ | ⟨_, ph⟩
      · exact ⟨SimRel.refl B p mw s, rfl, fun _ h => by cases h⟩
      · dsimp only
        split_ifs
        · exact ⟨⟨by rw [hfc]; exact .inl ⟨ph, rfl⟩, (SimRel.refl B p mw s).ver,
            by rw [htr]; exact .inl rfl⟩, rfl, fun _ h => by cases h; exact ⟨x, t, rfl⟩⟩
        · exact ⟨SimRel.refl B p mw s, rfl, fun _ h => by cases h⟩

private theorem simStep_valCom_bounds (decT : Decoder encT) (decE : Decoder encE)
    (decZ : Decoder encZ) (B : SimBounds cfg simComp decX decW encT encE encZ)
    (p : PPTParam 2) (mw : ℕ) (rq : RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
    (hreq : queryPayloadPred (W := W) (Z := Z) encX encT encE mw (.inr (.inr rq)))
    (s : SigmaZKSimState X T E Z) :
    let res := ValComState.stepRouted 1 p.corrupted rq s.fcom
    SimRel B p mw s { s with fcom := res.2 } ∧
      ((sigmaZKRealNetPort decX decW decT decE decZ).reply (.inr (.inr res.1))).length ≤
        (encSimState B.padK B.ds encX encT encE encZ { s with fcom := res.2 }).length := by
  dsimp only
  refine ⟨⟨?_, (SimRel.refl B p mw s).ver, ?_⟩, ?_⟩
  · rcases rq with ⟨_, cx⟩ | bq <;> dsimp only [ValComState.stepRouted]
    · split_ifs
      · rcases cx with _ | _ | _ <;> dsimp only [ValComState.stepInput] <;> split_ifs <;>
          rcases s.fcom with _ | ⟨_, _⟩ <;> simp [ValComState.committed, ValComState.applyOpen]
        dsimp [queryPayloadPred] at hreq
        omega
      · exact (SimRel.refl B p mw s).fcom
    · rcases bq with _ | _ | _ <;> rcases s.fcom with _ | ⟨_, _⟩ <;>
        dsimp only [ValComState.stepBackdoor, ValComState.applyDeliverCommit,
          ValComState.applyDeliverOpen] <;>
        (try split_ifs) <;> simp
  · rcases s.simTranscript with _ | ⟨_, _, _⟩ <;> simp
  · have hrep (r : RoutedNetR (ValComOutput E) (Option (ValComOutput E))) :
        ((sigmaZKRealNetPort decX decW decT decE decZ).reply (.inr (.inr r))).length =
          r.elim (fun o => ((valComBackPort decE).reply o).length + 3)
            (fun o => ((valComBackPort decE).reply o).length + 3) := by
      cases r <;> rfl
    rw [hrep]
    rcases rq with ⟨_, cx⟩ | bq <;> dsimp only [ValComState.stepRouted]
    · split_ifs
      · rcases cx with _ | _ | _ <;> dsimp only [ValComState.stepInput] <;> split_ifs <;>
          rcases hfc : s.fcom with _ | ⟨_, _⟩ <;>
          dsimp only [ValComState.receiverView] <;> (try split_ifs) <;>
          simp only [Sum.elim_inl, length_valComBackPort_reply] <;> grind
      · simp only [Sum.elim_inl, length_valComBackPort_reply]
        grind
    · rcases bq with _ | _ | _ <;> rcases hfc : s.fcom with _ | ⟨_, _⟩ <;>
        dsimp only [ValComState.stepBackdoor, ValComState.backdoorView,
          ValComState.applyDeliverCommit, ValComState.applyDeliverOpen] <;>
        (try split_ifs) <;> simp only [Sum.elim_inr, length_valComBackPort_reply] <;> grind

private theorem simStep_deliverCommit_rel [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (B : SimBounds cfg simComp decX decW encT encE encZ) (p : PPTParam 2) (mw : ℕ)
    (x : X) (t : T) (hx : (encX x).length ≤ mw) (ht : (encT t).length ≤ mw)
    (s : SigmaZKSimState X T E Z) (y : SigmaZKRealR X T E Z × SigmaZKSimState X T E Z)
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW)) p.replyBound
        (((sigmaZKSim cfg simComp p.secParam p.corrupted).handle
          (.inr (.inl (.deliverCommit x t)))).run s))) :
    SimRel B p mw s y.2 ∧ y.1 = .inr (.inl .ack) := by
  supp_cases hy [sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
    apply_ite (ProbOracleComp.simulate _), ProbOracleComp.simulate_pure] with ⟨-, rfl⟩ | ⟨-, hy⟩
  · exact ⟨SimRel.refl B p mw s, rfl⟩
  · cases hv : s.verifier <;> rw [hv] at hy <;> dsimp only at hy
    case committed e =>
      by_cases h0 : (0 : Fin 2) ∈ p.corrupted
      · supp_cases hy [h0, ProbOracleComp.simulate_pure]
        refine ⟨⟨?_, .inr ⟨.inl hv, hx, ht⟩, ?_⟩, rfl⟩
        · cases s.fcom <;> simp [ValComState.applyOpen]
        · rcases s.simTranscript with _ | ⟨_, _, _⟩ <;> simp
      · supp_cases hy [h0, ProbOracleComp.simulate_bind] with ⟨ms, hms, hfin⟩
        obtain ⟨hrel, hver, _⟩ := simEnsureTranscript_rel B p mw s hms
        split_ifs at hfin <;> supp_cases hfin [ProbOracleComp.simulate_pure]
        · refine ⟨hrel.trans ⟨?_, .inr ⟨.inl (hver.trans hv), hx, ht⟩, ?_⟩, rfl⟩
          · cases ms.2.fcom <;> simp [ValComState.applyOpen]
          · rcases ms.2.simTranscript with _ | ⟨_, _, _⟩ <;> simp
        · exact ⟨hrel, rfl⟩
    all_goals
      supp_cases hy [ProbOracleComp.simulate_pure]
      exact ⟨SimRel.refl B p mw s, rfl⟩

private theorem simStep_deliverResp_rel [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (B : SimBounds cfg simComp decX decW encT encE encZ) (p : PPTParam 2) (mw : ℕ)
    (z : Z) (s : SigmaZKSimState X T E Z) (y : SigmaZKRealR X T E Z × SigmaZKSimState X T E Z)
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW)) p.replyBound
        (((sigmaZKSim cfg simComp p.secParam p.corrupted).handle
          (.inr (.inl (.deliverResp z)))).run s))) :
    SimRel B p mw s y.2 ∧ y.1 = .inr (.inl .ack) := by
  obtain ⟨hrRel, hrVer, _⟩ := simEnsureResp_rel B p mw s
  supp_cases hy [sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
    apply_ite (ProbOracleComp.simulate _), ProbOracleComp.simulate_pure] with ⟨-, rfl⟩ | ⟨-, hy⟩
  · exact ⟨SimRel.refl B p mw s, rfl⟩
  · cases hv : s.verifier <;> rw [hv] at hy <;> dsimp only at hy
    case opened e x t =>
      by_cases h0 : (0 : Fin 2) ∈ p.corrupted <;> simp only [h0, ↓reduceIte] at hy
      · split_ifs at hy
        · supp_cases hy [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure]
          exact ⟨⟨(SimRel.refl B p mw s).fcom, .inl ⟨e, t, hv⟩,
            (SimRel.refl B p mw s).simTr⟩, rfl⟩
        · supp_cases hy [ProbOracleComp.simulate_pure]
          exact ⟨⟨(SimRel.refl B p mw s).fcom, trivial, (SimRel.refl B p mw s).simTr⟩, rfl⟩
      · split_ifs at hy
        · supp_cases hy [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure]
          exact ⟨hrRel.trans ⟨(SimRel.refl B p mw _).fcom, .inl ⟨e, t, hrVer.trans hv⟩,
            (SimRel.refl B p mw _).simTr⟩, rfl⟩
        · supp_cases hy [ProbOracleComp.simulate_pure]
          exact ⟨hrRel.trans ⟨(SimRel.refl B p mw _).fcom, trivial,
            (SimRel.refl B p mw _).simTr⟩, rfl⟩
        · supp_cases hy [ProbOracleComp.simulate_pure]
          exact ⟨hrRel, rfl⟩
    all_goals
      supp_cases hy [ProbOracleComp.simulate_pure]
      exact ⟨SimRel.refl B p mw s, rfl⟩

private theorem simStep_initChallenge_rel [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (B : SimBounds cfg simComp decX decW encT encE encZ) (p : PPTParam 2) (mw : ℕ)
    (s : SigmaZKSimState X T E Z) (y : SigmaZKRealR X T E Z × SigmaZKSimState X T E Z)
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW)) p.replyBound
        (((sigmaZKSim cfg simComp p.secParam p.corrupted).handle (.inr (.inl .initChallenge))).run
          s))) :
    SimRel B p mw s y.2 ∧ y.1 = .inr (.inl .ack) := by
  supp_cases hy [sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
    apply_ite (ProbOracleComp.simulate _), ProbOracleComp.simulate_pure] with ⟨-, rfl⟩ | ⟨-, hy⟩
  · exact ⟨SimRel.refl B p mw s, rfl⟩
  · cases hv : s.verifier with
    | idle =>
      supp_cases hy [hv, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
        ProbOracleComp.simulate_pure, ProbOracleComp.support_sample] with ⟨e, he, rfl⟩
      have he' := B.hc p.secParam e he
      exact ⟨⟨s.fcom.casesOn (.inr ⟨rfl, he'.trans (Nat.le_add_right _ _)⟩)
        (fun _ ph0 => .inl ⟨ph0, rfl⟩),
        .inr he', by rcases s.simTranscript with _ | ⟨_, _, _⟩ <;> simp⟩, rfl⟩
    | _ =>
      supp_cases hy [hv, ProbOracleComp.simulate_pure]
      exact ⟨SimRel.refl B p mw s, rfl⟩

/-- Single-step invariant and reply-length bound (`|reply| ≤ |encSimState nextState|`) for every
lowered activation of `sigmaZKSim`. -/
theorem simStep_bounds [DecidableEq X] [DecidableEq T] [DecidableEq Z]
    (decT : Decoder encT) (decE : Decoder encE) (decZ : Decoder encZ)
    (B : SimBounds cfg simComp decX decW encT encE encZ) (p : PPTParam 2) (mw : ℕ)
    (q : SigmaZKRealQ W X T E Z) (hreq : queryPayloadPred encX encT encE mw q)
    (s : SigmaZKSimState X T E Z) (y : SigmaZKRealR X T E Z × SigmaZKSimState X T E Z)
    (hy : y ∈ OracleComp.support
      (ProbOracleComp.lowerWith (WordInterface.net (zkIdealNetPort decX decW)) p.replyBound
        (((sigmaZKSim cfg simComp p.secParam p.corrupted).handle q).run s))) :
    SimRel B p mw s y.2 ∧
      ((sigmaZKRealNetPort decX decW decT decE decZ).reply y.1).length ≤
        (encSimState B.padK B.ds encX encT encE encZ y.2).length := by
  have hsmall {r : SigmaZKRealR X T E Z}
      (hr : ((sigmaZKRealNetPort decX decW decT decE decZ).reply r).length ≤ 6) (st) :=
    hr.trans (length_encSimState_ge_six B.padK B.ds encX encT encE encZ st)
  have hraw {r : SigmaZKNetR X T Z}
      (hr : ((sigmaZKNetPort decX decT decZ).reply r).length ≤ 4) :=
    hsmall (r := .inr (.inl r)) (Nat.add_le_add_right hr 2)
  rcases q with ⟨_, _⟩ | oq | rq
  · supp_cases hy [sigmaZKSim, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
    exact ⟨SimRel.refl B p mw s, hsmall (by
      simp [sigmaZKRealNetPort, zkPartyPort, WordPort.sum, WordPort.party]) s⟩
  · cases oq with
    | initChallenge =>
      obtain ⟨hrel, hrep⟩ := simStep_initChallenge_rel B p mw s y hy
      exact ⟨hrel, hrep ▸ hraw (by simp) y.2⟩
    | readCommit =>
      supp_cases hy [sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
        apply_ite (ProbOracleComp.simulate _), ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_pure] with ⟨-, rfl⟩ | ⟨-, ms, hms, rfl⟩
      · exact ⟨SimRel.refl B p mw s, hraw (by simp) s⟩
      · obtain ⟨hrel, _, htr⟩ := simEnsureTranscript_rel B p mw s hms
        refine ⟨hrel, ?_⟩
        rcases hm : ms.1 with _ | ⟨x, t⟩
        · exact hraw (by simp) ms.2
        · obtain ⟨z, hz⟩ := htr x t hm
          have hl := length_encSimState B.padK B.ds encX encT encE encZ ms.2
          enc_len [hz, sigmaZKRealNetPort, sigmaZKRawNetPort, WordPort.sum,
            length_sigmaZKNetPort_reply] at hl ⊢
    | deliverCommit x t =>
      obtain ⟨hrel, hrep⟩ := simStep_deliverCommit_rel B p mw x t hreq.1 hreq.2 s y hy
      exact ⟨hrel, hrep ▸ hraw (by simp) y.2⟩
    | readResp =>
      supp_cases hy [sigmaZKSim, StateT.run, ProbOracleComp.lowerWith,
        apply_ite (ProbOracleComp.simulate _), ProbOracleComp.simulate_pure]
        with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨SimRel.refl B p mw s, hraw (by simp) s⟩
      · obtain ⟨hrRel, _, hrTr⟩ := simEnsureResp_rel B p mw s
        refine ⟨hrRel, ?_⟩
        rcases hm : (simEnsureResp s).1 with _ | z
        · exact hraw (by simp) _
        · obtain ⟨x, t, hz⟩ := hrTr z hm
          have hl := length_encSimState B.padK B.ds encX encT encE encZ (simEnsureResp s).2
          enc_len [hz, sigmaZKRealNetPort, sigmaZKRawNetPort, WordPort.sum,
            length_sigmaZKNetPort_reply] at hl ⊢
    | deliverResp z =>
      obtain ⟨hrel, hrep⟩ := simStep_deliverResp_rel B p mw z s y hy
      exact ⟨hrel, hrep ▸ hraw (by simp) y.2⟩
  · supp_cases hy [sigmaZKSim, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
    exact simStep_valCom_bounds decT decE decZ B p mw rq hreq s

end Bounds

end Cslib.Crypto.Protocols.UC.SigmaZKInternal

end
