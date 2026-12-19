/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Handshake.NoiseCompiler.SuffixEngine
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap

/-!
# Generic Noise Pattern-Compiler Security Theorems and Defensive Counterexamples

Instantiates the shared suffix-propagation and DH-anchor engine of
`CslibFrontier.Crypto.Protocols.Handshake.NoiseCompiler.SuffixEngine` to prove machine-checked
concrete security bounds (in `ℝ≥0`, parameterized by `sampleExp`) for any valid `HandshakePattern`
satisfying the corresponding token-schedule invariant, specializes them to `Noise_XX`, `Noise_IK`,
`Noise_NK`, and `Noise_IKpsk2` (WireGuard), and proves three minimal defensive separation
counterexamples.

## Main definitions

* `NoiseFSView`, `NoiseFSAdversary`, `noiseFSExperiment`, `noiseFSInteractiveExperiment`:
  passive Forward Secrecy game with post-handshake compromise of `(s_i, s_r, psk)`.
* `NoisePSKView`, `NoisePSKAdversary`, `noisePSKExperiment`, `noisePSKInteractiveExperiment`:
  post-quantum PSK confidentiality game exposing all four DH private scalars `(s_i, s_r, e_i, e_r)`.
* `NoiseKCIKeyAdversary`, `noiseRespKCIKeyExperiment`, `noiseInitKCIKeyExperiment`: chosen-ephemeral
  honest-transcript KCI-resistant transport-key secrecy games (`se` and `es`).
* `NoiseInitStaticIndAdversary`, `noiseIKInitStaticIndExperiment`: passive initiator static-key
  confidentiality game for the `[.e, .es, .s]` flight-1 prefix of `IK` and `IKpsk2` (linked to
  `evalPattern` via `evalPattern_ik_flight1_staticCipher`).

## Main results

* `noiseCompiler_forwardSecrecy_adv_le`, `noiseCompiler_forwardSecrecy_interactive_adv_le`:
  generic Forward Secrecy for any pattern with unique `ee`, instantiated for `XX`, `IK`, `NK`,
  and `IKpsk2`.
* `noiseCompiler_psk_confidentiality_adv_le`, `noiseIKpsk2_psk_confidentiality_adv_le`:
  post-quantum PSK confidentiality with zero DH assumptions, instantiated for WireGuard `IKpsk2`.
* `noiseCompiler_respKCI_keySecrecy_adv_le`, `noiseCompiler_initKCI_keySecrecy_adv_le`:
  chosen-ephemeral honest-transcript responder-KCI (`se`, for `XX`, `IK`, `IKpsk2`) and
  initiator-KCI (`es`, for `XX`, `IK`, `NK`, `IKpsk2`) transport-key secrecy.
* `evalPattern_ik_flight1_staticCipher`, `noiseIK_initStaticInd_adv_le`: passive initiator
  static-key confidentiality for the flight-1 `(E_i, ct_s)` prefix of `IK`/`IKpsk2` via DDH on
  `(e_i, s_r)`, Dual-PRF on `es`, and one-time static-key AEAD secrecy.
* Defensive counterexamples:
  - `noiseNK_unauthenticated_initiator_counterexample`: `NK` leaves initiator unauthenticated.
  - `noiseIKNoEE_breaks_forwardSecrecy_counterexample`: omitting `ee` from `IK` breaks FS with
    exact distinguishing advantage `1 - |K × K|⁻¹`.
  - `noise_omitted_mixHash_transcript_binding_counterexample`: omitting `MixHash` lets a MITM swap
    flight 1 of interactive `Noise_XX` (`writeMessage`/`readMessage`) and still complete both
    parties with matching hashes and transport keys, whereas real `MixHash` rejects flight 2.

## Model scope and references

Reductions hold in the algebraic fixed-group symmetric-state model of `NoiseCompilerScheme`.

* T. Perrin, *The Noise Protocol Framework*, Revision 34 (2018), Sections 5, 7, 9
  (locator not verified).
* B. Dowling, P. Rösler, and J. Schwenk, *Flexible Authenticated and Confidential Channel
  Establishment (fACCE): Analyzing the Noise Protocol Framework*, PKC 2019
  (locator not verified).
* J. A. Donenfeld, *WireGuard: Next Generation Kernel Network Tunnel*, NDSS 2017
  (locator not verified).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 4.4,
  10.4.
-/

public section

namespace Cslib.Crypto.Protocols.Handshake.NoiseCompiler.NoiseCompilerScheme

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### 1. Generic Forward Secrecy (`ee`) and `XX`/`IK`/`NK`/`IKpsk2` instantiations -/

/-- Passive Forward Secrecy adversary view for any `HandshakePattern`: post-handshake compromise
of initiator static private key `s_i`, responder static private key `s_r`, and pre-shared key
`psk`, plus the wire transcript, final handshake hash, and challenge transport keys `(k₁, k₂)`. -/
structure NoiseFSView (G : Type) (q : ℕ) (K D PSK CTStatic CTEmpty : Type) where
  /-- Compromised initiator static private key `s_i`. -/
  initStaticPriv : ZMod q
  /-- Compromised responder static private key `s_r`. -/
  respStaticPriv : ZMod q
  /-- Compromised pre-shared key `psk`. -/
  psk : PSK
  /-- Full wire transcript observed passively. -/
  transcript : List (CompiledMessage G CTStatic CTEmpty)
  /-- Final handshake hash `h`. -/
  handshakeHash : D
  /-- Challenge transport keys `(k₁, k₂)` (real or uniformly random). -/
  challengeKeys : K × K

/-- Passive Forward Secrecy distinguisher against any `HandshakePattern`. -/
abbrev NoiseFSAdversary (G : Type) (q : ℕ) (K D PSK CTStatic CTEmpty : Type) :=
  NoiseFSView G q K D PSK CTStatic CTEmpty → Experiment

section ForwardSecrecy

variable {G K D PSK CTStatic CTEmpty : Type} {q : ℕ}
  [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype G] [DecidableEq G]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype D] [Nonempty D] [DecidableEq D]
  [Fintype PSK] [Nonempty PSK] [DecidableEq PSK]
  (S : NoiseCompilerScheme G q K D PSK CTStatic CTEmpty)

/-- Passive Forward Secrecy experiment using `evalPattern`. -/
@[expose] noncomputable def noiseFSExperiment (p : HandshakePattern)
    (A : NoiseFSAdversary G q K D PSK CTStatic CTEmpty) (ideal : Bool) : Experiment := do
  let sI ← $ᵗ ZMod q
  let sR ← $ᵗ ZMod q
  let eI ← $ᵗ ZMod q
  let eR ← $ᵗ ZMod q
  let psk ← $ᵗ PSK
  let (tr, stF) := S.evalPattern p (HandshakeDHInputs.ofScalars S.g ⟨sI, sR, eI, eR, psk⟩)
  let keys ← if ideal then $ᵗ (K × K) else pure (S.split stF)
  A ⟨sI, sR, psk, tr, stF.core.handshakeHash, keys⟩

/-- Interactive Forward Secrecy experiment running the full two-party compiler `runPattern`. -/
@[expose] noncomputable def noiseFSInteractiveExperiment (p : HandshakePattern)
    (A : NoiseFSAdversary G q K D PSK CTStatic CTEmpty) (ideal : Bool) : Experiment := do
  let sI ← $ᵗ ZMod q
  let sR ← $ᵗ ZMod q
  let eI ← $ᵗ ZMod q
  let eR ← $ᵗ ZMod q
  let psk ← $ᵗ PSK
  let res := S.runPattern p ⟨sI, sR, eI, eR, psk⟩
  match res.initSession with
  | none => return false
  | some sessI =>
    let keys ← if ideal then $ᵗ (K × K) else pure sessI.transportKeys
    A ⟨sI, sR, psk, res.transcript, sessI.handshakeHash, keys⟩

omit [Fintype G] [DecidableEq G] [DecidableEq K] [Fintype D] [Nonempty D] [DecidableEq D]
  [DecidableEq PSK] in
/-- For every valid pattern `p` under AEAD correctness, the interactive FS experiment has the exact
same law as `noiseFSExperiment`. -/
theorem eval_noiseFSInteractiveExperiment_eq (hS : S.aeadStatic.Correct)
    (hE : S.aeadEmpty.Correct) {p : HandshakePattern} (hp : p.validHandshake = true)
    (A : NoiseFSAdversary G q K D PSK CTStatic CTEmpty) (ideal : Bool) :
    ProbComp.eval (S.noiseFSInteractiveExperiment p A ideal) =
      ProbComp.eval (S.noiseFSExperiment p A ideal) := by
  simp only [noiseFSInteractiveExperiment, noiseFSExperiment, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  congr 1; funext sI; congr 1; funext sR; congr 1; funext eI; congr 1; funext eR; congr 1
  funext psk
  obtain ⟨sessI, _, hrun, _, _, hhI, _, hkI, _⟩ :=
    S.runPattern_eq_evalPattern hS hE hp ⟨sI, sR, eI, eR, psk⟩
  rw [hrun]
  dsimp only
  rw [hhI, hkI]
  cases ideal <;> rfl

/-- Compromised static/PSK context sampler for FS reductions, drawing `(s_i, s_r)` via
`sampleExp` and `psk` uniformly. -/
@[expose] noncomputable def fsCtxSampler (sampleExp : ProbComp (ZMod q)) :
    G → G → ProbComp (ZMod q × ZMod q × PSK) := fun _ _ => do
  let sI ← sampleExp
  let sR ← sampleExp
  let psk ← $ᵗ PSK
  return (sI, sR, psk)

/-- DH input embedding for Forward Secrecy (`ee` anchor): embeds `(X, Y, Z)` into
`(eIPub, eRPub, dhEE)` and computes `es = s_r • X`, `se = s_i • Y`, `ss = (s_i * s_r) • g`. -/
@[expose] def fsMkInputs (X Y Z : G) (ctx : ZMod q × ZMod q × PSK) : HandshakeDHInputs G PSK :=
  let (sI, sR, psk) := ctx
  ⟨sI • S.g, sR • S.g, X, Y, Z, sR • X, sI • Y, (sI * sR) • S.g, psk⟩

/-- Curried view adapter feeding `NoiseFSAdversary` from the generic DH-anchor engine. -/
@[expose] def fsViewAdapter (A : NoiseFSAdversary G q K D PSK CTStatic CTEmpty) :
    (ZMod q × ZMod q × PSK) → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment :=
  fun ⟨sI, sR, psk⟩ tr h keys => A ⟨sI, sR, psk, tr, h, keys⟩

omit [NeZero q] [Fintype G] [DecidableEq G] [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype D] [Nonempty D] [DecidableEq D] [Fintype PSK] [Nonempty PSK] [DecidableEq PSK] in
private theorem fsMkInputs_embedding : S.DHAnchorEmbedding .dhEE S.fsMkInputs where
  ne_psk := by decide
  sIPub_indep _ _ _ _ _ := rfl
  sRPub_indep _ _ _ _ _ := rfl
  eIPub_indep _ _ _ _ _ := rfl
  eRPub_indep _ _ _ _ _ := rfl
  other_indep _ _ _ _ _ ev hne := by
    cases ev with
    | dhEE => exact absurd rfl hne
    | ephemInit | ephemResp | dhES | dhSE | dhSS | psk => rfl
  anchor_val _ _ _ _ := rfl

/-- Explicit concrete FS security bound expression for a pattern `p` with `ee` at index `k`. -/
noncomputable abbrev noiseFSBound (sampleExp : ProbComp (ZMod q)) (δ : ℝ≥0)
    (p : HandshakePattern) (k : ℕ) (A : NoiseFSAdversary G q K D PSK CTStatic CTEmpty) : ℝ≥0 :=
  (ddhAdvantage q S.g
     (S.dhAnchorToDDH p (fsCtxSampler sampleExp) S.fsMkInputs (fsViewAdapter A) false) +
   PRF.advantage (fun z ck => S.hkdf2 ck z)
     (S.dhAnchorToDualPRF sampleExp p k (fsCtxSampler sampleExp) S.fsMkInputs
       (fsViewAdapter A) false) +
   S.suffixChainAdv p k (S.dhAnchorBase sampleExp (fsCtxSampler sampleExp) S.fsMkInputs)
     (fsViewAdapter A) false (p.mixSchedule.length - 1 - k)) +
  KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.splitOp
    (PMF.uniformOfFintype (K × K))
    (fun _ keys => ProbComp.eval (S.suffixSplitKDF p k
      (S.dhAnchorBase sampleExp (fsCtxSampler sampleExp) S.fsMkInputs)
      (fsViewAdapter A) keys)) +
  (ddhAdvantage q S.g
     (S.dhAnchorToDDH p (fsCtxSampler sampleExp) S.fsMkInputs (fsViewAdapter A) true) +
   PRF.advantage (fun z ck => S.hkdf2 ck z)
     (S.dhAnchorToDualPRF sampleExp p k (fsCtxSampler sampleExp) S.fsMkInputs
       (fsViewAdapter A) true) +
   S.suffixChainAdv p k (S.dhAnchorBase sampleExp (fsCtxSampler sampleExp) S.fsMkInputs)
     (fsViewAdapter A) true (p.mixSchedule.length - 1 - k)) +
  8 * δ

omit [DecidableEq D] in
/-- **Headline Theorem (`noiseCompiler_forwardSecrecy_adv_le`) — Generic Forward Secrecy for Any
Noise Pattern with Unique `ee`**: for any `HandshakePattern` `p` whose mixing schedule contains
`.dhEE` at unique index `k`, post-handshake compromise of `(s_i, s_r, psk)` yields distinguishing
advantage bounded in `ℝ≥0` by DDH on `(e_i, e_r)`, Dual-PRF on `ee`, the inductive post-`ee`
PRF suffix chain, `Split` KDF advantage, plus `8 * δ` exponent-sampling transfer. -/
theorem noiseCompiler_forwardSecrecy_adv_le
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (p : HandshakePattern) {k : ℕ}
    (hk : k < p.mixSchedule.length) (hAt : p.mixSchedule[k] = .dhEE)
    (hUniq : p.mixSchedule.count .dhEE = 1)
    (A : NoiseFSAdversary G q K D PSK CTStatic CTEmpty) :
    Experiment.advantage (S.noiseFSExperiment p A false) (S.noiseFSExperiment p A true) ≤
      S.noiseFSBound sampleExp δ p k A := by
  have hHop (ideal : Bool) :
      Game.advantage (ProbComp.eval (S.noiseFSExperiment p A ideal))
        (ProbComp.eval (ddhRealExperiment q S.g
          (S.dhAnchorToDDH p (fsCtxSampler sampleExp) S.fsMkInputs (fsViewAdapter A) ideal))) ≤
        2 * δ := by
    have hDDH : ProbComp.eval (ddhRealExperiment q S.g
          (S.dhAnchorToDDH p (fsCtxSampler sampleExp) S.fsMkInputs (fsViewAdapter A) ideal)) =
        (ProbComp.eval sampleExp).bind fun sI =>
          (ProbComp.eval sampleExp).bind fun sR =>
            (PMF.uniformOfFintype (ZMod q)).bind fun eI =>
              (PMF.uniformOfFintype (ZMod q)).bind fun eR =>
                (PMF.uniformOfFintype PSK).bind fun psk =>
                  let (tr, stF) := S.evalPattern p
                    (HandshakeDHInputs.ofScalars S.g ⟨sI, sR, eI, eR, psk⟩)
                  ProbComp.eval ((if ideal then $ᵗ (K × K) else pure (S.split stF)) >>=
                    fun keys => A ⟨sI, sR, psk, tr, stF.core.handshakeHash, keys⟩) := by
      simp only [ddhRealExperiment, dhAnchorToDDH, fsCtxSampler, fsMkInputs, fsViewAdapter,
        ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
      pmf_swap with sI sR eI eR psk
      have hInp : (⟨sI • S.g, sR • S.g, eI • S.g, eR • S.g, (eI * eR) • S.g,
          sR • (eI • S.g), sI • (eR • S.g), (sI * sR) • S.g, psk⟩ : HandshakeDHInputs G PSK) =
          HandshakeDHInputs.ofScalars S.g ⟨sI, sR, eI, eR, psk⟩ := by
        simp only [HandshakeDHInputs.ofScalars, smul_smul, mul_comm]
      cases ideal <;> simp only [↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind,
        ProbComp.eval_pure, pmf_norm, hInp]
    rw [hDDH]
    refine Game.closeTo_iff_advantage_le.mp ?_
    simp only [noiseFSExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
    have h2 := hExp.bind fun sI _ => hExp.bind_left fun sR =>
      (PMF.uniformOfFintype (ZMod q)).bind fun eI =>
        (PMF.uniformOfFintype (ZMod q)).bind fun eR =>
          (PMF.uniformOfFintype PSK).bind fun psk =>
            let (tr, stF) := S.evalPattern p
              (HandshakeDHInputs.ofScalars S.g ⟨sI, sR, eI, eR, psk⟩)
            ProbComp.eval ((if ideal then $ᵗ (K × K) else pure (S.split stF)) >>=
              fun keys => A ⟨sI, sR, psk, tr, stF.core.handshakeHash, keys⟩)
    cases ideal <;> simpa only [↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind,
      ProbComp.eval_pure, pmf_norm, two_mul, ENNReal.coe_add] using h2
  have hMain := S.noiseCompiler_dhAnchor_adv_le hg sampleExp hExp p hk hAt hUniq
    (fsCtxSampler sampleExp) S.fsMkInputs S.fsMkInputs_embedding (fsViewAdapter A)
  rw [Experiment.advantage]
  game_trans [
    ProbComp.eval (ddhRealExperiment q S.g
      (S.dhAnchorToDDH p (fsCtxSampler sampleExp) S.fsMkInputs (fsViewAdapter A) false)),
    ProbComp.eval (ddhRealExperiment q S.g
      (S.dhAnchorToDDH p (fsCtxSampler sampleExp) S.fsMkInputs (fsViewAdapter A) true))]
    using [hHop false, hMain, Game.advantage_comm _ _ ▸ hHop true]

omit [DecidableEq D] in
/-- Interactive Forward Secrecy soundness for any valid `HandshakePattern` `p` with unique `ee`. -/
theorem noiseCompiler_forwardSecrecy_interactive_adv_le
    (hS : S.aeadStatic.Correct) (hE : S.aeadEmpty.Correct)
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    {p : HandshakePattern} (hp : p.validHandshake = true) {k : ℕ}
    (hk : k < p.mixSchedule.length) (hAt : p.mixSchedule[k] = .dhEE)
    (hUniq : p.mixSchedule.count .dhEE = 1)
    (A : NoiseFSAdversary G q K D PSK CTStatic CTEmpty) :
    Experiment.advantage (S.noiseFSInteractiveExperiment p A false)
      (S.noiseFSInteractiveExperiment p A true) ≤
      S.noiseFSBound sampleExp δ p k A := by
  rw [Experiment.advantage, S.eval_noiseFSInteractiveExperiment_eq hS hE hp A false,
    S.eval_noiseFSInteractiveExperiment_eq hS hE hp A true]
  exact S.noiseCompiler_forwardSecrecy_adv_le hg sampleExp hExp p hk hAt hUniq A

omit [DecidableEq D] in
/-- Forward Secrecy instantiation for canonical `Noise_XX` (`ee` at schedule index `0`). -/
theorem noiseXX_compiler_forwardSecrecy_adv_le
    (hS : S.aeadStatic.Correct) (hE : S.aeadEmpty.Correct)
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (A : NoiseFSAdversary G q K D PSK CTStatic CTEmpty) :
    Experiment.advantage (S.noiseFSInteractiveExperiment noisePatternXX A false)
      (S.noiseFSInteractiveExperiment noisePatternXX A true) ≤
      S.noiseFSBound sampleExp δ noisePatternXX 0 A :=
  S.noiseCompiler_forwardSecrecy_interactive_adv_le hS hE hg sampleExp hExp
    (by decide) (k := 0) (by decide) (by decide) (by decide) A

omit [DecidableEq D] in
/-- Forward Secrecy instantiation for canonical `Noise_IK` (`ee` at schedule index `2`). -/
theorem noiseIK_compiler_forwardSecrecy_adv_le
    (hS : S.aeadStatic.Correct) (hE : S.aeadEmpty.Correct)
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (A : NoiseFSAdversary G q K D PSK CTStatic CTEmpty) :
    Experiment.advantage (S.noiseFSInteractiveExperiment noisePatternIK A false)
      (S.noiseFSInteractiveExperiment noisePatternIK A true) ≤
      S.noiseFSBound sampleExp δ noisePatternIK 2 A :=
  S.noiseCompiler_forwardSecrecy_interactive_adv_le hS hE hg sampleExp hExp
    (by decide) (k := 2) (by decide) (by decide) (by decide) A

omit [DecidableEq D] in
/-- Forward Secrecy instantiation for canonical `Noise_NK` (`ee` at schedule index `1`). -/
theorem noiseNK_compiler_forwardSecrecy_adv_le
    (hS : S.aeadStatic.Correct) (hE : S.aeadEmpty.Correct)
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (A : NoiseFSAdversary G q K D PSK CTStatic CTEmpty) :
    Experiment.advantage (S.noiseFSInteractiveExperiment noisePatternNK A false)
      (S.noiseFSInteractiveExperiment noisePatternNK A true) ≤
      S.noiseFSBound sampleExp δ noisePatternNK 1 A :=
  S.noiseCompiler_forwardSecrecy_interactive_adv_le hS hE hg sampleExp hExp
    (by decide) (k := 1) (by decide) (by decide) (by decide) A

omit [DecidableEq D] in
/-- Forward Secrecy instantiation for WireGuard `Noise_IKpsk2` (`ee` at schedule index `4`). -/
theorem noiseIKpsk2_compiler_forwardSecrecy_adv_le
    (hS : S.aeadStatic.Correct) (hE : S.aeadEmpty.Correct)
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (A : NoiseFSAdversary G q K D PSK CTStatic CTEmpty) :
    Experiment.advantage (S.noiseFSInteractiveExperiment noisePatternIKpsk2 A false)
      (S.noiseFSInteractiveExperiment noisePatternIKpsk2 A true) ≤
      S.noiseFSBound sampleExp δ noisePatternIKpsk2 4 A :=
  S.noiseCompiler_forwardSecrecy_interactive_adv_le hS hE hg sampleExp hExp
    (by decide) (k := 4) (by decide) (by decide) (by decide) A

end ForwardSecrecy

/-! ### 2. Post-quantum PSK confidentiality (`psk` anchor, zero DH assumptions) -/

/-- Post-quantum PSK confidentiality adversary view: exposes *all four* Diffie–Hellman private
scalars `(s_i, s_r, e_i, e_r)`, the wire transcript, final handshake hash, and challenge
transport keys `(k₁, k₂)`. -/
structure NoisePSKView (G : Type) (q : ℕ) (K D CTStatic CTEmpty : Type) where
  /-- Exposed initiator static private key `s_i`. -/
  initStaticPriv : ZMod q
  /-- Exposed responder static private key `s_r`. -/
  respStaticPriv : ZMod q
  /-- Exposed initiator ephemeral private key `e_i`. -/
  initEphemPriv : ZMod q
  /-- Exposed responder ephemeral private key `e_r`. -/
  respEphemPriv : ZMod q
  /-- Full wire transcript. -/
  transcript : List (CompiledMessage G CTStatic CTEmpty)
  /-- Final handshake hash `h`. -/
  handshakeHash : D
  /-- Challenge transport keys `(k₁, k₂)`. -/
  challengeKeys : K × K

/-- Post-quantum PSK distinguisher against any PSK-mode `HandshakePattern`. -/
abbrev NoisePSKAdversary (G : Type) (q : ℕ) (K D CTStatic CTEmpty : Type) :=
  NoisePSKView G q K D CTStatic CTEmpty → Experiment

section PSKConfidentiality

variable {G K D PSK CTStatic CTEmpty : Type} {q : ℕ}
  [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype G] [DecidableEq G]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype D] [Nonempty D] [DecidableEq D]
  [Fintype PSK] [Nonempty PSK] [DecidableEq PSK]
  (S : NoiseCompilerScheme G q K D PSK CTStatic CTEmpty)

/-- Post-quantum PSK confidentiality experiment (`evalPattern` form). -/
@[expose] noncomputable def noisePSKExperiment (p : HandshakePattern)
    (A : NoisePSKAdversary G q K D CTStatic CTEmpty) (ideal : Bool) : Experiment := do
  let sI ← $ᵗ ZMod q
  let sR ← $ᵗ ZMod q
  let eI ← $ᵗ ZMod q
  let eR ← $ᵗ ZMod q
  let psk ← $ᵗ PSK
  let (tr, stF) := S.evalPattern p (HandshakeDHInputs.ofScalars S.g ⟨sI, sR, eI, eR, psk⟩)
  let keys ← if ideal then $ᵗ (K × K) else pure (S.split stF)
  A ⟨sI, sR, eI, eR, tr, stF.core.handshakeHash, keys⟩

/-- Interactive post-quantum PSK confidentiality experiment running `runPattern`. -/
@[expose] noncomputable def noisePSKInteractiveExperiment (p : HandshakePattern)
    (A : NoisePSKAdversary G q K D CTStatic CTEmpty) (ideal : Bool) : Experiment := do
  let sI ← $ᵗ ZMod q
  let sR ← $ᵗ ZMod q
  let eI ← $ᵗ ZMod q
  let eR ← $ᵗ ZMod q
  let psk ← $ᵗ PSK
  let res := S.runPattern p ⟨sI, sR, eI, eR, psk⟩
  match res.initSession with
  | none => return false
  | some sessI =>
    let keys ← if ideal then $ᵗ (K × K) else pure sessI.transportKeys
    A ⟨sI, sR, eI, eR, res.transcript, sessI.handshakeHash, keys⟩

/-- Base sampler for PSK-PQ reductions: draws all 4 DH scalars via `sampleExp` and injects dummy
`psk₀` into the overridden `.psk` slot. -/
@[expose] noncomputable def pskBase (sampleExp : ProbComp (ZMod q)) (psk₀ : PSK) :
    ProbComp (HandshakeDHInputs G PSK × (ZMod q × ZMod q × ZMod q × ZMod q)) := do
  let sI ← sampleExp
  let sR ← sampleExp
  let eI ← sampleExp
  let eR ← sampleExp
  return (HandshakeDHInputs.ofScalars S.g ⟨sI, sR, eI, eR, psk₀⟩, (sI, sR, eI, eR))

/-- Curried view adapter feeding `NoisePSKAdversary` from the generic suffix engine. -/
@[expose] def pskViewAdapter (A : NoisePSKAdversary G q K D CTStatic CTEmpty) :
    (ZMod q × ZMod q × ZMod q × ZMod q) → List (CompiledMessage G CTStatic CTEmpty) →
      D → K × K → Experiment :=
  fun ⟨sI, sR, eI, eR⟩ tr h keys => A ⟨sI, sR, eI, eR, tr, h, keys⟩

/-- Dual-PRF reduction on `fun psk ck => S.hkdf3 ck psk` (keyed by uniform `psk ∈ PSK`) at unique
`.psk` schedule index `k`. Uses ZERO Diffie–Hellman assumptions. -/
@[expose] noncomputable def pskToDualPRF (sampleExp : ProbComp (ZMod q)) (psk₀ : PSK)
    (p : HandshakePattern) (k : ℕ) (A : NoisePSKAdversary G q K D CTStatic CTEmpty)
    (ideal : Bool) : ProbOracleComp (fun _ : K => K × D × K) Bool := do
  let sI ← ProbOracleComp.sample sampleExp
  let sR ← ProbOracleComp.sample sampleExp
  let eI ← ProbOracleComp.sample sampleExp
  let eR ← ProbOracleComp.sample sampleExp
  let inp₀ := HandshakeDHInputs.ofScalars S.g ⟨sI, sR, eI, eR, psk₀⟩
  let (_, _, capCK) := S.evalPatternWith p inp₀ k k []
  let triple ← ProbOracleComp.query capCK
  let (tr, stF, _) := S.evalPatternWith p inp₀ k k [triple]
  let keys ← ProbOracleComp.sample (if ideal then $ᵗ (K × K) else pure (S.split stF))
  ProbOracleComp.sample (A ⟨sI, sR, eI, eR, tr, stF.core.handshakeHash, keys⟩)

omit [DecidableEq D] in
/-- **Headline Theorem (`noiseCompiler_psk_confidentiality_adv_le`) — Post-Quantum PSK
Confidentiality**: for any `HandshakePattern` `p` whose mixing schedule contains `.psk` at unique
index `k`, even when *all four* Diffie–Hellman private scalars `(s_i, s_r, e_i, e_r)` are exposed
to the distinguisher, transport-key indistinguishability reduces purely to Dual-PRF security of
`hkdf3` keyed by `psk`, the post-`psk` symmetric PRF chain, `Split` KDF security, and `8 * δ`
exponent-sampling transfer (zero DH assumptions). -/
theorem noiseCompiler_psk_confidentiality_adv_le
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (psk₀ : PSK) (p : HandshakePattern) {k : ℕ}
    (hk : k < p.mixSchedule.length) (hAt : p.mixSchedule[k] = .psk)
    (hUniq : p.mixSchedule.count .psk = 1)
    (A : NoisePSKAdversary G q K D CTStatic CTEmpty) :
    Experiment.advantage (S.noisePSKExperiment p A false) (S.noisePSKExperiment p A true) ≤
      (PRF.advantage (fun psk ck => S.hkdf3 ck psk)
         (S.pskToDualPRF sampleExp psk₀ p k A false) +
       S.suffixChainAdv p k (S.pskBase sampleExp psk₀) (pskViewAdapter A) false
         (p.mixSchedule.length - 1 - k)) +
      KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.splitOp
        (PMF.uniformOfFintype (K × K))
        (fun _ keys => ProbComp.eval
          (S.suffixSplitKDF p k (S.pskBase sampleExp psk₀) (pskViewAdapter A) keys)) +
      (PRF.advantage (fun psk ck => S.hkdf3 ck psk)
         (S.pskToDualPRF sampleExp psk₀ p k A true) +
       S.suffixChainAdv p k (S.pskBase sampleExp psk₀) (pskViewAdapter A) true
         (p.mixSchedule.length - 1 - k)) +
      8 * δ := by
  have hNe : ∀ i (hi : i < p.mixSchedule.length), i ≠ k → p.mixSchedule[i] ≠ .psk :=
    fun i hi hne => list_getElem_ne_of_count_eq_one hk hi hAt hUniq hne
  have hToStage (ideal : Bool) :
      Game.advantage (ProbComp.eval (S.noisePSKExperiment p A ideal))
        (ProbComp.eval (S.suffixStage p k 0 (S.pskBase sampleExp psk₀) (pskViewAdapter A) ideal)) ≤
        PRF.advantage (fun psk ck => S.hkdf3 ck psk)
          (S.pskToDualPRF sampleExp psk₀ p k A ideal) + 4 * δ := by
    have hRealHop :
        Game.advantage (ProbComp.eval (S.noisePSKExperiment p A ideal))
          (ProbComp.eval (PRF.realExperiment (fun psk ck => S.hkdf3 ck psk)
            (S.pskToDualPRF sampleExp psk₀ p k A ideal))) ≤ 4 * δ := by
      have hDualEq : ProbComp.eval (PRF.realExperiment (fun psk ck => S.hkdf3 ck psk)
            (S.pskToDualPRF sampleExp psk₀ p k A ideal)) =
          (ProbComp.eval sampleExp).bind fun sI =>
            (ProbComp.eval sampleExp).bind fun sR =>
              (ProbComp.eval sampleExp).bind fun eI =>
                (ProbComp.eval sampleExp).bind fun eR =>
                  (PMF.uniformOfFintype PSK).bind fun psk =>
                    let (tr, stF) := S.evalPattern p
                      (HandshakeDHInputs.ofScalars S.g ⟨sI, sR, eI, eR, psk⟩)
                    ProbComp.eval ((if ideal then $ᵗ (K × K) else pure (S.split stF)) >>=
                      fun keys => A ⟨sI, sR, eI, eR, tr, stF.core.handshakeHash, keys⟩) := by
        simp only [PRF.realExperiment, pskToDualPRF, ProbComp.eval_bind,
          ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
          ProbOracleComp.run_query, ProbComp.eval_pure, pmf_norm]
        pmf_swap with sI sR eI eR psk
        let inpP := HandshakeDHInputs.ofScalars S.g ⟨sI, sR, eI, eR, psk⟩
        let inp0 := HandshakeDHInputs.ofScalars S.g ⟨sI, sR, eI, eR, psk₀⟩
        have hOther : ∀ ev, ev ≠ .psk → S.applyMixEvent inpP ev = S.applyMixEvent inp0 ev := by
          intro ev hne; cases ev <;> first | exact absurd rfl hne | rfl
        have hAnch : (S.evalPattern p inpP).1 =
              (S.evalPatternWith p inp0 k k
                [S.realMixTriple inpP p.mixSchedule[k]
                  (S.evalPatternWith p inp0 k k []).2.2]).1 ∧
            (S.evalPattern p inpP).2 =
              (S.evalPatternWith p inp0 k k
                [S.realMixTriple inpP p.mixSchedule[k]
                  (S.evalPatternWith p inp0 k k []).2.2]).2.1 :=
          S.evalPattern_eq_anchor_replace p hk inpP inp0
            rfl rfl rfl rfl fun i hi hne => hOther _ (hNe i hi hne)
        obtain ⟨hTrEq, hStEq⟩ := hAnch
        have hTrip : S.realMixTriple inpP p.mixSchedule[k] (S.evalPatternWith p inp0 k k []).2.2 =
            S.hkdf3 (S.evalPatternWith p inp0 k k []).2.2 psk := by
          rw [hAt]; rfl
        rw [hTrip] at hTrEq hStEq
        dsimp only [inpP, inp0] at hTrEq hStEq
        cases ideal <;> simp only [↓reduceIte, Bool.false_eq_true, ProbComp.eval_pure, pmf_norm,
          hTrEq, hStEq]
      rw [hDualEq]
      refine Game.closeTo_iff_advantage_le.mp ?_
      simp only [noisePSKExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
      have h4 := hExp.bind fun sI _ => hExp.bind fun sR _ =>
        hExp.bind fun eI _ => hExp.bind_left fun eR =>
          (PMF.uniformOfFintype PSK).bind fun psk =>
            let (tr, stF) := S.evalPattern p
              (HandshakeDHInputs.ofScalars S.g ⟨sI, sR, eI, eR, psk⟩)
            ProbComp.eval ((if ideal then $ᵗ (K × K) else pure (S.split stF)) >>=
              fun keys => A ⟨sI, sR, eI, eR, tr, stF.core.handshakeHash, keys⟩)
      have hcoef : ((δ : ENNReal) + ((δ : ENNReal) + ((δ : ENNReal) + (δ : ENNReal)))) =
          ((4 * δ : ℝ≥0) : ENNReal) := by
        rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add]
        congr 1; ring
      cases ideal <;> simpa only [↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind,
        ProbComp.eval_pure, pmf_norm, hcoef] using h4
    have hIdealEq :
        ProbComp.eval (PRF.idealExperiment (S.pskToDualPRF sampleExp psk₀ p k A ideal)) =
        ProbComp.eval
          (S.suffixStage p k 0 (S.pskBase sampleExp psk₀) (pskViewAdapter A) ideal) := by
      simp only [PRF.eval_idealExperiment_eq_runWith_memoize, pskToDualPRF, suffixStage, pskBase,
        pskViewAdapter, sampleOverrides, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        ProbOracleComp.runWith_query, memoize, List.lookup, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm,
        show (fun x : Bool => x) = id from rfl, PMF.map_id]
      simp_rw [← PMF.uniformOfFintype_prod]
      cases ideal <;> simp only [↓reduceIte, Bool.false_eq_true, List.nil_append,
        ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, Function.comp_def]
    rw [← hIdealEq]
    game_trans [ProbComp.eval (PRF.realExperiment (fun psk ck => S.hkdf3 ck psk)
        (S.pskToDualPRF sampleExp psk₀ p k A ideal))]
      using [hRealHop, le_rfl]
  have hM := S.suffixStage_zero_adv_le p k (S.pskBase sampleExp psk₀) (pskViewAdapter A) hk
  rw [Experiment.advantage]
  game_trans [
    ProbComp.eval (S.suffixStage p k 0 (S.pskBase sampleExp psk₀) (pskViewAdapter A) false),
    ProbComp.eval (S.suffixStage p k 0 (S.pskBase sampleExp psk₀) (pskViewAdapter A) true)]
    using [hToStage false, hM, Game.advantage_comm _ _ ▸ hToStage true]

omit [Fintype G] [DecidableEq G] [DecidableEq D] [DecidableEq PSK] in
/-- Post-quantum PSK confidentiality instantiation for WireGuard `Noise_IKpsk2` (`psk` at final
schedule index `6`, so `suffixChainAdv = 0` — purely Dual-PRF on `hkdf3` + `Split` KDF). -/
theorem noiseIKpsk2_psk_confidentiality_adv_le [Finite G]
    (hS : S.aeadStatic.Correct) (hE : S.aeadEmpty.Correct)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (psk₀ : PSK) (A : NoisePSKAdversary G q K D CTStatic CTEmpty) :
    Experiment.advantage (S.noisePSKInteractiveExperiment noisePatternIKpsk2 A false)
      (S.noisePSKInteractiveExperiment noisePatternIKpsk2 A true) ≤
      PRF.advantage (fun psk ck => S.hkdf3 ck psk)
        (S.pskToDualPRF sampleExp psk₀ noisePatternIKpsk2 6 A false) +
      KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.splitOp
        (PMF.uniformOfFintype (K × K))
        (fun _ keys => ProbComp.eval
          (S.suffixSplitKDF noisePatternIKpsk2 6 (S.pskBase sampleExp psk₀)
            (pskViewAdapter A) keys)) +
      PRF.advantage (fun psk ck => S.hkdf3 ck psk)
        (S.pskToDualPRF sampleExp psk₀ noisePatternIKpsk2 6 A true) +
      8 * δ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hInt (ideal : Bool) :
      ProbComp.eval (S.noisePSKInteractiveExperiment noisePatternIKpsk2 A ideal) =
        ProbComp.eval (S.noisePSKExperiment noisePatternIKpsk2 A ideal) := by
    simp only [noisePSKInteractiveExperiment, noisePSKExperiment, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    refine congrArg _ (funext fun sI => congrArg _ (funext fun sR =>
      congrArg _ (funext fun eI => congrArg _ (funext fun eR =>
        congrArg _ (funext fun psk => ?_)))))
    obtain ⟨sessI, _, hrun, _, _, hhI, _, hkI, _⟩ :=
      S.runPattern_eq_evalPattern hS hE (p := noisePatternIKpsk2) (by decide) ⟨sI, sR, eI, eR, psk⟩
    rw [hrun]
    dsimp only
    rw [hhI, hkI]
    cases ideal <;> rfl
  rw [Experiment.advantage, hInt false, hInt true]
  have h := S.noiseCompiler_psk_confidentiality_adv_le sampleExp hExp psk₀ noisePatternIKpsk2
    (k := 6) (by decide) (by decide) (by decide) A
  have hzero : noisePatternIKpsk2.mixSchedule.length - 1 - 6 = 0 := by decide
  rw [hzero] at h
  simpa only [suffixChainAdv, add_zero] using h

end PSKConfidentiality

/-! ### 3. Chosen-ephemeral honest-transcript KCI-resistant transport-key secrecy (`se` and `es`) -/

/-- Chosen-ephemeral honest-transcript KCI transport-key distinguisher: receives the honest peer's
static public key `S_peer`, the honest peer's ephemeral public key `E_peer` (so in Initiator-KCI,
`A` observes flight-1 `E_i` before choosing responder ephemeral `e_a`), its own compromised static
private key `s_comp`, and `psk` in `phase1`, adaptively picks an ephemeral scalar `e_a : ZMod q`
and state `st₁`, and then receives `(st₁, transcript, handshakeHash, challengeKeys)` in `phase2`.
Full active message-forging KCI impersonation for `Noise_XX` is formalized separately in
`NoiseXXScheme.noiseXXKCIExperiment`. -/
structure NoiseKCIKeyAdversary (G : Type) (q : ℕ) (K D PSK CTStatic CTEmpty St₁ : Type) where
  /-- Given `(S_peer, E_peer, s_comp, psk)`, choose ephemeral scalar `e_a` and state `st₁`. -/
  phase1 : G → G → ZMod q → PSK → ProbComp (ZMod q × St₁)
  /-- Given `(st₁, transcript, handshakeHash, challengeKeys)`, output a distinguishing bit. -/
  phase2 : St₁ → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment

section KCIKeySecrecy

variable {G K D PSK CTStatic CTEmpty St₁ : Type} {q : ℕ}
  [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype G] [DecidableEq G]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype D] [Nonempty D] [DecidableEq D]
  [Fintype PSK] [Nonempty PSK] [DecidableEq PSK]
  (S : NoiseCompilerScheme G q K D PSK CTStatic CTEmpty)

/-- Chosen-ephemeral honest-transcript Responder-KCI transport-key secrecy experiment: responder
static key `s_r` and `psk` are compromised upfront; `A` sees `(S_i, E_r, s_r, psk)` and adaptively
chooses initiator ephemeral `e_a`. -/
@[expose] noncomputable def noiseRespKCIKeyExperiment (p : HandshakePattern)
    (A : NoiseKCIKeyAdversary G q K D PSK CTStatic CTEmpty St₁) (ideal : Bool) : Experiment := do
  let sI ← $ᵗ ZMod q
  let sR ← $ᵗ ZMod q
  let eR ← $ᵗ ZMod q
  let psk ← $ᵗ PSK
  let (eA, st₁) ← A.phase1 (sI • S.g) (eR • S.g) sR psk
  let (tr, stF) := S.evalPattern p (HandshakeDHInputs.ofScalars S.g ⟨sI, sR, eA, eR, psk⟩)
  let keys ← if ideal then $ᵗ (K × K) else pure (S.split stF)
  A.phase2 st₁ tr stF.core.handshakeHash keys

/-- Chosen-ephemeral honest-transcript Initiator-KCI transport-key secrecy experiment: initiator
static key `s_i` and `psk` are compromised upfront; `A` sees `(S_r, E_i, s_i, psk)` (including the
initiator's flight-1 ephemeral `E_i = eI • S.g`) and adaptively chooses responder ephemeral `e_a`.
-/
@[expose] noncomputable def noiseInitKCIKeyExperiment (p : HandshakePattern)
    (A : NoiseKCIKeyAdversary G q K D PSK CTStatic CTEmpty St₁) (ideal : Bool) : Experiment := do
  let sR ← $ᵗ ZMod q
  let sI ← $ᵗ ZMod q
  let eI ← $ᵗ ZMod q
  let psk ← $ᵗ PSK
  let (eA, st₁) ← A.phase1 (sR • S.g) (eI • S.g) sI psk
  let (tr, stF) := S.evalPattern p (HandshakeDHInputs.ofScalars S.g ⟨sI, sR, eI, eA, psk⟩)
  let keys ← if ideal then $ᵗ (K × K) else pure (S.split stF)
  A.phase2 st₁ tr stF.core.handshakeHash keys

/-- Context sampler for Responder-KCI (`se` anchor) and Initiator-KCI (`es` anchor) reductions,
forwarding both DDH challenge shares `(X, Y)` to `phase1`. -/
@[expose] noncomputable def kciCtxSampler (sampleExp : ProbComp (ZMod q))
    (phase1 : G → G → ZMod q → PSK → ProbComp (ZMod q × St₁)) (X Y : G) :
    ProbComp (ZMod q × PSK × ZMod q × St₁) := do
  let sComp ← sampleExp
  let psk ← $ᵗ PSK
  let (eA, st₁) ← phase1 X Y sComp psk
  return (sComp, psk, eA, st₁)

/-- DH input embedding for Responder-KCI (`se` anchor): `(X, Y, Z) = (S_i, E_r, se)`. -/
@[expose] def respKCIMkInputs (X Y Z : G) (ctx : ZMod q × PSK × ZMod q × St₁) :
    HandshakeDHInputs G PSK :=
  let (sR, psk, eA, _) := ctx
  ⟨X, sR • S.g, eA • S.g, Y, eA • Y, (eA * sR) • S.g, Z, sR • X, psk⟩

/-- DH input embedding for Initiator-KCI (`es` anchor): `(X, Y, Z) = (S_r, E_i, es)`. -/
@[expose] def initKCIMkInputs (X Y Z : G) (ctx : ZMod q × PSK × ZMod q × St₁) :
    HandshakeDHInputs G PSK :=
  let (sI, psk, eA, _) := ctx
  ⟨sI • S.g, X, Y, eA • S.g, eA • Y, Z, (sI * eA) • S.g, sI • X, psk⟩

/-- Adapter forwarding `phase2` from the KCI context tuple `(sComp, psk, eA, st₁)`. -/
@[expose] def kciPhase2Adapter
    (phase2 : St₁ → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment) :
    (ZMod q × PSK × ZMod q × St₁) → List (CompiledMessage G CTStatic CTEmpty) →
      D → K × K → Experiment :=
  fun ⟨_, _, _, st₁⟩ tr h keys => phase2 st₁ tr h keys

/-- Explicit concrete KCI security bound expression for a DH-anchor embedding `mkInputs`. -/
noncomputable abbrev noiseKCIKeyBound (sampleExp : ProbComp (ZMod q)) (δ : ℝ≥0)
    (p : HandshakePattern) (k : ℕ)
    (mkInputs : G → G → G → (ZMod q × PSK × ZMod q × St₁) → HandshakeDHInputs G PSK)
    (A : NoiseKCIKeyAdversary G q K D PSK CTStatic CTEmpty St₁) : ℝ≥0 :=
  (ddhAdvantage q S.g
     (S.dhAnchorToDDH p (kciCtxSampler sampleExp A.phase1) mkInputs
       (kciPhase2Adapter A.phase2) false) +
   PRF.advantage (fun z ck => S.hkdf2 ck z)
     (S.dhAnchorToDualPRF sampleExp p k (kciCtxSampler sampleExp A.phase1) mkInputs
       (kciPhase2Adapter A.phase2) false) +
   S.suffixChainAdv p k
     (S.dhAnchorBase sampleExp (kciCtxSampler sampleExp A.phase1) mkInputs)
     (kciPhase2Adapter A.phase2) false (p.mixSchedule.length - 1 - k)) +
  KeyDerivation.advantage (PMF.uniformOfFintype K) (fun _ => ()) S.splitOp
    (PMF.uniformOfFintype (K × K))
    (fun _ keys => ProbComp.eval (S.suffixSplitKDF p k
      (S.dhAnchorBase sampleExp (kciCtxSampler sampleExp A.phase1) mkInputs)
      (kciPhase2Adapter A.phase2) keys)) +
  (ddhAdvantage q S.g
     (S.dhAnchorToDDH p (kciCtxSampler sampleExp A.phase1) mkInputs
       (kciPhase2Adapter A.phase2) true) +
   PRF.advantage (fun z ck => S.hkdf2 ck z)
     (S.dhAnchorToDualPRF sampleExp p k (kciCtxSampler sampleExp A.phase1) mkInputs
       (kciPhase2Adapter A.phase2) true) +
   S.suffixChainAdv p k
     (S.dhAnchorBase sampleExp (kciCtxSampler sampleExp A.phase1) mkInputs)
     (kciPhase2Adapter A.phase2) true (p.mixSchedule.length - 1 - k)) +
  6 * δ

omit [DecidableEq D] in
/-- Shared KCI reduction kernel shared between Responder-KCI (`se`) and Initiator-KCI (`es`). -/
private theorem kci_keySecrecy_core
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (p : HandshakePattern) {evAnchor : MixEvent} {k : ℕ}
    (hk : k < p.mixSchedule.length) (hAt : p.mixSchedule[k] = evAnchor)
    (hUniq : p.mixSchedule.count evAnchor = 1)
    (mkInputs : G → G → G → (ZMod q × PSK × ZMod q × St₁) → HandshakeDHInputs G PSK)
    (hEmb : S.DHAnchorEmbedding evAnchor mkInputs)
    (A : NoiseKCIKeyAdversary G q K D PSK CTStatic CTEmpty St₁)
    (exp : Bool → Experiment)
    (hExpEq : ∀ ideal, ProbComp.eval (exp ideal) =
      (PMF.uniformOfFintype (ZMod q)).bind fun sPeer =>
        (PMF.uniformOfFintype (ZMod q)).bind fun sComp =>
          (PMF.uniformOfFintype (ZMod q)).bind fun ePeer =>
            (PMF.uniformOfFintype PSK).bind fun psk =>
              (ProbComp.eval (A.phase1 (sPeer • S.g) (ePeer • S.g) sComp psk)).bind fun ⟨eA, st₁⟩ =>
                let (tr, stF) := S.evalPattern p
                  (mkInputs (sPeer • S.g) (ePeer • S.g) ((sPeer * ePeer) • S.g)
                    (sComp, psk, eA, st₁))
                ProbComp.eval ((if ideal then $ᵗ (K × K) else pure (S.split stF)) >>=
                  A.phase2 st₁ tr stF.core.handshakeHash)) :
    Experiment.advantage (exp false) (exp true) ≤
      S.noiseKCIKeyBound sampleExp δ p k mkInputs A := by
  have hHop (ideal : Bool) :
      Game.advantage (ProbComp.eval (exp ideal))
        (ProbComp.eval (ddhRealExperiment q S.g
          (S.dhAnchorToDDH p (kciCtxSampler sampleExp A.phase1) mkInputs
            (kciPhase2Adapter A.phase2) ideal))) ≤ δ := by
    have hDDH : ProbComp.eval (ddhRealExperiment q S.g
          (S.dhAnchorToDDH p (kciCtxSampler sampleExp A.phase1) mkInputs
            (kciPhase2Adapter A.phase2) ideal)) =
        (ProbComp.eval sampleExp).bind fun sComp =>
          (PMF.uniformOfFintype (ZMod q)).bind fun sPeer =>
            (PMF.uniformOfFintype (ZMod q)).bind fun ePeer =>
              (PMF.uniformOfFintype PSK).bind fun psk =>
                (ProbComp.eval (A.phase1 (sPeer • S.g) (ePeer • S.g) sComp psk)).bind
                  fun ⟨eA, st₁⟩ =>
                    let (tr, stF) := S.evalPattern p
                      (mkInputs (sPeer • S.g) (ePeer • S.g) ((sPeer * ePeer) • S.g)
                        (sComp, psk, eA, st₁))
                    ProbComp.eval ((if ideal then $ᵗ (K × K) else pure (S.split stF)) >>=
                      A.phase2 st₁ tr stF.core.handshakeHash) := by
      simp only [ddhRealExperiment, dhAnchorToDDH, kciCtxSampler, kciPhase2Adapter,
        ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
      pmf_hoist (ProbComp.eval sampleExp)
      refine congrArg _ (funext fun sComp => congrArg _ (funext fun sPeer =>
        congrArg _ (funext fun ePeer => congrArg _ (funext fun psk =>
          congrArg _ (funext fun ⟨eA, st₁⟩ => ?_)))))
      cases ideal <;> simp only [↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind,
        ProbComp.eval_pure, pmf_norm]
    rw [hDDH, hExpEq ideal]
    refine Game.closeTo_iff_advantage_le.mp ?_
    rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod q)) (PMF.uniformOfFintype (ZMod q))]
    exact hExp.bind_left _
  have hMain := S.noiseCompiler_dhAnchor_adv_le hg sampleExp hExp p hk hAt hUniq
    (kciCtxSampler sampleExp A.phase1) mkInputs hEmb (kciPhase2Adapter A.phase2)
  rw [Experiment.advantage]
  game_trans [
    ProbComp.eval (ddhRealExperiment q S.g
      (S.dhAnchorToDDH p (kciCtxSampler sampleExp A.phase1) mkInputs
        (kciPhase2Adapter A.phase2) false)),
    ProbComp.eval (ddhRealExperiment q S.g
      (S.dhAnchorToDDH p (kciCtxSampler sampleExp A.phase1) mkInputs
        (kciPhase2Adapter A.phase2) true))]
    using [hHop false, hMain, Game.advantage_comm _ _ ▸ hHop true]

omit [DecidableEq D] in
/-- **Headline Theorem (`noiseCompiler_respKCI_keySecrecy_adv_le`) — Chosen-Ephemeral
Responder-KCI-Resistant Transport-Key Secrecy (`se` anchor)**: for any pattern `p` with unique
`.dhSE` at index `k`, even when `s_r` and `psk` are compromised upfront and `A` sees `(S_i, E_r)`
before adaptively choosing `e_a` (in the honest-transcript model), transport-key
indistinguishability reduces to DDH on `(s_i, e_r)`, Dual-PRF on `se`, the post-`se` PRF chain,
`Split` KDF, plus `6 * δ`. -/
theorem noiseCompiler_respKCI_keySecrecy_adv_le
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (p : HandshakePattern) {k : ℕ}
    (hk : k < p.mixSchedule.length) (hAt : p.mixSchedule[k] = .dhSE)
    (hUniq : p.mixSchedule.count .dhSE = 1)
    (A : NoiseKCIKeyAdversary G q K D PSK CTStatic CTEmpty St₁) :
    Experiment.advantage (S.noiseRespKCIKeyExperiment p A false)
      (S.noiseRespKCIKeyExperiment p A true) ≤
      S.noiseKCIKeyBound sampleExp δ p k S.respKCIMkInputs A :=
  S.kci_keySecrecy_core hg sampleExp hExp p hk hAt hUniq S.respKCIMkInputs
    ⟨by decide, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
     fun _ _ _ _ _ => rfl, fun _ _ _ _ _ ev hne => by
       cases ev with | dhSE => exact absurd rfl hne | _ => rfl, fun _ _ _ _ => rfl⟩
    A (S.noiseRespKCIKeyExperiment p A) fun ideal => by
      simp only [noiseRespKCIKeyExperiment, respKCIMkInputs, HandshakeDHInputs.ofScalars,
        ProbComp.eval_bind, ProbComp.eval_uniform, smul_smul, mul_comm]
      refine congrArg _ (funext fun sI => congrArg _ (funext fun sR =>
        congrArg _ (funext fun eR => congrArg _ (funext fun psk =>
          congrArg _ (funext fun ⟨eA, st₁⟩ => ?_)))))
      cases ideal <;> simp only [↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind,
        ProbComp.eval_pure, pmf_norm]

omit [DecidableEq D] in
/-- **Headline Theorem (`noiseCompiler_initKCI_keySecrecy_adv_le`) — Chosen-Ephemeral
Initiator-KCI-Resistant Transport-Key Secrecy (`es` anchor)**: for any pattern `p` with unique
`.dhES` at index `k`, even when `s_i` and `psk` are compromised upfront and `A` observes flight-1
ephemeral `E_i` alongside `S_r` before adaptively choosing responder ephemeral `e_a` (in the
honest-transcript model), transport-key indistinguishability reduces to DDH on `(s_r, e_i)`,
Dual-PRF on `es`, the post-`es` PRF chain, `Split` KDF, plus `6 * δ`. -/
theorem noiseCompiler_initKCI_keySecrecy_adv_le
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (p : HandshakePattern) {k : ℕ}
    (hk : k < p.mixSchedule.length) (hAt : p.mixSchedule[k] = .dhES)
    (hUniq : p.mixSchedule.count .dhES = 1)
    (A : NoiseKCIKeyAdversary G q K D PSK CTStatic CTEmpty St₁) :
    Experiment.advantage (S.noiseInitKCIKeyExperiment p A false)
      (S.noiseInitKCIKeyExperiment p A true) ≤
      S.noiseKCIKeyBound sampleExp δ p k S.initKCIMkInputs A :=
  S.kci_keySecrecy_core hg sampleExp hExp p hk hAt hUniq S.initKCIMkInputs
    ⟨by decide, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
     fun _ _ _ _ _ => rfl, fun _ _ _ _ _ ev hne => by
       cases ev with | dhES => exact absurd rfl hne | _ => rfl, fun _ _ _ _ => rfl⟩
    A (S.noiseInitKCIKeyExperiment p A) fun ideal => by
      simp only [noiseInitKCIKeyExperiment, initKCIMkInputs, HandshakeDHInputs.ofScalars,
        ProbComp.eval_bind, ProbComp.eval_uniform, smul_smul, mul_comm]
      refine congrArg _ (funext fun sR => congrArg _ (funext fun sI =>
        congrArg _ (funext fun eI => congrArg _ (funext fun psk =>
          congrArg _ (funext fun ⟨eA, st₁⟩ => ?_)))))
      cases ideal <;> simp only [↓reduceIte, Bool.false_eq_true, ProbComp.eval_bind,
        ProbComp.eval_pure, pmf_norm]

omit [DecidableEq D] in
/-- Responder-KCI instantiation for `Noise_XX` (`se` at index `2`). -/
theorem noiseXX_compiler_respKCI_adv_le
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (A : NoiseKCIKeyAdversary G q K D PSK CTStatic CTEmpty St₁) :
    Experiment.advantage (S.noiseRespKCIKeyExperiment noisePatternXX A false)
      (S.noiseRespKCIKeyExperiment noisePatternXX A true) ≤
      S.noiseKCIKeyBound sampleExp δ noisePatternXX 2 S.respKCIMkInputs A :=
  S.noiseCompiler_respKCI_keySecrecy_adv_le hg sampleExp hExp noisePatternXX
    (k := 2) (by decide) (by decide) (by decide) A

omit [DecidableEq D] in
/-- Responder-KCI instantiation for `Noise_IK` (`se` at index `3`). -/
theorem noiseIK_compiler_respKCI_adv_le
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (A : NoiseKCIKeyAdversary G q K D PSK CTStatic CTEmpty St₁) :
    Experiment.advantage (S.noiseRespKCIKeyExperiment noisePatternIK A false)
      (S.noiseRespKCIKeyExperiment noisePatternIK A true) ≤
      S.noiseKCIKeyBound sampleExp δ noisePatternIK 3 S.respKCIMkInputs A :=
  S.noiseCompiler_respKCI_keySecrecy_adv_le hg sampleExp hExp noisePatternIK
    (k := 3) (by decide) (by decide) (by decide) A

omit [DecidableEq D] in
/-- Responder-KCI instantiation for WireGuard `Noise_IKpsk2` (`se` at index `5`). -/
theorem noiseIKpsk2_compiler_respKCI_adv_le
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (A : NoiseKCIKeyAdversary G q K D PSK CTStatic CTEmpty St₁) :
    Experiment.advantage (S.noiseRespKCIKeyExperiment noisePatternIKpsk2 A false)
      (S.noiseRespKCIKeyExperiment noisePatternIKpsk2 A true) ≤
      S.noiseKCIKeyBound sampleExp δ noisePatternIKpsk2 5 S.respKCIMkInputs A :=
  S.noiseCompiler_respKCI_keySecrecy_adv_le hg sampleExp hExp noisePatternIKpsk2
    (k := 5) (by decide) (by decide) (by decide) A

omit [DecidableEq D] in
/-- Initiator-KCI instantiation for `Noise_NK` (`es` at index `0`). -/
theorem noiseNK_compiler_initKCI_adv_le
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (A : NoiseKCIKeyAdversary G q K D PSK CTStatic CTEmpty St₁) :
    Experiment.advantage (S.noiseInitKCIKeyExperiment noisePatternNK A false)
      (S.noiseInitKCIKeyExperiment noisePatternNK A true) ≤
      S.noiseKCIKeyBound sampleExp δ noisePatternNK 0 S.initKCIMkInputs A :=
  S.noiseCompiler_initKCI_keySecrecy_adv_le hg sampleExp hExp noisePatternNK
    (k := 0) (by decide) (by decide) (by decide) A

end KCIKeySecrecy

/-! ### 4. Passive initiator static-key confidentiality (`IK`/`IKpsk2` flight-1 prefix) -/

/-- Passive initiator identity-hiding adversary: given responder static public key `S_r`, chooses
two candidate initiator static public keys `(S₀, S₁)` and state `st`, then observes the initiator's
flight-1 ephemeral share `E_i` and encrypted static-key ciphertext `ct_s` (the `[.e, .es, .s]`
prefix of `IK`/`IKpsk2`, excluding the trailing `ss`-encrypted empty payload) and guesses which
identity was encrypted. -/
structure NoiseInitStaticIndAdversary (G CTStatic St : Type) where
  /-- Given `S_r`, output candidate initiator static public keys `(S₀, S₁)` and state `st`. -/
  choose : G → ProbComp (G × G × St)
  /-- Given `(st, E_i, ct_s)`, guess the challenge bit. -/
  guess : St → G → CTStatic → Experiment

section IdentityHiding

variable {G K D PSK CTStatic CTEmpty St : Type} {q : ℕ}
  [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype G] [DecidableEq G]
  [Fintype K] [Nonempty K] [DecidableEq K]
  (S : NoiseCompilerScheme G q K D PSK CTStatic CTEmpty)

/-- Prefix state of `IK` (`isPSK = false`) or `IKpsk2` (`isPSK = true`) flight 1 immediately
before the `es` token: `MixHash(S_r)`, `MixHash(E_i)`, and (when `isPSK = true`) `MixKey(E_i)`. -/
@[expose] def ikPreESState (isPSK : Bool) (sRPub eIPub : G) : CompilerSymmetricState K D :=
  let st₀ := S.mixHash S.initState (S.encodeGroup sRPub)
  let st₁ := S.mixHash st₀ (S.encodeGroup eIPub)
  if isPSK then S.mixKey st₁ eIPub else st₁

omit [NeZero q] [Fintype G] [DecidableEq G] [Fintype K] [Nonempty K] [DecidableEq K] in
/-- **Compiler linkage for `IK` / `IKpsk2` flight-1 static-key encryption**: for both
`noisePatternIK` (`isPSK = false`) and `noisePatternIKpsk2` (`isPSK = true`), the wire tokens
emitted in flight 1 of `S.evalPattern` (and hence `S.runPattern` via `runPattern_eq_evalPattern`)
are `[.ephemeral (eI • g), .staticCipher ctS]`, where `ctS` is the exact ciphertext encrypted in
`noiseIKInitStaticIndExperiment`. -/
theorem evalPattern_ik_flight1_staticCipher (isPSK : Bool) (keys : HandshakeKeyBundle q PSK) :
    let p := if isPSK then noisePatternIKpsk2 else noisePatternIK
    let pre := S.ikPreESState isPSK (keys.sR • S.g) (keys.eI • S.g)
    let (_, kES) := S.hkdf2 pre.core.chainingKey ((keys.eI * keys.sR) • S.g)
    let ctS := S.aeadStatic.encrypt kES (keys.sI • S.g) pre.core.handshakeHash 0
    ∃ pl rest,
      (S.evalPattern p (HandshakeDHInputs.ofScalars S.g keys)).1 =
        ⟨[.ephemeral (keys.eI • S.g), .staticCipher ctS], pl⟩ :: rest := by
  cases isPSK <;> exact ⟨_, _, rfl⟩

/-- Passive initiator static-key confidentiality experiment for the flight-1 `[.e, .es, .s]` wire
prefix `(E_i, ct_s)` of `IK` (`isPSK = false`) and `IKpsk2` (`isPSK = true`), omitting the
trailing `ss`-encrypted empty payload. -/
@[expose] noncomputable def noiseIKInitStaticIndExperiment (isPSK : Bool)
    (A : NoiseInitStaticIndAdversary G CTStatic St) (b : Bool) : Experiment := do
  let sR ← $ᵗ ZMod q
  let eI ← $ᵗ ZMod q
  let (s0, s1, st) ← A.choose (sR • S.g)
  let pre := S.ikPreESState isPSK (sR • S.g) (eI • S.g)
  let (_, kES) := S.hkdf2 pre.core.chainingKey ((eI * sR) • S.g)
  let ctS := S.aeadStatic.encrypt kES (if b then s1 else s0) pre.core.handshakeHash 0
  A.guess st (eI • S.g) ctS

/-- One-time nonce-0 IND-CPA experiment for `S.aeadStatic`. -/
@[expose] noncomputable def aeadStaticOneTimeIndExperiment {StA : Type}
    (choose : ProbComp (G × G × D × StA)) (guess : StA → CTStatic → Experiment)
    (b : Bool) : Experiment := do
  let k ← $ᵗ K
  let (pt0, pt1, ad, st) ← choose
  let ct := S.aeadStatic.encrypt k (if b then pt1 else pt0) ad 0
  guess st ct

/-- One-time nonce-0 IND-CPA advantage for `S.aeadStatic`. -/
noncomputable abbrev aeadStaticOneTimeIndAdvantage {StA : Type}
    (choose : ProbComp (G × G × D × StA)) (guess : StA → CTStatic → Experiment) : ℝ≥0 :=
  Experiment.advantage (S.aeadStaticOneTimeIndExperiment choose guess false)
    (S.aeadStaticOneTimeIndExperiment choose guess true)

/-- DDH reduction for passive initiator static-key confidentiality in `IK` / `IKpsk2` flight 1. -/
@[expose] noncomputable def ikInitStaticToDDH (isPSK : Bool)
    (A : NoiseInitStaticIndAdversary G CTStatic St) (b : Bool) (X Y Z : G) : Experiment := do
  let (s0, s1, st) ← A.choose Y
  let pre := S.ikPreESState isPSK Y X
  let (_, kES) := S.hkdf2 pre.core.chainingKey Z
  let ctS := S.aeadStatic.encrypt kES (if b then s1 else s0) pre.core.handshakeHash 0
  A.guess st X ctS

/-- Dual-PRF reduction on `fun z ck => S.hkdf2 ck z` for `IK` / `IKpsk2` flight 1 static-key
confidentiality, drawing `(s_r, e_i)` from `sampleExp`. -/
@[expose] noncomputable def ikInitStaticToDualPRF (sampleExp : ProbComp (ZMod q)) (isPSK : Bool)
    (A : NoiseInitStaticIndAdversary G CTStatic St) (b : Bool) :
    ProbOracleComp (fun _ : K => K × K) Bool := do
  let eI ← ProbOracleComp.sample sampleExp
  let sR ← ProbOracleComp.sample sampleExp
  let (s0, s1, st) ← ProbOracleComp.sample (A.choose (sR • S.g))
  let pre := S.ikPreESState isPSK (sR • S.g) (eI • S.g)
  let (_, kES) ← ProbOracleComp.query pre.core.chainingKey
  let ctS := S.aeadStatic.encrypt kES (if b then s1 else s0) pre.core.handshakeHash 0
  ProbOracleComp.sample (A.guess st (eI • S.g) ctS)

/-- One-time `aeadStatic` choose-phase reduction for `IK` / `IKpsk2` flight 1. -/
@[expose] noncomputable def ikInitStaticToAEADChoose (sampleExp : ProbComp (ZMod q)) (isPSK : Bool)
    (A : NoiseInitStaticIndAdversary G CTStatic St) : ProbComp (G × G × D × (St × G)) := do
  let eI ← sampleExp
  let sR ← sampleExp
  let (s0, s1, st) ← A.choose (sR • S.g)
  let pre := S.ikPreESState isPSK (sR • S.g) (eI • S.g)
  return (s0, s1, pre.core.handshakeHash, (st, eI • S.g))

/-- One-time `aeadStatic` guess-phase reduction for `IK` / `IKpsk2` flight 1. -/
@[expose] def ikInitStaticToAEADGuess
    (A : NoiseInitStaticIndAdversary G CTStatic St) (stE : St × G) (ctS : CTStatic) : Experiment :=
  A.guess stE.1 stE.2 ctS

omit [DecidableEq G] in
/-- **Headline Theorem (`noiseIK_initStaticInd_adv_le`) — Passive Initiator Static-Key
Confidentiality for the `IK` / `IKpsk2` Flight-1 `(E_i, ct_s)` Prefix**: distinguishing candidate
initiator static keys `(S₀, S₁)` from the flight-1 ephemeral and static ciphertext `(E_i, ct_s)`
(linked to `evalPattern` via `evalPattern_ik_flight1_staticCipher`; excludes the trailing
`ss`-encrypted empty payload) reduces to DDH on `(e_i, s_r)`, Dual-PRF security of `hkdf2` keyed
by `es`, one-time nonce-0 IND-CPA security of `aeadStatic`, plus `4 * δ` exponent-sampling
transfer. -/
theorem noiseIK_initStaticInd_adv_le
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (isPSK : Bool) (A : NoiseInitStaticIndAdversary G CTStatic St) :
    Experiment.advantage (S.noiseIKInitStaticIndExperiment isPSK A false)
      (S.noiseIKInitStaticIndExperiment isPSK A true) ≤
      (ddhAdvantage q S.g (S.ikInitStaticToDDH isPSK A false) +
       PRF.advantage (fun z ck => S.hkdf2 ck z)
         (S.ikInitStaticToDualPRF sampleExp isPSK A false)) +
      S.aeadStaticOneTimeIndAdvantage (S.ikInitStaticToAEADChoose sampleExp isPSK A)
        (ikInitStaticToAEADGuess A) +
      (ddhAdvantage q S.g (S.ikInitStaticToDDH isPSK A true) +
       PRF.advantage (fun z ck => S.hkdf2 ck z)
         (S.ikInitStaticToDualPRF sampleExp isPSK A true)) +
      4 * δ := by
  have hSide (b : Bool) :
      Game.advantage (ProbComp.eval (S.noiseIKInitStaticIndExperiment isPSK A b))
        (ProbComp.eval (S.aeadStaticOneTimeIndExperiment
          (S.ikInitStaticToAEADChoose sampleExp isPSK A) (ikInitStaticToAEADGuess A) b)) ≤
        ddhAdvantage q S.g (S.ikInitStaticToDDH isPSK A b) +
        PRF.advantage (fun z ck => S.hkdf2 ck z)
          (S.ikInitStaticToDualPRF sampleExp isPSK A b) + 2 * δ := by
    have hDDHReal : ProbComp.eval (S.noiseIKInitStaticIndExperiment isPSK A b) =
        ProbComp.eval (ddhRealExperiment q S.g (S.ikInitStaticToDDH isPSK A b)) := by
      simp only [noiseIKInitStaticIndExperiment, ddhRealExperiment, ikInitStaticToDDH,
        ProbComp.eval_bind, ProbComp.eval_uniform]
      rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod q)) (PMF.uniformOfFintype (ZMod q))]
    have hRandToDual :
        Game.advantage
          (ProbComp.eval (ddhRandomExperiment q S.g (S.ikInitStaticToDDH isPSK A b)))
          (ProbComp.eval (PRF.realExperiment (fun z ck => S.hkdf2 ck z)
            (S.ikInitStaticToDualPRF sampleExp isPSK A b))) ≤ 2 * δ := by
      have hDualEq : ProbComp.eval (PRF.realExperiment (fun z ck => S.hkdf2 ck z)
            (S.ikInitStaticToDualPRF sampleExp isPSK A b)) =
          (ProbComp.eval sampleExp).bind fun eI =>
            (ProbComp.eval sampleExp).bind fun sR =>
              (PMF.uniformOfFintype G).bind fun z =>
                ProbComp.eval (S.ikInitStaticToDDH isPSK A b (eI • S.g) (sR • S.g) z) := by
        simp only [PRF.realExperiment, ikInitStaticToDualPRF, ikInitStaticToDDH,
          ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.run_bind,
          ProbOracleComp.run_sample, ProbOracleComp.run_query, ProbComp.eval_pure, pmf_norm]
        pmf_swap with eI sR z
        rfl
      have hDDHRand : ProbComp.eval (ddhRandomExperiment q S.g (S.ikInitStaticToDDH isPSK A b)) =
          (PMF.uniformOfFintype (ZMod q)).bind fun eI =>
            (PMF.uniformOfFintype (ZMod q)).bind fun sR =>
              (PMF.uniformOfFintype G).bind fun z =>
                ProbComp.eval (S.ikInitStaticToDDH isPSK A b (eI • S.g) (sR • S.g) z) := by
        simp only [ddhRandomExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
        refine congrArg _ (funext fun eI => congrArg _ (funext fun sR => ?_))
        exact uniformOfFintype_bind_smul hg fun z =>
          ProbComp.eval (S.ikInitStaticToDDH isPSK A b (eI • S.g) (sR • S.g) z)
      rw [hDualEq, hDDHRand]
      refine Game.closeTo_iff_advantage_le.mp ?_
      have h2 := hExp.bind fun eI _ => hExp.bind_left fun sR =>
        (PMF.uniformOfFintype G).bind fun z =>
          ProbComp.eval (S.ikInitStaticToDDH isPSK A b (eI • S.g) (sR • S.g) z)
      simpa only [two_mul, ENNReal.coe_add] using h2
    have hIdealEq : ProbComp.eval (PRF.idealExperiment
          (S.ikInitStaticToDualPRF sampleExp isPSK A b)) =
        ProbComp.eval (S.aeadStaticOneTimeIndExperiment
          (S.ikInitStaticToAEADChoose sampleExp isPSK A) (ikInitStaticToAEADGuess A) b) := by
      simp only [PRF.eval_idealExperiment_eq_runWith_memoize, ikInitStaticToDualPRF,
        aeadStaticOneTimeIndExperiment, ikInitStaticToAEADChoose, ikInitStaticToAEADGuess,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query,
        memoize, List.lookup, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
        pmf_norm, show (fun x : Bool => x) = id from rfl, PMF.map_id]
      simp_rw [← PMF.uniformOfFintype_prod]
      simp only [pmf_norm, Function.comp_def]
      pmf_hoist (occ := 2) (PMF.uniformOfFintype K)
      refine congrArg _ (funext fun kES => congrArg _ (funext fun eI =>
        congrArg _ (funext fun sR => congrArg _ (funext fun ⟨s0, s1, st⟩ => ?_))))
      exact PMF.bind_const _ _
    rw [hDDHReal, ← hIdealEq]
    game_trans [
      ProbComp.eval (ddhRandomExperiment q S.g (S.ikInitStaticToDDH isPSK A b)),
      ProbComp.eval (PRF.realExperiment (fun z ck => S.hkdf2 ck z)
        (S.ikInitStaticToDualPRF sampleExp isPSK A b))]
      using [le_rfl, hRandToDual, le_rfl]
    exact le_of_eq (by simp only [ddhAdvantage, PRF.advantage]; ring)
  rw [Experiment.advantage]
  game_trans [
    ProbComp.eval (S.aeadStaticOneTimeIndExperiment
      (S.ikInitStaticToAEADChoose sampleExp isPSK A) (ikInitStaticToAEADGuess A) false),
    ProbComp.eval (S.aeadStaticOneTimeIndExperiment
      (S.ikInitStaticToAEADChoose sampleExp isPSK A) (ikInitStaticToAEADGuess A) true)]
    using [hSide false, le_rfl, Game.advantage_comm _ _ ▸ hSide true]

end IdentityHiding

/-! ### 5. Minimal defensive counterexamples separating Noise patterns and checks -/

section DefensiveCounterexamples

variable {G K D PSK CTStatic CTEmpty : Type} {q : ℕ}
  [AddCommGroup G] [Module (ZMod q) G]
  (S : NoiseCompilerScheme G q K D PSK CTStatic CTEmpty)

/-- **Defensive Counterexample 1 (`noiseNK_unauthenticated_initiator_counterexample`)**: in
`Noise_NK` (`← s; ...; → e, es; ← e, ee`), the interactive execution `runPattern` is completely
independent of the initiator's static private key `s_i` (`s_i` is never read), the responder
always accepts with `peerStatic = none` for *any* arbitrary unauthenticated initiator key
`s_fake : ZMod q`, and both sides still derive identical transport keys. This formally separates
`Noise_NK` from mutually authenticated patterns (`Noise_XX`, `Noise_IK`, `Noise_IKpsk2`). -/
theorem noiseNK_unauthenticated_initiator_counterexample
    (hS : S.aeadStatic.Correct) (hE : S.aeadEmpty.Correct)
    (sI₁ sI₂ sR eI eR : ZMod q) (psk : PSK) :
    S.runPattern noisePatternNK ⟨sI₁, sR, eI, eR, psk⟩ =
      S.runPattern noisePatternNK ⟨sI₂, sR, eI, eR, psk⟩ ∧
    ∃ sessI sessR,
      S.runPattern noisePatternNK ⟨sI₁, sR, eI, eR, psk⟩ =
        ⟨some sessI, some sessR, (S.evalPattern noisePatternNK
          (HandshakeDHInputs.ofScalars S.g ⟨sI₁, sR, eI, eR, psk⟩)).1⟩ ∧
      sessR.peerStatic = none ∧
      sessI.transportKeys = sessR.transportKeys := by
  dsimp only [NonceCipher.Correct] at hE
  have hcomm (a b : ZMod q) : a • (b • S.g) = b • (a • S.g) := by
    rw [smul_smul, smul_smul, mul_comm]
  have hIndep : S.runPattern noisePatternNK ⟨sI₁, sR, eI, eR, psk⟩ =
      S.runPattern noisePatternNK ⟨sI₂, sR, eI, eR, psk⟩ := by
    simp [runPattern, noisePatternNK, initPreMessagesState, runMessages, writeMessage,
      readMessage, writeTokens, readTokens, writeToken, readToken, encryptAndHashPayload,
      decryptAndHashPayload, mixHash, mixKey, HandshakeDHInputs.ofScalars, hcomm eI sR,
      hcomm eI eR, hE]
  refine ⟨hIndep, ?_⟩
  obtain ⟨sessI, sessR, hrun, _, _, _, _, hkI, hkR⟩ :=
    S.runPattern_eq_evalPattern hS hE (p := noisePatternNK) (by decide) ⟨sI₁, sR, eI, eR, psk⟩
  refine ⟨sessI, sessR, hrun, ?_, hkI.trans hkR.symm⟩
  have hNK : (S.runPattern noisePatternNK ⟨sI₁, sR, eI, eR, psk⟩).respSession.map
      CompiledSession.peerStatic = some none := by
    simp [runPattern, noisePatternNK, initPreMessagesState, runMessages, writeMessage,
      readMessage, writeTokens, readTokens, writeToken, readToken, encryptAndHashPayload,
      decryptAndHashPayload, mixHash, mixKey, HandshakeDHInputs.ofScalars, hcomm eI sR,
      hcomm eI eR, hE]
  rw [hrun] at hNK
  exact Option.some.inj hNK

/-- Explicit passive Forward Secrecy distinguisher against `noisePatternIKNoEE` (which omits `ee`):
using only the compromised static private keys `(s_i, s_r)` and the public ephemerals `(E_i, E_r)`
extracted from the wire transcript, recomputes `es = s_r • E_i`, `ss = (s_i * s_r) • g`, and
`se = s_i • E_r` without knowing `e_i` or `e_r`, derives the exact real transport keys `kReal`,
and outputs `decide (v.challengeKeys = kReal)`. -/
@[expose] def ikNoEEFSAttack [DecidableEq K]
    (v : NoiseFSView G q K D PSK CTStatic CTEmpty) : Experiment :=
  match v.transcript with
  | [msg1, msg2] =>
    match msg1.wireTokens, msg2.wireTokens with
    | [.ephemeral eIPub, _], [.ephemeral eRPub] =>
      let inp : HandshakeDHInputs G PSK :=
        ⟨v.initStaticPriv • S.g, v.respStaticPriv • S.g, eIPub, eRPub,
         0, v.respStaticPriv • eIPub, v.initStaticPriv • eRPub,
         (v.initStaticPriv * v.respStaticPriv) • S.g, v.psk⟩
      let (_, stF) := S.evalPattern noisePatternIKNoEE inp
      pure (decide (v.challengeKeys = S.split stF))
    | _, _ => pure false
  | _ => pure false

/-- **Defensive Counterexample 2 (`noiseIKNoEE_breaks_forwardSecrecy_counterexample`)**: omitting
the `ee` token from `Noise_IK` (`noisePatternIKNoEE`) completely destroys Forward Secrecy: the
explicit passive attacker `ikNoEEFSAttack` recovers the exact real transport keys with probability
`1` in the real world and guesses them with probability `|K × K|⁻¹` in the ideal world, achieving
exact distinguishing advantage `1 - (Fintype.card (K × K) : ℝ≥0)⁻¹`. -/
theorem noiseIKNoEE_breaks_forwardSecrecy_counterexample
    [NeZero q] [Fintype K] [Nonempty K] [DecidableEq K] [Fintype PSK] [Nonempty PSK] :
    Experiment.advantage (S.noiseFSExperiment noisePatternIKNoEE S.ikNoEEFSAttack false)
      (S.noiseFSExperiment noisePatternIKNoEE S.ikNoEEFSAttack true) =
      1 - (Fintype.card (K × K) : ℝ≥0)⁻¹ := by
  have hRecomp : ∀ (sI sR eI eR : ZMod q) (psk : PSK) (keys : K × K),
      let (tr, stF) := S.evalPattern noisePatternIKNoEE
        (HandshakeDHInputs.ofScalars S.g ⟨sI, sR, eI, eR, psk⟩)
      S.ikNoEEFSAttack ⟨sI, sR, psk, tr, stF.core.handshakeHash, keys⟩ =
        pure (decide (keys = S.split stF)) := by
    intro sI sR eI eR psk keys
    have hSame : S.evalPattern noisePatternIKNoEE
        ⟨sI • S.g, sR • S.g, eI • S.g, eR • S.g, 0, sR • (eI • S.g), sI • (eR • S.g),
          (sI * sR) • S.g, psk⟩ =
        S.evalPattern noisePatternIKNoEE
          (HandshakeDHInputs.ofScalars S.g ⟨sI, sR, eI, eR, psk⟩) := by
      simp only [evalPattern]
      have hc := S.evalPatternWith_congr_inp noisePatternIKNoEE
        (inp₁ := ⟨sI • S.g, sR • S.g, eI • S.g, eR • S.g, 0, sR • (eI • S.g), sI • (eR • S.g),
          (sI * sR) • S.g, psk⟩)
        (inp₂ := HandshakeDHInputs.ofScalars S.g ⟨sI, sR, eI, eR, psk⟩)
        0 0 [] rfl rfl rfl rfl fun i hi _ st => by
          have hmem : noisePatternIKNoEE.mixSchedule[i] ∈ [.dhES, .dhSS, .dhSE] :=
            List.getElem_mem hi
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h <;> (
            rw [h]
            simp only [applyMixEvent, HandshakeDHInputs.ofScalars, HandshakeDHInputs.mixGroupInput,
              smul_smul, mul_comm])
      exact congrArg (fun r => (r.1, r.2.1)) hc
    have hTrEq : ∃ ctS p1 p2,
        (S.evalPattern noisePatternIKNoEE
          (HandshakeDHInputs.ofScalars S.g ⟨sI, sR, eI, eR, psk⟩)).1 =
          [⟨[.ephemeral (eI • S.g), ctS], p1⟩, ⟨[.ephemeral (eR • S.g)], p2⟩] :=
      ⟨_, _, _, rfl⟩
    obtain ⟨ctS, p1, p2, hTrEq⟩ := hTrEq
    dsimp only
    rw [hTrEq]
    simp only [ikNoEEFSAttack, congrArg Prod.snd hSame]
  have hReal : Game.succProbability
      (ProbComp.eval (S.noiseFSExperiment noisePatternIKNoEE S.ikNoEEFSAttack false)) = 1 := by
    have hEval : ProbComp.eval (S.noiseFSExperiment noisePatternIKNoEE S.ikNoEEFSAttack false) =
        PMF.pure true := by
      simp only [noiseFSExperiment, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm, hRecomp, decide_true, PMF.bind_const]
    rw [hEval]
    simp [Game.succProbability]
  have hIdeal : Game.succProbability
      (ProbComp.eval (S.noiseFSExperiment noisePatternIKNoEE S.ikNoEEFSAttack true)) =
      (Fintype.card (K × K) : ℝ≥0)⁻¹ := by
    have hTrue : (ProbComp.eval (S.noiseFSExperiment noisePatternIKNoEE S.ikNoEEFSAttack true))
        true = (Fintype.card (K × K) : ENNReal)⁻¹ := by
      simp only [noiseFSExperiment, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform]
      have hInner : ∀ target : K × K,
          ((PMF.uniformOfFintype (K × K)).bind fun k => PMF.pure (decide (k = target))) true =
            (Fintype.card (K × K) : ENNReal)⁻¹ := fun target => by
        simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply]
        rw [tsum_eq_single target]
        · simp
        · intro k hne; simp [hne]
      refine Probability.PMF.bind_apply_of_forall _ fun sI =>
        Probability.PMF.bind_apply_of_forall _ fun sR =>
          Probability.PMF.bind_apply_of_forall _ fun eI =>
            Probability.PMF.bind_apply_of_forall _ fun eR =>
              Probability.PMF.bind_apply_of_forall _ fun psk => ?_
      simp only [hRecomp, ProbComp.eval_pure]
      exact hInner _
    simp only [Game.succProbability, hTrue, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  rw [Experiment.advantage, Game.advantage_eq_tsub_of_le (by
    rw [hReal, hIdeal]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := K × K))), hReal, hIdeal]

/-- **Defensive Counterexample 3 (`noise_omitted_mixHash_transcript_binding_counterexample`)**:
interactive `writeMessage`/`readMessage` transcript-binding separation on real `Noise_XX` with
genuinely realizable scalar keys `(sI, sR, e₁, e₂, eR, psk)` satisfying `e₁ • g ≠ e₂ • g` and
`eR • (e₁ • g) = eR • (e₂ • g)` and `sR • (e₁ • g) = sR • (e₂ • g)` (for example `eR = sR = 0` in
any group, or Curve25519 low-order cofactor-8 torsion `e₂ = e₁ + T`):
1. When `MixHash` is omitted (`SNoMix := { S with mixHashOp := fun h _ => h }`), an active MITM
   swapping flight 1 from `m₁ = ⟨[.ephemeral (e₁ • g)], none⟩` to
   `m₁' = ⟨[.ephemeral (e₂ • g)], none⟩ ≠ m₁` completes all three `Noise_XX` flights via real
   `writeMessage`/`readMessage` on both parties with **identical** final `handshakeHash` and
   **identical** split transport keys despite Alice and Bob processing distinct transcripts.
2. With real `MixHash` (`S`), an AD-authenticating `aeadStatic`, and first-flight hash separation
   `hHashSep`, Alice's `readMessage` deterministically **rejects (`= none`)** flight 2. -/
theorem noise_omitted_mixHash_transcript_binding_counterexample
    (hS : S.aeadStatic.Correct) (hE : S.aeadEmpty.Correct)
    (hADStatic : ∀ k pt ad₁ ad₂ n, ad₁ ≠ ad₂ →
      S.aeadStatic.decrypt k (S.aeadStatic.encrypt k pt ad₁ n) ad₂ n = none)
    (sI sR e₁ e₂ eR : ZMod q) (psk : PSK)
    (hNe : e₁ • S.g ≠ e₂ • S.g)
    (hCollE : eR • (e₁ • S.g) = eR • (e₂ • S.g))
    (hCollS : sR • (e₁ • S.g) = sR • (e₂ • S.g))
    (hHashSep :
      let h1 (e : G) :=
        (S.encryptAndHashPayload (S.mixHash S.initState (S.encodeGroup e))).2.core.handshakeHash
      S.mixHashOp (h1 (e₁ • S.g)) (S.encodeGroup (eR • S.g)) ≠
        S.mixHashOp (h1 (e₂ • S.g)) (S.encodeGroup (eR • S.g))) :
    let SNoMix : NoiseCompilerScheme G q K D PSK CTStatic CTEmpty :=
      { S with mixHashOp := fun h _ => h }
    let f1 : MessagePattern := ⟨.initiator, [.e]⟩
    let f2 : MessagePattern := ⟨.responder, [.e, .ee, .s, .es]⟩
    let f3 : MessagePattern := ⟨.initiator, [.s, .se]⟩
    let ksI₀ : PartyKeyState G q := ⟨sI, e₁, none, none⟩
    let ksR₀ : PartyKeyState G q := ⟨sR, eR, none, none⟩
    let m₁' : CompiledMessage G CTStatic CTEmpty := ⟨[.ephemeral (e₂ • S.g)], none⟩
    (∃ m₁ m₂ m₃ stI₁ ksR₁ stR₁ stR₂ ksI₂ stI₂ stI₃ ksR₃ stR₃,
      m₁ ≠ m₁' ∧
      SNoMix.writeMessage false psk f1 ksI₀ SNoMix.initState = some (m₁, stI₁) ∧
      SNoMix.readMessage false psk f1 ksR₀ SNoMix.initState m₁' = some (ksR₁, stR₁) ∧
      SNoMix.writeMessage false psk f2 ksR₁ stR₁ = some (m₂, stR₂) ∧
      SNoMix.readMessage false psk f2 ksI₀ stI₁ m₂ = some (ksI₂, stI₂) ∧
      SNoMix.writeMessage false psk f3 ksI₂ stI₂ = some (m₃, stI₃) ∧
      SNoMix.readMessage false psk f3 ksR₁ stR₂ m₃ = some (ksR₃, stR₃) ∧
      stI₃.core.handshakeHash = stR₃.core.handshakeHash ∧
      SNoMix.split stI₃ = SNoMix.split stR₃) ∧
    (∃ m₁ m₂ stI₁ ksR₁ stR₁ stR₂,
      m₁ ≠ m₁' ∧
      S.writeMessage false psk f1 ksI₀ S.initState = some (m₁, stI₁) ∧
      S.readMessage false psk f1 ksR₀ S.initState m₁' = some (ksR₁, stR₁) ∧
      S.writeMessage false psk f2 ksR₁ stR₁ = some (m₂, stR₂) ∧
      S.readMessage false psk f2 ksI₀ stI₁ m₂ = none) := by
  have hcomm (a b : ZMod q) : a • (b • S.g) = b • (a • S.g) := by
    rw [smul_smul, smul_smul, mul_comm]
  have hM1Ne : (⟨[.ephemeral (e₁ • S.g)], none⟩ : CompiledMessage G CTStatic CTEmpty) ≠
      ⟨[.ephemeral (e₂ • S.g)], none⟩ := by
    intro heq
    exact hNe (WireToken.ephemeral.inj (List.cons.inj (CompiledMessage.mk.inj heq).1).1)
  dsimp only [NonceCipher.Correct] at hS hE
  refine ⟨?_, ?_⟩
  · set SNoMix : NoiseCompilerScheme G q K D PSK CTStatic CTEmpty :=
      { S with mixHashOp := fun h _ => h }
    set ck₁ := (S.hkdf2 S.initChainingKey (eR • (e₂ • S.g))).1
    set k₁ := (S.hkdf2 S.initChainingKey (eR • (e₂ • S.g))).2
    set ck₂ := (S.hkdf2 ck₁ (sR • (e₂ • S.g))).1
    set k₂ := (S.hkdf2 ck₁ (sR • (e₂ • S.g))).2
    set ck₃ := (S.hkdf2 ck₂ (sI • (eR • S.g))).1
    set k₃ := (S.hkdf2 ck₂ (sI • (eR • S.g))).2
    set m₂ : CompiledMessage G CTStatic CTEmpty :=
      ⟨[.ephemeral (eR • S.g), .staticCipher (S.aeadStatic.encrypt k₁ (sR • S.g) S.initHash 0)],
        some (S.aeadEmpty.encrypt k₂ () S.initHash 0)⟩
    set m₃ : CompiledMessage G CTStatic CTEmpty :=
      ⟨[.staticCipher (S.aeadStatic.encrypt k₂ (sI • S.g) S.initHash 1)],
        some (S.aeadEmpty.encrypt k₃ () S.initHash 0)⟩
    have hw1 : SNoMix.writeMessage false psk ⟨.initiator, [.e]⟩ ⟨sI, e₁, none, none⟩
        SNoMix.initState = some (⟨[.ephemeral (e₁ • S.g)], none⟩, SNoMix.initState) := by
      simp [SNoMix, writeMessage, writeTokens, writeToken, encryptAndHashPayload, mixHash,
        initState]
    have hr1 : SNoMix.readMessage false psk ⟨.initiator, [.e]⟩ ⟨sR, eR, none, none⟩
        SNoMix.initState ⟨[.ephemeral (e₂ • S.g)], none⟩ =
        some (⟨sR, eR, none, some (e₂ • S.g)⟩, SNoMix.initState) := by
      simp [SNoMix, readMessage, readTokens, readToken, decryptAndHashPayload, mixHash, initState]
    have hw2 : SNoMix.writeMessage false psk ⟨.responder, [.e, .ee, .s, .es]⟩
        ⟨sR, eR, none, some (e₂ • S.g)⟩ SNoMix.initState =
        some (m₂, ⟨⟨ck₂, S.initHash⟩, some k₂, 1⟩) := by
      simp [SNoMix, m₂, ck₁, k₁, ck₂, k₂, writeMessage, writeTokens, writeToken,
        encryptAndHashStatic, encryptAndHashPayload, mixHash, mixKey, initState]
    have hr2 : SNoMix.readMessage false psk ⟨.responder, [.e, .ee, .s, .es]⟩
        ⟨sI, e₁, none, none⟩ SNoMix.initState m₂ =
        some (⟨sI, e₁, some (sR • S.g), some (eR • S.g)⟩, ⟨⟨ck₂, S.initHash⟩, some k₂, 1⟩) := by
      simp [SNoMix, m₂, ck₁, k₁, ck₂, k₂, readMessage, readTokens, readToken,
        decryptAndHashStatic, decryptAndHashPayload, mixHash, mixKey, initState,
        hcomm e₁ eR, hCollE, hS, hcomm e₁ sR, hCollS, hE]
    have hw3 : SNoMix.writeMessage false psk ⟨.initiator, [.s, .se]⟩
        ⟨sI, e₁, some (sR • S.g), some (eR • S.g)⟩ ⟨⟨ck₂, S.initHash⟩, some k₂, 1⟩ =
        some (m₃, ⟨⟨ck₃, S.initHash⟩, some k₃, 1⟩) := by
      simp [SNoMix, m₃, ck₃, k₃, writeMessage, writeTokens, writeToken,
        encryptAndHashStatic, encryptAndHashPayload, mixHash, mixKey]
    have hr3 : SNoMix.readMessage false psk ⟨.initiator, [.s, .se]⟩
        ⟨sR, eR, none, some (e₂ • S.g)⟩ ⟨⟨ck₂, S.initHash⟩, some k₂, 1⟩ m₃ =
        some (⟨sR, eR, some (sI • S.g), some (e₂ • S.g)⟩, ⟨⟨ck₃, S.initHash⟩, some k₃, 1⟩) := by
      simp [SNoMix, m₃, ck₃, k₃, readMessage, readTokens, readToken,
        decryptAndHashStatic, decryptAndHashPayload, mixHash, mixKey, hcomm eR sI, hS, hE]
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, hM1Ne, hw1, hr1, hw2, hr2, hw3, hr3, rfl, rfl⟩
  · set stI₁ := (S.encryptAndHashPayload (S.mixHash S.initState (S.encodeGroup (e₁ • S.g)))).2
    set stR₁ := (S.encryptAndHashPayload (S.mixHash S.initState (S.encodeGroup (e₂ • S.g)))).2
    have hw1 : S.writeMessage false psk ⟨.initiator, [.e]⟩ ⟨sI, e₁, none, none⟩ S.initState =
        some (⟨[.ephemeral (e₁ • S.g)], none⟩, stI₁) := by
      simp [stI₁, writeMessage, writeTokens, writeToken, encryptAndHashPayload, mixHash, initState]
    have hr1 : S.readMessage false psk ⟨.initiator, [.e]⟩ ⟨sR, eR, none, none⟩ S.initState
        ⟨[.ephemeral (e₂ • S.g)], none⟩ = some (⟨sR, eR, none, some (e₂ • S.g)⟩, stR₁) := by
      simp [stR₁, readMessage, readTokens, readToken, decryptAndHashPayload,
        encryptAndHashPayload, mixHash, initState]
    set stR2e := S.mixKey (S.mixHash stR₁ (S.encodeGroup (eR • S.g))) (eR • (e₂ • S.g))
    set stR2s := (S.encryptAndHashStatic stR2e (sR • S.g)).2
    set stR2es := S.mixKey stR2s (sR • (e₂ • S.g))
    set m₂ : CompiledMessage G CTStatic CTEmpty :=
      ⟨[.ephemeral (eR • S.g), (S.encryptAndHashStatic stR2e (sR • S.g)).1],
        (S.encryptAndHashPayload stR2es).1⟩
    have hw2 : S.writeMessage false psk ⟨.responder, [.e, .ee, .s, .es]⟩
        ⟨sR, eR, none, some (e₂ • S.g)⟩ stR₁ =
        some (m₂, (S.encryptAndHashPayload stR2es).2) := by
      simp [m₂, stR2e, stR2s, stR2es, writeMessage, writeTokens, writeToken]
    have hr2 : S.readMessage false psk ⟨.responder, [.e, .ee, .s, .es]⟩
        ⟨sI, e₁, none, none⟩ stI₁ m₂ = none := by
      have hckI : stI₁.core.chainingKey = S.initChainingKey := by simp [stI₁, initState]
      have hckR : stR₁.core.chainingKey = S.initChainingKey := by simp [stR₁, initState]
      have hAD : S.mixHashOp stR₁.core.handshakeHash (S.encodeGroup (eR • S.g)) ≠
          S.mixHashOp stI₁.core.handshakeHash (S.encodeGroup (eR • S.g)) := hHashSep.symm
      simp [m₂, stR2e, readMessage, readTokens, readToken, encryptAndHashStatic,
        decryptAndHashStatic, mixHash, mixKey, hckI, hckR, hcomm e₁ eR, hCollE,
        hADStatic _ _ _ _ _ hAD]
    exact ⟨_, _, _, _, _, _, hM1Ne, hw1, hr1, hw2, hr2⟩

end DefensiveCounterexamples

end Cslib.Crypto.Protocols.Handshake.NoiseCompiler.NoiseCompilerScheme
