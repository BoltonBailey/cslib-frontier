/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Crypto.Protocols.Handshake.HandshakeEfficiency
public import CslibFrontier.Crypto.Protocols.Handshake.NoiseCompiler.Security
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Efficiency Certificates for Parametric Noise Pattern Compiler Reductions

Fixed-parameter strict-PPT (`IsPPTOn`) and strict oracle-PPT (`IsOraclePPTOn`, lowered to word
oracles via `Cslib.OracleCodec.toWord`) efficiency certificates for every explicit security
reduction in `CslibFrontier.Crypto.Protocols.Handshake.NoiseCompiler.SuffixEngine` and
`CslibFrontier.Crypto.Protocols.Handshake.NoiseCompiler.Security`, together with a concrete
odd-prime non-vacuity witness (`G = ZMod 7`, `q = 7`) using `ProbComp.sampleModNat`,
`isPPTOn_sampleModNat`, and `closeTo_uniform_sampleModNat`.

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.NoiseCompilerEncCtx`: fixed-parameter encoding,
  `sampleExp`, and primitive-PPT context for a `NoiseCompilerScheme`.
* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.encWireToken`, `encCompiledMessage`,
  `encHandshakeDHInputs`, `encNoiseFSView`, `encNoisePSKView`: polynomial-time encodings for
  parametric Noise wire messages, DH inputs, and adversary views.

## Main results

* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.computable_evalPatternWith`,
  `computable_evalPattern`: polynomial-time evaluation of `evalPatternWith` and `evalPattern`
  for every fixed `HandshakePattern`.
* Strict-PPT and strict oracle-PPT certificates for all suffix-engine and security reductions
  (`isPPTOn_sampleOverrides`, `isOraclePPTOn_suffixStepPRF2`, `isOraclePPTOn_suffixStepPRF3`,
  `isPPTOn_suffixSplitKDF`, `isPPTOn_dhAnchorBase`, `isPPTOn_dhAnchorToDDH`,
  `isOraclePPTOn_dhAnchorToDualPRF`, `isPPTOn_fsCtxSampler`, `computable_fsMkInputs`,
  `isPPTOn_fsViewAdapter`, `isPPTOn_pskBase`, `isPPTOn_pskViewAdapter`,
  `isOraclePPTOn_pskToDualPRF`, `isPPTOn_kciCtxSampler`, `computable_respKCIMkInputs`,
  `computable_initKCIMkInputs`, `isPPTOn_kciPhase2Adapter`, `isPPTOn_ikInitStaticToDDH`,
  `isOraclePPTOn_ikInitStaticToDualPRF`, `isPPTOn_ikInitStaticToAEADChoose`,
  `isPPTOn_ikInitStaticToAEADGuess`, and `isPPTOn_ikNoEEFSAttack`).
-/

public section

namespace Cslib.Crypto.Protocols.Handshake.NoiseCompiler

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.Handshake Cslib.Probability Turing.MultiTapeTM
open NoiseCompilerScheme

/-! ### 1. Encodings for Noise compiler wire types and adversary views -/

section Encodings

variable {G K D PSK CTStatic CTEmpty : Type} {q : ℕ}

/-- Sum representation of `WireToken G CTStatic`: `ephemeral` maps to `Sum.inl`, `staticPlain` to
`Sum.inr ∘ Sum.inl`, and `staticCipher` to `Sum.inr ∘ Sum.inr`. -/
@[expose] def wireTokenToSum : WireToken G CTStatic → G ⊕ (G ⊕ CTStatic)
  | .ephemeral pk => Sum.inl pk
  | .staticPlain pk => Sum.inr (Sum.inl pk)
  | .staticCipher ct => Sum.inr (Sum.inr ct)

/-- Polynomial-time encoding of `WireToken G CTStatic` via right-nested `encSum`. -/
@[expose] def encWireToken (encG : G ↪ List Bool) (encS : CTStatic ↪ List Bool) :
    WireToken G CTStatic ↪ List Bool :=
  ⟨fun wt => encSum encG (encSum encG encS) (wireTokenToSum wt), fun a b h => by
    have hsum := (encSum encG (encSum encG encS)).injective h
    cases a <;> cases b <;> simp only [wireTokenToSum, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq] at hsum
    all_goals subst_vars; rfl⟩

/-- Constructing `WireToken.ephemeral` is polynomial-time under `encWireToken`. -/
theorem computable_wireToken_ephemeral (encG : G ↪ List Bool) (encS : CTStatic ↪ List Bool) :
    ComputableInPolyTime (WireToken.ephemeral (G := G) (CTStatic := CTStatic))
      encG (encWireToken encG encS) :=
  (ComputableInPolyTime.sumInl encG (encSum encG encS)).of_enc_eq fun _ => rfl

/-- Constructing `WireToken.staticPlain` is polynomial-time under `encWireToken`. -/
theorem computable_wireToken_staticPlain (encG : G ↪ List Bool) (encS : CTStatic ↪ List Bool) :
    ComputableInPolyTime (WireToken.staticPlain (G := G) (CTStatic := CTStatic))
      encG (encWireToken encG encS) :=
  ((ComputableInPolyTime.sumInr encG (encSum encG encS)).comp
    (ComputableInPolyTime.sumInl encG encS)).of_enc_eq fun _ => rfl

/-- Constructing `WireToken.staticCipher` is polynomial-time under `encWireToken`. -/
theorem computable_wireToken_staticCipher (encG : G ↪ List Bool) (encS : CTStatic ↪ List Bool) :
    ComputableInPolyTime (WireToken.staticCipher (G := G) (CTStatic := CTStatic))
      encS (encWireToken encG encS) :=
  ((ComputableInPolyTime.sumInr encG (encSum encG encS)).comp
    (ComputableInPolyTime.sumInr encG encS)).of_enc_eq fun _ => rfl

/-- Converting `WireToken` to its sum representation is polynomial-time under `encWireToken`. -/
theorem computable_wireTokenToSum (encG : G ↪ List Bool) (encS : CTStatic ↪ List Bool) :
    ComputableInPolyTime (wireTokenToSum (G := G) (CTStatic := CTStatic))
      (encWireToken encG encS) (encSum encG (encSum encG encS)) :=
  ComputableInPolyTime.id'.of_enc_eq fun _ => rfl

/-- Polynomial-time encoding of `CompiledMessage`. -/
enc_structure encCompiledMessage (encG : G ↪ List Bool) (encS : CTStatic ↪ List Bool)
    (encE : CTEmpty ↪ List Bool) :
    CompiledMessage G CTStatic CTEmpty where
  wireTokens : (encList (encWireToken encG encS)), payload : (encOption encE)

/-- Polynomial-time encoding of `NoiseSymmetricState`. -/
enc_structure encCompilerCoreState (encK : K ↪ List Bool) (encD : D ↪ List Bool) :
    NoiseSymmetricState K D where
  chainingKey : encK, handshakeHash : encD

/-- Polynomial-time encoding of `CompilerSymmetricState`. -/
enc_structure encCompilerSymmetricState (encK : K ↪ List Bool) (encD : D ↪ List Bool) :
    CompilerSymmetricState K D where
  core : (encCompilerCoreState encK encD), cipherKey : (encOption encK), nonce : encNat

/-- Polynomial-time encoding of `HandshakeDHInputs`. -/
enc_structure encHandshakeDHInputs (encG : G ↪ List Bool) (encPSK : PSK ↪ List Bool) :
    HandshakeDHInputs G PSK where
  sIPub : encG, sRPub : encG, eIPub : encG, eRPub : encG,
  dhEE : encG, dhES : encG, dhSE : encG, dhSS : encG, psk : encPSK

/-- Polynomial-time encoding of `EvalAcc`. -/
enc_structure encEvalAcc (encG : G ↪ List Bool) (encK : K ↪ List Bool) (encD : D ↪ List Bool)
    (encS : CTStatic ↪ List Bool) :
    EvalAcc G K D CTStatic where
  sym : (encCompilerSymmetricState encK encD), mixIdx : encNat, capturedCK : encK,
  wireRev : (encList (encWireToken encG encS))

/-- Polynomial-time encoding of `NoiseFSView`. -/
enc_structure encNoiseFSView (encExp : ZMod q ↪ List Bool) (encG : G ↪ List Bool)
    (encK : K ↪ List Bool) (encD : D ↪ List Bool) (encPSK : PSK ↪ List Bool)
    (encS : CTStatic ↪ List Bool) (encE : CTEmpty ↪ List Bool) :
    NoiseFSView G q K D PSK CTStatic CTEmpty where
  initStaticPriv : encExp, respStaticPriv : encExp, psk : encPSK,
  transcript : (encList (encCompiledMessage encG encS encE)),
  handshakeHash : encD, challengeKeys : (encProd encK encK)

/-- Polynomial-time encoding of `NoisePSKView`. -/
enc_structure encNoisePSKView (encExp : ZMod q ↪ List Bool) (encG : G ↪ List Bool)
    (encK : K ↪ List Bool) (encD : D ↪ List Bool) (encS : CTStatic ↪ List Bool)
    (encE : CTEmpty ↪ List Bool) :
    NoisePSKView G q K D CTStatic CTEmpty where
  initStaticPriv : encExp, respStaticPriv : encExp,
  initEphemPriv : encExp, respEphemPriv : encExp,
  transcript : (encList (encCompiledMessage encG encS encE)),
  handshakeHash : encD, challengeKeys : (encProd encK encK)

end Encodings

/-! ### 2. Fixed-parameter encoding and primitive-PPT context (`NoiseCompilerEncCtx`) -/

/-- Fixed-parameter encoding, exponent-sampler, and primitive-PPT context for a
`NoiseCompilerScheme`. -/
structure NoiseCompilerEncCtx {G K D PSK CTStatic CTEmpty : Type} {q : ℕ} [NeZero q]
    [AddCommGroup G] [Module (ZMod q) G]
    [Fintype K] [Nonempty K] [Fintype D] [Nonempty D] [Fintype PSK] [Nonempty PSK]
    (S : NoiseCompilerScheme G q K D PSK CTStatic CTEmpty) (sampleExp : ProbComp (ZMod q)) where
  /-- Encoding of group elements. -/
  encG : G ↪ List Bool
  /-- Encoding of scalars in `ZMod q`. -/
  encExp : ZMod q ↪ List Bool
  /-- Encoding of symmetric keys. -/
  encK : K ↪ List Bool
  /-- Encoding of handshake digests. -/
  encD : D ↪ List Bool
  /-- Encoding of pre-shared keys. -/
  encPSK : PSK ↪ List Bool
  /-- Encoding of encrypted static-key ciphertexts. -/
  encS : CTStatic ↪ List Bool
  /-- Encoding of encrypted empty-payload ciphertexts. -/
  encE : CTEmpty ↪ List Bool
  /-- Strict-PPT fair-coin-realizable scalar sampler `sampleExp`. -/
  hSampleExp : IsPPTOn encUnit encExp (fun _ => sampleExp)
  /-- Strict-PPT uniform key sampler. -/
  hUnifK : IsPPTOn encUnit encK (fun _ => ProbComp.uniform K)
  /-- Strict-PPT uniform digest sampler. -/
  hUnifD : IsPPTOn encUnit encD (fun _ => ProbComp.uniform D)
  /-- Strict-PPT uniform PSK sampler. -/
  hUnifPSK : IsPPTOn encUnit encPSK (fun _ => ProbComp.uniform PSK)
  /-- Poly-time arbitrary scalar multiplication `(y, X) ↦ y • X`. -/
  hSmul2 : ComputableInPolyTime (fun p : ZMod q × G => p.1 • p.2) (encProd encExp encG) encG
  /-- Poly-time scalar multiplication in `ZMod q`. -/
  hMulExp : ComputableInPolyTime (fun p : ZMod q × ZMod q => p.1 * p.2)
    (encProd encExp encExp) encExp
  /-- Poly-time `hkdf2`. -/
  hHkdf2 : ComputableInPolyTime (fun p : K × G => S.hkdf2 p.1 p.2)
    (encProd encK encG) (encProd encK encK)
  /-- Poly-time `hkdf3`. -/
  hHkdf3 : ComputableInPolyTime (fun p : K × PSK => S.hkdf3 p.1 p.2)
    (encProd encK encPSK) (encProd encK (encProd encD encK))
  /-- Poly-time `splitOp`. -/
  hSplitOp : ComputableInPolyTime S.splitOp encK (encProd encK encK)
  /-- Poly-time `mixHashOp` on encoded group elements. -/
  hMixHashG : ComputableInPolyTime (fun p : D × G => S.mixHashOp p.1 (S.encodeGroup p.2))
    (encProd encD encG) encD
  /-- Poly-time `mixHashOp` on encoded digests. -/
  hMixHashD : ComputableInPolyTime (fun p : D × D => S.mixHashOp p.1 (S.encodeDigest p.2))
    (encProd encD encD) encD
  /-- Poly-time `mixHashOp` on encoded static ciphertexts. -/
  hMixHashS : ComputableInPolyTime (fun p : D × CTStatic => S.mixHashOp p.1 (S.encodeCTStatic p.2))
    (encProd encD encS) encD
  /-- Poly-time `mixHashOp` on encoded empty-payload ciphertexts. -/
  hMixHashE : ComputableInPolyTime (fun p : D × CTEmpty => S.mixHashOp p.1 (S.encodeCTEmpty p.2))
    (encProd encD encE) encD
  /-- Poly-time `mixHashOp` on the empty byte string `[]`. -/
  hMixHashEmpty : ComputableInPolyTime (fun h : D => S.mixHashOp h []) encD encD
  /-- Poly-time `aeadStatic.encrypt`. -/
  hEncStatic : ComputableInPolyTime (fun (k, pt, ad, n) => S.aeadStatic.encrypt k pt ad n)
    (encProd encK (encProd encG (encProd encD encNat))) encS
  /-- Poly-time `aeadEmpty.encrypt` on `()`. -/
  hEncEmpty : ComputableInPolyTime (fun (k, ad, n) => S.aeadEmpty.encrypt k () ad n)
    (encProd encK (encProd encD encNat)) encE

/-! ### 3. Polynomial-time pattern evaluation and `sampleOverrides` -/

section EvaluatorCerts

variable {G K D PSK CTStatic CTEmpty : Type} {q : ℕ} [NeZero q]
  [AddCommGroup G] [Module (ZMod q) G]
  [Fintype K] [Nonempty K] [Fintype D] [Nonempty D] [Fintype PSK] [Nonempty PSK]
  {S : NoiseCompilerScheme G q K D PSK CTStatic CTEmpty} {sampleExp : ProbComp (ZMod q)}
  (ctx : NoiseCompilerEncCtx S sampleExp)

/-- Wire-message list (transcript) encoding shorthand for `ctx`: framed `encList` of
`encCompiledMessage`. -/
abbrev NoiseCompilerEncCtx.encTranscript :=
  encList (encCompiledMessage ctx.encG ctx.encS ctx.encE)

/-- Override triple encoding shorthand `(ck, th, ek)` for `ctx`: right-nested `encProd` framing
`ck` (`ctx.encK`), then `th` (`ctx.encD`), followed by unframed `ek` (`ctx.encK`). -/
abbrev NoiseCompilerEncCtx.encOverride :=
  encProd ctx.encK (encProd ctx.encD ctx.encK)

/-- Symmetric-state encoding shorthand for `ctx`. -/
abbrev NoiseCompilerEncCtx.encSym := encCompilerSymmetricState ctx.encK ctx.encD

/-- DH-input bundle encoding shorthand for `ctx`. -/
abbrev NoiseCompilerEncCtx.encInp := encHandshakeDHInputs ctx.encG ctx.encPSK

/-- Forward-secrecy view encoding shorthand for `ctx`. -/
abbrev NoiseCompilerEncCtx.encFSView :=
  encNoiseFSView ctx.encExp ctx.encG ctx.encK ctx.encD ctx.encPSK ctx.encS ctx.encE

/-- Post-quantum PSK view encoding shorthand for `ctx`. -/
abbrev NoiseCompilerEncCtx.encPSKView :=
  encNoisePSKView ctx.encExp ctx.encG ctx.encK ctx.encD ctx.encS ctx.encE

/-- Encoded handshake output `(transcript, handshakeHash, (k₁, k₂))` for `ctx`: right-nested
`encProd` framing transcript, digest, and transport key pair. -/
abbrev NoiseCompilerEncCtx.encTranscriptOut :=
  encProd ctx.encTranscript (encProd ctx.encD (encProd ctx.encK ctx.encK))

/-- Encoded suffix-stage adversary input `(ctxVal, transcript, handshakeHash, (k₁, k₂))`: frames
context `encCtx` followed by `ctx.encTranscriptOut`. -/
abbrev NoiseCompilerEncCtx.encStageView {Ctx : Type} (encCtx : Ctx ↪ List Bool) :=
  encProd encCtx ctx.encTranscriptOut

/-- Encoded peer group-element pair `(X, Y)` for `ctx`. -/
abbrev NoiseCompilerEncCtx.encGroupPair := encProd ctx.encG ctx.encG

/-- Encoded Forward-Secrecy context `(s_i, s_r, psk)` for `ctx`: right-nested `encProd` framing
both static scalars followed by `ctx.encPSK`. -/
abbrev NoiseCompilerEncCtx.encFSCtx :=
  encProd ctx.encExp (encProd ctx.encExp ctx.encPSK)

/-- Encoded KCI context `(s_comp, psk, e_a, st₁)` for `ctx`: right-nested `encProd` framing the
compromised static scalar, `psk`, adversary ephemeral scalar, and phase-1 state `encSt₁`. -/
abbrev NoiseCompilerEncCtx.encKCICtx {St₁ : Type} (encSt₁ : St₁ ↪ List Bool) :=
  encProd ctx.encExp (encProd ctx.encPSK (encProd ctx.encExp encSt₁))

/-- Encoded DH-anchor input constructor argument `(X, Y, Z, ctxVal)` for `ctx`: right-nested
`encProd` framing the three group elements followed by `encCtx`. -/
abbrev NoiseCompilerEncCtx.encDHInputsArgs {Ctx : Type} (encCtx : Ctx ↪ List Bool) :=
  encProd ctx.encG (encProd ctx.encG (encProd ctx.encG encCtx))

/-- Encoded `IK`/`IKpsk2` flight-1 identity-hiding choose output `(S₀, S₁, st)` for `ctx`:
right-nested `encProd` framing both candidate static keys followed by `encSt`. -/
abbrev NoiseCompilerEncCtx.encIKChooseOut {St : Type} (encSt : St ↪ List Bool) :=
  encProd ctx.encG (encProd ctx.encG encSt)

/-- Encoded `IK`/`IKpsk2` flight-1 identity-hiding guess input `(st, E_i, ct_s)` for `ctx`:
right-nested `encProd` framing `encSt` and `E_i` followed by `ctx.encS`. -/
abbrev NoiseCompilerEncCtx.encIKGuessIn {St : Type} (encSt : St ↪ List Bool) :=
  encProd encSt (encProd ctx.encG ctx.encS)

private abbrev encAcc := encEvalAcc ctx.encG ctx.encK ctx.encD ctx.encS

private theorem computable_smulBase :
    ComputableInPolyTime (fun x : ZMod q => x • S.g) ctx.encExp ctx.encG := by
  have := ctx.hSmul2
  realize_ppt

private theorem isPPTOn_unifKK :
    IsPPTOn encUnit (encProd ctx.encK ctx.encK) (fun _ => ProbComp.uniform (K × K)) := by
  have hPair : IsPPTOn encUnit (encProd ctx.encK ctx.encK) (fun _ => do
      let a ← $ᵗ K
      let b ← $ᵗ K
      return (a, b)) := by
    have := ctx.hUnifK
    realize_ppt
  refine hPair.congr fun _ => ?_
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
  rw [← PMF.uniformOfFintype_prod]
  simp only [← _root_.PMF.bind_pure_comp, Function.comp_def]

/-- **Strict-PPT certificate for `sampleOverrides`**: sampling `m` independent uniform override
triples `(ck, th, ek)` is strict-PPT for every fixed `m : ℕ`. -/
theorem isPPTOn_sampleOverrides (m : ℕ) :
    IsPPTOn encUnit (encList ctx.encOverride)
      (fun _ => sampleOverrides (K := K) (D := D) m) := by
  induction m with
  | zero =>
    unfold sampleOverrides
    realize_ppt
  | succ m ih =>
    have := ctx.hUnifK
    have := ctx.hUnifD
    have := ih
    unfold sampleOverrides
    realize_ppt

private theorem computable_applyMixEvent (ev : MixEvent) :
    ComputableInPolyTime
      (fun p : HandshakeDHInputs G PSK × CompilerSymmetricState K D =>
        S.applyMixEvent p.1 ev p.2)
      (encProd ctx.encInp ctx.encSym) ctx.encSym := by
  have := ctx.hHkdf2
  have := ctx.hHkdf3
  have := ctx.hMixHashD
  cases ev with
  | psk =>
    unfold applyMixEvent mixKeyAndHash
    realize_ppt
  | ephemInit | ephemResp | dhEE | dhES | dhSE | dhSS =>
    unfold applyMixEvent mixKey HandshakeDHInputs.mixGroupInput
    realize_ppt

private theorem computable_applyOverride (ev : MixEvent) :
    ComputableInPolyTime
      (fun p : CompilerSymmetricState K D × (K × D × K) => S.applyOverride ev p.1 p.2)
      (encProd ctx.encSym ctx.encOverride) ctx.encSym := by
  have := ctx.hMixHashD
  cases ev with
  | psk =>
    unfold applyOverride
    realize_ppt
  | ephemInit | ephemResp | dhEE | dhES | dhSE | dhSS =>
    unfold applyOverride
    realize_ppt

private theorem computable_overrideHandler (cutStart : ℕ) (ev : MixEvent) :
    ComputableInPolyTime
      (fun p : HandshakeDHInputs G PSK × List (K × D × K) × ℕ × CompilerSymmetricState K D =>
        S.overrideHandler p.1 cutStart p.2.1 p.2.2.1 ev p.2.2.2)
      (encProd ctx.encInp (encProd (encList ctx.encOverride) (encProd encNat ctx.encSym)))
      ctx.encSym := by
  have := computable_applyMixEvent ctx ev
  have := computable_applyOverride ctx ev
  have hget : ComputableInPolyTime
      (fun p : List (K × D × K) × ℕ =>
        p.1.getD p.2 (S.initChainingKey, S.initHash, S.initChainingKey))
      (encProd (encList ctx.encOverride) encNat) ctx.encOverride :=
    ComputableInPolyTime.listGetD_binary (S.initChainingKey, S.initHash, S.initChainingKey)
      (by fun_prop) (by fun_prop)
  unfold overrideHandler
  realize_ppt

private theorem computable_encryptAndHashStatic :
    ComputableInPolyTime
      (fun p : CompilerSymmetricState K D × G => S.encryptAndHashStatic p.1 p.2)
      (encProd ctx.encSym ctx.encG)
      (encProd (encWireToken ctx.encG ctx.encS) ctx.encSym) := by
  have := ctx.hMixHashG
  have := ctx.hMixHashS
  have := ctx.hEncStatic
  have := computable_wireToken_staticPlain ctx.encG ctx.encS
  have := computable_wireToken_staticCipher ctx.encG ctx.encS
  unfold encryptAndHashStatic NoiseCompilerScheme.mixHash
  realize_ppt

private theorem computable_encryptAndHashPayload :
    ComputableInPolyTime (fun st : CompilerSymmetricState K D => S.encryptAndHashPayload st)
      ctx.encSym (encProd (encOption ctx.encE) ctx.encSym) := by
  have := ctx.hMixHashE
  have := ctx.hMixHashEmpty
  have := ctx.hEncEmpty
  unfold encryptAndHashPayload NoiseCompilerScheme.mixHash
  realize_ppt

private theorem computable_evalMixStepBy (captureIdx cutStart : ℕ) (ev : MixEvent) :
    ComputableInPolyTime
      (fun p : HandshakeDHInputs G PSK × List (K × D × K) × EvalAcc G K D CTStatic =>
        evalMixStepBy captureIdx (S.overrideHandler p.1 cutStart p.2.1) ev p.2.2)
      (encProd ctx.encInp (encProd (encList ctx.encOverride) (encAcc ctx)))
      (encAcc ctx) := by
  have := computable_overrideHandler ctx cutStart ev
  unfold evalMixStepBy
  realize_ppt

private theorem computable_evalTokenBy (isPSK : Bool) (sender : HandshakeRole)
    (captureIdx cutStart : ℕ) (tok : NoiseToken) :
    ComputableInPolyTime
      (fun p : HandshakeDHInputs G PSK × List (K × D × K) × EvalAcc G K D CTStatic =>
        S.evalTokenBy isPSK sender p.1 captureIdx (S.overrideHandler p.1 cutStart p.2.1) p.2.2 tok)
      (encProd ctx.encInp (encProd (encList ctx.encOverride) (encAcc ctx)))
      (encAcc ctx) := by
  have := ctx.hMixHashG
  have := computable_wireToken_ephemeral ctx.encG ctx.encS
  have := computable_encryptAndHashStatic ctx
  have := computable_evalMixStepBy ctx captureIdx cutStart .ephemInit
  have := computable_evalMixStepBy ctx captureIdx cutStart .ephemResp
  have := computable_evalMixStepBy ctx captureIdx cutStart .dhEE
  have := computable_evalMixStepBy ctx captureIdx cutStart .dhES
  have := computable_evalMixStepBy ctx captureIdx cutStart .dhSE
  have := computable_evalMixStepBy ctx captureIdx cutStart .dhSS
  have := computable_evalMixStepBy ctx captureIdx cutStart .psk
  cases tok with
  | e =>
    cases sender <;> cases isPSK <;>
      · unfold evalTokenBy NoiseCompilerScheme.mixHash
        simp only [Bool.false_eq_true, ↓reduceIte]
        realize_ppt
  | s =>
    cases sender <;>
      · unfold evalTokenBy
        realize_ppt
  | ee | es | se | ss | psk =>
    unfold evalTokenBy
    realize_ppt

private theorem computable_foldl_evalTokenBy (isPSK : Bool) (sender : HandshakeRole)
    (captureIdx cutStart : ℕ) (ts : List NoiseToken) :
    ComputableInPolyTime
      (fun p : HandshakeDHInputs G PSK × List (K × D × K) × EvalAcc G K D CTStatic =>
        ts.foldl (S.evalTokenBy isPSK sender p.1 captureIdx (S.overrideHandler p.1 cutStart p.2.1))
          p.2.2)
      (encProd ctx.encInp (encProd (encList ctx.encOverride) (encAcc ctx)))
      (encAcc ctx) := by
  induction ts with
  | nil =>
    simp only [List.foldl_nil]
    realize_ppt
  | cons tok rest ih =>
    have hstep := computable_evalTokenBy ctx isPSK sender captureIdx cutStart tok
    have := ih
    simp only [List.foldl_cons]
    realize_ppt

private theorem computable_evalMessageBy (isPSK : Bool) (captureIdx cutStart : ℕ)
    (m : MessagePattern) :
    ComputableInPolyTime
      (fun p : HandshakeDHInputs G PSK × List (K × D × K) ×
          CompilerSymmetricState K D × ℕ × K =>
        S.evalMessageBy isPSK p.1 captureIdx (S.overrideHandler p.1 cutStart p.2.1) m
          p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd ctx.encInp (encProd (encList ctx.encOverride)
        (encProd ctx.encSym (encProd encNat ctx.encK))))
      (encProd (encCompiledMessage ctx.encG ctx.encS ctx.encE)
        (encProd ctx.encSym (encProd encNat ctx.encK))) := by
  have := computable_foldl_evalTokenBy ctx isPSK m.sender captureIdx cutStart m.tokens
  have := computable_encryptAndHashPayload ctx
  unfold evalMessageBy
  realize_ppt

private theorem computable_evalMessagesBy (isPSK : Bool) (captureIdx cutStart : ℕ)
    (ms : List MessagePattern) :
    ComputableInPolyTime
      (fun p : HandshakeDHInputs G PSK × List (K × D × K) ×
          CompilerSymmetricState K D × ℕ × K =>
        S.evalMessagesBy isPSK p.1 captureIdx (S.overrideHandler p.1 cutStart p.2.1) ms
          p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd ctx.encInp (encProd (encList ctx.encOverride)
        (encProd ctx.encSym (encProd encNat ctx.encK))))
      (encProd ctx.encTranscript (encProd ctx.encSym (encProd encNat ctx.encK))) := by
  induction ms with
  | nil =>
    unfold evalMessagesBy
    realize_ppt
  | cons m rest ih =>
    have hmsg := computable_evalMessageBy ctx isPSK captureIdx cutStart m
    have := ih
    unfold evalMessagesBy
    realize_ppt

private theorem computable_mixPreToken (tok : PreMessageToken) :
    ComputableInPolyTime
      (fun p : G × G × CompilerSymmetricState K D => S.mixPreToken p.1 p.2.1 p.2.2 tok)
      (encProd ctx.encG (encProd ctx.encG ctx.encSym)) ctx.encSym := by
  have := ctx.hMixHashG
  cases tok <;>
    · unfold mixPreToken NoiseCompilerScheme.mixHash
      realize_ppt

private theorem computable_foldl_mixPreToken (ps : List PreMessageToken) :
    ComputableInPolyTime
      (fun p : G × G × CompilerSymmetricState K D =>
        ps.foldl (S.mixPreToken p.1 p.2.1) p.2.2)
      (encProd ctx.encG (encProd ctx.encG ctx.encSym)) ctx.encSym := by
  induction ps with
  | nil =>
    simp only [List.foldl_nil]
    realize_ppt
  | cons tok rest ih =>
    have hstep := computable_mixPreToken ctx tok
    have := ih
    simp only [List.foldl_cons]
    realize_ppt

private theorem computable_initPreMessagesState (p : HandshakePattern) :
    ComputableInPolyTime (S.initPreMessagesState p) ctx.encInp ctx.encSym := by
  have hI := computable_foldl_mixPreToken ctx p.initPreMessages
  have hR := computable_foldl_mixPreToken ctx p.respPreMessages
  unfold initPreMessagesState
  realize_ppt

/-- **Polynomial-time evaluation of `evalPatternWith`** for every fixed `HandshakePattern`,
`captureIdx`, and `cutStart`. -/
theorem computable_evalPatternWith (p : HandshakePattern) (captureIdx cutStart : ℕ) :
    ComputableInPolyTime
      (fun x : HandshakeDHInputs G PSK × List (K × D × K) =>
        S.evalPatternWith p x.1 captureIdx cutStart x.2)
      (encProd ctx.encInp (encList ctx.encOverride))
      (encProd ctx.encTranscript (encProd ctx.encSym ctx.encK)) := by
  have := computable_initPreMessagesState ctx p
  have := computable_evalMessagesBy ctx p.isPSK captureIdx cutStart p.messages
  unfold evalPatternWith evalPatternBy
  realize_ppt

private theorem computable_evalPatternWith_snd (p : HandshakePattern) (captureIdx cutStart : ℕ) :
    ComputableInPolyTime
      (fun x : HandshakeDHInputs G PSK × List (K × D × K) =>
        (S.evalPatternWith p x.1 captureIdx cutStart x.2).2)
      (encProd ctx.encInp (encList ctx.encOverride))
      (encProd ctx.encSym ctx.encK) := by
  have := computable_evalPatternWith ctx p captureIdx cutStart
  realize_ppt

/-- **Polynomial-time evaluation of `evalPattern`** for every fixed `HandshakePattern`. -/
theorem computable_evalPattern (p : HandshakePattern) :
    ComputableInPolyTime (S.evalPattern p) ctx.encInp
      (encProd ctx.encTranscript ctx.encSym) := by
  have := computable_evalPatternWith ctx p 0 0
  unfold evalPattern
  realize_ppt

/-! ### 4. Suffix-engine and generic DH-anchor PPT certificates -/

private theorem computable_mixGroupInput (ev : MixEvent) :
    ComputableInPolyTime (fun inp : HandshakeDHInputs G PSK => inp.mixGroupInput ev)
      ctx.encInp ctx.encG := by
  cases ev <;>
    · unfold HandshakeDHInputs.mixGroupInput
      realize_ppt

/-- **Strict oracle-PPT certificate for `suffixStepPRF2`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_suffixStepPRF2 {Ctx : Type} (encCtx : Ctx ↪ List Bool)
    (p : HandshakePattern) (k r : ℕ) (evJ : MixEvent)
    (base : ProbComp (HandshakeDHInputs G PSK × Ctx))
    (hBase : IsPPTOn encUnit (encProd ctx.encInp encCtx) (fun _ => base))
    (A : Ctx → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment)
    (hA : IsPPTOn (ctx.encStageView encCtx) encBool (fun (c, tr, h, keys) => A c tr h keys))
    (ideal : Bool)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op G fun _ => K × K)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encG (encProd opEncoding encBits))
    (decKK : List Bool → K × K)
    (hDecKK : ComputableInPolyTime decKK encBits (encProd ctx.encK ctx.encK)) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decKK)
        (S.suffixStepPRF2 p k r evJ base A ideal)) := by
  have := hBase
  have := isPPTOn_sampleOverrides ctx r
  have := ctx.hUnifD
  have := ctx.hUnifK
  have := isPPTOn_unifKK ctx
  have := computable_mixGroupInput ctx evJ
  have := computable_evalPatternWith ctx p k k
  have := computable_evalPatternWith_snd ctx p k k
  have := ctx.hSplitOp
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecKK maxReply
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decKK)
        (S.suffixStepPRF2 p k r evJ base A ideal)) = (fun _ => do
      let (inp, cVal) ← ProbOracleComp.sample base
      let pre ← ProbOracleComp.sample (sampleOverrides (K := K) (D := D) r)
      let th ← ProbOracleComp.sample ($ᵗ D)
      let ek ← ProbOracleComp.sample ($ᵗ K)
      let (ck', ek') ← c.queryWord (fun _ => maxReply) (fun _ => decKK) (inp.mixGroupInput evJ)
      let (tr, stF, _) := S.evalPatternWith p inp k k
        (pre ++ [(S.initChainingKey, th, ek), (ck', S.initHash, ek')])
      let keys ← ProbOracleComp.sample
        (if ideal then $ᵗ (K × K) else pure (S.split stF))
      ProbOracleComp.sample (A cVal tr stF.core.handshakeHash keys)) := by
    funext _
    simp only [suffixStepPRF2, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
      OracleCodec.toWord_query]
  rw [heq]
  cases ideal <;>
    · dsimp only [Bool.false_eq_true, ↓reduceIte, split]
      realize_ppt

/-- **Strict oracle-PPT certificate for `suffixStepPRF3`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_suffixStepPRF3 {Ctx : Type} (encCtx : Ctx ↪ List Bool)
    (p : HandshakePattern) (k r : ℕ)
    (base : ProbComp (HandshakeDHInputs G PSK × Ctx))
    (hBase : IsPPTOn encUnit (encProd ctx.encInp encCtx) (fun _ => base))
    (A : Ctx → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment)
    (hA : IsPPTOn (ctx.encStageView encCtx) encBool (fun (c, tr, h, keys) => A c tr h keys))
    (ideal : Bool)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op PSK fun _ => K × D × K)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encPSK (encProd opEncoding encBits))
    (decKDK : List Bool → K × D × K)
    (hDecKDK : ComputableInPolyTime decKDK encBits ctx.encOverride) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decKDK)
        (S.suffixStepPRF3 p k r base A ideal)) := by
  have := hBase
  have := isPPTOn_sampleOverrides ctx r
  have := ctx.hUnifD
  have := ctx.hUnifK
  have := isPPTOn_unifKK ctx
  have := computable_evalPatternWith ctx p k k
  have := computable_evalPatternWith_snd ctx p k k
  have := ctx.hSplitOp
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecKDK maxReply
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decKDK)
        (S.suffixStepPRF3 p k r base A ideal)) = (fun _ => do
      let (inp, cVal) ← ProbOracleComp.sample base
      let pre ← ProbOracleComp.sample (sampleOverrides (K := K) (D := D) r)
      let th ← ProbOracleComp.sample ($ᵗ D)
      let ek ← ProbOracleComp.sample ($ᵗ K)
      let (ck', th', ek') ← c.queryWord (fun _ => maxReply) (fun _ => decKDK) inp.psk
      let (tr, stF, _) := S.evalPatternWith p inp k k
        (pre ++ [(S.initChainingKey, th, ek), (ck', th', ek')])
      let keys ← ProbOracleComp.sample
        (if ideal then $ᵗ (K × K) else pure (S.split stF))
      ProbOracleComp.sample (A cVal tr stF.core.handshakeHash keys)) := by
    funext _
    simp only [suffixStepPRF3, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
      OracleCodec.toWord_query]
  rw [heq]
  cases ideal <;>
    · dsimp only [Bool.false_eq_true, ↓reduceIte, split]
      realize_ppt

/-- **Strict-PPT certificate for `suffixSplitKDF`**. -/
theorem isPPTOn_suffixSplitKDF {Ctx : Type} (encCtx : Ctx ↪ List Bool)
    (p : HandshakePattern) (k : ℕ)
    (base : ProbComp (HandshakeDHInputs G PSK × Ctx))
    (hBase : IsPPTOn encUnit (encProd ctx.encInp encCtx) (fun _ => base))
    (A : Ctx → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment)
    (hA : IsPPTOn (ctx.encStageView encCtx) encBool (fun (c, tr, h, keys) => A c tr h keys)) :
    IsPPTOn (encProd ctx.encK ctx.encK) encBool (S.suffixSplitKDF p k base A) := by
  have := hBase
  have := isPPTOn_sampleOverrides ctx (p.mixSchedule.length - 1 - k)
  have := ctx.hUnifD
  have := ctx.hUnifK
  have := computable_evalPatternWith ctx p k k
  have := computable_evalPatternWith_snd ctx p k k
  unfold suffixSplitKDF
  realize_ppt

/-- **Strict-PPT certificate for `dhAnchorBase`**. -/
theorem isPPTOn_dhAnchorBase {Ctx : Type} (encCtx : Ctx ↪ List Bool)
    (sampleCtx : G → G → ProbComp Ctx)
    (hSampleCtx : IsPPTOn ctx.encGroupPair encCtx (fun p => sampleCtx p.1 p.2))
    (mkInputs : G → G → G → Ctx → HandshakeDHInputs G PSK)
    (hMk : ComputableInPolyTime (fun (X, Y, Z, c) => mkInputs X Y Z c)
      (ctx.encDHInputsArgs encCtx) ctx.encInp) :
    IsPPTOn encUnit (encProd ctx.encInp encCtx)
      (fun _ => S.dhAnchorBase sampleExp sampleCtx mkInputs) := by
  have := ctx.hSampleExp
  have := computable_smulBase ctx
  have := hSampleCtx
  have := hMk
  unfold dhAnchorBase
  realize_ppt

/-- **Strict-PPT certificate for `dhAnchorToDDH`** (both real and ideal branches). -/
theorem isPPTOn_dhAnchorToDDH {Ctx : Type} (encCtx : Ctx ↪ List Bool)
    (p : HandshakePattern)
    (sampleCtx : G → G → ProbComp Ctx)
    (hSampleCtx : IsPPTOn ctx.encGroupPair encCtx (fun p => sampleCtx p.1 p.2))
    (mkInputs : G → G → G → Ctx → HandshakeDHInputs G PSK)
    (hMk : ComputableInPolyTime (fun (X, Y, Z, c) => mkInputs X Y Z c)
      (ctx.encDHInputsArgs encCtx) ctx.encInp)
    (A : Ctx → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment)
    (hA : IsPPTOn (ctx.encStageView encCtx) encBool (fun (c, tr, h, keys) => A c tr h keys))
    (ideal : Bool) :
    IsPPTOn (encDDHTriple ctx.encG) encBool
      (fun (X, Y, Z) => S.dhAnchorToDDH p sampleCtx mkInputs A ideal X Y Z) := by
  have := hSampleCtx
  have := hMk
  have := computable_evalPattern ctx p
  have := ctx.hSplitOp
  have := isPPTOn_unifKK ctx
  cases ideal
  all_goals
    unfold dhAnchorToDDH split
    dsimp only [Bool.false_eq_true, ↓reduceIte]
    realize_ppt

/-- **Strict oracle-PPT certificate for `dhAnchorToDualPRF`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_dhAnchorToDualPRF {Ctx : Type} (encCtx : Ctx ↪ List Bool)
    (p : HandshakePattern) (k : ℕ)
    (sampleCtx : G → G → ProbComp Ctx)
    (hSampleCtx : IsPPTOn ctx.encGroupPair encCtx (fun p => sampleCtx p.1 p.2))
    (mkInputs : G → G → G → Ctx → HandshakeDHInputs G PSK)
    (hMk : ComputableInPolyTime (fun (X, Y, Z, c) => mkInputs X Y Z c)
      (ctx.encDHInputsArgs encCtx) ctx.encInp)
    (A : Ctx → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment)
    (hA : IsPPTOn (ctx.encStageView encCtx) encBool (fun (c, tr, h, keys) => A c tr h keys))
    (ideal : Bool)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op K fun _ => K × K)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encK (encProd opEncoding encBits))
    (decKK : List Bool → K × K)
    (hDecKK : ComputableInPolyTime decKK encBits (encProd ctx.encK ctx.encK)) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decKK)
        (S.dhAnchorToDualPRF sampleExp p k sampleCtx mkInputs A ideal)) := by
  have := ctx.hSampleExp
  have := computable_smulBase ctx
  have := hSampleCtx
  have := hMk
  have := computable_evalPatternWith ctx p k k
  have := computable_evalPatternWith_snd ctx p k k
  have := ctx.hSplitOp
  have := isPPTOn_unifKK ctx
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecKK maxReply
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decKK)
        (S.dhAnchorToDualPRF sampleExp p k sampleCtx mkInputs A ideal)) = (fun _ => do
      let a ← ProbOracleComp.sample sampleExp
      let b ← ProbOracleComp.sample sampleExp
      let cVal ← ProbOracleComp.sample (sampleCtx (a • S.g) (b • S.g))
      let inp₀ := mkInputs (a • S.g) (b • S.g) 0 cVal
      let ckAtK := (S.evalPatternWith p inp₀ k k []).2.2
      let (ck', ek') ← c.queryWord (fun _ => maxReply) (fun _ => decKK) ckAtK
      let (tr, stF, _) := S.evalPatternWith p inp₀ k k [(ck', S.initHash, ek')]
      let keys ← ProbOracleComp.sample
        (if ideal then $ᵗ (K × K) else pure (S.split stF))
      ProbOracleComp.sample (A cVal tr stF.core.handshakeHash keys)) := by
    funext _
    simp only [dhAnchorToDualPRF, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
      OracleCodec.toWord_query]
  rw [heq]
  cases ideal <;>
    · dsimp only [Bool.false_eq_true, ↓reduceIte, split]
      realize_ppt

/-! ### 5. Instantiated FS, PSK, KCI, identity-hiding, and counterexample PPT certificates -/

/-- **Strict-PPT certificate for `fsCtxSampler`**. -/
theorem isPPTOn_fsCtxSampler :
    IsPPTOn ctx.encGroupPair ctx.encFSCtx
      (fun p => fsCtxSampler (G := G) (PSK := PSK) sampleExp p.1 p.2) := by
  have := ctx.hSampleExp
  have := ctx.hUnifPSK
  unfold fsCtxSampler
  realize_ppt

/-- **Poly-time certificate for `fsMkInputs`**. -/
theorem computable_fsMkInputs :
    ComputableInPolyTime
      (fun (X, Y, Z, c) => S.fsMkInputs X Y Z c)
      (ctx.encDHInputsArgs ctx.encFSCtx)
      ctx.encInp := by
  have := ctx.hSmul2
  have := ctx.hMulExp
  have := computable_smulBase ctx
  unfold fsMkInputs
  realize_ppt

/-- **Strict-PPT certificate for `fsViewAdapter`**. -/
theorem isPPTOn_fsViewAdapter
    (A : NoiseFSAdversary G q K D PSK CTStatic CTEmpty)
    (hA : IsPPTOn ctx.encFSView encBool A) :
    IsPPTOn (ctx.encStageView ctx.encFSCtx) encBool
      (fun (c, tr, h, keys) => fsViewAdapter A c tr h keys) := by
  unfold fsViewAdapter
  realize_ppt

/-- **Strict-PPT certificate for `pskBase`**. -/
theorem isPPTOn_pskBase (psk₀ : PSK) :
    IsPPTOn encUnit
      (encProd ctx.encInp
        (encProd ctx.encExp (encProd ctx.encExp (encProd ctx.encExp ctx.encExp))))
      (fun _ => S.pskBase sampleExp psk₀) := by
  have := ctx.hSampleExp
  have := computable_smulBase ctx
  have := ctx.hMulExp
  unfold pskBase HandshakeDHInputs.ofScalars
  realize_ppt

/-- **Strict-PPT certificate for `pskViewAdapter`**. -/
theorem isPPTOn_pskViewAdapter
    (A : NoisePSKAdversary G q K D CTStatic CTEmpty)
    (hA : IsPPTOn ctx.encPSKView encBool A) :
    IsPPTOn (ctx.encStageView
        (encProd ctx.encExp (encProd ctx.encExp (encProd ctx.encExp ctx.encExp)))) encBool
      (fun (c, tr, h, keys) => pskViewAdapter A c tr h keys) := by
  unfold pskViewAdapter
  realize_ppt

/-- **Strict oracle-PPT certificate for `pskToDualPRF`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_pskToDualPRF (psk₀ : PSK) (p : HandshakePattern) (k : ℕ)
    (A : NoisePSKAdversary G q K D CTStatic CTEmpty)
    (hA : IsPPTOn ctx.encPSKView encBool A) (ideal : Bool)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op K fun _ => K × D × K)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encK (encProd opEncoding encBits))
    (decKDK : List Bool → K × D × K)
    (hDecKDK : ComputableInPolyTime decKDK encBits ctx.encOverride) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decKDK)
        (S.pskToDualPRF sampleExp psk₀ p k A ideal)) := by
  have := ctx.hSampleExp
  have := computable_smulBase ctx
  have := ctx.hMulExp
  have := computable_evalPatternWith ctx p k k
  have := computable_evalPatternWith_snd ctx p k k
  have := ctx.hSplitOp
  have := isPPTOn_unifKK ctx
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecKDK maxReply
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decKDK)
        (S.pskToDualPRF sampleExp psk₀ p k A ideal)) = (fun _ => do
      let sI ← ProbOracleComp.sample sampleExp
      let sR ← ProbOracleComp.sample sampleExp
      let eI ← ProbOracleComp.sample sampleExp
      let eR ← ProbOracleComp.sample sampleExp
      let inp₀ := HandshakeDHInputs.ofScalars S.g ⟨sI, sR, eI, eR, psk₀⟩
      let ckAtK := (S.evalPatternWith p inp₀ k k []).2.2
      let (ck', th', ek') ← c.queryWord (fun _ => maxReply) (fun _ => decKDK) ckAtK
      let (tr, stF, _) := S.evalPatternWith p inp₀ k k [(ck', th', ek')]
      let keys ← ProbOracleComp.sample
        (if ideal then $ᵗ (K × K) else pure (S.split stF))
      ProbOracleComp.sample (A ⟨sI, sR, eI, eR, tr, stF.core.handshakeHash, keys⟩)) := by
    funext _
    simp only [pskToDualPRF, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
      OracleCodec.toWord_query]
  rw [heq]
  cases ideal <;>
    · unfold HandshakeDHInputs.ofScalars split
      dsimp only [Bool.false_eq_true, ↓reduceIte]
      realize_ppt

/-- **Strict-PPT certificate for `kciCtxSampler`**. -/
theorem isPPTOn_kciCtxSampler {St₁ : Type} (encSt₁ : St₁ ↪ List Bool)
    (phase1 : G → G → ZMod q → PSK → ProbComp (ZMod q × St₁))
    (hP1 : IsPPTOn (encProd ctx.encG (encProd ctx.encG (encProd ctx.encExp ctx.encPSK)))
      (encProd ctx.encExp encSt₁) (fun (sPeer, ePeer, sComp, psk) =>
        phase1 sPeer ePeer sComp psk)) :
    IsPPTOn ctx.encGroupPair
      (ctx.encKCICtx encSt₁)
      (fun p => kciCtxSampler sampleExp phase1 p.1 p.2) := by
  have := ctx.hSampleExp
  have := ctx.hUnifPSK
  unfold kciCtxSampler
  realize_ppt

/-- **Poly-time certificate for `respKCIMkInputs`**. -/
theorem computable_respKCIMkInputs {St₁ : Type} (encSt₁ : St₁ ↪ List Bool) :
    ComputableInPolyTime
      (fun (X, Y, Z, c) => S.respKCIMkInputs (St₁ := St₁) X Y Z c)
      (ctx.encDHInputsArgs (ctx.encKCICtx encSt₁))
      ctx.encInp := by
  have := ctx.hSmul2
  have := ctx.hMulExp
  have := computable_smulBase ctx
  unfold respKCIMkInputs
  realize_ppt

/-- **Poly-time certificate for `initKCIMkInputs`**. -/
theorem computable_initKCIMkInputs {St₁ : Type} (encSt₁ : St₁ ↪ List Bool) :
    ComputableInPolyTime
      (fun (X, Y, Z, c) => S.initKCIMkInputs (St₁ := St₁) X Y Z c)
      (ctx.encDHInputsArgs (ctx.encKCICtx encSt₁))
      ctx.encInp := by
  have := ctx.hSmul2
  have := ctx.hMulExp
  have := computable_smulBase ctx
  unfold initKCIMkInputs
  realize_ppt

/-- **Strict-PPT certificate for `kciPhase2Adapter`**. -/
theorem isPPTOn_kciPhase2Adapter {St₁ : Type} (encSt₁ : St₁ ↪ List Bool)
    (phase2 : St₁ → List (CompiledMessage G CTStatic CTEmpty) → D → K × K → Experiment)
    (hP2 : IsPPTOn (ctx.encStageView encSt₁) encBool
      (fun (st₁, tr, h, keys) => phase2 st₁ tr h keys)) :
    IsPPTOn (ctx.encStageView (ctx.encKCICtx encSt₁)) encBool
      (fun (c, tr, h, keys) => kciPhase2Adapter phase2 c tr h keys) := by
  unfold kciPhase2Adapter
  realize_ppt

private theorem computable_ikPreESState (isPSK : Bool) :
    ComputableInPolyTime (fun p : G × G => S.ikPreESState isPSK p.1 p.2)
      (encProd ctx.encG ctx.encG) ctx.encSym := by
  have := ctx.hMixHashG
  have := ctx.hHkdf2
  cases isPSK <;>
    · unfold ikPreESState NoiseCompilerScheme.mixHash mixKey initState
      dsimp only [Bool.false_eq_true, ↓reduceIte]
      realize_ppt

/-- **Strict-PPT certificate for `ikInitStaticToDDH`**. -/
theorem isPPTOn_ikInitStaticToDDH {St : Type} (encSt : St ↪ List Bool)
    (isPSK : Bool) (A : NoiseInitStaticIndAdversary G CTStatic St)
    (hChoose : IsPPTOn ctx.encG (ctx.encIKChooseOut encSt) A.choose)
    (hGuess : IsPPTOn (ctx.encIKGuessIn encSt) encBool
      (fun (st, eI, ctS) => A.guess st eI ctS))
    (b : Bool) :
    IsPPTOn (encDDHTriple ctx.encG) encBool
      (fun (X, Y, Z) => S.ikInitStaticToDDH isPSK A b X Y Z) := by
  have := computable_ikPreESState ctx isPSK
  have := ctx.hHkdf2
  have := ctx.hEncStatic
  cases b
  all_goals
    unfold ikInitStaticToDDH
    dsimp only [Bool.false_eq_true, ↓reduceIte]
    realize_ppt

/-- **Strict oracle-PPT certificate for `ikInitStaticToDualPRF`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_ikInitStaticToDualPRF {St : Type} (encSt : St ↪ List Bool)
    (isPSK : Bool) (A : NoiseInitStaticIndAdversary G CTStatic St)
    (hChoose : IsPPTOn ctx.encG (ctx.encIKChooseOut encSt) A.choose)
    (hGuess : IsPPTOn (ctx.encIKGuessIn encSt) encBool
      (fun (st, eI, ctS) => A.guess st eI ctS))
    (b : Bool)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op K fun _ => K × K)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encK (encProd opEncoding encBits))
    (decKK : List Bool → K × K)
    (hDecKK : ComputableInPolyTime decKK encBits (encProd ctx.encK ctx.encK)) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decKK)
        (S.ikInitStaticToDualPRF sampleExp isPSK A b)) := by
  have := ctx.hSampleExp
  have := computable_smulBase ctx
  have := computable_ikPreESState ctx isPSK
  have := ctx.hEncStatic
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecKK maxReply
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decKK)
        (S.ikInitStaticToDualPRF sampleExp isPSK A b)) = (fun _ => do
      let eI ← ProbOracleComp.sample sampleExp
      let sR ← ProbOracleComp.sample sampleExp
      let (s0, s1, st) ← ProbOracleComp.sample (A.choose (sR • S.g))
      let pre := S.ikPreESState isPSK (sR • S.g) (eI • S.g)
      let (_, kES) ← c.queryWord (fun _ => maxReply) (fun _ => decKK) pre.core.chainingKey
      let ctS := S.aeadStatic.encrypt kES (if b then s1 else s0) pre.core.handshakeHash 0
      ProbOracleComp.sample (A.guess st (eI • S.g) ctS)) := by
    funext _
    simp only [ikInitStaticToDualPRF, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
      OracleCodec.toWord_query]
  rw [heq]
  cases b <;>
    · dsimp only [Bool.false_eq_true, ↓reduceIte]
      realize_ppt

/-- **Strict-PPT certificate for `ikInitStaticToAEADChoose`**. -/
theorem isPPTOn_ikInitStaticToAEADChoose {St : Type} (encSt : St ↪ List Bool)
    (isPSK : Bool) (A : NoiseInitStaticIndAdversary G CTStatic St)
    (hChoose : IsPPTOn ctx.encG (ctx.encIKChooseOut encSt) A.choose) :
    IsPPTOn encUnit (encProd ctx.encG (encProd ctx.encG (encProd ctx.encD
        (encProd encSt ctx.encG))))
      (fun _ => S.ikInitStaticToAEADChoose sampleExp isPSK A) := by
  have := ctx.hSampleExp
  have := computable_smulBase ctx
  have := computable_ikPreESState ctx isPSK
  unfold ikInitStaticToAEADChoose
  realize_ppt

/-- **Strict-PPT certificate for `ikInitStaticToAEADGuess`**. -/
theorem isPPTOn_ikInitStaticToAEADGuess {St : Type} (encSt : St ↪ List Bool)
    (A : NoiseInitStaticIndAdversary G CTStatic St)
    (hGuess : IsPPTOn (ctx.encIKGuessIn encSt) encBool
      (fun (st, eI, ctS) => A.guess st eI ctS)) :
    IsPPTOn (encProd (encProd encSt ctx.encG) ctx.encS) encBool
      (fun (stE, ctS) => ikInitStaticToAEADGuess A stE ctS) := by
  unfold ikInitStaticToAEADGuess
  realize_ppt

private def extractEphemeral? (wt : WireToken G CTStatic) : Option G :=
  match wireTokenToSum wt with
  | Sum.inl pk => some pk
  | Sum.inr _ => none

private theorem computable_extractEphemeral? :
    ComputableInPolyTime (extractEphemeral? (G := G) (CTStatic := CTStatic))
      (encWireToken ctx.encG ctx.encS) (encOption ctx.encG) := by
  have := computable_wireTokenToSum ctx.encG ctx.encS
  unfold extractEphemeral?
  realize_ppt

private def ikNoEEFSAttackBit [DecidableEq K]
    (S : NoiseCompilerScheme G q K D PSK CTStatic CTEmpty)
    (v : NoiseFSView G q K D PSK CTStatic CTEmpty) : Bool :=
  let ms := v.transcript
  if decide (ms.length = 2) then
    let m1 := ms.headD ⟨[], none⟩
    let m2 := ms.tail.headD ⟨[], none⟩
    if decide (m1.wireTokens.length = 2) && decide (m2.wireTokens.length = 1) then
      match extractEphemeral? (m1.wireTokens.headD (.ephemeral 0)) with
      | none => false
      | some eIPub =>
        match extractEphemeral? (m2.wireTokens.headD (.ephemeral 0)) with
        | none => false
        | some eRPub =>
          let inp : HandshakeDHInputs G PSK :=
            ⟨v.initStaticPriv • S.g, v.respStaticPriv • S.g, eIPub, eRPub,
             0, v.respStaticPriv • eIPub, v.initStaticPriv • eRPub,
             (v.initStaticPriv * v.respStaticPriv) • S.g, v.psk⟩
          let (_, stF) := S.evalPattern noisePatternIKNoEE inp
          decide (v.challengeKeys = S.split stF)
    else false
  else false

/-- **Strict-PPT certificate for the defensive counterexample attacker `ikNoEEFSAttack`**:
proves the passive Forward-Secrecy attack against `noisePatternIKNoEE` is itself strict-PPT. -/
theorem isPPTOn_ikNoEEFSAttack [DecidableEq K] :
    IsPPTOn ctx.encFSView encBool S.ikNoEEFSAttack := by
  have := ctx.hSmul2
  have := ctx.hMulExp
  have := computable_smulBase ctx
  have := computable_evalPattern ctx noisePatternIKNoEE
  have := ctx.hSplitOp
  have := computable_extractEphemeral? ctx
  have hbit : ComputableInPolyTime (ikNoEEFSAttackBit S) ctx.encFSView encBool := by
    unfold ikNoEEFSAttackBit split
    realize_ppt
  have heq : S.ikNoEEFSAttack = fun v => pure (ikNoEEFSAttackBit S v) := by
    funext v
    unfold ikNoEEFSAttack ikNoEEFSAttackBit
    cases v.transcript with
    | nil => simp
    | cons m1 rest1 =>
      cases rest1 with
      | nil => simp
      | cons m2 rest2 =>
        cases rest2 with
        | cons m3 rest3 => simp
        | nil =>
          rcases m1 with ⟨wt1, p1⟩
          rcases m2 with ⟨wt2, p2⟩
          simp only [List.length_cons, List.length_nil, decide_true, ↓reduceIte,
            List.headD_cons, List.tail_cons]
          cases wt1 with
          | nil => simp
          | cons w1 rw1 =>
            cases rw1 with
            | nil => simp
            | cons w2 rw2 =>
              cases rw2 with
              | cons w3 rw3 => simp
              | nil =>
                cases wt2 with
                | nil => simp
                | cons u1 ru1 =>
                  cases ru1 with
                  | cons u2 ru2 => simp
                  | nil =>
                    cases w1 <;> cases u1 <;> simp [extractEphemeral?, wireTokenToSum]
  rw [heq]
  realize_ppt

end EvaluatorCerts

/-! ### 6. Concrete odd-prime non-vacuity witness (`G = ZMod 7`, `q = 7`) -/

open scoped ENNReal NNReal

private abbrev encZMod7NC : ZMod 7 ↪ List Bool :=
  ⟨fun a => encNat a.val, encNat.injective.comp (ZMod.val_injective 7)⟩

private noncomputable def ncZMod7SampleExp (w : ℕ) : ProbComp (ZMod 7) :=
  (Nat.cast : ℕ → ZMod 7) <$> ProbComp.sampleModNat w 7

private theorem computable_natCast_zmod7NC :
    ComputableInPolyTime (Nat.cast : ℕ → ZMod 7) encNat encZMod7NC :=
  (show ComputableInPolyTime (fun x : ℕ => x % 7) encNat encNat by realize_ppt).of_enc_eq
    fun x => congrArg encNat (ZMod.val_natCast 7 x)

private theorem isPPTOn_ncZMod7SampleExp (w : ℕ) :
    IsPPTOn encUnit encZMod7NC (fun _ => ncZMod7SampleExp w) :=
  (isPPTOn_sampleModNat (input := encUnit) (width := fun _ => w) (modulus := fun _ => 7)
    (.const w) (.const 7)).map computable_natCast_zmod7NC

private theorem closeTo_ncZMod7SampleExp (w : ℕ) :
    CloseTo (PMF.uniformOfFintype (ZMod 7)) (ProbComp.eval (ncZMod7SampleExp w))
      (((7 : ℝ≥0) / 2 ^ w : ℝ≥0) : ℝ≥0∞) := by
  simpa only [ncZMod7SampleExp, ProbComp.eval_map,
    ENNReal.coe_div (pow_ne_zero w two_ne_zero), ENNReal.coe_ofNat, ENNReal.coe_pow,
    Nat.cast_ofNat] using closeTo_uniform_sampleModNat w 7

/-- Concrete odd-prime `NoiseCompilerScheme` over `G = ZMod 7`, `q = 7`, `K = D = PSK = Bool`,
`CTStatic = ZMod 7 × Bool`, `CTEmpty = Bool` (with AD-authenticating `aeadStatic` and
content-sensitive `mixHashOp`) witnessing joint satisfiability of AEAD correctness,
`NoiseCompilerEncCtx`, `OracleCodec.toWord`, and every parametric security theorem. -/
private def noiseCompilerZMod7Scheme :
    NoiseCompilerScheme (ZMod 7) 7 Bool Bool Bool (ZMod 7 × Bool) Bool where
  g := 1
  initChainingKey := false
  initHash := false
  mixHashOp h bs := xor h (decide (bs.headD 0 = 1))
  hkdf2 ck dh := (xor ck (decide (dh = 1)), ck)
  hkdf3 ck psk := (xor ck psk, psk, ck)
  splitOp ck := (ck, !ck)
  aeadStatic :=
    { encrypt := fun k pt ad n =>
        (pt + (if k then 1 else 0) + (if ad then 2 else 0) + (if n = 1 then 4 else 0), ad)
      decrypt := fun k ct ad n =>
        if ct.2 = ad then
          some (ct.1 - (if k then 1 else 0) - (if ad then 2 else 0) - (if n = 1 then 4 else 0))
        else none }
  aeadEmpty :=
    { encrypt := fun k _ ad n => xor k (xor (decide (n = 1)) ad)
      decrypt := fun k ct ad n =>
        if ct = xor k (xor (decide (n = 1)) ad) then some () else none }
  encodeGroup x := [⟨x.val, lt_trans x.val_lt (by decide)⟩]
  encodeDigest d := [if d then 1 else 0]
  encodeCTStatic c := [⟨c.1.val, lt_trans c.1.val_lt (by decide)⟩, if c.2 then 1 else 0]
  encodeCTEmpty c := [if c then 1 else 0]

private theorem ncZMod7_aeadStatic_correct : noiseCompilerZMod7Scheme.aeadStatic.Correct := by
  intro k pt ad n
  simp only [noiseCompilerZMod7Scheme, ↓reduceIte, Option.some.injEq]
  ring

private theorem ncZMod7_aeadStatic_adCheck :
    ∀ k pt ad₁ ad₂ n, ad₁ ≠ ad₂ →
      noiseCompilerZMod7Scheme.aeadStatic.decrypt k
        (noiseCompilerZMod7Scheme.aeadStatic.encrypt k pt ad₁ n) ad₂ n = none := by
  intro k pt ad₁ ad₂ n hne
  simp [noiseCompilerZMod7Scheme, hne]

private theorem ncZMod7_aeadEmpty_correct : noiseCompilerZMod7Scheme.aeadEmpty.Correct := by
  intro k pt ad n
  cases pt
  simp [noiseCompilerZMod7Scheme]

private def ncZMod7Ctx (w : ℕ) :
    NoiseCompilerEncCtx noiseCompilerZMod7Scheme (ncZMod7SampleExp w) where
  encG := encZMod7NC
  encExp := encZMod7NC
  encK := encBool
  encD := encBool
  encPSK := encBool
  encS := encProd encZMod7NC encBool
  encE := encBool
  hSampleExp := isPPTOn_ncZMod7SampleExp w
  hUnifK := isPPTOn_uniform_bool encUnit
  hUnifD := isPPTOn_uniform_bool encUnit
  hUnifPSK := isPPTOn_uniform_bool encUnit
  hSmul2 := ComputableInPolyTime.of_finite _
  hMulExp := ComputableInPolyTime.of_finite _
  hHkdf2 := ComputableInPolyTime.of_finite _
  hHkdf3 := ComputableInPolyTime.of_finite _
  hSplitOp := ComputableInPolyTime.of_finite _
  hMixHashG := ComputableInPolyTime.of_finite _
  hMixHashD := ComputableInPolyTime.of_finite _
  hMixHashS := ComputableInPolyTime.of_finite _
  hMixHashE := ComputableInPolyTime.of_finite _
  hMixHashEmpty := ComputableInPolyTime.of_finite _
  hEncStatic := by
    let f : Bool × ZMod 7 × Bool × Bool → ZMod 7 × Bool := fun (k, pt, ad, b) =>
      (pt + (if k then 1 else 0) + (if ad then 2 else 0) + (if b then 4 else 0), ad)
    have hf : ComputableInPolyTime f
        (encProd encBool (encProd encZMod7NC (encProd encBool encBool)))
        (encProd encZMod7NC encBool) :=
      ComputableInPolyTime.of_finite f
    have hproj : ComputableInPolyTime (fun (k, pt, ad, n) => (k, pt, ad, decide (n = 1)))
        (encProd encBool (encProd encZMod7NC (encProd encBool encNat)))
        (encProd encBool (encProd encZMod7NC (encProd encBool encBool))) := by realize_ppt
    exact (hf.comp hproj).of_enc_eq fun ⟨k, pt, ad, n⟩ => by
      simp [f, noiseCompilerZMod7Scheme]
  hEncEmpty := by realize_ppt [noiseCompilerZMod7Scheme]

private def boolPairCodec : OracleCodec Unit Bool fun _ => Bool × Bool where
  encodeQuery b := ((), [b])
  decodeQuery req := match req.2 with | [b] => some b | _ => none
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, w⟩ b
    cases w with
    | nil => simp
    | cons x xs =>
      cases xs <;> simp [eq_comm]
  encodeReply _ := ⟨fun p => [p.1, p.2], fun a b h => by
    cases a; cases b; simpa using h⟩

private def decBoolPairNC (w : List Bool) : Bool × Bool :=
  (w.getD 0 false, w.getD 1 false)

/-- Concrete odd-prime non-vacuity witness instantiating `NoiseCompilerEncCtx`,
`OracleCodec.toWord`, interactive Forward Secrecy on `IKpsk2`, post-quantum PSK confidentiality on
`IKpsk2`, the `IKNoEE` Forward-Secrecy counterexample (with strict-PPT attacker certificate), and
the interactive omitted-`MixHash` transcript-binding counterexample on `G = ZMod 7`, `q = 7`. -/
private example (w : ℕ) :
    IsPPTOn (encDDHTriple (ncZMod7Ctx w).encG) encBool
      (fun (X, Y, Z) => noiseCompilerZMod7Scheme.dhAnchorToDDH noisePatternIKpsk2
        (fsCtxSampler (ncZMod7SampleExp w)) noiseCompilerZMod7Scheme.fsMkInputs
        (fsViewAdapter (fun _ => pure false)) false X Y Z) ∧
    IsOraclePPTOn encUnit encBool (fun _ =>
      boolPairCodec.toWord (fun _ => 2) (fun _ => decBoolPairNC)
        (noiseCompilerZMod7Scheme.dhAnchorToDualPRF (ncZMod7SampleExp w) noisePatternIKpsk2 4
          (fsCtxSampler (ncZMod7SampleExp w)) noiseCompilerZMod7Scheme.fsMkInputs
          (fsViewAdapter (fun _ => pure false)) false)) ∧
    IsPPTOn (ncZMod7Ctx w).encFSView encBool noiseCompilerZMod7Scheme.ikNoEEFSAttack ∧
    (∃ bound : ℝ≥0,
      Experiment.advantage
        (noiseCompilerZMod7Scheme.noiseFSInteractiveExperiment noisePatternIKpsk2
          (fun _ => pure false) false)
        (noiseCompilerZMod7Scheme.noiseFSInteractiveExperiment noisePatternIKpsk2
          (fun _ => pure false) true) ≤ bound) ∧
    (∃ bound : ℝ≥0,
      Experiment.advantage
        (noiseCompilerZMod7Scheme.noisePSKInteractiveExperiment noisePatternIKpsk2
          (fun _ => pure false) false)
        (noiseCompilerZMod7Scheme.noisePSKInteractiveExperiment noisePatternIKpsk2
          (fun _ => pure false) true) ≤ bound) ∧
    Experiment.advantage
      (noiseCompilerZMod7Scheme.noiseFSExperiment noisePatternIKNoEE
        noiseCompilerZMod7Scheme.ikNoEEFSAttack false)
      (noiseCompilerZMod7Scheme.noiseFSExperiment noisePatternIKNoEE
        noiseCompilerZMod7Scheme.ikNoEEFSAttack true) =
      1 - (Fintype.card (Bool × Bool) : ℝ≥0)⁻¹ ∧
    (let f1 : MessagePattern := ⟨.initiator, [.e]⟩
     let f2 : MessagePattern := ⟨.responder, [.e, .ee, .s, .es]⟩
     let ksI₀ : PartyKeyState (ZMod 7) 7 := ⟨3, 1, none, none⟩
     let ksR₀ : PartyKeyState (ZMod 7) 7 := ⟨0, 0, none, none⟩
     let m₁' : CompiledMessage (ZMod 7) (ZMod 7 × Bool) Bool := ⟨[.ephemeral 2], none⟩
     ∃ m₁ m₂ stI₁ ksR₁ stR₁ stR₂,
       m₁ ≠ m₁' ∧
       noiseCompilerZMod7Scheme.writeMessage false false f1 ksI₀
         noiseCompilerZMod7Scheme.initState = some (m₁, stI₁) ∧
       noiseCompilerZMod7Scheme.readMessage false false f1 ksR₀
         noiseCompilerZMod7Scheme.initState m₁' = some (ksR₁, stR₁) ∧
       noiseCompilerZMod7Scheme.writeMessage false false f2 ksR₁ stR₁ = some (m₂, stR₂) ∧
       noiseCompilerZMod7Scheme.readMessage false false f2 ksI₀ stI₁ m₂ = none) := by
  have hbi : Function.Bijective fun c : ZMod 7 => c • (1 : ZMod 7) :=
    ⟨fun _ _ h => by simpa using h, fun y => ⟨y, by simp⟩⟩
  have hTrivFS : IsPPTOn (ncZMod7Ctx w).encFSView encBool
      (fun _ => pure false) := by realize_ppt
  have hMixCE := noiseCompilerZMod7Scheme.noise_omitted_mixHash_transcript_binding_counterexample
    ncZMod7_aeadStatic_correct ncZMod7_aeadEmpty_correct ncZMod7_aeadStatic_adCheck
    3 0 1 2 0 false (by decide) (by decide) (by decide) (by decide)
  refine ⟨
    isPPTOn_dhAnchorToDDH (ncZMod7Ctx w) _ noisePatternIKpsk2
      _ (isPPTOn_fsCtxSampler (ncZMod7Ctx w))
      _ (computable_fsMkInputs (ncZMod7Ctx w))
      _ (isPPTOn_fsViewAdapter (ncZMod7Ctx w) _ hTrivFS) false,
    isOraclePPTOn_dhAnchorToDualPRF (ncZMod7Ctx w) _ noisePatternIKpsk2 4
      _ (isPPTOn_fsCtxSampler (ncZMod7Ctx w))
      _ (computable_fsMkInputs (ncZMod7Ctx w))
      _ (isPPTOn_fsViewAdapter (ncZMod7Ctx w) _ hTrivFS) false
      encUnit boolPairCodec (ComputableInPolyTime.of_finite _)
      decBoolPairNC (by realize_ppt [decBoolPairNC]) 2,
    isPPTOn_ikNoEEFSAttack (ncZMod7Ctx w),
    ⟨_, noiseCompilerZMod7Scheme.noiseIKpsk2_compiler_forwardSecrecy_adv_le
      ncZMod7_aeadStatic_correct ncZMod7_aeadEmpty_correct hbi
      (ncZMod7SampleExp w) (closeTo_ncZMod7SampleExp w) _⟩,
    ⟨_, noiseCompilerZMod7Scheme.noiseIKpsk2_psk_confidentiality_adv_le
      ncZMod7_aeadStatic_correct ncZMod7_aeadEmpty_correct
      (ncZMod7SampleExp w) (closeTo_ncZMod7SampleExp w) false _⟩,
    noiseCompilerZMod7Scheme.noiseIKNoEE_breaks_forwardSecrecy_counterexample,
    hMixCE.2⟩

end Cslib.Crypto.Protocols.Handshake.NoiseCompiler
