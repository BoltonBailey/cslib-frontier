/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Handshake.NoiseCompiler.Compiler

/-!
# Schedule-Indexed Noise Pattern Evaluation, Honest Agreement, and Isolation Invariants

Provides the schedule-indexed pure Noise compiler evaluator (`evalPatternBy`, `evalPatternWith`,
`evalPattern`), proves its exact agreement with the interactive two-party compiler `runPattern`
for every valid `HandshakePattern` (`runPattern_eq_evalPattern`, `runPattern_honest_agreement`),
and establishes the deterministic chaining-key isolation invariants consumed by the generic
pattern-compiler security reductions in
`CslibFrontier.Crypto.Protocols.Handshake.NoiseCompiler.Security`.

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.NoiseCompilerScheme.MixHandler`: schedule-step
  mixing handler `ℕ → MixEvent → CompilerSymmetricState K D → CompilerSymmetricState K D`.
* `Cslib.Crypto.Protocols.Handshake.NoiseCompiler.NoiseCompilerScheme.evalPatternBy`,
  `overrideHandler`, `evalPatternWith`, `evalPattern`: pure schedule-indexed evaluators.

## Main results

* `NoiseCompilerScheme.runPattern_eq_evalPattern` and `runPattern_honest_agreement`: every
  `validHandshake` pattern completes on both sides with matching chaining keys, handshake hashes,
  and split transport keys, matching `evalPattern`.
* `NoiseCompilerScheme.evalPatternWith_anchor_eq`: isolating step `k` via a single override at
  the captured chaining key reproduces the exact all-real execution.
* `NoiseCompilerScheme.evalPatternWith_step_eq`: advancing an override window across step `j`
  isolates the preceding step's chaining key cleanly for one PRF query.
* `NoiseCompilerScheme.evalPatternWith_final_eq`: once the full suffix is overridden, the final
  chaining key equals the last override's chaining key while the transcript and hash do not depend
  on it.
* `NoiseCompilerScheme.evalPatternWith_congr_inp`, `evalPatternWith_capturedCK_congr`: input
  independence lemmas for overridden and post-cut mixing events.
-/

public section

namespace Cslib.Crypto.Protocols.Handshake.NoiseCompiler.NoiseCompilerScheme

open Cslib Cslib.Crypto

/-! ### 1. Handler-parameterized pure pattern evaluator (`evalPatternBy`) -/

section Evaluator

variable {G K D PSK CTStatic CTEmpty : Type} {q : ℕ}
  (S : NoiseCompilerScheme G q K D PSK CTStatic CTEmpty)

/-- Schedule-step mixing handler mapping `(mixIdx, ev, st)` to the next `CompilerSymmetricState`. -/
abbrev MixHandler (K D : Type) :=
  ℕ → MixEvent → CompilerSymmetricState K D → CompilerSymmetricState K D

/-- Accumulator threaded through `evalPatternBy`. -/
structure EvalAcc (G K D CTStatic : Type) where
  /-- Current symmetric state. -/
  sym : CompilerSymmetricState K D
  /-- Number of `MixEvent`s processed so far. -/
  mixIdx : ℕ
  /-- Chaining key captured immediately before mixing event `captureIdx`. -/
  capturedCK : K
  /-- Reversed wire tokens emitted in the current flight. -/
  wireRev : List (WireToken G CTStatic)
  deriving DecidableEq

/-- Process one `MixEvent` through handler `h`, capturing `ck` at `captureIdx`. -/
@[expose] def evalMixStepBy (captureIdx : ℕ) (h : MixHandler K D) (ev : MixEvent)
    (acc : EvalAcc G K D CTStatic) : EvalAcc G K D CTStatic :=
  let cap := if acc.mixIdx = captureIdx then acc.sym.core.chainingKey else acc.capturedCK
  ⟨h acc.mixIdx ev acc.sym, acc.mixIdx + 1, cap, acc.wireRev⟩

/-- Process one `NoiseToken` through handler `h`. -/
@[expose] def evalTokenBy (isPSK : Bool) (sender : HandshakeRole) (inp : HandshakeDHInputs G PSK)
    (captureIdx : ℕ) (h : MixHandler K D) (acc : EvalAcc G K D CTStatic) :
    NoiseToken → EvalAcc G K D CTStatic
  | .e =>
    let ePub := match sender with | .initiator => inp.eIPub | .responder => inp.eRPub
    let acc₁ : EvalAcc G K D CTStatic :=
      ⟨S.mixHash acc.sym (S.encodeGroup ePub), acc.mixIdx, acc.capturedCK,
        .ephemeral ePub :: acc.wireRev⟩
    if isPSK then
      let ev := match sender with | .initiator => MixEvent.ephemInit | .responder => .ephemResp
      evalMixStepBy captureIdx h ev acc₁
    else
      acc₁
  | .s =>
    let sPub := match sender with | .initiator => inp.sIPub | .responder => inp.sRPub
    let (wt, sym') := S.encryptAndHashStatic acc.sym sPub
    ⟨sym', acc.mixIdx, acc.capturedCK, wt :: acc.wireRev⟩
  | .ee => evalMixStepBy captureIdx h .dhEE acc
  | .es => evalMixStepBy captureIdx h .dhES acc
  | .se => evalMixStepBy captureIdx h .dhSE acc
  | .ss => evalMixStepBy captureIdx h .dhSS acc
  | .psk => evalMixStepBy captureIdx h .psk acc

/-- Process one `MessagePattern` through handler `h`. -/
@[expose] def evalMessageBy (isPSK : Bool) (inp : HandshakeDHInputs G PSK) (captureIdx : ℕ)
    (h : MixHandler K D) (m : MessagePattern) (sym : CompilerSymmetricState K D)
    (mixIdx : ℕ) (cap : K) :
    CompiledMessage G CTStatic CTEmpty × CompilerSymmetricState K D × ℕ × K :=
  let acc := m.tokens.foldl (S.evalTokenBy isPSK m.sender inp captureIdx h) ⟨sym, mixIdx, cap, []⟩
  let (pl, sym') := S.encryptAndHashPayload acc.sym
  (⟨acc.wireRev.reverse, pl⟩, sym', acc.mixIdx, acc.capturedCK)

/-- Process a list of `MessagePattern`s through handler `h`. -/
@[expose] def evalMessagesBy (isPSK : Bool) (inp : HandshakeDHInputs G PSK) (captureIdx : ℕ)
    (h : MixHandler K D) :
    List MessagePattern → CompilerSymmetricState K D → ℕ → K →
    List (CompiledMessage G CTStatic CTEmpty) × CompilerSymmetricState K D × ℕ × K
  | [], sym, mixIdx, cap => ([], sym, mixIdx, cap)
  | m :: ms, sym, mixIdx, cap =>
    let (msg, sym₁, idx₁, cap₁) := S.evalMessageBy isPSK inp captureIdx h m sym mixIdx cap
    let (tr, sym₂, idx₂, cap₂) := evalMessagesBy isPSK inp captureIdx h ms sym₁ idx₁ cap₁
    (msg :: tr, sym₂, idx₂, cap₂)

/-- Handler-parameterized pure pattern evaluator returning
`(transcript, finalSymState, capturedCKAtCaptureIdx)`. -/
@[expose] def evalPatternBy (p : HandshakePattern) (inp : HandshakeDHInputs G PSK)
    (captureIdx : ℕ) (h : MixHandler K D) :
    List (CompiledMessage G CTStatic CTEmpty) × CompilerSymmetricState K D × K :=
  let st₀ := S.initPreMessagesState p inp
  let (tr, stF, _, cap) :=
    S.evalMessagesBy p.isPSK inp captureIdx h p.messages st₀ 0 S.initChainingKey
  (tr, stF, cap)

/-- Default mixing handler applying overrides on `[cutStart, cutStart + overrides.length)` and
the real `applyMixEvent` everywhere else. -/
@[expose] def overrideHandler (inp : HandshakeDHInputs G PSK) (cutStart : ℕ)
    (overrides : List (K × D × K)) : MixHandler K D :=
  fun idx ev st =>
    if cutStart ≤ idx ∧ idx - cutStart < overrides.length then
      S.applyOverride ev st
        (overrides.getD (idx - cutStart) (S.initChainingKey, S.initHash, S.initChainingKey))
    else
      S.applyMixEvent inp ev st

/-- Schedule-indexed pure evaluator with override window
`[cutStart, cutStart + overrides.length)`. -/
@[expose] def evalPatternWith (p : HandshakePattern) (inp : HandshakeDHInputs G PSK)
    (captureIdx cutStart : ℕ) (overrides : List (K × D × K)) :
    List (CompiledMessage G CTStatic CTEmpty) × CompilerSymmetricState K D × K :=
  S.evalPatternBy p inp captureIdx (S.overrideHandler inp cutStart overrides)

/-- Pure honest pattern evaluation (no overrides). -/
@[expose] def evalPattern (p : HandshakePattern) (inp : HandshakeDHInputs G PSK) :
    List (CompiledMessage G CTStatic CTEmpty) × CompilerSymmetricState K D :=
  let (tr, stF, _) := S.evalPatternWith p inp 0 0 []
  (tr, stF)

end Evaluator

/-! ### 2. General congruence, prefix-capture, and chaining-key relation lemmas -/

section GeneralLemmas

variable {G K D PSK CTStatic CTEmpty : Type} {q : ℕ}
  (S : NoiseCompilerScheme G q K D PSK CTStatic CTEmpty)

private theorem evalTokenBy_mixIdx (isPSK : Bool) (sender : HandshakeRole)
    (inp : HandshakeDHInputs G PSK) (capIdx : ℕ) (h : MixHandler K D)
    (acc : EvalAcc G K D CTStatic) (t : NoiseToken) :
    (S.evalTokenBy isPSK sender inp capIdx h acc t).mixIdx =
      acc.mixIdx + ([t].filterMap (NoiseToken.toMixEvent isPSK sender)).length := by
  cases t with
  | e => cases isPSK <;> cases sender <;> simp [evalTokenBy, evalMixStepBy, NoiseToken.toMixEvent]
  | s => simp [evalTokenBy, NoiseToken.toMixEvent]
  | ee | es | se | ss | psk => simp [evalTokenBy, evalMixStepBy, NoiseToken.toMixEvent]

private theorem foldl_evalTokenBy_mixIdx (isPSK : Bool) (sender : HandshakeRole)
    (inp : HandshakeDHInputs G PSK) (capIdx : ℕ) (h : MixHandler K D)
    (ts : List NoiseToken) (acc : EvalAcc G K D CTStatic) :
    (ts.foldl (S.evalTokenBy isPSK sender inp capIdx h) acc).mixIdx =
      acc.mixIdx + (ts.filterMap (NoiseToken.toMixEvent isPSK sender)).length := by
  induction ts generalizing acc with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, ih, evalTokenBy_mixIdx]
    have hfm : ((t :: ts).filterMap (NoiseToken.toMixEvent isPSK sender)).length =
        ([t].filterMap (NoiseToken.toMixEvent isPSK sender)).length +
          (ts.filterMap (NoiseToken.toMixEvent isPSK sender)).length := by
      cases hte : NoiseToken.toMixEvent isPSK sender t <;> simp [hte, Nat.add_comm]
    omega

/-- Total `mixIdx` after `evalMessagesBy` equals `idx₀ + schedule.length`. -/
theorem evalMessagesBy_mixIdx (isPSK : Bool) (inp : HandshakeDHInputs G PSK)
    (capIdx : ℕ) (h : MixHandler K D) (ms : List MessagePattern)
    (sym : CompilerSymmetricState K D) (idx₀ : ℕ) (cap : K) :
    let (_, _, idxEnd, _) := S.evalMessagesBy isPSK inp capIdx h ms sym idx₀ cap
    idxEnd = idx₀ + (ms.flatMap fun m =>
      m.tokens.filterMap (NoiseToken.toMixEvent isPSK m.sender)).length := by
  induction ms generalizing sym idx₀ cap with
  | nil => simp [evalMessagesBy]
  | cons m ms ih =>
    simp only [evalMessagesBy, evalMessageBy, ih, foldl_evalTokenBy_mixIdx, List.flatMap_cons,
      List.length_append]
    omega

/-- Symmetric-state relation agreeing on `(handshakeHash, cipherKey, nonce)` and agreeing on
`chainingKey` except possibly at `idx = j`, where the two states hold `ck₁` and `ck₂`. -/
private def SymRelAt (j : ℕ) (ck₁ ck₂ : K) (idx : ℕ)
    (st₁ st₂ : CompilerSymmetricState K D) : Prop :=
  st₁.core.handshakeHash = st₂.core.handshakeHash ∧
  st₁.cipherKey = st₂.cipherKey ∧
  st₁.nonce = st₂.nonce ∧
  (idx = j → st₁.core.chainingKey = ck₁ ∧ st₂.core.chainingKey = ck₂) ∧
  (idx ≠ j → st₁.core.chainingKey = st₂.core.chainingKey)

private theorem SymRelAt.eq_of_ne {j : ℕ} {ck₁ ck₂ : K} {idx : ℕ}
    {st₁ st₂ : CompilerSymmetricState K D} (h : SymRelAt j ck₁ ck₂ idx st₁ st₂) (hne : idx ≠ j) :
    st₁ = st₂ := by
  rcases st₁ with ⟨⟨ck1, h1⟩, k1, n1⟩
  rcases st₂ with ⟨⟨ck2, h2⟩, k2, n2⟩
  rcases h with ⟨hh, hk, hn, _, hck⟩
  have := hck hne
  simp_all

private theorem symRelAt_refl (j : ℕ) (ck₁ ck₂ : K) {idx : ℕ} (hne : idx ≠ j)
    (st : CompilerSymmetricState K D) : SymRelAt j ck₁ ck₂ idx st st :=
  ⟨rfl, rfl, rfl, fun heq => absurd heq hne, fun _ => rfl⟩

private theorem encryptAndHashPayload_symRel {j : ℕ} {ck₁ ck₂ : K} {idx : ℕ}
    {st₁ st₂ : CompilerSymmetricState K D} (hrel : SymRelAt j ck₁ ck₂ idx st₁ st₂) :
    (S.encryptAndHashPayload st₁).1 = (S.encryptAndHashPayload st₂).1 ∧
    SymRelAt j ck₁ ck₂ idx (S.encryptAndHashPayload st₁).2 (S.encryptAndHashPayload st₂).2 := by
  rcases hrel with ⟨hh, hk, hn, hckEq, hckNe⟩
  cases hck : st₁.cipherKey with
  | none =>
    have hck2 : st₂.cipherKey = none := hk.symm.trans hck
    simp only [encryptAndHashPayload, hck, hck2, true_and]
    split_ifs
    · exact ⟨by simp [mixHash, hh], by simp [mixHash, hck, hck2],
        by simp [mixHash, hn], hckEq, hckNe⟩
    · exact ⟨hh, hck.trans hck2.symm, hn, hckEq, hckNe⟩
  | some k =>
    have hck2 : st₂.cipherKey = some k := hk.symm.trans hck
    simp only [encryptAndHashPayload, hck, hck2, hh, hn, true_and]
    exact ⟨rfl, rfl, rfl, hckEq, hckNe⟩

/-- Single-token preservation of `SymRelAt j ck₁ ck₂` for arbitrary handlers `(h₁, h₂)`. -/
private theorem evalTokenBy_symRel (isPSK : Bool) (sender : HandshakeRole)
    (inp : HandshakeDHInputs G PSK) (capIdx j : ℕ) (ck₁ ck₂ : K) (h₁ h₂ : MixHandler K D)
    (acc₁ acc₂ : EvalAcc G K D CTStatic) (t : NoiseToken)
    (hidx : acc₁.mixIdx = acc₂.mixIdx) (hwire : acc₁.wireRev = acc₂.wireRev)
    (hrel : SymRelAt j ck₁ ck₂ acc₁.mixIdx acc₁.sym acc₂.sym)
    (hstep : ∀ ev, NoiseToken.toMixEvent isPSK sender t = some ev →
      ∀ st₁ st₂, SymRelAt j ck₁ ck₂ acc₁.mixIdx st₁ st₂ →
        SymRelAt j ck₁ ck₂ (acc₁.mixIdx + 1) (h₁ acc₁.mixIdx ev st₁) (h₂ acc₁.mixIdx ev st₂)) :
    let r₁ := S.evalTokenBy isPSK sender inp capIdx h₁ acc₁ t
    let r₂ := S.evalTokenBy isPSK sender inp capIdx h₂ acc₂ t
    r₁.mixIdx = r₂.mixIdx ∧ r₁.wireRev = r₂.wireRev ∧
      SymRelAt j ck₁ ck₂ r₁.mixIdx r₁.sym r₂.sym := by
  cases t with
  | e =>
    rcases hrel with ⟨hh, hk, hn, hckEq, hckNe⟩
    cases sender <;> cases hp : isPSK
    · exact ⟨hidx, by simp [evalTokenBy, hwire],
        ⟨by simp [evalTokenBy, mixHash, hh], by simp [evalTokenBy, hk],
         by simp [evalTokenBy, hn], by simpa [evalTokenBy] using hckEq,
         by simpa [evalTokenBy] using hckNe⟩⟩
    · refine ⟨by simp [evalTokenBy, evalMixStepBy, hidx],
        by simp [evalTokenBy, evalMixStepBy, hwire], ?_⟩
      simp only [evalTokenBy, ↓reduceIte, evalMixStepBy, ← hidx]
      exact hstep .ephemInit (by simp [NoiseToken.toMixEvent, hp]) _ _
        ⟨by simp [mixHash, hh], hk, hn, hckEq, hckNe⟩
    · exact ⟨hidx, by simp [evalTokenBy, hwire],
        ⟨by simp [evalTokenBy, mixHash, hh], by simp [evalTokenBy, hk],
         by simp [evalTokenBy, hn], by simpa [evalTokenBy] using hckEq,
         by simpa [evalTokenBy] using hckNe⟩⟩
    · refine ⟨by simp [evalTokenBy, evalMixStepBy, hidx],
        by simp [evalTokenBy, evalMixStepBy, hwire], ?_⟩
      simp only [evalTokenBy, ↓reduceIte, evalMixStepBy, ← hidx]
      exact hstep .ephemResp (by simp [NoiseToken.toMixEvent, hp]) _ _
        ⟨by simp [mixHash, hh], hk, hn, hckEq, hckNe⟩
  | s =>
    rcases hrel with ⟨hh, hk, hn, hckEq, hckNe⟩
    simp only [evalTokenBy]
    cases hck : acc₁.sym.cipherKey with
    | none =>
      have hck2 : acc₂.sym.cipherKey = none := hk.symm.trans hck
      exact ⟨hidx, by simp [encryptAndHashStatic, hck, hck2, hwire],
        ⟨by simp [encryptAndHashStatic, mixHash, hck, hck2, hh],
         by simp [encryptAndHashStatic, mixHash, hck, hck2],
         by simp [encryptAndHashStatic, mixHash, hck, hck2, hn],
         by simpa [encryptAndHashStatic, mixHash, hck, hck2] using hckEq,
         by simpa [encryptAndHashStatic, mixHash, hck, hck2] using hckNe⟩⟩
    | some k =>
      have hck2 : acc₂.sym.cipherKey = some k := hk.symm.trans hck
      exact ⟨hidx, by simp [encryptAndHashStatic, hck, hck2, hh, hn, hwire],
        ⟨by simp [encryptAndHashStatic, hck, hck2, hh, hn],
         by simp [encryptAndHashStatic, hck, hck2],
         by simp [encryptAndHashStatic, hck, hck2, hn],
         by simpa [encryptAndHashStatic, hck, hck2] using hckEq,
         by simpa [encryptAndHashStatic, hck, hck2] using hckNe⟩⟩
  | ee => exact ⟨by simp [evalTokenBy, evalMixStepBy, hidx], hwire,
      by simpa [evalTokenBy, evalMixStepBy, hidx] using hstep .dhEE rfl _ _ hrel⟩
  | es => exact ⟨by simp [evalTokenBy, evalMixStepBy, hidx], hwire,
      by simpa [evalTokenBy, evalMixStepBy, hidx] using hstep .dhES rfl _ _ hrel⟩
  | se => exact ⟨by simp [evalTokenBy, evalMixStepBy, hidx], hwire,
      by simpa [evalTokenBy, evalMixStepBy, hidx] using hstep .dhSE rfl _ _ hrel⟩
  | ss => exact ⟨by simp [evalTokenBy, evalMixStepBy, hidx], hwire,
      by simpa [evalTokenBy, evalMixStepBy, hidx] using hstep .dhSS rfl _ _ hrel⟩
  | psk => exact ⟨by simp [evalTokenBy, evalMixStepBy, hidx], hwire,
      by simpa [evalTokenBy, evalMixStepBy, hidx] using hstep .psk rfl _ _ hrel⟩

/-- Token-list preservation of `SymRelAt`. -/
private theorem foldl_evalTokenBy_symRel (isPSK : Bool) (sender : HandshakeRole)
    (inp : HandshakeDHInputs G PSK) (capIdx j : ℕ) (ck₁ ck₂ : K) (h₁ h₂ : MixHandler K D)
    (ts : List NoiseToken) (acc₁ acc₂ : EvalAcc G K D CTStatic)
    (hidx : acc₁.mixIdx = acc₂.mixIdx) (hwire : acc₁.wireRev = acc₂.wireRev)
    (hrel : SymRelAt j ck₁ ck₂ acc₁.mixIdx acc₁.sym acc₂.sym)
    (hstep : ∀ i (hi : i < (ts.filterMap (NoiseToken.toMixEvent isPSK sender)).length),
      ∀ st₁ st₂, SymRelAt j ck₁ ck₂ (acc₁.mixIdx + i) st₁ st₂ →
        SymRelAt j ck₁ ck₂ (acc₁.mixIdx + i + 1)
          (h₁ (acc₁.mixIdx + i) (ts.filterMap (NoiseToken.toMixEvent isPSK sender))[i] st₁)
          (h₂ (acc₁.mixIdx + i) (ts.filterMap (NoiseToken.toMixEvent isPSK sender))[i] st₂)) :
    let r₁ := ts.foldl (S.evalTokenBy isPSK sender inp capIdx h₁) acc₁
    let r₂ := ts.foldl (S.evalTokenBy isPSK sender inp capIdx h₂) acc₂
    r₁.mixIdx = r₂.mixIdx ∧ r₁.wireRev = r₂.wireRev ∧
      SymRelAt j ck₁ ck₂ r₁.mixIdx r₁.sym r₂.sym := by
  induction ts generalizing acc₁ acc₂ with
  | nil => exact ⟨hidx, hwire, hrel⟩
  | cons t ts ih =>
    have h1 := S.evalTokenBy_symRel isPSK sender inp capIdx j ck₁ ck₂ h₁ h₂ acc₁ acc₂ t
      hidx hwire hrel fun ev hte st₁ st₂ hr => by
        simpa [hte] using hstep 0 (by simp [hte]) st₁ st₂ (by simpa using hr)
    refine ih _ _ h1.1 h1.2.1 h1.2.2 fun i hi st₁ st₂ hr => ?_
    have hm := S.evalTokenBy_mixIdx isPSK sender inp capIdx h₁ acc₁ t
    cases hte : NoiseToken.toMixEvent isPSK sender t with
    | none =>
      have hix : (S.evalTokenBy isPSK sender inp capIdx h₁ acc₁ t).mixIdx = acc₁.mixIdx := by
        simpa [hte] using hm
      rw [hix] at hr ⊢
      simpa [hte] using hstep i (by simpa [hte] using hi) st₁ st₂ hr
    | some ev =>
      have hix : (S.evalTokenBy isPSK sender inp capIdx h₁ acc₁ t).mixIdx = acc₁.mixIdx + 1 := by
        simpa [hte] using hm
      rw [hix] at hr ⊢
      have hspec := hstep (i + 1) (by simp only [List.filterMap_cons, hte, List.length_cons]; omega)
        st₁ st₂ (by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hr)
      simpa [hte, Nat.add_assoc, Nat.add_comm 1 i] using hspec

/-- Message-list preservation of `SymRelAt`. -/
private theorem evalMessagesBy_symRel (isPSK : Bool) (inp : HandshakeDHInputs G PSK)
    (capIdx j : ℕ) (ck₁ ck₂ : K) (h₁ h₂ : MixHandler K D) (ms : List MessagePattern)
    (st₁ st₂ : CompilerSymmetricState K D) (idx₀ : ℕ) (cap₁ cap₂ : K)
    (hrel : SymRelAt j ck₁ ck₂ idx₀ st₁ st₂)
    (hstep : ∀ i (hi : i < (ms.flatMap fun m =>
        m.tokens.filterMap (NoiseToken.toMixEvent isPSK m.sender)).length),
      ∀ s₁ s₂, SymRelAt j ck₁ ck₂ (idx₀ + i) s₁ s₂ →
        SymRelAt j ck₁ ck₂ (idx₀ + i + 1)
          (h₁ (idx₀ + i) (ms.flatMap fun m =>
            m.tokens.filterMap (NoiseToken.toMixEvent isPSK m.sender))[i] s₁)
          (h₂ (idx₀ + i) (ms.flatMap fun m =>
            m.tokens.filterMap (NoiseToken.toMixEvent isPSK m.sender))[i] s₂)) :
    let r₁ := S.evalMessagesBy isPSK inp capIdx h₁ ms st₁ idx₀ cap₁
    let r₂ := S.evalMessagesBy isPSK inp capIdx h₂ ms st₂ idx₀ cap₂
    r₁.1 = r₂.1 ∧ r₁.2.2.1 = r₂.2.2.1 ∧ SymRelAt j ck₁ ck₂ r₁.2.2.1 r₁.2.1 r₂.2.1 := by
  induction ms generalizing st₁ st₂ idx₀ cap₁ cap₂ with
  | nil => exact ⟨rfl, rfl, hrel⟩
  | cons m ms ih =>
    let evsM := m.tokens.filterMap (NoiseToken.toMixEvent isPSK m.sender)
    let evsMs := ms.flatMap fun m' => m'.tokens.filterMap (NoiseToken.toMixEvent isPSK m'.sender)
    have htok := S.foldl_evalTokenBy_symRel isPSK m.sender inp capIdx j ck₁ ck₂ h₁ h₂ m.tokens
      ⟨st₁, idx₀, cap₁, []⟩ ⟨st₂, idx₀, cap₂, []⟩ rfl rfl hrel fun i hi s₁ s₂ hr => by
        have hspec := hstep i (by simp only [List.flatMap_cons, List.length_append]; omega) s₁ s₂ hr
        simpa [evsM, evsMs, List.getElem_append_left hi] using hspec
    have hpl := S.encryptAndHashPayload_symRel htok.2.2
    let acc₁ := m.tokens.foldl (S.evalTokenBy isPSK m.sender inp capIdx h₁) ⟨st₁, idx₀, cap₁, []⟩
    let acc₂ := m.tokens.foldl (S.evalTokenBy isPSK m.sender inp capIdx h₂) ⟨st₂, idx₀, cap₂, []⟩
    have hidxM : acc₁.mixIdx = idx₀ + evsM.length :=
      S.foldl_evalTokenBy_mixIdx isPSK m.sender inp capIdx h₁ m.tokens ⟨st₁, idx₀, cap₁, []⟩
    have hrec := ih _ _ (idx₀ + evsM.length) acc₁.capturedCK acc₂.capturedCK (hidxM ▸ hpl.2)
      fun i hi s₁ s₂ hr => by
        have hspec := hstep (evsM.length + i)
          (by simp only [List.flatMap_cons, List.length_append]; exact Nat.add_lt_add_left hi _)
          s₁ s₂ (by simpa [Nat.add_assoc] using hr)
        have hge : evsM.length ≤ evsM.length + i := Nat.le_add_right _ _
        simpa [evsM, evsMs, Nat.add_assoc, List.getElem_append_right hge] using hspec
    have hidxM2 : acc₂.mixIdx = idx₀ + evsM.length := htok.1.symm.trans hidxM
    dsimp only [acc₁, acc₂] at hidxM hidxM2 hrec
    simp only [evalMessagesBy, evalMessageBy, hidxM, hidxM2]
    refine ⟨?_, hrec.2.1, hrec.2.2⟩
    simp only [htok.2.1, hpl.1, hrec.1]

/-- Shared prefix step lemma for `SymRelAt` comparing two `overrideHandler` lists sharing `pre`
and differing only in the chaining key `(ck₁` vs `ck₂)` at index `cutStart + pre.length`. -/
private theorem overrideHandler_symRel_prefix (inp : HandshakeDHInputs G PSK)
    (cutStart : ℕ) (pre : List (K × D × K)) (ck₁ ck₂ : K) (thPrev : D) (kPrev : K)
    (tail₁ tail₂ : List (K × D × K)) {i : ℕ} (hi : i < cutStart + pre.length + 1)
    (ev : MixEvent) {s₁ s₂ : CompilerSymmetricState K D}
    (hr : SymRelAt (cutStart + pre.length + 1) ck₁ ck₂ i s₁ s₂) :
    SymRelAt (cutStart + pre.length + 1) ck₁ ck₂ (i + 1)
      (S.overrideHandler inp cutStart (pre ++ (ck₁, thPrev, kPrev) :: tail₁) i ev s₁)
      (S.overrideHandler inp cutStart (pre ++ (ck₂, thPrev, kPrev) :: tail₂) i ev s₂) := by
  let ov₁ := pre ++ (ck₁, thPrev, kPrev) :: tail₁
  let ov₂ := pre ++ (ck₂, thPrev, kPrev) :: tail₂
  rw [hr.eq_of_ne (by omega)]
  change SymRelAt (cutStart + pre.length + 1) ck₁ ck₂ (i + 1)
    (S.overrideHandler inp cutStart ov₁ i ev s₂) (S.overrideHandler inp cutStart ov₂ i ev s₂)
  simp only [overrideHandler]
  by_cases hltC : i < cutStart
  · have hnc : ¬ cutStart ≤ i := by omega
    simp only [hnc, false_and, ↓reduceIte]
    exact symRelAt_refl (cutStart + pre.length + 1) ck₁ ck₂ (by omega) _
  · push Not at hltC
    have h1 : i - cutStart < ov₁.length := by simp [ov₁]; omega
    have h2 : i - cutStart < ov₂.length := by simp [ov₂]; omega
    by_cases hpre : i - cutStart < pre.length
    · have hget : ov₁.getD (i - cutStart) (S.initChainingKey, S.initHash, S.initChainingKey) =
          ov₂.getD (i - cutStart) (S.initChainingKey, S.initHash, S.initChainingKey) := by
        simp only [ov₁, ov₂, List.getD_eq_getElem?_getD, List.getElem?_append_left hpre]
      simp only [hltC, h1, h2, and_self, ↓reduceIte, hget]
      exact symRelAt_refl (cutStart + pre.length + 1) ck₁ ck₂ (by omega) _
    · have hprev : i - cutStart = pre.length := by omega
      have hget1 : ov₁.getD (i - cutStart)
          (S.initChainingKey, S.initHash, S.initChainingKey) = (ck₁, thPrev, kPrev) := by
        simp only [ov₁, hprev, List.getD_eq_getElem?_getD,
          List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
          Option.getD_some]
      have hget2 : ov₂.getD (i - cutStart)
          (S.initChainingKey, S.initHash, S.initChainingKey) = (ck₂, thPrev, kPrev) := by
        simp only [ov₂, hprev, List.getD_eq_getElem?_getD,
          List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
          Option.getD_some]
      simp only [hltC, h1, h2, and_self, ↓reduceIte, hget1, hget2]
      cases ev <;>
        exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun hn => absurd (by omega) hn⟩

private theorem evalMessagesBy_mixIdx_end (p : HandshakePattern) (inp : HandshakeDHInputs G PSK)
    (captureIdx : ℕ) (h : MixHandler K D) :
    (S.evalMessagesBy p.isPSK inp captureIdx h
      p.messages (S.initPreMessagesState p inp) 0 S.initChainingKey).2.2.1 =
    p.mixSchedule.length := by
  simpa [HandshakePattern.mixSchedule] using
    S.evalMessagesBy_mixIdx p.isPSK inp captureIdx h
      p.messages (S.initPreMessagesState p inp) 0 S.initChainingKey

private theorem overrideHandler_symRel_tail {i j cutStart : ℕ} {ck₁ ck₂ : K}
    {ov₁ ov₂ : List (K × D × K)} {inp : HandshakeDHInputs G PSK} {ev : MixEvent}
    {s₁ s₂ : CompilerSymmetricState K D}
    (hr : SymRelAt j ck₁ ck₂ i s₁ s₂) (hgt : j < i)
    (h1 : ¬ i - cutStart < ov₁.length) (h2 : ¬ i - cutStart < ov₂.length) :
    SymRelAt j ck₁ ck₂ (i + 1)
      (S.overrideHandler inp cutStart ov₁ i ev s₁)
      (S.overrideHandler inp cutStart ov₂ i ev s₂) := by
  rw [hr.eq_of_ne (by omega)]
  simp only [overrideHandler, h1, h2, and_false, ↓reduceIte]
  exact symRelAt_refl j ck₁ ck₂ (by omega) _

/-- **Chaining-key step isolation (`evalPatternWith_step_eq`)**: when
`j = cutStart + pre.length + 1` lies strictly inside `p.mixSchedule` with
`evJ = p.mixSchedule[j]`, replacing the chaining key `ck₁` of override `j - 1` by any dummy `ck₂`
and appending `realMixTriple inp evJ ck₁` as override `j` leaves the transcript and final
`CompilerSymmetricState` completely unchanged. -/
theorem evalPatternWith_step_eq (p : HandshakePattern) (inp : HandshakeDHInputs G PSK)
    (captureIdx cutStart : ℕ) (pre : List (K × D × K)) (ck₁ ck₂ : K) (thPrev : D) (kPrev : K)
    (hlt : cutStart + pre.length + 1 < p.mixSchedule.length) :
    let evJ := p.mixSchedule[cutStart + pre.length + 1]
    let (tr₁, st₁, _) := S.evalPatternWith p inp captureIdx cutStart (pre ++ [(ck₁, thPrev, kPrev)])
    let (tr₂, st₂, _) := S.evalPatternWith p inp captureIdx cutStart
      (pre ++ [(ck₂, thPrev, kPrev), S.realMixTriple inp evJ ck₁])
    tr₁ = tr₂ ∧ st₁ = st₂ := by
  let j := cutStart + pre.length + 1
  let evJ := p.mixSchedule[j]
  let ov₁ := pre ++ [(ck₁, thPrev, kPrev)]
  let ov₂ := pre ++ [(ck₂, thPrev, kPrev), S.realMixTriple inp evJ ck₁]
  have hms := S.evalMessagesBy_symRel p.isPSK inp captureIdx j ck₁ ck₂
    (S.overrideHandler inp cutStart ov₁) (S.overrideHandler inp cutStart ov₂) p.messages
    (S.initPreMessagesState p inp) (S.initPreMessagesState p inp) 0 S.initChainingKey
    S.initChainingKey (symRelAt_refl j ck₁ ck₂ (by omega) _) fun i hi s₁ s₂ hr => by
      simp only [Nat.zero_add] at hr ⊢
      by_cases hltJ : i < j
      · exact S.overrideHandler_symRel_prefix inp cutStart pre ck₁ ck₂ thPrev kPrev []
          [S.realMixTriple inp evJ ck₁] hltJ _ hr
      · by_cases hiEq : i = j
        · have hltC : cutStart ≤ i := by omega
          have h1 : ¬ i - cutStart < ov₁.length := by simp [ov₁]; omega
          have h2 : i - cutStart < ov₂.length := by simp [ov₂]; omega
          have hcur : i - cutStart = pre.length + 1 := by omega
          have hget2 : ov₂.getD (i - cutStart)
              (S.initChainingKey, S.initHash, S.initChainingKey) =
              S.realMixTriple inp evJ ck₁ := by rw [hcur]; simp [ov₂]
          have hevEq : (p.messages.flatMap fun m =>
              m.tokens.filterMap (NoiseToken.toMixEvent p.isPSK m.sender))[i] = evJ := by
            simp only [evJ, HandshakePattern.mixSchedule, hiEq]
          have hck1 : s₁.core.chainingKey = ck₁ := (hr.2.2.2.1 (by omega)).1
          have heqSym : S.applyMixEvent inp evJ s₁ =
              S.applyOverride evJ s₂ (S.realMixTriple inp evJ ck₁) := by
            rw [← hck1, ← S.applyOverride_realMixTriple inp evJ s₁]
            exact S.applyOverride_congr_sym evJ hr.1 _
          simp only [overrideHandler, hltC, h1, h2, and_false, and_self, ↓reduceIte, hget2,
            hevEq, heqSym]
          exact symRelAt_refl j ck₁ ck₂ (by omega) _
        · exact S.overrideHandler_symRel_tail hr (by omega)
            (by simp [ov₁]; omega) (by simp [ov₂]; omega)
  exact ⟨hms.1, hms.2.2.eq_of_ne (by rw [S.evalMessagesBy_mixIdx_end]; omega)⟩

/-- **Final chaining-key isolation (`evalPatternWith_final_eq`)**: once all mixing events from
`cutStart` through the end of `p.mixSchedule` are overridden (`cutStart + pre.length + 1 =
p.mixSchedule.length`), the final chaining key equals the last override's `ck₁`, while the wire
transcript and final handshake hash are completely independent of `ck₁`. -/
theorem evalPatternWith_final_eq (p : HandshakePattern) (inp : HandshakeDHInputs G PSK)
    (captureIdx cutStart : ℕ) (pre : List (K × D × K)) (ck₁ ck₂ : K) (thPrev : D) (kPrev : K)
    (hlen : cutStart + pre.length + 1 = p.mixSchedule.length) :
    let (tr₁, st₁, _) := S.evalPatternWith p inp captureIdx cutStart (pre ++ [(ck₁, thPrev, kPrev)])
    let (tr₂, st₂, _) := S.evalPatternWith p inp captureIdx cutStart (pre ++ [(ck₂, thPrev, kPrev)])
    tr₁ = tr₂ ∧
    st₁.core.handshakeHash = st₂.core.handshakeHash ∧
    st₁.core.chainingKey = ck₁ := by
  let j := cutStart + pre.length + 1
  let ov₁ := pre ++ [(ck₁, thPrev, kPrev)]
  let ov₂ := pre ++ [(ck₂, thPrev, kPrev)]
  have hms := S.evalMessagesBy_symRel p.isPSK inp captureIdx j ck₁ ck₂
    (S.overrideHandler inp cutStart ov₁) (S.overrideHandler inp cutStart ov₂) p.messages
    (S.initPreMessagesState p inp) (S.initPreMessagesState p inp) 0 S.initChainingKey
    S.initChainingKey (symRelAt_refl j ck₁ ck₂ (by omega) _) fun i hi s₁ s₂ hr => by
      simp only [Nat.zero_add] at hr ⊢
      have hiLt : i < j := by simp only [HandshakePattern.mixSchedule] at hlen; omega
      exact S.overrideHandler_symRel_prefix inp cutStart pre ck₁ ck₂ thPrev kPrev [] [] hiLt _ hr
  have hidxEnd : (S.evalMessagesBy p.isPSK inp captureIdx (S.overrideHandler inp cutStart ov₁)
      p.messages (S.initPreMessagesState p inp) 0 S.initChainingKey).2.2.1 = j := by
    rw [S.evalMessagesBy_mixIdx, Nat.zero_add]
    exact hlen.symm
  exact ⟨hms.1, hms.2.2.1, (hms.2.2.2.2.2.1 hidxEnd).1⟩

/-- **Overridden chaining-key erasure (`evalPatternWith_prevCK_indep`)**: when override
`cutStart + pre.length` is immediately followed by another override `next` at index
`cutStart + pre.length + 1 < p.mixSchedule.length`, replacing `ck₁` by `ck₂` in override
`cutStart + pre.length` leaves `(transcript, finalSymState)` unchanged. -/
theorem evalPatternWith_prevCK_indep (p : HandshakePattern) (inp : HandshakeDHInputs G PSK)
    (captureIdx cutStart : ℕ) (pre : List (K × D × K)) (ck₁ ck₂ : K) (thPrev : D) (kPrev : K)
    (next : K × D × K) (hlt : cutStart + pre.length + 1 < p.mixSchedule.length) :
    let (tr₁, st₁, _) :=
      S.evalPatternWith p inp captureIdx cutStart (pre ++ [(ck₁, thPrev, kPrev), next])
    let (tr₂, st₂, _) :=
      S.evalPatternWith p inp captureIdx cutStart (pre ++ [(ck₂, thPrev, kPrev), next])
    tr₁ = tr₂ ∧ st₁ = st₂ := by
  let j := cutStart + pre.length + 1
  let ov₁ := pre ++ [(ck₁, thPrev, kPrev), next]
  let ov₂ := pre ++ [(ck₂, thPrev, kPrev), next]
  have hms := S.evalMessagesBy_symRel p.isPSK inp captureIdx j ck₁ ck₂
    (S.overrideHandler inp cutStart ov₁) (S.overrideHandler inp cutStart ov₂) p.messages
    (S.initPreMessagesState p inp) (S.initPreMessagesState p inp) 0 S.initChainingKey
    S.initChainingKey (symRelAt_refl j ck₁ ck₂ (by omega) _) fun i hi s₁ s₂ hr => by
      simp only [Nat.zero_add] at hr ⊢
      by_cases hltJ : i < j
      · exact S.overrideHandler_symRel_prefix inp cutStart pre ck₁ ck₂ thPrev kPrev [next] [next]
          hltJ _ hr
      · by_cases hiEq : i = j
        · have hcur : i - cutStart = pre.length + 1 := by omega
          have hget1 : ov₁.getD (i - cutStart)
              (S.initChainingKey, S.initHash, S.initChainingKey) = next := by rw [hcur]; simp [ov₁]
          have hget2 : ov₂.getD (i - cutStart)
              (S.initChainingKey, S.initHash, S.initChainingKey) = next := by rw [hcur]; simp [ov₂]
          have hltC : cutStart ≤ i := by omega
          have h1 : i - cutStart < ov₁.length := by simp [ov₁]; omega
          have h2 : i - cutStart < ov₂.length := by simp [ov₂]; omega
          simp only [overrideHandler, hltC, h1, h2, and_self, ↓reduceIte, hget1, hget2,
            S.applyOverride_congr_sym _ hr.1 next]
          exact symRelAt_refl j ck₁ ck₂ (by omega) _
        · exact S.overrideHandler_symRel_tail hr (by omega)
            (by simp [ov₁]; omega) (by simp [ov₂]; omega)
  exact ⟨hms.1, hms.2.2.eq_of_ne (by rw [S.evalMessagesBy_mixIdx_end]; omega)⟩

/-- Changing `captureIdx` never affects the transcript or final symmetric state of
`evalPatternBy`. -/
private theorem evalPatternBy_captureIdx_indep (p : HandshakePattern)
    (inp : HandshakeDHInputs G PSK) (c₁ c₂ : ℕ) (h : MixHandler K D) :
    let (tr₁, st₁, _) := S.evalPatternBy p inp c₁ h
    let (tr₂, st₂, _) := S.evalPatternBy p inp c₂ h
    tr₁ = tr₂ ∧ st₁ = st₂ := by
  have htok : ∀ (sender : HandshakeRole) (ts : List NoiseToken) (st : CompilerSymmetricState K D)
      (idx : ℕ) (cap₁ cap₂ : K) (wr : List (WireToken G CTStatic)),
      let a₁ := ts.foldl (S.evalTokenBy p.isPSK sender inp c₁ h) ⟨st, idx, cap₁, wr⟩
      let a₂ := ts.foldl (S.evalTokenBy p.isPSK sender inp c₂ h) ⟨st, idx, cap₂, wr⟩
      a₁.sym = a₂.sym ∧ a₁.mixIdx = a₂.mixIdx ∧ a₁.wireRev = a₂.wireRev := by
    intro sender ts
    induction ts with
    | nil => intro _ _ _ _ _; exact ⟨rfl, rfl, rfl⟩
    | cons t ts ih =>
      intro st idx cap₁ cap₂ wr
      have h1 : (S.evalTokenBy p.isPSK sender inp c₁ h ⟨st, idx, cap₁, wr⟩ t).sym =
            (S.evalTokenBy p.isPSK sender inp c₂ h ⟨st, idx, cap₂, wr⟩ t).sym ∧
          (S.evalTokenBy p.isPSK sender inp c₁ h ⟨st, idx, cap₁, wr⟩ t).mixIdx =
            (S.evalTokenBy p.isPSK sender inp c₂ h ⟨st, idx, cap₂, wr⟩ t).mixIdx ∧
          (S.evalTokenBy p.isPSK sender inp c₁ h ⟨st, idx, cap₁, wr⟩ t).wireRev =
            (S.evalTokenBy p.isPSK sender inp c₂ h ⟨st, idx, cap₂, wr⟩ t).wireRev := by
        cases t with
        | e => cases p.isPSK <;> cases sender <;> simp [evalTokenBy, evalMixStepBy]
        | s => cases sender <;> simp [evalTokenBy]
        | ee | es | se | ss | psk => simp [evalTokenBy, evalMixStepBy]
      simp only [List.foldl_cons]
      have hrec := ih (S.evalTokenBy p.isPSK sender inp c₁ h ⟨st, idx, cap₁, wr⟩ t).sym
        (S.evalTokenBy p.isPSK sender inp c₁ h ⟨st, idx, cap₁, wr⟩ t).mixIdx
        (S.evalTokenBy p.isPSK sender inp c₁ h ⟨st, idx, cap₁, wr⟩ t).capturedCK
        (S.evalTokenBy p.isPSK sender inp c₂ h ⟨st, idx, cap₂, wr⟩ t).capturedCK
        (S.evalTokenBy p.isPSK sender inp c₁ h ⟨st, idx, cap₁, wr⟩ t).wireRev
      have ha2 : S.evalTokenBy p.isPSK sender inp c₂ h ⟨st, idx, cap₂, wr⟩ t =
          ⟨(S.evalTokenBy p.isPSK sender inp c₁ h ⟨st, idx, cap₁, wr⟩ t).sym,
           (S.evalTokenBy p.isPSK sender inp c₁ h ⟨st, idx, cap₁, wr⟩ t).mixIdx,
           (S.evalTokenBy p.isPSK sender inp c₂ h ⟨st, idx, cap₂, wr⟩ t).capturedCK,
           (S.evalTokenBy p.isPSK sender inp c₁ h ⟨st, idx, cap₁, wr⟩ t).wireRev⟩ := by
        cases hA : S.evalTokenBy p.isPSK sender inp c₂ h ⟨st, idx, cap₂, wr⟩ t
        rw [hA] at h1
        simp only [h1.1, h1.2.1, h1.2.2]
      simpa only [← ha2] using hrec
  have hms : ∀ (ms : List MessagePattern) (st : CompilerSymmetricState K D)
      (idx : ℕ) (cap₁ cap₂ : K),
      let r₁ := S.evalMessagesBy p.isPSK inp c₁ h ms st idx cap₁
      let r₂ := S.evalMessagesBy p.isPSK inp c₂ h ms st idx cap₂
      r₁.1 = r₂.1 ∧ r₁.2.1 = r₂.2.1 := by
    intro ms
    induction ms with
    | nil => intro _ _ _ _; exact ⟨rfl, rfl⟩
    | cons m ms ih =>
      intro st idx cap₁ cap₂
      have ht := htok m.sender m.tokens st idx cap₁ cap₂ []
      let a₁ := m.tokens.foldl (S.evalTokenBy p.isPSK m.sender inp c₁ h) ⟨st, idx, cap₁, []⟩
      let a₂ := m.tokens.foldl (S.evalTokenBy p.isPSK m.sender inp c₂ h) ⟨st, idx, cap₂, []⟩
      simp only [evalMessagesBy, evalMessageBy, ht.1, ht.2.1, ht.2.2]
      have hrec := ih (S.encryptAndHashPayload a₂.sym).2 a₂.mixIdx a₁.capturedCK a₂.capturedCK
      exact ⟨congrArg _ hrec.1, hrec.2⟩
  exact hms p.messages (S.initPreMessagesState p inp) 0 S.initChainingKey S.initChainingKey

/-- Changing `captureIdx` never affects the transcript or final symmetric state of
`evalPatternWith`. -/
theorem evalPatternWith_captureIdx_indep (p : HandshakePattern) (inp : HandshakeDHInputs G PSK)
    (c₁ c₂ cutStart : ℕ) (ov : List (K × D × K)) :
    let (tr₁, st₁, _) := S.evalPatternWith p inp c₁ cutStart ov
    let (tr₂, st₂, _) := S.evalPatternWith p inp c₂ cutStart ov
    tr₁ = tr₂ ∧ st₁ = st₂ :=
  S.evalPatternBy_captureIdx_indep p inp c₁ c₂ (S.overrideHandler inp cutStart ov)

/-- Single-token handler and input congruence. -/
private theorem evalTokenBy_congr (isPSK : Bool) (sender : HandshakeRole)
    {inp₁ inp₂ : HandshakeDHInputs G PSK} (capIdx : ℕ) (h₁ h₂ : MixHandler K D)
    (hsI : inp₁.sIPub = inp₂.sIPub) (hsR : inp₁.sRPub = inp₂.sRPub)
    (heI : inp₁.eIPub = inp₂.eIPub) (heR : inp₁.eRPub = inp₂.eRPub)
    (acc : EvalAcc G K D CTStatic) (t : NoiseToken)
    (hm : ∀ ev, NoiseToken.toMixEvent isPSK sender t = some ev →
      ∀ st, h₁ acc.mixIdx ev st = h₂ acc.mixIdx ev st) :
    S.evalTokenBy isPSK sender inp₁ capIdx h₁ acc t =
      S.evalTokenBy isPSK sender inp₂ capIdx h₂ acc t := by
  cases t with
  | e =>
    cases sender <;> cases hp : isPSK <;> simp only [evalTokenBy, heI, heR, ↓reduceIte,
      Bool.false_eq_true, evalMixStepBy]
    · rw [hm .ephemInit (by simp [NoiseToken.toMixEvent, hp])]
    · rw [hm .ephemResp (by simp [NoiseToken.toMixEvent, hp])]
  | s => cases sender <;> simp [evalTokenBy, hsI, hsR]
  | ee => simp [evalTokenBy, evalMixStepBy, hm .dhEE rfl]
  | es => simp [evalTokenBy, evalMixStepBy, hm .dhES rfl]
  | se => simp [evalTokenBy, evalMixStepBy, hm .dhSE rfl]
  | ss => simp [evalTokenBy, evalMixStepBy, hm .dhSS rfl]
  | psk => simp [evalTokenBy, evalMixStepBy, hm .psk rfl]

/-- **Handler and input congruence (`evalPatternBy_congr`)**: if two inputs agree on public keys
and two handlers agree at every index `i < p.mixSchedule.length` on `p.mixSchedule[i]`, then
`evalPatternBy` produces identical outputs. -/
theorem evalPatternBy_congr (p : HandshakePattern) {inp₁ inp₂ : HandshakeDHInputs G PSK}
    (capIdx : ℕ) (h₁ h₂ : MixHandler K D)
    (hsI : inp₁.sIPub = inp₂.sIPub) (hsR : inp₁.sRPub = inp₂.sRPub)
    (heI : inp₁.eIPub = inp₂.eIPub) (heR : inp₁.eRPub = inp₂.eRPub)
    (hmix : ∀ i (hi : i < p.mixSchedule.length) st,
      h₁ i p.mixSchedule[i] st = h₂ i p.mixSchedule[i] st) :
    S.evalPatternBy p inp₁ capIdx h₁ = S.evalPatternBy p inp₂ capIdx h₂ := by
  have htok : ∀ (sender : HandshakeRole) (ts : List NoiseToken) (acc : EvalAcc G K D CTStatic),
      (∀ i (hi : i < (ts.filterMap (NoiseToken.toMixEvent p.isPSK sender)).length) st,
        h₁ (acc.mixIdx + i) (ts.filterMap (NoiseToken.toMixEvent p.isPSK sender))[i] st =
          h₂ (acc.mixIdx + i) (ts.filterMap (NoiseToken.toMixEvent p.isPSK sender))[i] st) →
      ts.foldl (S.evalTokenBy p.isPSK sender inp₁ capIdx h₁) acc =
        ts.foldl (S.evalTokenBy p.isPSK sender inp₂ capIdx h₂) acc := by
    intro sender ts
    induction ts with
    | nil => intro _ _; rfl
    | cons t ts ih =>
      intro acc hm
      have h1 := S.evalTokenBy_congr p.isPSK sender capIdx h₁ h₂ hsI hsR heI heR acc t
        fun ev hte st => by simpa [hte] using hm 0 (by simp [hte]) st
      simp only [List.foldl_cons, h1]
      refine ih _ fun i hi st => ?_
      have hix := S.evalTokenBy_mixIdx p.isPSK sender inp₂ capIdx h₂ acc t
      cases hte : NoiseToken.toMixEvent p.isPSK sender t with
      | none =>
        have hx : (S.evalTokenBy p.isPSK sender inp₂ capIdx h₂ acc t).mixIdx = acc.mixIdx := by
          simpa [hte] using hix
        rw [hx]; simpa [hte] using hm i (by simpa [hte] using hi) st
      | some ev =>
        have hx : (S.evalTokenBy p.isPSK sender inp₂ capIdx h₂ acc t).mixIdx = acc.mixIdx + 1 := by
          simpa [hte] using hix
        rw [hx]
        simpa [hte, Nat.add_assoc, Nat.add_comm 1 i] using
          hm (i + 1) (by simp only [List.filterMap_cons, hte, List.length_cons]; omega) st
  have hms : ∀ (ms : List MessagePattern) (st : CompilerSymmetricState K D) (idx₀ : ℕ) (cap : K),
      (∀ i (hi : i < (ms.flatMap fun m =>
          m.tokens.filterMap (NoiseToken.toMixEvent p.isPSK m.sender)).length) st',
        h₁ (idx₀ + i) (ms.flatMap fun m =>
          m.tokens.filterMap (NoiseToken.toMixEvent p.isPSK m.sender))[i] st' =
        h₂ (idx₀ + i) (ms.flatMap fun m =>
          m.tokens.filterMap (NoiseToken.toMixEvent p.isPSK m.sender))[i] st') →
      S.evalMessagesBy p.isPSK inp₁ capIdx h₁ ms st idx₀ cap =
        S.evalMessagesBy p.isPSK inp₂ capIdx h₂ ms st idx₀ cap := by
    intro ms
    induction ms with
    | nil => intro _ _ _ _; rfl
    | cons m ms ih =>
      intro st idx₀ cap hm
      let evsM := m.tokens.filterMap (NoiseToken.toMixEvent p.isPSK m.sender)
      let evsMs := ms.flatMap fun m' =>
        m'.tokens.filterMap (NoiseToken.toMixEvent p.isPSK m'.sender)
      have hm1 := htok m.sender m.tokens ⟨st, idx₀, cap, []⟩ fun i hi st' => by
        have hs := hm i (by simp only [List.flatMap_cons, List.length_append]; omega) st'
        simpa [evsM, evsMs, List.getElem_append_left hi] using hs
      simp only [evalMessagesBy, evalMessageBy, hm1]
      have hix : (m.tokens.foldl (S.evalTokenBy p.isPSK m.sender inp₂ capIdx h₂)
          ⟨st, idx₀, cap, []⟩).mixIdx = idx₀ + evsM.length :=
        S.foldl_evalTokenBy_mixIdx p.isPSK m.sender inp₂ capIdx h₂ m.tokens ⟨st, idx₀, cap, []⟩
      rw [ih _ _ _ fun i hi st' => by
        rw [hix]
        have hs := hm (evsM.length + i)
          (by simp only [List.flatMap_cons, List.length_append]; exact Nat.add_lt_add_left hi _) st'
        have hge : evsM.length ≤ evsM.length + i := Nat.le_add_right _ _
        have hidxAdd : idx₀ + (evsM.length + i) = idx₀ + evsM.length + i :=
          (Nat.add_assoc idx₀ evsM.length i).symm
        rw [← hidxAdd]
        simpa [evsM, evsMs, List.getElem_append_right hge] using hs]
  have hinit : S.initPreMessagesState p inp₁ = S.initPreMessagesState p inp₂ := by
    simp only [initPreMessagesState, hsI, hsR, heI, heR]
  simp only [evalPatternBy, hinit]
  have hres := hms p.messages (S.initPreMessagesState p inp₂) 0 S.initChainingKey
    fun i hi st' => by simpa [HandshakePattern.mixSchedule] using hmix i hi st'
  simp only [hres]

/-- **Override-guarded input congruence (`evalPatternWith_congr_inp`)**: if two
`HandshakeDHInputs` agree on public keys and on every non-overridden `MixEvent` in `p.mixSchedule`,
then `evalPatternWith` produces the exact same `(transcript, finalSymState, capturedCK)`. -/
theorem evalPatternWith_congr_inp (p : HandshakePattern)
    {inp₁ inp₂ : HandshakeDHInputs G PSK} (captureIdx cutStart : ℕ) (ov : List (K × D × K))
    (hsI : inp₁.sIPub = inp₂.sIPub) (hsR : inp₁.sRPub = inp₂.sRPub)
    (heI : inp₁.eIPub = inp₂.eIPub) (heR : inp₁.eRPub = inp₂.eRPub)
    (hmix : ∀ i (hlt : i < p.mixSchedule.length),
      ¬ (cutStart ≤ i ∧ i - cutStart < ov.length) →
      ∀ st, S.applyMixEvent inp₁ p.mixSchedule[i] st = S.applyMixEvent inp₂ p.mixSchedule[i] st) :
    S.evalPatternWith p inp₁ captureIdx cutStart ov =
      S.evalPatternWith p inp₂ captureIdx cutStart ov :=
  S.evalPatternBy_congr p captureIdx (S.overrideHandler inp₁ cutStart ov)
    (S.overrideHandler inp₂ cutStart ov) hsI hsR heI heR fun i hi st => by
      simp only [overrideHandler]
      split_ifs with hc
      · rfl
      · exact hmix i hi hc st

/-- Prefix-capture congruence across a single token. -/
private theorem evalTokenBy_prefixCap (isPSK : Bool) (sender : HandshakeRole)
    {inp₁ inp₂ : HandshakeDHInputs G PSK} (k : ℕ) (h₁ h₂ : MixHandler K D)
    (hsI : inp₁.sIPub = inp₂.sIPub) (hsR : inp₁.sRPub = inp₂.sRPub)
    (heI : inp₁.eIPub = inp₂.eIPub) (heR : inp₁.eRPub = inp₂.eRPub)
    (a₁ a₂ : EvalAcc G K D CTStatic) (t : NoiseToken)
    (hidx : a₁.mixIdx = a₂.mixIdx)
    (hle : a₁.mixIdx ≤ k → a₁.sym = a₂.sym ∧ a₁.capturedCK = a₂.capturedCK)
    (hgt : k < a₁.mixIdx → a₁.capturedCK = a₂.capturedCK)
    (hm : a₁.mixIdx < k → ∀ ev, NoiseToken.toMixEvent isPSK sender t = some ev →
      ∀ st, h₁ a₁.mixIdx ev st = h₂ a₁.mixIdx ev st) :
    let b₁ := S.evalTokenBy isPSK sender inp₁ k h₁ a₁ t
    let b₂ := S.evalTokenBy isPSK sender inp₂ k h₂ a₂ t
    b₁.mixIdx = b₂.mixIdx ∧
    (b₁.mixIdx ≤ k → b₁.sym = b₂.sym ∧ b₁.capturedCK = b₂.capturedCK) ∧
    (k < b₁.mixIdx → b₁.capturedCK = b₂.capturedCK) := by
  have hmStep (ev : MixEvent)
      (x₁ x₂ : EvalAcc G K D CTStatic) (hxIdx : x₁.mixIdx = x₂.mixIdx)
      (hxLe : x₁.mixIdx ≤ k → x₁.sym = x₂.sym ∧ x₁.capturedCK = x₂.capturedCK)
      (hxGt : k < x₁.mixIdx → x₁.capturedCK = x₂.capturedCK)
      (hxHm : x₁.mixIdx < k → h₁ x₁.mixIdx ev x₁.sym = h₂ x₁.mixIdx ev x₁.sym) :
      let y₁ := evalMixStepBy k h₁ ev x₁
      let y₂ := evalMixStepBy k h₂ ev x₂
      y₁.mixIdx = y₂.mixIdx ∧
      (y₁.mixIdx ≤ k → y₁.sym = y₂.sym ∧ y₁.capturedCK = y₂.capturedCK) ∧
      (k < y₁.mixIdx → y₁.capturedCK = y₂.capturedCK) := by
    simp only [evalMixStepBy, hxIdx, true_and]
    constructor
    · intro hle'
      have hlt : x₁.mixIdx < k := by omega
      obtain ⟨hs, hc⟩ := hxLe (le_of_lt hlt)
      exact ⟨by rw [← hxIdx, ← hs, hxHm hlt], by simp [Nat.ne_of_lt hlt, ← hxIdx, hc]⟩
    · intro hgt'
      by_cases heq : x₁.mixIdx = k
      · obtain ⟨hs, _⟩ := hxLe (le_of_eq heq)
        simp [heq, ← hxIdx, hs]
      · have hgt0 : k < x₁.mixIdx := by omega
        simp [Nat.ne_of_gt hgt0, ← hxIdx, hxGt hgt0]
  cases t with
  | e =>
    cases sender <;> cases hp : isPSK
    · exact ⟨hidx, fun h => by
        obtain ⟨hs, hc⟩ := hle h
        exact ⟨by simp [evalTokenBy, hs, heI], hc⟩, hgt⟩
    · simp only [evalTokenBy, ↓reduceIte]
      exact hmStep .ephemInit _ _ hidx
        (fun h => by obtain ⟨hs, hc⟩ := hle h; exact ⟨by simp [hs, heI], hc⟩)
        hgt (fun hlt => hm hlt .ephemInit (by simp [NoiseToken.toMixEvent, hp]) _)
    · exact ⟨hidx, fun h => by
        obtain ⟨hs, hc⟩ := hle h
        exact ⟨by simp [evalTokenBy, hs, heR], hc⟩, hgt⟩
    · simp only [evalTokenBy, ↓reduceIte]
      exact hmStep .ephemResp _ _ hidx
        (fun h => by obtain ⟨hs, hc⟩ := hle h; exact ⟨by simp [hs, heR], hc⟩)
        hgt (fun hlt => hm hlt .ephemResp (by simp [NoiseToken.toMixEvent, hp]) _)
  | s =>
    exact ⟨hidx, fun h => by
        obtain ⟨hs, hc⟩ := hle h
        exact ⟨by cases sender <;> simp [evalTokenBy, hs, hsI, hsR], hc⟩, hgt⟩
  | ee => exact hmStep .dhEE a₁ a₂ hidx hle hgt fun hlt => hm hlt .dhEE rfl _
  | es => exact hmStep .dhES a₁ a₂ hidx hle hgt fun hlt => hm hlt .dhES rfl _
  | se => exact hmStep .dhSE a₁ a₂ hidx hle hgt fun hlt => hm hlt .dhSE rfl _
  | ss => exact hmStep .dhSS a₁ a₂ hidx hle hgt fun hlt => hm hlt .dhSS rfl _
  | psk => exact hmStep .psk a₁ a₂ hidx hle hgt fun hlt => hm hlt .psk rfl _

/-- Token-list lift of `evalTokenBy_prefixCap`. -/
private theorem foldl_evalTokenBy_prefixCap (isPSK : Bool) (sender : HandshakeRole)
    {inp₁ inp₂ : HandshakeDHInputs G PSK} (k : ℕ) (h₁ h₂ : MixHandler K D)
    (hsI : inp₁.sIPub = inp₂.sIPub) (hsR : inp₁.sRPub = inp₂.sRPub)
    (heI : inp₁.eIPub = inp₂.eIPub) (heR : inp₁.eRPub = inp₂.eRPub)
    (ts : List NoiseToken) (a₁ a₂ : EvalAcc G K D CTStatic)
    (hidx : a₁.mixIdx = a₂.mixIdx)
    (hle : a₁.mixIdx ≤ k → a₁.sym = a₂.sym ∧ a₁.capturedCK = a₂.capturedCK)
    (hgt : k < a₁.mixIdx → a₁.capturedCK = a₂.capturedCK)
    (hm : ∀ i (hi : i < (ts.filterMap (NoiseToken.toMixEvent isPSK sender)).length),
      a₁.mixIdx + i < k → ∀ st,
        h₁ (a₁.mixIdx + i) (ts.filterMap (NoiseToken.toMixEvent isPSK sender))[i] st =
          h₂ (a₁.mixIdx + i) (ts.filterMap (NoiseToken.toMixEvent isPSK sender))[i] st) :
    let b₁ := ts.foldl (S.evalTokenBy isPSK sender inp₁ k h₁) a₁
    let b₂ := ts.foldl (S.evalTokenBy isPSK sender inp₂ k h₂) a₂
    b₁.mixIdx = b₂.mixIdx ∧
    (b₁.mixIdx ≤ k → b₁.sym = b₂.sym ∧ b₁.capturedCK = b₂.capturedCK) ∧
    (k < b₁.mixIdx → b₁.capturedCK = b₂.capturedCK) := by
  induction ts generalizing a₁ a₂ with
  | nil => exact ⟨hidx, hle, hgt⟩
  | cons t ts ih =>
    have h1 := S.evalTokenBy_prefixCap isPSK sender k h₁ h₂ hsI hsR heI heR a₁ a₂ t
      hidx hle hgt fun hlt ev hte st => by
        simpa [hte] using hm 0 (by simp [hte]) (by simpa using hlt) st
    refine ih _ _ h1.1 h1.2.1 h1.2.2 fun i hi hlt st => ?_
    have hix := S.evalTokenBy_mixIdx isPSK sender inp₁ k h₁ a₁ t
    cases hte : NoiseToken.toMixEvent isPSK sender t with
    | none =>
      have hx : (S.evalTokenBy isPSK sender inp₁ k h₁ a₁ t).mixIdx = a₁.mixIdx := by
        simpa [hte] using hix
      rw [hx] at hlt ⊢
      simpa [hte] using hm i (by simpa [hte] using hi) hlt st
    | some ev =>
      have hx : (S.evalTokenBy isPSK sender inp₁ k h₁ a₁ t).mixIdx = a₁.mixIdx + 1 := by
        simpa [hte] using hix
      rw [hx] at hlt ⊢
      simpa [hte, Nat.add_assoc, Nat.add_comm 1 i] using
        hm (i + 1) (by simp only [List.filterMap_cons, hte, List.length_cons]; omega)
          (by omega) st

/-- **Prefix independence of `capturedCK` (`evalPatternBy_capturedCK_congr`)**: if two inputs
agree on public keys and two handlers agree on every `MixEvent` strictly before index `k`, then
both capture the exact same chaining key at `captureIdx = k`. -/
private theorem evalPatternBy_capturedCK_congr (p : HandshakePattern)
    {inp₁ inp₂ : HandshakeDHInputs G PSK} (k : ℕ) (h₁ h₂ : MixHandler K D)
    (hsI : inp₁.sIPub = inp₂.sIPub) (hsR : inp₁.sRPub = inp₂.sRPub)
    (heI : inp₁.eIPub = inp₂.eIPub) (heR : inp₁.eRPub = inp₂.eRPub)
    (hpre : ∀ i (_ : i < k) (hlt : i < p.mixSchedule.length) st,
      h₁ i p.mixSchedule[i] st = h₂ i p.mixSchedule[i] st) :
    let (_, _, cap₁) := S.evalPatternBy p inp₁ k h₁
    let (_, _, cap₂) := S.evalPatternBy p inp₂ k h₂
    cap₁ = cap₂ := by
  have hms : ∀ (ms : List MessagePattern) (st₁ st₂ : CompilerSymmetricState K D) (idx₀ : ℕ)
      (cap₁ cap₂ : K),
      (idx₀ ≤ k → st₁ = st₂ ∧ cap₁ = cap₂) →
      (k < idx₀ → cap₁ = cap₂) →
      (∀ i (hi : i < (ms.flatMap fun m =>
          m.tokens.filterMap (NoiseToken.toMixEvent p.isPSK m.sender)).length),
        idx₀ + i < k → ∀ st,
          h₁ (idx₀ + i) (ms.flatMap fun m =>
            m.tokens.filterMap (NoiseToken.toMixEvent p.isPSK m.sender))[i] st =
          h₂ (idx₀ + i) (ms.flatMap fun m =>
            m.tokens.filterMap (NoiseToken.toMixEvent p.isPSK m.sender))[i] st) →
      (S.evalMessagesBy p.isPSK inp₁ k h₁ ms st₁ idx₀ cap₁).2.2.2 =
        (S.evalMessagesBy p.isPSK inp₂ k h₂ ms st₂ idx₀ cap₂).2.2.2 := by
    intro ms
    induction ms with
    | nil =>
      intro st₁ st₂ idx₀ cap₁ cap₂ hle hgt _
      by_cases h : idx₀ ≤ k
      · exact (hle h).2
      · exact hgt (by omega)
    | cons m ms ih =>
      intro st₁ st₂ idx₀ cap₁ cap₂ hle hgt hm
      let evsM := m.tokens.filterMap (NoiseToken.toMixEvent p.isPSK m.sender)
      let evsMs := ms.flatMap fun m' =>
        m'.tokens.filterMap (NoiseToken.toMixEvent p.isPSK m'.sender)
      have ht := S.foldl_evalTokenBy_prefixCap p.isPSK m.sender k h₁ h₂ hsI hsR heI heR m.tokens
        ⟨st₁, idx₀, cap₁, []⟩ ⟨st₂, idx₀, cap₂, []⟩ rfl hle hgt fun i hi hlt st => by
          have hs := hm i (by simp only [List.flatMap_cons, List.length_append]; omega) hlt st
          simpa [evsM, evsMs, List.getElem_append_left hi] using hs
      have hix : (m.tokens.foldl (S.evalTokenBy p.isPSK m.sender inp₁ k h₁)
          ⟨st₁, idx₀, cap₁, []⟩).mixIdx = idx₀ + evsM.length :=
        S.foldl_evalTokenBy_mixIdx p.isPSK m.sender inp₁ k h₁ m.tokens ⟨st₁, idx₀, cap₁, []⟩
      simp only [evalMessagesBy, evalMessageBy, ← ht.1]
      exact ih _ _ _ _ _ (fun hle' => by
        obtain ⟨hs, hc⟩ := ht.2.1 hle'
        exact ⟨by rw [hs], hc⟩) ht.2.2 fun i hi hlt st => by
        rw [hix] at hlt ⊢
        have hs := hm (evsM.length + i)
          (by simp only [List.flatMap_cons, List.length_append]; exact Nat.add_lt_add_left hi _)
          (by omega) st
        have hge : evsM.length ≤ evsM.length + i := Nat.le_add_right _ _
        have hidxAdd : idx₀ + (evsM.length + i) = idx₀ + evsM.length + i :=
          (Nat.add_assoc idx₀ evsM.length i).symm
        rw [← hidxAdd]
        simpa [evsM, evsMs, List.getElem_append_right hge] using hs
  have hinit : S.initPreMessagesState p inp₁ = S.initPreMessagesState p inp₂ := by
    simp only [initPreMessagesState, hsI, hsR, heI, heR]
  simp only [evalPatternBy, hinit]
  exact hms p.messages (S.initPreMessagesState p inp₂) (S.initPreMessagesState p inp₂) 0
    S.initChainingKey S.initChainingKey (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl) fun i hi hlt st => by
      simpa [HandshakePattern.mixSchedule] using hpre i (by omega) hi st

/-- **Prefix independence of `capturedCK` for `evalPatternWith`**. -/
theorem evalPatternWith_capturedCK_congr (p : HandshakePattern)
    {inp₁ inp₂ : HandshakeDHInputs G PSK} (k : ℕ)
    (hsI : inp₁.sIPub = inp₂.sIPub) (hsR : inp₁.sRPub = inp₂.sRPub)
    (heI : inp₁.eIPub = inp₂.eIPub) (heR : inp₁.eRPub = inp₂.eRPub)
    (hpre : ∀ i (_ : i < k) (hlt : i < p.mixSchedule.length) st,
      S.applyMixEvent inp₁ p.mixSchedule[i] st = S.applyMixEvent inp₂ p.mixSchedule[i] st) :
    let (_, _, cap₁) := S.evalPatternWith p inp₁ k k []
    let (_, _, cap₂) := S.evalPatternWith p inp₂ k k []
    cap₁ = cap₂ :=
  S.evalPatternBy_capturedCK_congr p k (S.overrideHandler inp₁ k []) (S.overrideHandler inp₂ k [])
    hsI hsR heI heR fun i hi hlt st => by
      simp only [overrideHandler, List.length_nil, Nat.not_lt_zero, and_false, ↓reduceIte]
      exact hpre i hi hlt st

/-- Once `mixIdx > k`, `capturedCK` at `captureIdx = k` stays frozen across `evalTokenBy`. -/
private theorem foldl_evalTokenBy_cap_freeze (isPSK : Bool) (sender : HandshakeRole)
    (inp : HandshakeDHInputs G PSK) (k : ℕ) (h : MixHandler K D) (ts : List NoiseToken)
    (acc : EvalAcc G K D CTStatic) (hgt : k < acc.mixIdx) :
    (ts.foldl (S.evalTokenBy isPSK sender inp k h) acc).capturedCK = acc.capturedCK := by
  induction ts generalizing acc with
  | nil => rfl
  | cons t ts ih =>
    have hstep : (S.evalTokenBy isPSK sender inp k h acc t).capturedCK = acc.capturedCK ∧
        k < (S.evalTokenBy isPSK sender inp k h acc t).mixIdx := by
      cases t with
      | e => cases isPSK <;> simp [evalTokenBy, evalMixStepBy, Nat.ne_of_gt hgt] <;> omega
      | s => exact ⟨rfl, hgt⟩
      | ee | es | se | ss | psk =>
        simp only [evalTokenBy, evalMixStepBy, Nat.ne_of_gt hgt, ↓reduceIte]
        exact ⟨trivial, by omega⟩
    exact (ih _ hstep.2).trans hstep.1

/-- Once `idx₀ > k`, `capturedCK` at `captureIdx = k` stays frozen across `evalMessagesBy`. -/
private theorem evalMessagesBy_cap_freeze (isPSK : Bool) (inp : HandshakeDHInputs G PSK)
    (k : ℕ) (h : MixHandler K D) (ms : List MessagePattern)
    (st : CompilerSymmetricState K D) (idx₀ : ℕ) (cap : K) (hgt : k < idx₀) :
    (S.evalMessagesBy isPSK inp k h ms st idx₀ cap).2.2.2 = cap := by
  induction ms generalizing st idx₀ cap with
  | nil => rfl
  | cons m ms ih =>
    have hix : (m.tokens.foldl (S.evalTokenBy isPSK m.sender inp k h)
        ⟨st, idx₀, cap, []⟩).mixIdx =
        idx₀ + (m.tokens.filterMap (NoiseToken.toMixEvent isPSK m.sender)).length :=
      S.foldl_evalTokenBy_mixIdx isPSK m.sender inp k h m.tokens ⟨st, idx₀, cap, []⟩
    simp only [evalMessagesBy, evalMessageBy]
    rw [ih _ _ _ (by omega),
      S.foldl_evalTokenBy_cap_freeze isPSK m.sender inp k h m.tokens ⟨st, idx₀, cap, []⟩ hgt]

/-- Single-token anchor step when `acc.mixIdx = k` and `t` produces `some ev`. -/
private theorem evalTokenBy_anchor_at_k (isPSK : Bool) (sender : HandshakeRole)
    (inp : HandshakeDHInputs G PSK) (k : ℕ) (h₁ : MixHandler K D) (h₂ : K → MixHandler K D)
    (acc : EvalAcc G K D CTStatic) (t : NoiseToken) (ev : MixEvent)
    (hmeq : acc.mixIdx = k) (ht : NoiseToken.toMixEvent isPSK sender t = some ev)
    (heq : ∀ st, h₂ st.core.chainingKey k ev st = h₁ k ev st) :
    (S.evalTokenBy isPSK sender inp k h₁ acc t).capturedCK = acc.sym.core.chainingKey ∧
    S.evalTokenBy isPSK sender inp k (h₂ acc.sym.core.chainingKey) acc t =
      S.evalTokenBy isPSK sender inp k h₁ acc t := by
  cases t with
  | e =>
    cases hp : isPSK
    · simp [NoiseToken.toMixEvent, hp] at ht
    · cases sender <;> (
        simp only [NoiseToken.toMixEvent, hp, ↓reduceIte, Option.some.injEq] at ht
        subst ht
        simp only [evalTokenBy, ↓reduceIte, evalMixStepBy, hmeq]
        refine ⟨rfl, ?_⟩
        have hck : ∀ bs, (S.mixHash acc.sym bs).core.chainingKey = acc.sym.core.chainingKey :=
          fun _ => rfl
        rw [← hck, heq])
  | s => simp [NoiseToken.toMixEvent] at ht
  | ee | es | se | ss | psk =>
    simp only [NoiseToken.toMixEvent, Option.some.injEq] at ht
    subst ht
    simp only [evalTokenBy, evalMixStepBy, hmeq, ↓reduceIte]
    exact ⟨trivial, by rw [heq]⟩

/-- Anchor equality across tokens. -/
private theorem foldl_evalTokenBy_anchor (isPSK : Bool) (sender : HandshakeRole)
    (inp : HandshakeDHInputs G PSK) (k : ℕ) (h₁ : MixHandler K D) (h₂ : K → MixHandler K D)
    (ts : List NoiseToken) (acc : EvalAcc G K D CTStatic)
    (hne : ∀ c i ev st, i ≠ k → h₂ c i ev st = h₁ i ev st)
    (heq : ∀ i (hi : i < (ts.filterMap (NoiseToken.toMixEvent isPSK sender)).length) st,
      acc.mixIdx + i = k →
      h₂ st.core.chainingKey k (ts.filterMap (NoiseToken.toMixEvent isPSK sender))[i] st =
        h₁ k (ts.filterMap (NoiseToken.toMixEvent isPSK sender))[i] st) :
    let aReal := ts.foldl (S.evalTokenBy isPSK sender inp k h₁) acc
    (k < acc.mixIdx ∨ acc.mixIdx +
      (ts.filterMap (NoiseToken.toMixEvent isPSK sender)).length ≤ k →
      ∀ c, ts.foldl (S.evalTokenBy isPSK sender inp k (h₂ c)) acc = aReal) ∧
    (acc.mixIdx ≤ k → k < acc.mixIdx +
      (ts.filterMap (NoiseToken.toMixEvent isPSK sender)).length →
      ts.foldl (S.evalTokenBy isPSK sender inp k (h₂ aReal.capturedCK)) acc = aReal) := by
  induction ts generalizing acc with
  | nil => exact ⟨fun _ _ => rfl, fun h1 h2 => by simp at h2; omega⟩
  | cons t ts ih =>
    have hm := S.evalTokenBy_mixIdx isPSK sender inp k h₁ acc t
    have hStepNe (hneq : acc.mixIdx ≠ k) (c : K) :
        S.evalTokenBy isPSK sender inp k (h₂ c) acc t =
          S.evalTokenBy isPSK sender inp k h₁ acc t :=
      S.evalTokenBy_congr isPSK sender k (h₂ c) h₁ rfl rfl rfl rfl acc t
        fun ev _ st => hne c acc.mixIdx ev st hneq
    have hSub : ∀ i (hi : i < (ts.filterMap (NoiseToken.toMixEvent isPSK sender)).length) st,
        (S.evalTokenBy isPSK sender inp k h₁ acc t).mixIdx + i = k →
        h₂ st.core.chainingKey k (ts.filterMap (NoiseToken.toMixEvent isPSK sender))[i] st =
          h₁ k (ts.filterMap (NoiseToken.toMixEvent isPSK sender))[i] st := by
      intro i hi st hk
      cases ht : NoiseToken.toMixEvent isPSK sender t with
      | none =>
        have hx : (S.evalTokenBy isPSK sender inp k h₁ acc t).mixIdx = acc.mixIdx := by
          simpa [ht] using hm
        rw [hx] at hk; simpa [ht] using heq i (by simpa [ht] using hi) st hk
      | some ev =>
        have hx : (S.evalTokenBy isPSK sender inp k h₁ acc t).mixIdx = acc.mixIdx + 1 := by
          simpa [ht] using hm
        rw [hx] at hk
        simpa [ht] using heq (i + 1)
          (by simp only [List.filterMap_cons, ht, List.length_cons]; omega) st (by omega)
    have hrec := ih (S.evalTokenBy isPSK sender inp k h₁ acc t) hSub
    constructor
    · intro hdisj c
      cases ht : NoiseToken.toMixEvent isPSK sender t with
      | none =>
        have hx : (S.evalTokenBy isPSK sender inp k h₁ acc t).mixIdx = acc.mixIdx := by
          simpa [ht] using hm
        have hstep := S.evalTokenBy_congr (inp₁ := inp) (inp₂ := inp) isPSK sender k (h₂ c) h₁
          rfl rfl rfl rfl acc t fun ev hte _ => absurd (ht.symm.trans hte) (by simp)
        simp only [List.foldl_cons, hstep]
        exact hrec.1 (by simp only [List.filterMap_cons, ht] at hdisj; rwa [hx]) c
      | some ev =>
        have hx : (S.evalTokenBy isPSK sender inp k h₁ acc t).mixIdx = acc.mixIdx + 1 := by
          simpa [ht] using hm
        have hneq : acc.mixIdx ≠ k := by
          simp only [List.filterMap_cons, ht, List.length_cons] at hdisj; omega
        simp only [List.foldl_cons, hStepNe hneq c]
        exact hrec.1
          (by simp only [List.filterMap_cons, ht, List.length_cons] at hdisj; rw [hx]; omega) c
    · intro hle hltB
      by_cases hmeq : acc.mixIdx = k
      · cases ht : NoiseToken.toMixEvent isPSK sender t with
        | none =>
          have hx : (S.evalTokenBy isPSK sender inp k h₁ acc t).mixIdx = acc.mixIdx := by
            simpa [ht] using hm
          have hstep (c : K) := S.evalTokenBy_congr (inp₁ := inp) (inp₂ := inp) isPSK sender k
            (h₂ c) h₁ rfl rfl rfl rfl acc t fun ev hte _ => absurd (ht.symm.trans hte) (by simp)
          simp only [List.foldl_cons, hstep]
          exact hrec.2 (by rwa [hx]) (by simp only [List.filterMap_cons, ht] at hltB; rwa [hx])
        | some ev =>
          have hx : (S.evalTokenBy isPSK sender inp k h₁ acc t).mixIdx = acc.mixIdx + 1 := by
            simpa [ht] using hm
          obtain ⟨hcap0, hstepK⟩ := S.evalTokenBy_anchor_at_k isPSK sender inp k h₁ h₂ acc t ev
            hmeq ht fun st => by simpa [ht] using heq 0 (by simp [ht]) st (by omega)
          have hcapF : (ts.foldl (S.evalTokenBy isPSK sender inp k h₁)
              (S.evalTokenBy isPSK sender inp k h₁ acc t)).capturedCK =
              acc.sym.core.chainingKey :=
            (S.foldl_evalTokenBy_cap_freeze isPSK sender inp k h₁ ts _ (by omega)).trans hcap0
          simp only [List.foldl_cons, hcapF, hstepK]
          exact hrec.1 (Or.inl (by omega)) _
      · simp only [List.foldl_cons, hStepNe hmeq _]
        have hlt' : k < (S.evalTokenBy isPSK sender inp k h₁ acc t).mixIdx +
            (ts.filterMap (NoiseToken.toMixEvent isPSK sender)).length := by
          rw [hm]
          cases ht : NoiseToken.toMixEvent isPSK sender t <;>
            simp only [List.filterMap_cons, ht, List.length_cons, List.filterMap_nil] at hltB ⊢ <;>
            omega
        exact hrec.2 (by
          rw [hm]
          cases ht : NoiseToken.toMixEvent isPSK sender t <;> simp [ht] <;> omega) hlt'

/-- **Anchor isolation (`evalPatternWith_anchor_eq`)**: running all-real (`overrides = []`) at
`captureIdx = k < p.mixSchedule.length` agrees identically on `(transcript, finalSymState)` with
overriding only event `k` by `realMixTriple inp (p.mixSchedule[k]) capturedCK`. -/
theorem evalPatternWith_anchor_eq (p : HandshakePattern) (inp : HandshakeDHInputs G PSK)
    (k : ℕ) (hlt : k < p.mixSchedule.length) :
    let evK := p.mixSchedule[k]
    let (trReal, stReal, capReal) := S.evalPatternWith p inp k k []
    let (trOne, stOne, _) := S.evalPatternWith p inp k k [S.realMixTriple inp evK capReal]
    trReal = trOne ∧ stReal = stOne := by
  let evK := p.mixSchedule[k]
  let h₁ := S.overrideHandler inp k []
  let h₂ (c : K) := S.overrideHandler inp k [S.realMixTriple inp evK c]
  have hne : ∀ c i ev st, i ≠ k → h₂ c i ev st = h₁ i ev st := fun c i ev st hneq => by
    have hnot : ¬ (k ≤ i ∧ i - k < 1) := by omega
    simp only [h₁, h₂, overrideHandler, List.length_singleton, List.length_nil, Nat.not_lt_zero,
      and_false, ↓reduceIte, hnot]
  have hms : ∀ (ms : List MessagePattern) (st : CompilerSymmetricState K D) (idx₀ : ℕ) (cap : K),
      (∀ i (hi : i < (ms.flatMap fun m =>
          m.tokens.filterMap (NoiseToken.toMixEvent p.isPSK m.sender)).length),
        idx₀ + i = k →
        (ms.flatMap fun m =>
          m.tokens.filterMap (NoiseToken.toMixEvent p.isPSK m.sender))[i] = evK) →
      (k < idx₀ ∨ idx₀ + (ms.flatMap fun m =>
        m.tokens.filterMap (NoiseToken.toMixEvent p.isPSK m.sender)).length > k) →
      let rReal := S.evalMessagesBy p.isPSK inp k h₁ ms st idx₀ cap
      S.evalMessagesBy p.isPSK inp k (h₂ rReal.2.2.2) ms st idx₀ cap = rReal := by
    intro ms
    induction ms with
    | nil => intro _ _ _ _ _; rfl
    | cons m ms ih =>
      intro st idx₀ cap hev hreach
      let evsM := m.tokens.filterMap (NoiseToken.toMixEvent p.isPSK m.sender)
      let evsMs := ms.flatMap fun m' =>
        m'.tokens.filterMap (NoiseToken.toMixEvent p.isPSK m'.sender)
      let accR := m.tokens.foldl (S.evalTokenBy p.isPSK m.sender inp k h₁) ⟨st, idx₀, cap, []⟩
      let plR := S.encryptAndHashPayload accR.sym
      let rTail := S.evalMessagesBy p.isPSK inp k h₁ ms plR.2 accR.mixIdx accR.capturedCK
      have hidxM : accR.mixIdx = idx₀ + evsM.length :=
        S.foldl_evalTokenBy_mixIdx p.isPSK m.sender inp k h₁ m.tokens ⟨st, idx₀, cap, []⟩
      have htok := S.foldl_evalTokenBy_anchor p.isPSK m.sender inp k h₁ h₂ m.tokens
        ⟨st, idx₀, cap, []⟩ hne fun i hi st' hki => by
          have hs := hev i (by simp only [List.flatMap_cons, List.length_append]; omega) hki
          have hevM : evsM[i] = evK := by simpa [evsM, evsMs, List.getElem_append_left hi] using hs
          dsimp only [evsM] at hevM
          rw [hevM]
          simp only [h₁, h₂, overrideHandler, le_rfl, Nat.sub_self, List.length_singleton,
            List.length_nil, Nat.zero_lt_one, Nat.not_lt_zero, and_self, and_false, ↓reduceIte,
            List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
            applyOverride_realMixTriple]
      by_cases hInM : idx₀ ≤ k ∧ k < idx₀ + evsM.length
      · have hcapEq : rTail.2.2.2 = accR.capturedCK :=
          S.evalMessagesBy_cap_freeze p.isPSK inp k h₁ ms plR.2 accR.mixIdx accR.capturedCK
            (by omega)
        have ht1 : m.tokens.foldl (S.evalTokenBy p.isPSK m.sender inp k (h₂ rTail.2.2.2))
            ⟨st, idx₀, cap, []⟩ = accR := by rw [hcapEq]; exact htok.2 hInM.1 hInM.2
        have htail1 := ih plR.2 accR.mixIdx accR.capturedCK (fun _ _ hki => by omega)
          (Or.inl (by omega))
        simp only [evalMessagesBy, evalMessageBy]
        rw [ht1]
        exact congrArg (fun r => (⟨accR.wireRev.reverse, plR.1⟩ :: r.1, r.2)) htail1
      · have hdisj : k < idx₀ ∨ idx₀ + evsM.length ≤ k := by omega
        have ht1 := htok.1 hdisj rTail.2.2.2
        have htail1 := ih plR.2 accR.mixIdx accR.capturedCK (fun i hi hki => by
          rw [hidxM] at hki
          have hs := hev (evsM.length + i)
            (by simp only [List.flatMap_cons, List.length_append]; exact Nat.add_lt_add_left hi _)
            (by omega)
          have hge : evsM.length ≤ evsM.length + i := Nat.le_add_right _ _
          simpa [evsM, evsMs, List.getElem_append_right hge] using hs) (by
          rcases hreach with h1 | h2
          · exact Or.inl (by omega)
          · rcases hdisj with h1 | h3
            · exact Or.inl (by omega)
            · right
              simp only [List.flatMap_cons, List.length_append] at h2
              dsimp only [evsM, evsMs] at hidxM h3 ⊢
              omega)
        simp only [evalMessagesBy, evalMessageBy]
        rw [ht1]
        exact congrArg (fun r => (⟨accR.wireRev.reverse, plR.1⟩ :: r.1, r.2)) htail1
  have hres := hms p.messages (S.initPreMessagesState p inp) 0 S.initChainingKey
    (fun i _ hki => by
      have hiEq : i = k := by omega
      simp [evK, HandshakePattern.mixSchedule, hiEq])
    (Or.inr (by simpa [HandshakePattern.mixSchedule] using hlt))
  simp only [evalPatternWith, evalPatternBy]
  have heq1 : S.evalMessagesBy p.isPSK inp k (h₂ (S.evalMessagesBy p.isPSK inp k h₁ p.messages
      (S.initPreMessagesState p inp) 0 S.initChainingKey).2.2.2) p.messages
      (S.initPreMessagesState p inp) 0 S.initChainingKey =
      S.evalMessagesBy p.isPSK inp k h₁ p.messages (S.initPreMessagesState p inp) 0
        S.initChainingKey := hres
  exact ⟨congrArg Prod.fst heq1.symm, congrArg (fun r => r.2.1) heq1.symm⟩

end GeneralLemmas

/-! ### 3. Interactive-to-pure compiler equivalence and honest agreement -/

section HonestAgreement

variable {G K D PSK CTStatic CTEmpty : Type} {q : ℕ} [AddCommGroup G] [Module (ZMod q) G]
  (S : NoiseCompilerScheme G q K D PSK CTStatic CTEmpty)

/-- Synchronization invariant coupling `(ksI, stI, ksR, stR)` with `KeyAvailability` `av`. -/
private def PartySync (keys : HandshakeKeyBundle q PSK) (av : KeyAvailability)
    (ksI : PartyKeyState G q) (stI : CompilerSymmetricState K D)
    (ksR : PartyKeyState G q) (stR : CompilerSymmetricState K D) : Prop :=
  stI = stR ∧
  ksI.sPriv = keys.sI ∧ ksI.ePriv = keys.eI ∧
  ksR.sPriv = keys.sR ∧ ksR.ePriv = keys.eR ∧
  (av.initHasE = true → ksR.rePub = some (keys.eI • S.g)) ∧
  (av.respHasE = true → ksI.rePub = some (keys.eR • S.g)) ∧
  (av.initHasS = true → ksR.rsPub = some (keys.sI • S.g)) ∧
  (av.respHasS = true → ksI.rsPub = some (keys.sR • S.g))

/-- Select the sender's `PartyKeyState` from `(ksI, ksR)`. -/
private def senderKS (sender : HandshakeRole) (ksI ksR : PartyKeyState G q) : PartyKeyState G q :=
  match sender with | .initiator => ksI | .responder => ksR

/-- Select the receiver's `PartyKeyState` from `(ksI, ksR)`. -/
private def receiverKS (sender : HandshakeRole) (ksI ksR : PartyKeyState G q) : PartyKeyState G q :=
  match sender with | .initiator => ksR | .responder => ksI

/-- Update the receiver's `PartyKeyState` inside `(ksI, ksR)`. -/
private def setReceiverKS (sender : HandshakeRole) (ksI ksR ksRecv' : PartyKeyState G q) :
    PartyKeyState G q × PartyKeyState G q :=
  match sender with | .initiator => (ksI, ksRecv') | .responder => (ksRecv', ksR)

/-- Single-token lockstep agreement for either sender role. -/
private theorem token_sync_step (hS : S.aeadStatic.Correct) (isPSK : Bool)
    (sender : HandshakeRole) (keys : HandshakeKeyBundle q PSK) (av av' : KeyAvailability)
    (ksI ksR : PartyKeyState G q) (st : CompilerSymmetricState K D) (t : NoiseToken)
    (hsync : S.PartySync keys av ksI st ksR st)
    (hav : HandshakePattern.stepTokenAvailability isPSK sender av t = some av') :
    let inp := HandshakeDHInputs.ofScalars S.g keys
    ∃ wt st' ksRecv',
      S.writeToken isPSK sender keys.psk (senderKS sender ksI ksR) st t = some (wt, st') ∧
      (∀ rest, S.readToken isPSK sender keys.psk (receiverKS sender ksI ksR) st (wt ++ rest) t =
        some (rest, ksRecv', st')) ∧
      S.PartySync keys av' (setReceiverKS sender ksI ksR ksRecv').1 st'
        (setReceiverKS sender ksI ksR ksRecv').2 st' ∧
      ∀ idx cap wireRev,
        let acc' := S.evalTokenBy isPSK sender inp 0 (S.overrideHandler inp 0 [])
          ⟨st, idx, cap, wireRev⟩ t
        acc'.sym = st' ∧ acc'.wireRev = wt.reverse ++ wireRev := by
  rcases hsync with ⟨-, hsI, heI, hsR, heR, hiE, hrE, hiS, hrS⟩
  have hdhL (a b : ZMod q) : a • (b • S.g) = (a * b) • S.g := by rw [smul_smul]
  let stEv := (S.evalTokenBy isPSK sender (HandshakeDHInputs.ofScalars S.g keys) 0
    (S.overrideHandler (HandshakeDHInputs.ofScalars S.g keys) 0 [])
    ⟨st, 0, S.initChainingKey, []⟩ t).sym
  cases t with
  | e =>
    cases sender <;> (
      simp only [HandshakePattern.stepTokenAvailability] at hav
      split_ifs at hav
      obtain rfl := Option.some.inj hav)
    · refine ⟨[.ephemeral (keys.eI • S.g)],
        if isPSK then S.mixKey (S.mixHash st (S.encodeGroup (keys.eI • S.g))) (keys.eI • S.g)
        else S.mixHash st (S.encodeGroup (keys.eI • S.g)),
        { ksR with rePub := some (keys.eI • S.g) },
        by simp [writeToken, senderKS, heI], fun _ => by simp [readToken, receiverKS],
        ⟨rfl, hsI, heI, hsR, heR, fun _ => rfl, hrE, hiS, hrS⟩, fun _ _ _ => ?_⟩
      cases isPSK <;> simp [evalTokenBy, evalMixStepBy, overrideHandler, applyMixEvent,
        HandshakeDHInputs.ofScalars, HandshakeDHInputs.mixGroupInput]
    · refine ⟨[.ephemeral (keys.eR • S.g)],
        if isPSK then S.mixKey (S.mixHash st (S.encodeGroup (keys.eR • S.g))) (keys.eR • S.g)
        else S.mixHash st (S.encodeGroup (keys.eR • S.g)),
        { ksI with rePub := some (keys.eR • S.g) },
        by simp [writeToken, senderKS, heR], fun _ => by simp [readToken, receiverKS],
        ⟨rfl, hsI, heI, hsR, heR, hiE, fun _ => rfl, hiS, hrS⟩, fun _ _ _ => ?_⟩
      cases isPSK <;> simp [evalTokenBy, evalMixStepBy, overrideHandler, applyMixEvent,
        HandshakeDHInputs.ofScalars, HandshakeDHInputs.mixGroupInput]
  | s =>
    cases sender <;> (
      simp only [HandshakePattern.stepTokenAvailability] at hav
      split_ifs at hav
      obtain rfl := Option.some.inj hav)
    · rcases hEnc : S.encryptAndHashStatic st (keys.sI • S.g) with ⟨wt, st'⟩
      have hDec := S.decryptAndHashStatic_encryptAndHashStatic hS st (keys.sI • S.g)
      rw [hEnc] at hDec
      exact ⟨[wt], st', { ksR with rsPub := some (keys.sI • S.g) },
        by simp [writeToken, senderKS, hsI, hEnc], fun _ => by simp [readToken, receiverKS, hDec],
        ⟨rfl, hsI, heI, hsR, heR, hiE, hrE, fun _ => rfl, hrS⟩,
        fun _ _ _ => by simp [evalTokenBy, HandshakeDHInputs.ofScalars, hEnc]⟩
    · rcases hEnc : S.encryptAndHashStatic st (keys.sR • S.g) with ⟨wt, st'⟩
      have hDec := S.decryptAndHashStatic_encryptAndHashStatic hS st (keys.sR • S.g)
      rw [hEnc] at hDec
      exact ⟨[wt], st', { ksI with rsPub := some (keys.sR • S.g) },
        by simp [writeToken, senderKS, hsR, hEnc], fun _ => by simp [readToken, receiverKS, hDec],
        ⟨rfl, hsI, heI, hsR, heR, hiE, hrE, hiS, fun _ => rfl⟩,
        fun _ _ _ => by simp [evalTokenBy, HandshakeDHInputs.ofScalars, hEnc]⟩
  | ee | es | se | ss =>
    let recv := receiverKS sender ksI ksR
    cases sender <;> (
      simp only [HandshakePattern.stepTokenAvailability, Bool.and_eq_true] at hav
      split_ifs at hav with h1
      obtain rfl := Option.some.inj hav
      refine ⟨[], stEv, recv, ?_, ?_, ?_, ?_⟩
      · simp only [stEv, writeToken, senderKS, evalTokenBy, evalMixStepBy, overrideHandler,
          applyMixEvent, HandshakeDHInputs.ofScalars, HandshakeDHInputs.mixGroupInput,
          List.length_nil, Nat.not_lt_zero, and_false, ↓reduceIte, hsI, heI, hsR, heR, hiE, hrE,
          hiS, hrS, h1, hdhL, Option.map_some, mul_comm]
      · intro _
        simp only [stEv, readToken, receiverKS, recv, evalTokenBy, evalMixStepBy, overrideHandler,
          applyMixEvent, HandshakeDHInputs.ofScalars, HandshakeDHInputs.mixGroupInput,
          List.length_nil, Nat.not_lt_zero, and_false, ↓reduceIte, hsI, heI, hsR, heR, hiE, hrE,
          hiS, hrS, h1, hdhL, Option.map_some, List.nil_append, mul_comm]
      · exact ⟨rfl, hsI, heI, hsR, heR, hiE, hrE, hiS, hrS⟩
      · intro _ _ _
        simp only [stEv, evalTokenBy, evalMixStepBy, overrideHandler, applyMixEvent,
          HandshakeDHInputs.ofScalars, HandshakeDHInputs.mixGroupInput, List.length_nil,
          Nat.not_lt_zero, and_false, ↓reduceIte, List.reverse_nil, List.nil_append, and_self])
  | psk =>
    simp only [HandshakePattern.stepTokenAvailability] at hav
    split_ifs at hav
    obtain rfl := Option.some.inj hav
    cases sender <;> exact ⟨[], S.mixKeyAndHash st keys.psk, _, rfl, fun _ => rfl,
      ⟨rfl, hsI, heI, hsR, heR, hiE, hrE, hiS, hrS⟩, fun _ _ _ => by
        simp [evalTokenBy, evalMixStepBy, overrideHandler, applyMixEvent,
          HandshakeDHInputs.ofScalars]⟩

/-- Token-list lockstep agreement for either sender role. -/
private theorem tokens_sync_step (hS : S.aeadStatic.Correct) (isPSK : Bool)
    (sender : HandshakeRole) (keys : HandshakeKeyBundle q PSK)
    (ts : List NoiseToken) (av av' : KeyAvailability)
    (ksI ksR : PartyKeyState G q) (st : CompilerSymmetricState K D)
    (hsync : S.PartySync keys av ksI st ksR st)
    (hav : ts.foldlM (HandshakePattern.stepTokenAvailability isPSK sender) av = some av') :
    let inp := HandshakeDHInputs.ofScalars S.g keys
    ∃ wt st' ksRecv',
      S.writeTokens isPSK sender keys.psk (senderKS sender ksI ksR) st ts = some (wt, st') ∧
      (∀ rest, S.readTokens isPSK sender keys.psk (receiverKS sender ksI ksR) st (wt ++ rest) ts =
        some (rest, ksRecv', st')) ∧
      S.PartySync keys av' (setReceiverKS sender ksI ksR ksRecv').1 st'
        (setReceiverKS sender ksI ksR ksRecv').2 st' ∧
      ∀ idx cap wireRev,
        let acc' := ts.foldl (S.evalTokenBy isPSK sender inp 0 (S.overrideHandler inp 0 []))
          ⟨st, idx, cap, wireRev⟩
        acc'.sym = st' ∧ acc'.wireRev = wt.reverse ++ wireRev := by
  induction ts generalizing av ksI ksR st with
  | nil =>
    obtain rfl := Option.some.inj hav
    refine ⟨[], st, receiverKS sender ksI ksR, rfl, fun _ => rfl, ?_, fun _ _ _ => ⟨rfl, rfl⟩⟩
    cases sender <;> exact hsync
  | cons t ts ih =>
    simp only [List.foldlM_cons] at hav
    cases hav₁ : HandshakePattern.stepTokenAvailability isPSK sender av t with
    | none => simp [hav₁] at hav
    | some av₁ =>
      simp only [hav₁, Option.bind_eq_bind, Option.bind_some] at hav
      obtain ⟨w₁, st₁, ksRecv₁, hw₁, hr₁, hsync₁, hev₁⟩ :=
        S.token_sync_step hS isPSK sender keys av av₁ ksI ksR st t hsync hav₁
      rcases hpair₁ : setReceiverKS sender ksI ksR ksRecv₁ with ⟨ksI₁, ksR₁⟩
      rw [hpair₁] at hsync₁
      obtain ⟨w₂, st₂, ksRecv₂, hw₂, hr₂, hsync₂, hev₂⟩ := ih av₁ ksI₁ ksR₁ st₁ hsync₁ hav
      have ⟨hSameS, hSameR, hSet2⟩ :
          senderKS sender ksI₁ ksR₁ = senderKS sender ksI ksR ∧
          receiverKS sender ksI₁ ksR₁ = ksRecv₁ ∧
          setReceiverKS sender ksI₁ ksR₁ ksRecv₂ = setReceiverKS sender ksI ksR ksRecv₂ := by
        cases sender <;> (
          simp only [setReceiverKS, senderKS, receiverKS, Prod.mk.injEq] at hpair₁ ⊢
          rcases hpair₁ with ⟨rfl, rfl⟩
          simp)
      rw [hSameS] at hw₂
      rw [hSameR] at hr₂
      rw [hSet2] at hsync₂
      refine ⟨w₁ ++ w₂, st₂, ksRecv₂, by simp [writeTokens, hw₁, hw₂],
        fun rest => by simp [readTokens, List.append_assoc, hr₁, hr₂], hsync₂,
        fun idx cap wr => ?_⟩
      simp only [List.foldl_cons]
      obtain ⟨hs1, hw1⟩ := hev₁ idx cap wr
      generalize S.evalTokenBy isPSK sender (HandshakeDHInputs.ofScalars S.g keys) 0
        (S.overrideHandler (HandshakeDHInputs.ofScalars S.g keys) 0 [])
        ⟨st, idx, cap, wr⟩ t = a₁ at hs1 hw1 ⊢
      cases a₁ with | mk s i c w =>
        dsimp only at hs1 hw1
        subst hs1; subst hw1
        obtain ⟨hs2, hw2⟩ := hev₂ i c (w₁.reverse ++ wr)
        exact ⟨hs2, by simp [hw2, List.reverse_append, List.append_assoc]⟩

/-- Message-list lockstep agreement between interactive `runMessages` and pure `evalMessagesBy`. -/
private theorem runMessages_eq_evalMessages (hS : S.aeadStatic.Correct) (hE : S.aeadEmpty.Correct)
    (isPSK : Bool) (keys : HandshakeKeyBundle q PSK)
    (ms : List MessagePattern) (av av' : KeyAvailability)
    (ksI ksR : PartyKeyState G q) (st : CompilerSymmetricState K D)
    (hsync : S.PartySync keys av ksI st ksR st)
    (hav : ms.foldlM (fun a m => HandshakePattern.stepMessageAvailability isPSK m a) av =
      some av') :
    let inp := HandshakeDHInputs.ofScalars S.g keys
    ∀ idx cap,
      let (tr, stF, _, _) := S.evalMessagesBy isPSK inp 0 (S.overrideHandler inp 0 []) ms st idx cap
      ∃ ksIf ksRf,
        S.runMessages isPSK keys.psk ms ksI st ksR st = some (tr, ksIf, stF, ksRf, stF) ∧
        S.PartySync keys av' ksIf stF ksRf stF := by
  induction ms generalizing av ksI ksR st with
  | nil =>
    obtain rfl := Option.some.inj hav
    dsimp only
    intro _ _
    exact ⟨ksI, ksR, rfl, hsync⟩
  | cons m ms ih =>
    simp only [List.foldlM_cons] at hav
    cases hav₁ : HandshakePattern.stepMessageAvailability isPSK m av with
    | none => simp [hav₁] at hav
    | some av₁ =>
      simp only [hav₁, Option.bind_eq_bind, Option.bind_some] at hav
      dsimp only
      intro idx cap
      obtain ⟨wt, st₁, ksRecv₁, hw, hr, hsync₁, hev⟩ :=
        S.tokens_sync_step hS isPSK m.sender keys m.tokens av av₁ ksI ksR st hsync hav₁
      rcases hpair₁ : setReceiverKS m.sender ksI ksR ksRecv₁ with ⟨ksI₁, ksR₁⟩
      rw [hpair₁] at hsync₁
      obtain ⟨hsym1, hwire1⟩ := hev idx cap []
      let acc := m.tokens.foldl (S.evalTokenBy isPSK m.sender
        (HandshakeDHInputs.ofScalars S.g keys) 0
        (S.overrideHandler (HandshakeDHInputs.ofScalars S.g keys) 0 [])) ⟨st, idx, cap, []⟩
      rcases hpl : S.encryptAndHashPayload st₁ with ⟨pl, st₂⟩
      have hplDec := S.decryptAndHashPayload_encryptAndHashPayload hE st₁
      rw [hpl] at hplDec
      have hsync₂ : S.PartySync keys av₁ ksI₁ st₂ ksR₁ st₂ := by
        rcases hsync₁ with ⟨-, h1, h2, h3, h4, h5, h6, h7, h8⟩
        exact ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩
      obtain ⟨ksIf, ksRf, hrec, hsyncF⟩ :=
        ih av₁ ksI₁ ksR₁ st₂ hsync₂ hav acc.mixIdx acc.capturedCK
      have hr0 : S.readTokens isPSK m.sender keys.psk (receiverKS m.sender ksI ksR) st wt
          m.tokens = some ([], ksRecv₁, st₁) := by simpa using hr []
      simp only [evalMessagesBy, evalMessageBy, hsym1, hwire1, List.append_nil,
        List.reverse_reverse, hpl]
      refine ⟨ksIf, ksRf, ?_, hsyncF⟩
      cases hrole : m.sender <;> (
        simp only [hrole, setReceiverKS, senderKS, receiverKS, Prod.mk.injEq] at hpair₁ hw hr0
        rcases hpair₁ with ⟨rfl, rfl⟩
        simp only [runMessages, hrole, writeMessage, readMessage, hw, hr0, Option.bind_some,
          Option.map_some, List.isEmpty_nil, ↓reduceIte, hpl, hplDec, hrec, acc])

/-- **Interactive-to-pure compiler equivalence (`runPattern_eq_evalPattern`)**: for every valid
`HandshakePattern` `p` under AEAD correctness, `runPattern` completes on both sides with the exact
transcript, final chaining key, final handshake hash, and split transport keys computed by
`evalPattern`. -/
theorem runPattern_eq_evalPattern (hS : S.aeadStatic.Correct) (hE : S.aeadEmpty.Correct)
    {p : HandshakePattern} (hp : p.validHandshake = true) (keys : HandshakeKeyBundle q PSK) :
    let (tr, stF) := S.evalPattern p (HandshakeDHInputs.ofScalars S.g keys)
    ∃ sessI sessR,
      S.runPattern p keys = ⟨some sessI, some sessR, tr⟩ ∧
      sessI.chainingKey = stF.core.chainingKey ∧
      sessR.chainingKey = stF.core.chainingKey ∧
      sessI.handshakeHash = stF.core.handshakeHash ∧
      sessR.handshakeHash = stF.core.handshakeHash ∧
      sessI.transportKeys = S.split stF ∧
      sessR.transportKeys = S.split stF := by
  have havSome : p.finalAvailability.isSome = true := by
    simp only [HandshakePattern.validHandshake, Bool.and_eq_true] at hp
    exact hp.2
  obtain ⟨avF, havF⟩ := Option.isSome_iff_exists.mp havSome
  let inp := HandshakeDHInputs.ofScalars S.g keys
  let st₀ := S.initPreMessagesState p inp
  let ksI₀ : PartyKeyState G q :=
    ⟨keys.sI, keys.eI,
      if p.respPreMessages.contains .s then some inp.sRPub else none,
      if p.respPreMessages.contains .e then some inp.eRPub else none⟩
  let ksR₀ : PartyKeyState G q :=
    ⟨keys.sR, keys.eR,
      if p.initPreMessages.contains .s then some inp.sIPub else none,
      if p.initPreMessages.contains .e then some inp.eIPub else none⟩
  have hsync0 : S.PartySync keys p.initAvailability ksI₀ st₀ ksR₀ st₀ := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro h
      simp only [HandshakePattern.initAvailability] at h
      simp only [ksR₀, inp, HandshakeDHInputs.ofScalars, h, ↓reduceIte]
    · intro h
      simp only [HandshakePattern.initAvailability] at h
      simp only [ksI₀, inp, HandshakeDHInputs.ofScalars, h, ↓reduceIte]
    · intro h
      simp only [HandshakePattern.initAvailability] at h
      simp only [ksR₀, inp, HandshakeDHInputs.ofScalars, h, ↓reduceIte]
    · intro h
      simp only [HandshakePattern.initAvailability] at h
      simp only [ksI₀, inp, HandshakeDHInputs.ofScalars, h, ↓reduceIte]
  obtain ⟨ksIf, ksRf, hrun, _⟩ :=
    S.runMessages_eq_evalMessages hS hE p.isPSK keys p.messages p.initAvailability avF
      ksI₀ ksR₀ st₀ hsync0 havF 0 S.initChainingKey
  simp only [evalPattern, evalPatternWith, evalPatternBy, runPattern]
  rw [hrun]
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Exact honest-run agreement for every valid Noise pattern (`runPattern_honest_agreement`)**:
for any `HandshakePattern` `p` passing `validHandshake`, under AEAD correctness, initiator and
responder both complete with identical chaining key, handshake hash, and split transport keys. -/
theorem runPattern_honest_agreement (hS : S.aeadStatic.Correct) (hE : S.aeadEmpty.Correct)
    {p : HandshakePattern} (hp : p.validHandshake = true) (keys : HandshakeKeyBundle q PSK) :
    ∃ sessI sessR,
      (S.runPattern p keys).initSession = some sessI ∧
      (S.runPattern p keys).respSession = some sessR ∧
      sessI.chainingKey = sessR.chainingKey ∧
      sessI.handshakeHash = sessR.handshakeHash ∧
      sessI.transportKeys = sessR.transportKeys := by
  obtain ⟨sessI, sessR, hrun, hckI, hckR, hhI, hhR, hkI, hkR⟩ :=
    S.runPattern_eq_evalPattern hS hE hp keys
  exact ⟨sessI, sessR, by rw [hrun], by rw [hrun], hckI.trans hckR.symm, hhI.trans hhR.symm,
    hkI.trans hkR.symm⟩

end HonestAgreement

end Cslib.Crypto.Protocols.Handshake.NoiseCompiler.NoiseCompilerScheme
