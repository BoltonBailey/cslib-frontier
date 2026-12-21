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

/-- Non-mixing pre-step of `evalTokenBy` (hash/encrypt/wire-emit only; leaves `mixIdx`,
`capturedCK`, and `chainingKey` untouched). -/
private def evalTokenPre (sender : HandshakeRole) (inp : HandshakeDHInputs G PSK)
    (acc : EvalAcc G K D CTStatic) : NoiseToken → EvalAcc G K D CTStatic
  | .e =>
    let ePub := match sender with | .initiator => inp.eIPub | .responder => inp.eRPub
    ⟨S.mixHash acc.sym (S.encodeGroup ePub), acc.mixIdx, acc.capturedCK,
      .ephemeral ePub :: acc.wireRev⟩
  | .s =>
    let sPub := match sender with | .initiator => inp.sIPub | .responder => inp.sRPub
    let (wt, sym') := S.encryptAndHashStatic acc.sym sPub
    ⟨sym', acc.mixIdx, acc.capturedCK, wt :: acc.wireRev⟩
  | _ => acc

/-- Every `evalTokenBy` step factors cleanly as `evalTokenPre` followed by `evalMixStepBy` iff
`NoiseToken.toMixEvent` yields `some ev`. -/
private theorem evalTokenBy_eq_pre_mix (isPSK : Bool) (sender : HandshakeRole)
    (inp : HandshakeDHInputs G PSK) (capIdx : ℕ) (h : MixHandler K D)
    (acc : EvalAcc G K D CTStatic) (t : NoiseToken) :
    S.evalTokenBy isPSK sender inp capIdx h acc t =
      match NoiseToken.toMixEvent isPSK sender t with
      | none => S.evalTokenPre sender inp acc t
      | some ev => evalMixStepBy capIdx h ev (S.evalTokenPre sender inp acc t) := by
  cases t with
  | e => cases sender <;> cases isPSK <;> rfl
  | s | ee | es | se | ss | psk => rfl

private theorem evalTokenBy_mixIdx (isPSK : Bool) (sender : HandshakeRole)
    (inp : HandshakeDHInputs G PSK) (capIdx : ℕ) (h : MixHandler K D)
    (acc : EvalAcc G K D CTStatic) (t : NoiseToken) :
    (S.evalTokenBy isPSK sender inp capIdx h acc t).mixIdx =
      acc.mixIdx + ([t].filterMap (NoiseToken.toMixEvent isPSK sender)).length := by
  rw [evalTokenBy_eq_pre_mix]
  cases hte : NoiseToken.toMixEvent isPSK sender t <;> cases t <;>
    simp [evalMixStepBy, evalTokenPre, hte]

private theorem foldl_evalTokenBy_mixIdx (isPSK : Bool) (sender : HandshakeRole)
    (inp : HandshakeDHInputs G PSK) (capIdx : ℕ) (h : MixHandler K D)
    (ts : List NoiseToken) (acc : EvalAcc G K D CTStatic) :
    (ts.foldl (S.evalTokenBy isPSK sender inp capIdx h) acc).mixIdx =
      acc.mixIdx + (ts.filterMap (NoiseToken.toMixEvent isPSK sender)).length := by
  induction ts generalizing acc with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons, ih, evalTokenBy_mixIdx]
    cases hte : NoiseToken.toMixEvent isPSK sender t <;>
      simp only [List.filterMap_cons, List.filterMap_nil, hte, List.length_cons,
        List.length_nil, Nat.add_zero, Nat.add_right_comm _ 1, Nat.add_assoc]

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
      List.length_append, Nat.add_assoc]

/-- Agreement of two symmetric states on `(handshakeHash, cipherKey, nonce)` (everything except
`chainingKey`). -/
private def SymAgree (st₁ st₂ : CompilerSymmetricState K D) : Prop :=
  st₁.core.handshakeHash = st₂.core.handshakeHash ∧
  st₁.cipherKey = st₂.cipherKey ∧
  st₁.nonce = st₂.nonce

private theorem SymAgree.eq_of_ck {st₁ st₂ : CompilerSymmetricState K D}
    (ha : SymAgree st₁ st₂) (hck : st₁.core.chainingKey = st₂.core.chainingKey) :
    st₁ = st₂ := by
  rcases st₁ with ⟨⟨_, _⟩, _, _⟩
  rcases st₂ with ⟨⟨_, _⟩, _, _⟩
  rcases ha with ⟨rfl, rfl, rfl⟩
  cases hck
  rfl

private theorem SymAgree.encryptAndHashStatic {st₁ st₂ : CompilerSymmetricState K D}
    (ha : SymAgree st₁ st₂) (pk : G) :
    (S.encryptAndHashStatic st₁ pk).1 = (S.encryptAndHashStatic st₂ pk).1 ∧
    SymAgree (S.encryptAndHashStatic st₁ pk).2 (S.encryptAndHashStatic st₂ pk).2 := by
  rcases ha with ⟨hh, hk, hn⟩
  cases hck : st₁.cipherKey <;>
    simp [SymAgree, NoiseCompilerScheme.encryptAndHashStatic, mixHash, hck,
      hk.symm.trans hck, hh, hn]

private theorem SymAgree.encryptAndHashPayload {st₁ st₂ : CompilerSymmetricState K D}
    (ha : SymAgree st₁ st₂) :
    (S.encryptAndHashPayload st₁).1 = (S.encryptAndHashPayload st₂).1 ∧
    SymAgree (S.encryptAndHashPayload st₁).2 (S.encryptAndHashPayload st₂).2 := by
  rcases ha with ⟨hh, hk, hn⟩
  cases hck : st₁.cipherKey <;> cases hp : S.hashEmptyPlainPayload <;>
    simp [SymAgree, NoiseCompilerScheme.encryptAndHashPayload, mixHash, hck,
      hk.symm.trans hck, hh, hn, hp]

/-- Master relational simulation across `evalMessagesBy` with optional backwards-closed guard
`Guard`: unifies chaining-key isolation (`SymRelAt`), `captureIdx` independence, handler/input
congruence, prefix-capture congruence, and single-step anchor isolation in one induction. -/
private theorem evalMessagesBy_rel (isPSK : Bool) {inp₁ inp₂ : HandshakeDHInputs G PSK}
    (hsI : inp₁.sIPub = inp₂.sIPub) (hsR : inp₁.sRPub = inp₂.sRPub)
    (heI : inp₁.eIPub = inp₂.eIPub) (heR : inp₁.eRPub = inp₂.eRPub)
    (c₁ c₂ : ℕ) (h₁ h₂ : MixHandler K D)
    (Guard : ℕ → K → Prop)
    (R : ℕ → CompilerSymmetricState K D → K → CompilerSymmetricState K D → K → Prop)
    (hBack : ∀ idx ck cap, Guard (idx + 1) (if idx = c₁ then ck else cap) → Guard idx cap)
    (hHash : ∀ idx st₁ cap₁ st₂ cap₂ bs, R idx st₁ cap₁ st₂ cap₂ →
      R idx (S.mixHash st₁ bs) cap₁ (S.mixHash st₂ bs) cap₂)
    (hStatic : ∀ idx st₁ cap₁ st₂ cap₂ pk, R idx st₁ cap₁ st₂ cap₂ →
      R idx (S.encryptAndHashStatic st₁ pk).2 cap₁ (S.encryptAndHashStatic st₂ pk).2 cap₂)
    (hPayload : ∀ idx st₁ cap₁ st₂ cap₂, R idx st₁ cap₁ st₂ cap₂ →
      R idx (S.encryptAndHashPayload st₁).2 cap₁ (S.encryptAndHashPayload st₂).2 cap₂)
    (ms : List MessagePattern) (st₁ st₂ : CompilerSymmetricState K D)
    (idx₀ : ℕ) (cap₁ cap₂ : K) :
    let r₁ := S.evalMessagesBy isPSK inp₁ c₁ h₁ ms st₁ idx₀ cap₁
    let r₂ := S.evalMessagesBy isPSK inp₂ c₂ h₂ ms st₂ idx₀ cap₂
    Guard r₁.2.2.1 r₁.2.2.2 → Guard idx₀ cap₁ ∧
    (R idx₀ st₁ cap₁ st₂ cap₂ →
      (∀ i (hi : i < (ms.flatMap fun m =>
          m.tokens.filterMap (NoiseToken.toMixEvent isPSK m.sender)).length)
        st₁' cap₁' st₂' cap₂',
        Guard (idx₀ + i + 1) (if idx₀ + i = c₁ then st₁'.core.chainingKey else cap₁') →
        R (idx₀ + i) st₁' cap₁' st₂' cap₂' →
        let ev := (ms.flatMap fun m =>
          m.tokens.filterMap (NoiseToken.toMixEvent isPSK m.sender))[i]
        R (idx₀ + i + 1) (h₁ (idx₀ + i) ev st₁')
          (if idx₀ + i = c₁ then st₁'.core.chainingKey else cap₁')
          (h₂ (idx₀ + i) ev st₂')
          (if idx₀ + i = c₂ then st₂'.core.chainingKey else cap₂')) →
      r₁.2.2.1 = r₂.2.2.1 ∧ R r₁.2.2.1 r₁.2.1 r₁.2.2.2 r₂.2.1 r₂.2.2.2 ∧
      ((∀ idx s₁ k₁ s₂ k₂, R idx s₁ k₁ s₂ k₂ → SymAgree s₁ s₂) → r₁.1 = r₂.1)) := by
  let W := ∀ idx s₁ k₁ s₂ k₂, R idx s₁ k₁ s₂ k₂ → SymAgree s₁ s₂
  let AccR (a₁ a₂ : EvalAcc G K D CTStatic) := a₁.mixIdx = a₂.mixIdx ∧
    (W → a₁.wireRev = a₂.wireRev) ∧ R a₁.mixIdx a₁.sym a₁.capturedCK a₂.sym a₂.capturedCK
  let StepOk (idx : ℕ) (evs : List MixEvent) := ∀ i (hi : i < evs.length) s₁ k₁ s₂ k₂,
    Guard (idx + i + 1) (if idx + i = c₁ then s₁.core.chainingKey else k₁) →
    R (idx + i) s₁ k₁ s₂ k₂ →
    R (idx + i + 1) (h₁ (idx + i) evs[i] s₁) (if idx + i = c₁ then s₁.core.chainingKey else k₁)
      (h₂ (idx + i) evs[i] s₂) (if idx + i = c₂ then s₂.core.chainingKey else k₂)
  let f₁ (s : HandshakeRole) := S.evalTokenBy isPSK s inp₁ c₁ h₁
  let f₂ (s : HandshakeRole) := S.evalTokenBy isPSK s inp₂ c₂ h₂
  have hTok (sender : HandshakeRole) (ts : List NoiseToken) (a₁ a₂ : EvalAcc G K D CTStatic) :
      Guard (ts.foldl (f₁ sender) a₁).mixIdx (ts.foldl (f₁ sender) a₁).capturedCK →
      Guard a₁.mixIdx a₁.capturedCK ∧ (AccR a₁ a₂ →
        StepOk a₁.mixIdx (ts.filterMap (NoiseToken.toMixEvent isPSK sender)) →
        AccR (ts.foldl (f₁ sender) a₁) (ts.foldl (f₂ sender) a₂)) := by
    induction ts generalizing a₁ a₂ with
    | nil => exact fun hg => ⟨hg, fun hacc _ => hacc⟩
    | cons t ts ih =>
      intro hg
      obtain ⟨hg1, hrec⟩ := ih _ _ hg
      have hpre (h : AccR a₁ a₂) :
          AccR (S.evalTokenPre sender inp₁ a₁ t) (S.evalTokenPre sender inp₂ a₂ t) := by
        cases t with
        | e => cases sender <;> exact ⟨h.1, fun hW => by simp [evalTokenPre, heI, heR, h.2.1 hW],
            by simpa [evalTokenPre, heI, heR] using hHash _ _ _ _ _ _ h.2.2⟩
        | s => cases sender <;> exact ⟨h.1, fun hW => by simp [evalTokenPre, hsI, hsR, h.2.1 hW,
              ((hW _ _ _ _ _ h.2.2).encryptAndHashStatic S _).1],
            by simpa [evalTokenPre, hsI, hsR] using hStatic _ _ _ _ _ _ h.2.2⟩
        | _ => exact h
      have hp : (S.evalTokenPre sender inp₁ a₁ t).mixIdx = a₁.mixIdx := by cases t <;> rfl
      simp only [f₁, evalTokenBy_eq_pre_mix] at hg1
      cases hte : NoiseToken.toMixEvent isPSK sender t with
      | none =>
        simp only [hte] at hg1
        exact ⟨by cases t <;> exact hg1, fun hacc hstep => hrec
          (by simpa only [f₁, f₂, evalTokenBy_eq_pre_mix, hte] using hpre hacc)
          (by simpa only [f₁, evalTokenBy_eq_pre_mix, hte, hp, List.filterMap_cons] using hstep)⟩
      | some ev =>
        simp only [hte, evalMixStepBy, hp] at hg1
        refine ⟨by cases t <;> exact hBack _ _ _ hg1, fun hacc hstep => hrec ?_ ?_⟩
        · have hp' := hpre hacc
          simp only [AccR, f₁, f₂, evalTokenBy_eq_pre_mix, hte, evalMixStepBy, hp,
            hp'.1.symm.trans hp]
          exact ⟨trivial, hp'.2.1, by
            simpa only [List.filterMap_cons, hte, List.getElem_cons_zero, Nat.add_zero] using
              hstep 0 (by simp [hte]) _ _ _ _ (by simpa only [Nat.add_zero] using hg1)
                (by simpa only [Nat.add_zero, hp] using hp'.2.2)⟩
        · intro i hi s₁ k₁ s₂ k₂ hg' hr'
          have hk : (f₁ sender a₁ t).mixIdx + i = a₁.mixIdx + (i + 1) := by
            simp only [f₁, evalTokenBy_eq_pre_mix, hte, evalMixStepBy, hp, Nat.add_assoc,
              Nat.add_comm 1 i]
          rw [hk] at hg' hr' ⊢
          simpa only [List.filterMap_cons, hte, List.getElem_cons_succ] using
            hstep (i + 1) (by simpa [hte] using Nat.succ_lt_succ hi) s₁ k₁ s₂ k₂ hg' hr'
  dsimp only
  induction ms generalizing st₁ st₂ idx₀ cap₁ cap₂ with
  | nil => exact fun hg => ⟨hg, fun hi _ => ⟨rfl, hi, fun _ => rfl⟩⟩
  | cons m ms ih =>
    intro hg
    let b₁ := m.tokens.foldl (f₁ m.sender) ⟨st₁, idx₀, cap₁, []⟩
    let b₂ := m.tokens.foldl (f₂ m.sender) ⟨st₂, idx₀, cap₂, []⟩
    obtain ⟨hgM, hrec⟩ := ih (S.encryptAndHashPayload b₁.sym).2 (S.encryptAndHashPayload b₂.sym).2
      b₁.mixIdx b₁.capturedCK b₂.capturedCK hg
    obtain ⟨hg0, htokF⟩ := hTok m.sender m.tokens ⟨st₁, idx₀, cap₁, []⟩ ⟨st₂, idx₀, cap₂, []⟩ hgM
    refine ⟨hg0, fun hi hst => ?_⟩
    simp only [List.flatMap_cons] at hst
    have htok := htokF ⟨rfl, fun _ => rfl, hi⟩ fun i hi' s₁ k₁ s₂ k₂ hg' hr' => by
      simpa only [List.getElem_append_left hi'] using
        hst i (by rw [List.length_append]; exact Nat.lt_add_right _ hi') s₁ k₁ s₂ k₂ hg' hr'
    obtain ⟨hidx, hr, htr⟩ := hrec (hPayload _ _ _ _ _ htok.2.2) fun i hi' s₁ k₁ s₂ k₂ hg' hr' => by
      have hk : b₁.mixIdx + i =
          idx₀ + ((m.tokens.filterMap (NoiseToken.toMixEvent isPSK m.sender)).length + i) := by
        simp only [b₁, f₁, S.foldl_evalTokenBy_mixIdx, Nat.add_assoc]
      rw [hk] at hg' hr' ⊢
      simpa only [List.getElem_append_right (Nat.le_add_right _ i), Nat.add_sub_cancel_left] using
        hst (_ + i) (by rw [List.length_append]; exact Nat.add_lt_add_left hi' _)
          s₁ k₁ s₂ k₂ hg' hr'
    dsimp only [b₁, b₂, f₁, f₂] at htok hidx hr htr
    simp only [evalMessagesBy, evalMessageBy, ← htok.1]
    exact ⟨hidx, hr, fun hW => by
      simp only [htok.2.1 hW, ((hW _ _ _ _ _ htok.2.2).encryptAndHashPayload S).1, htr hW]⟩

/-- Specialization of `evalMessagesBy_rel` for `SymAgree st₁ st₂ ∧ P idx ck₁ cap₁ ck₂ cap₂`,
discharging all non-mixing obligations (`mixHash`, `encryptAndHashStatic`, `encryptAndHashPayload`)
automatically. -/
private theorem evalPatternBy_symAgree (p : HandshakePattern) {inp₁ inp₂ : HandshakeDHInputs G PSK}
    (hsI : inp₁.sIPub = inp₂.sIPub) (hsR : inp₁.sRPub = inp₂.sRPub)
    (heI : inp₁.eIPub = inp₂.eIPub) (heR : inp₁.eRPub = inp₂.eRPub)
    (c₁ c₂ : ℕ) (h₁ h₂ : MixHandler K D)
    (Guard : ℕ → K → Prop) (P : ℕ → K → K → K → K → Prop)
    (hBack : ∀ idx ck cap, Guard (idx + 1) (if idx = c₁ then ck else cap) → Guard idx cap)
    (hinit : P 0 (S.initPreMessagesState p inp₁).core.chainingKey S.initChainingKey
      (S.initPreMessagesState p inp₁).core.chainingKey S.initChainingKey)
    (hStep : ∀ i (hi : i < p.mixSchedule.length) s₁ k₁ s₂ k₂,
      Guard (i + 1) (if i = c₁ then s₁.core.chainingKey else k₁) →
      SymAgree s₁ s₂ → P i s₁.core.chainingKey k₁ s₂.core.chainingKey k₂ →
      SymAgree (h₁ i p.mixSchedule[i] s₁) (h₂ i p.mixSchedule[i] s₂) ∧
      P (i + 1) (h₁ i p.mixSchedule[i] s₁).core.chainingKey
        (if i = c₁ then s₁.core.chainingKey else k₁)
        (h₂ i p.mixSchedule[i] s₂).core.chainingKey
        (if i = c₂ then s₂.core.chainingKey else k₂)) :
    let r₁ := S.evalPatternBy p inp₁ c₁ h₁
    let r₂ := S.evalPatternBy p inp₂ c₂ h₂
    Guard p.mixSchedule.length r₁.2.2 →
    r₁.1 = r₂.1 ∧ SymAgree r₁.2.1 r₂.2.1 ∧
      P p.mixSchedule.length r₁.2.1.core.chainingKey r₁.2.2 r₂.2.1.core.chainingKey r₂.2.2 := by
  have hst0 : S.initPreMessagesState p inp₁ = S.initPreMessagesState p inp₂ := by
    simp only [initPreMessagesState, hsI, hsR, heI, heR]
  have hms := S.evalMessagesBy_rel p.isPSK hsI hsR heI heR c₁ c₂ h₁ h₂ Guard
    (fun idx s₁ k₁ s₂ k₂ => SymAgree s₁ s₂ ∧ P idx s₁.core.chainingKey k₁ s₂.core.chainingKey k₂)
    hBack
    (fun _ _ _ _ _ _ ⟨⟨hh, hk, hn⟩, hp⟩ => ⟨⟨by simp [mixHash, hh], hk, hn⟩, hp⟩)
    (fun _ _ _ _ _ _ ⟨ha, hp⟩ =>
      ⟨(ha.encryptAndHashStatic S _).2, by simpa [encryptAndHashStatic_chainingKey] using hp⟩)
    (fun _ _ _ _ _ ⟨ha, hp⟩ =>
      ⟨(ha.encryptAndHashPayload S).2, by simpa [encryptAndHashPayload_chainingKey] using hp⟩)
    p.messages (S.initPreMessagesState p inp₁) (S.initPreMessagesState p inp₂) 0
    S.initChainingKey S.initChainingKey
  have hEnd : (S.evalMessagesBy p.isPSK inp₁ c₁ h₁ p.messages (S.initPreMessagesState p inp₁) 0
      S.initChainingKey).2.2.1 = p.mixSchedule.length := by
    simpa only [HandshakePattern.mixSchedule, Nat.zero_add] using
      S.evalMessagesBy_mixIdx p.isPSK inp₁ c₁ h₁ p.messages (S.initPreMessagesState p inp₁) 0
        S.initChainingKey
  dsimp only
  intro hg
  obtain ⟨_, hrel, htr⟩ := (hms (by simpa only [evalPatternBy, hEnd] using hg)).2
    ⟨by rw [hst0]; exact ⟨rfl, rfl, rfl⟩, by rw [← hst0]; exact hinit⟩
    fun i hi s₁ k₁ s₂ k₂ hg' ⟨ha, hp⟩ => by
      simpa only [HandshakePattern.mixSchedule, Nat.zero_add] using
        hStep i hi s₁ k₁ s₂ k₂ (by simpa only [Nat.zero_add] using hg') ha
          (by simpa only [Nat.zero_add] using hp)
  rw [hEnd] at hrel
  exact ⟨htr fun _ _ _ _ _ h => h.1, hrel.1, hrel.2⟩

/-- Chaining-key predicate agreeing everywhere except possibly at `idx = j`, where the two chaining
keys are `ck₁` and `ck₂`. -/
private def CKRelAt (j : ℕ) (ck₁ ck₂ : K) (idx : ℕ) (a b : K) : Prop :=
  (idx = j → a = ck₁ ∧ b = ck₂) ∧ (idx ≠ j → a = b)

/-- Shared prefix step lemma for `SymAgree ∧ CKRelAt` comparing two `overrideHandler` lists sharing
`pre` and differing only in the chaining key `(ck₁` vs `ck₂)` at index `cutStart + pre.length`. -/
private theorem overrideHandler_symRel_prefix (inp : HandshakeDHInputs G PSK)
    (cutStart : ℕ) (pre : List (K × D × K)) (ck₁ ck₂ : K) (thPrev : D) (kPrev : K)
    (tail₁ tail₂ : List (K × D × K)) {i : ℕ} (hi : i < cutStart + pre.length + 1)
    (ev : MixEvent) {s₁ s₂ : CompilerSymmetricState K D}
    (ha : SymAgree s₁ s₂) (hck : CKRelAt (cutStart + pre.length + 1) ck₁ ck₂ i
      s₁.core.chainingKey s₂.core.chainingKey) :
    let st₁' := S.overrideHandler inp cutStart (pre ++ (ck₁, thPrev, kPrev) :: tail₁) i ev s₁
    let st₂' := S.overrideHandler inp cutStart (pre ++ (ck₂, thPrev, kPrev) :: tail₂) i ev s₂
    SymAgree st₁' st₂' ∧ CKRelAt (cutStart + pre.length + 1) ck₁ ck₂ (i + 1)
      st₁'.core.chainingKey st₂'.core.chainingKey := by
  let ov₁ := pre ++ (ck₁, thPrev, kPrev) :: tail₁
  let ov₂ := pre ++ (ck₂, thPrev, kPrev) :: tail₂
  rw [ha.eq_of_ck (hck.2 (by omega))]
  change SymAgree (S.overrideHandler inp cutStart ov₁ i ev s₂)
    (S.overrideHandler inp cutStart ov₂ i ev s₂) ∧
    CKRelAt (cutStart + pre.length + 1) ck₁ ck₂ (i + 1)
      (S.overrideHandler inp cutStart ov₁ i ev s₂).core.chainingKey
      (S.overrideHandler inp cutStart ov₂ i ev s₂).core.chainingKey
  simp only [overrideHandler]
  by_cases hltC : i < cutStart
  · have hnc : ¬ cutStart ≤ i := by omega
    simp only [hnc, false_and, ↓reduceIte]
    exact ⟨⟨rfl, rfl, rfl⟩, fun heq => absurd heq (by omega), fun _ => rfl⟩
  · have h1 : i - cutStart < ov₁.length := by simp [ov₁]; omega
    have h2 : i - cutStart < ov₂.length := by simp [ov₂]; omega
    have hleC : cutStart ≤ i := by omega
    by_cases hpre : i - cutStart < pre.length
    · have hget : ov₁.getD (i - cutStart) (S.initChainingKey, S.initHash, S.initChainingKey) =
          ov₂.getD (i - cutStart) (S.initChainingKey, S.initHash, S.initChainingKey) := by
        simp only [ov₁, ov₂, List.getD_eq_getElem?_getD, List.getElem?_append_left hpre]
      simp only [hleC, h1, h2, and_self, ↓reduceIte, hget]
      exact ⟨⟨rfl, rfl, rfl⟩, fun heq => absurd heq (by omega), fun _ => rfl⟩
    · have hprev : i - cutStart = pre.length := by omega
      simp only [hleC, h1, h2, and_self, ↓reduceIte]
      simp only [ov₁, ov₂, hprev, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      cases ev <;>
        exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun hn => absurd (by omega) hn⟩

private theorem overrideHandler_symRel_tail {i j cutStart : ℕ} {ck₁ ck₂ : K}
    {ov₁ ov₂ : List (K × D × K)} {inp : HandshakeDHInputs G PSK} {ev : MixEvent}
    {s₁ s₂ : CompilerSymmetricState K D}
    (ha : SymAgree s₁ s₂) (hck : CKRelAt j ck₁ ck₂ i s₁.core.chainingKey s₂.core.chainingKey)
    (hgt : j < i) (h1 : ¬ i - cutStart < ov₁.length) (h2 : ¬ i - cutStart < ov₂.length) :
    let st₁' := S.overrideHandler inp cutStart ov₁ i ev s₁
    let st₂' := S.overrideHandler inp cutStart ov₂ i ev s₂
    SymAgree st₁' st₂' ∧ CKRelAt j ck₁ ck₂ (i + 1) st₁'.core.chainingKey st₂'.core.chainingKey := by
  rw [ha.eq_of_ck (hck.2 (by omega))]
  simp only [overrideHandler, h1, h2, and_false, ↓reduceIte]
  exact ⟨⟨rfl, rfl, rfl⟩, fun heq => absurd heq (by omega), fun _ => rfl⟩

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
  obtain ⟨htr, ha, hck⟩ := S.evalPatternBy_symAgree p rfl rfl rfl rfl captureIdx captureIdx
    (S.overrideHandler inp cutStart ov₁) (S.overrideHandler inp cutStart ov₂)
    (fun _ _ => True) (fun idx a _ b _ => CKRelAt j ck₁ ck₂ idx a b)
    (fun _ _ _ _ => trivial) ⟨fun h => absurd h (by omega), fun _ => rfl⟩
    (fun i _ s₁ _ s₂ _ _ ha hck => by
      by_cases hltJ : i < j
      · exact S.overrideHandler_symRel_prefix inp cutStart pre ck₁ ck₂ thPrev kPrev []
          [S.realMixTriple inp evJ ck₁] hltJ _ ha hck
      · by_cases hiEq : i = j
        · have h1 : ¬ i - cutStart < ov₁.length := by simp [ov₁]; omega
          have h2 : i - cutStart < ov₂.length := by simp [ov₂]; omega
          have hcur : i - cutStart = pre.length + 1 := by omega
          have hget2 : ov₂.getD (i - cutStart)
              (S.initChainingKey, S.initHash, S.initChainingKey) =
              S.realMixTriple inp evJ ck₁ := by rw [hcur]; simp [ov₂]
          have heqSym : S.applyMixEvent inp evJ s₁ =
              S.applyOverride evJ s₂ (S.realMixTriple inp evJ ck₁) := by
            rw [← (hck.1 hiEq).1, ← S.applyOverride_realMixTriple inp evJ s₁]
            exact S.applyOverride_congr_sym evJ ha.1 _
          simp only [overrideHandler, show cutStart ≤ i by omega, h1, h2, and_false, and_self,
            ↓reduceIte, hget2, show p.mixSchedule[i] = evJ by simp only [evJ, hiEq], heqSym]
          exact ⟨⟨rfl, rfl, rfl⟩, fun h => absurd h (by omega), fun _ => rfl⟩
        · exact S.overrideHandler_symRel_tail ha hck (by omega)
            (by simp [ov₁]; omega) (by simp [ov₂]; omega)) trivial
  exact ⟨htr, ha.eq_of_ck (hck.2 (by omega))⟩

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
  obtain ⟨htr, ha, hck⟩ := S.evalPatternBy_symAgree p rfl rfl rfl rfl captureIdx captureIdx
    (S.overrideHandler inp cutStart (pre ++ [(ck₁, thPrev, kPrev)]))
    (S.overrideHandler inp cutStart (pre ++ [(ck₂, thPrev, kPrev)]))
    (fun _ _ => True) (fun idx a _ b _ => CKRelAt j ck₁ ck₂ idx a b)
    (fun _ _ _ _ => trivial) ⟨fun h => absurd h (by omega), fun _ => rfl⟩
    (fun i hi _ _ _ _ _ ha hck => S.overrideHandler_symRel_prefix inp cutStart pre ck₁ ck₂
      thPrev kPrev [] [] (by omega) _ ha hck) trivial
  exact ⟨htr, ha.1, (hck.1 hlen.symm).1⟩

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
  obtain ⟨htr, ha, hck⟩ := S.evalPatternBy_symAgree p rfl rfl rfl rfl captureIdx captureIdx
    (S.overrideHandler inp cutStart ov₁) (S.overrideHandler inp cutStart ov₂)
    (fun _ _ => True) (fun idx a _ b _ => CKRelAt j ck₁ ck₂ idx a b)
    (fun _ _ _ _ => trivial) ⟨fun h => absurd h (by omega), fun _ => rfl⟩
    (fun i _ s₁ _ s₂ _ _ ha hck => by
      by_cases hltJ : i < j
      · exact S.overrideHandler_symRel_prefix inp cutStart pre ck₁ ck₂ thPrev kPrev [next] [next]
          hltJ _ ha hck
      · by_cases hiEq : i = j
        · have hcur : i - cutStart = pre.length + 1 := by omega
          have hget1 : ov₁.getD (i - cutStart)
              (S.initChainingKey, S.initHash, S.initChainingKey) = next := by rw [hcur]; simp [ov₁]
          have hget2 : ov₂.getD (i - cutStart)
              (S.initChainingKey, S.initHash, S.initChainingKey) = next := by rw [hcur]; simp [ov₂]
          simp only [overrideHandler, show cutStart ≤ i by omega,
            show i - cutStart < ov₁.length by simp [ov₁]; omega,
            show i - cutStart < ov₂.length by simp [ov₂]; omega, and_self, ↓reduceIte, hget1, hget2,
            S.applyOverride_congr_sym _ ha.1 next]
          exact ⟨⟨rfl, rfl, rfl⟩, fun h => absurd h (by omega), fun _ => rfl⟩
        · exact S.overrideHandler_symRel_tail ha hck (by omega)
            (by simp [ov₁]; omega) (by simp [ov₂]; omega)) trivial
  exact ⟨htr, ha.eq_of_ck (hck.2 (by omega))⟩

/-- Changing `captureIdx` never affects the transcript or final symmetric state of
`evalPatternWith`. -/
theorem evalPatternWith_captureIdx_indep (p : HandshakePattern) (inp : HandshakeDHInputs G PSK)
    (c₁ c₂ cutStart : ℕ) (ov : List (K × D × K)) :
    let (tr₁, st₁, _) := S.evalPatternWith p inp c₁ cutStart ov
    let (tr₂, st₂, _) := S.evalPatternWith p inp c₂ cutStart ov
    tr₁ = tr₂ ∧ st₁ = st₂ := by
  let h := S.overrideHandler inp cutStart ov
  have hTok (sender : HandshakeRole) (ts : List NoiseToken) (a₁ a₂ : EvalAcc G K D CTStatic)
      (hsym : a₁.sym = a₂.sym) (hidx : a₁.mixIdx = a₂.mixIdx) (hw : a₁.wireRev = a₂.wireRev) :
      let r₁ := ts.foldl (S.evalTokenBy p.isPSK sender inp c₁ h) a₁
      let r₂ := ts.foldl (S.evalTokenBy p.isPSK sender inp c₂ h) a₂
      r₁.sym = r₂.sym ∧ r₁.mixIdx = r₂.mixIdx ∧ r₁.wireRev = r₂.wireRev := by
    induction ts generalizing a₁ a₂ with
    | nil => exact ⟨hsym, hidx, hw⟩
    | cons t ts ih =>
      apply ih
      all_goals
        rw [evalTokenBy_eq_pre_mix, evalTokenBy_eq_pre_mix]
        cases NoiseToken.toMixEvent p.isPSK sender t <;> cases t <;>
          simp only [evalMixStepBy, evalTokenPre, hsym, hidx, hw]
  suffices ∀ (ms : List MessagePattern) (st : CompilerSymmetricState K D) (idx : ℕ) (k₁ k₂ : K),
      (S.evalMessagesBy p.isPSK inp c₁ h ms st idx k₁).1 =
        (S.evalMessagesBy p.isPSK inp c₂ h ms st idx k₂).1 ∧
      (S.evalMessagesBy p.isPSK inp c₁ h ms st idx k₁).2.1 =
        (S.evalMessagesBy p.isPSK inp c₂ h ms st idx k₂).2.1 from
    this p.messages (S.initPreMessagesState p inp) 0 S.initChainingKey S.initChainingKey
  intro ms
  induction ms with
  | nil => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | cons m ms ih =>
    intro st idx k₁ k₂
    obtain ⟨hsym, hidx, hw⟩ :=
      hTok m.sender m.tokens ⟨st, idx, k₁, []⟩ ⟨st, idx, k₂, []⟩ rfl rfl rfl
    simp only [evalMessagesBy, evalMessageBy, hsym, hidx, hw]
    obtain ⟨htr, hst⟩ := ih _ _ _ _
    exact ⟨congrArg _ htr, hst⟩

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
  obtain ⟨htr, ha, hck, hcap⟩ := S.evalPatternBy_symAgree p hsI hsR heI heR capIdx capIdx h₁ h₂
    (fun _ _ => True) (fun _ a k₁ b k₂ => a = b ∧ k₁ = k₂) (fun _ _ _ _ => trivial) ⟨rfl, rfl⟩
    (fun i hi s₁ _ s₂ _ _ ha ⟨hck, hcap⟩ => by
      rw [ha.eq_of_ck hck, hmix i hi, hcap]
      exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩) trivial
  exact Prod.ext htr (Prod.ext (ha.eq_of_ck hck) hcap)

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

/-- **Prefix independence of `capturedCK` for `evalPatternWith`**. -/
theorem evalPatternWith_capturedCK_congr (p : HandshakePattern)
    {inp₁ inp₂ : HandshakeDHInputs G PSK} (k : ℕ)
    (hsI : inp₁.sIPub = inp₂.sIPub) (hsR : inp₁.sRPub = inp₂.sRPub)
    (heI : inp₁.eIPub = inp₂.eIPub) (heR : inp₁.eRPub = inp₂.eRPub)
    (hpre : ∀ i (_ : i < k) (hlt : i < p.mixSchedule.length) st,
      S.applyMixEvent inp₁ p.mixSchedule[i] st = S.applyMixEvent inp₂ p.mixSchedule[i] st) :
    let (_, _, cap₁) := S.evalPatternWith p inp₁ k k []
    let (_, _, cap₂) := S.evalPatternWith p inp₂ k k []
    cap₁ = cap₂ := by
  have hst0 : S.initPreMessagesState p inp₁ = S.initPreMessagesState p inp₂ := by
    simp only [initPreMessagesState, hsI, hsR, heI, heR]
  have hms := S.evalMessagesBy_rel p.isPSK hsI hsR heI heR k k
    (S.overrideHandler inp₁ k []) (S.overrideHandler inp₂ k []) (fun _ _ => True)
    (fun idx s₁ c₁ s₂ c₂ => (idx ≤ k → s₁ = s₂ ∧ c₁ = c₂) ∧ (k < idx → c₁ = c₂))
    (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ ⟨h1, h2⟩ => ⟨fun h => ⟨congrArg (S.mixHash · _) (h1 h).1, (h1 h).2⟩, h2⟩)
    (fun _ _ _ _ _ _ ⟨h1, h2⟩ =>
      ⟨fun h => ⟨congrArg (fun st => (S.encryptAndHashStatic st _).2) (h1 h).1, (h1 h).2⟩, h2⟩)
    (fun _ _ _ _ _ ⟨h1, h2⟩ =>
      ⟨fun h => ⟨congrArg (fun st => (S.encryptAndHashPayload st).2) (h1 h).1, (h1 h).2⟩, h2⟩)
    p.messages (S.initPreMessagesState p inp₁) (S.initPreMessagesState p inp₂) 0
    S.initChainingKey S.initChainingKey
  have hres := (hms trivial).2 ⟨fun _ => ⟨hst0, rfl⟩, fun _ => rfl⟩
    fun i hi s₁ c₁ s₂ c₂ _ ⟨h1, h2⟩ => by
      simp only [Nat.zero_add] at h1 h2 ⊢
      refine ⟨fun hle => ?_, fun hgt => ?_⟩
      · obtain ⟨rfl, rfl⟩ := h1 (by omega)
        simp only [overrideHandler, List.length_nil, Nat.not_lt_zero, and_false, ↓reduceIte,
          Nat.ne_of_lt (by omega : i < k)]
        simpa [HandshakePattern.mixSchedule] using hpre i (by omega) hi s₁
      · by_cases heq : i = k
        · obtain ⟨rfl, _⟩ := h1 (by omega)
          simp [heq]
        · simp [Nat.ne_of_gt (by omega : k < i), h2 (by omega)]
  by_cases hle : (S.evalMessagesBy p.isPSK inp₁ k (S.overrideHandler inp₁ k []) p.messages
      (S.initPreMessagesState p inp₁) 0 S.initChainingKey).2.2.1 ≤ k
  · exact (hres.2.1.1 hle).2
  · exact hres.2.1.2 (by omega)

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
  let capReal := (S.evalPatternWith p inp k k []).2.2
  obtain ⟨htr, ha, hck, _⟩ := S.evalPatternBy_symAgree p rfl rfl rfl rfl k k
    (S.overrideHandler inp k []) (S.overrideHandler inp k [S.realMixTriple inp evK capReal])
    (fun idx cap => idx ≤ k ∨ cap = capReal) (fun _ a c₁ b c₂ => a = b ∧ c₁ = c₂)
    (fun idx st cap hg => by
      rcases hg with hle | hcap
      · exact Or.inl (by omega)
      · by_cases hlt' : idx ≤ k
        · exact Or.inl hlt'
        · exact Or.inr (by simpa [Nat.ne_of_gt (by omega : k < idx)] using hcap))
    ⟨rfl, rfl⟩
    (fun i _ s₁ c₁ s₂ c₂ hg ha ⟨hck, hcap⟩ => by
      rw [ha.eq_of_ck hck, hcap]
      have hst : S.overrideHandler inp k [] i p.mixSchedule[i] s₂ =
          S.overrideHandler inp k [S.realMixTriple inp evK capReal] i p.mixSchedule[i] s₂ := by
        by_cases hi : i = k
        · subst hi
          have hckEq : s₂.core.chainingKey = capReal := by
            rcases hg with hle | hcap'
            · omega
            · simpa only [↓reduceIte, ha.eq_of_ck hck] using hcap'
          simp only [overrideHandler, le_rfl, Nat.sub_self, List.length_singleton,
            List.length_nil, Nat.zero_lt_one, Nat.not_lt_zero, and_self, and_false, ↓reduceIte,
            List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, evK, ← hckEq,
            applyOverride_realMixTriple]
        · have hnot : ¬ (k ≤ i ∧ i - k < 1) := by omega
          simp only [overrideHandler, List.length_singleton, List.length_nil, Nat.not_lt_zero,
            and_false, ↓reduceIte, hnot]
      rw [hst]
      exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩)
    (Or.inr rfl)
  exact ⟨htr, ha.eq_of_ck hck⟩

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
  let inp := HandshakeDHInputs.ofScalars S.g keys
  let recv := receiverKS sender ksI ksR
  let st' := (S.evalTokenBy isPSK sender inp 0 (S.overrideHandler inp 0 [])
    ⟨st, 0, S.initChainingKey, []⟩ t).sym
  cases t with
  | e =>
    let ePub := match sender with | .initiator => keys.eI • S.g | .responder => keys.eR • S.g
    cases sender <;> (
      simp only [HandshakePattern.stepTokenAvailability] at hav
      split_ifs at hav
      obtain rfl := Option.some.inj hav
      refine ⟨[.ephemeral ePub], st', { recv with rePub := some ePub },
        by cases isPSK <;> simp [writeToken, senderKS, heI, heR, st', evalTokenBy, evalMixStepBy,
          overrideHandler, applyMixEvent, inp, HandshakeDHInputs.ofScalars,
          HandshakeDHInputs.mixGroupInput, ePub],
        fun _ => by cases isPSK <;> simp [readToken, recv, receiverKS, st', evalTokenBy,
          evalMixStepBy, overrideHandler, applyMixEvent, inp, HandshakeDHInputs.ofScalars,
          HandshakeDHInputs.mixGroupInput, ePub],
        ⟨rfl, hsI, heI, hsR, heR, ?_, ?_, hiS, hrS⟩, fun _ _ _ => by
          cases isPSK <;> simp [st', evalTokenBy, evalMixStepBy, overrideHandler, ePub, inp,
            HandshakeDHInputs.ofScalars]⟩ <;>
        first | exact fun _ => rfl | exact hiE | exact hrE)
  | s =>
    let sPub := match sender with | .initiator => keys.sI • S.g | .responder => keys.sR • S.g
    cases sender <;> (
      simp only [HandshakePattern.stepTokenAvailability] at hav
      split_ifs at hav
      obtain rfl := Option.some.inj hav
      refine ⟨[(S.encryptAndHashStatic st sPub).1], (S.encryptAndHashStatic st sPub).2,
        { recv with rsPub := some sPub },
        by simp [writeToken, senderKS, hsI, hsR, sPub],
        fun _ => by simp [readToken, recv, receiverKS,
          S.decryptAndHashStatic_encryptAndHashStatic hS, sPub],
        ⟨rfl, hsI, heI, hsR, heR, hiE, hrE, ?_, ?_⟩,
        fun _ _ _ => by simp [evalTokenBy, HandshakeDHInputs.ofScalars, sPub]⟩ <;>
        first | exact fun _ => rfl | exact hiS | exact hrS)
  | ee | es | se | ss =>
    cases sender <;> (
      simp only [HandshakePattern.stepTokenAvailability, Bool.and_eq_true] at hav
      split_ifs at hav with h1
      obtain rfl := Option.some.inj hav
      exact ⟨[], st', recv,
        by simp [writeToken, senderKS, hsI, heI, hsR, heR, hiE, hrE, hiS, hrS, h1, st',
          evalTokenBy, evalMixStepBy, overrideHandler, applyMixEvent, inp,
          HandshakeDHInputs.ofScalars, HandshakeDHInputs.mixGroupInput, smul_smul, mul_comm],
        fun _ => by simp [readToken, recv, receiverKS, hsI, heI, hsR, heR, hiE, hrE, hiS, hrS, h1,
          st', evalTokenBy, evalMixStepBy, overrideHandler, applyMixEvent, inp,
          HandshakeDHInputs.ofScalars, HandshakeDHInputs.mixGroupInput, smul_smul, mul_comm],
        ⟨rfl, hsI, heI, hsR, heR, hiE, hrE, hiS, hrS⟩,
        fun _ _ _ => by simp [st', evalTokenBy, evalMixStepBy, overrideHandler, inp]⟩)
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
    exact ⟨[], st, receiverKS sender ksI ksR, rfl, fun _ => rfl, by cases sender <;> exact hsync,
      fun _ _ _ => ⟨rfl, rfl⟩⟩
  | cons t ts ih =>
    simp only [List.foldlM_cons] at hav
    cases hav₁ : HandshakePattern.stepTokenAvailability isPSK sender av t with
    | none => simp [hav₁] at hav
    | some av₁ =>
      simp only [hav₁, Option.bind_eq_bind, Option.bind_some] at hav
      obtain ⟨w₁, st₁, ksRecv₁, hw₁, hr₁, hsync₁, hev₁⟩ :=
        S.token_sync_step hS isPSK sender keys av av₁ ksI ksR st t hsync hav₁
      obtain ⟨w₂, st₂, ksRecv₂, hw₂, hr₂, hsync₂, hev₂⟩ := ih av₁ _ _ st₁ hsync₁ hav
      let inp := HandshakeDHInputs.ofScalars S.g keys
      have hstep : ∀ idx cap wr,
          let acc' := (t :: ts).foldl (S.evalTokenBy isPSK sender inp 0
            (S.overrideHandler inp 0 [])) ⟨st, idx, cap, wr⟩
          acc'.sym = st₂ ∧ acc'.wireRev = (w₁ ++ w₂).reverse ++ wr := by
        intro idx cap wr
        obtain ⟨hs1, hw1⟩ := hev₁ idx cap wr
        let a₁ := S.evalTokenBy isPSK sender inp 0 (S.overrideHandler inp 0 [])
          ⟨st, idx, cap, wr⟩ t
        obtain ⟨hs2, hw2⟩ := hev₂ a₁.mixIdx a₁.capturedCK (w₁.reverse ++ wr)
        have ha₁ : (⟨st₁, a₁.mixIdx, a₁.capturedCK, w₁.reverse ++ wr⟩ : EvalAcc G K D CTStatic) =
            a₁ := by rw [← hs1, ← hw1]
        simp only [List.foldl_cons]
        rw [ha₁] at hs2 hw2
        exact ⟨hs2, by simpa only [List.reverse_append, List.append_assoc] using hw2⟩
      cases sender <;>
        simp only [setReceiverKS, senderKS, receiverKS] at hw₁ hr₁ hw₂ hr₂ hsync₂ ⊢ <;>
        exact ⟨w₁ ++ w₂, st₂, ksRecv₂, by simp [writeTokens, hw₁, hw₂],
          fun rest => by simp [readTokens, List.append_assoc, hr₁, hr₂], hsync₂, hstep⟩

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
  dsimp only
  induction ms generalizing av ksI ksR st with
  | nil =>
    obtain rfl := Option.some.inj hav
    exact fun _ _ => ⟨ksI, ksR, rfl, hsync⟩
  | cons m ms ih =>
    simp only [List.foldlM_cons] at hav
    cases hav₁ : HandshakePattern.stepMessageAvailability isPSK m av with
    | none => simp [hav₁] at hav
    | some av₁ =>
      simp only [hav₁, Option.bind_eq_bind, Option.bind_some] at hav
      intro idx cap
      obtain ⟨wt, st₁, ksRecv₁, hw, hr, hsync₁, hev⟩ :=
        S.tokens_sync_step hS isPSK m.sender keys m.tokens av av₁ ksI ksR st hsync hav₁
      obtain ⟨hsym1, hwire1⟩ := hev idx cap []
      obtain ⟨ksIf, ksRf, hrec, hsyncF⟩ :=
        ih av₁ _ _ (S.encryptAndHashPayload st₁).2 ⟨rfl, hsync₁.2⟩ hav _ _
      have hr0 : S.readTokens isPSK m.sender keys.psk (receiverKS m.sender ksI ksR) st wt
          m.tokens = some ([], ksRecv₁, st₁) := by simpa using hr []
      simp only [evalMessagesBy, evalMessageBy, hsym1, hwire1, List.append_nil,
        List.reverse_reverse]
      refine ⟨ksIf, ksRf, ?_, hsyncF⟩
      cases hrole : m.sender <;>
        simp only [hrole, setReceiverKS, senderKS, receiverKS] at hw hr0 hrec ⊢ <;>
        simp only [runMessages, hrole, writeMessage, readMessage, hw, hr0, Option.bind_some,
          Option.map_some, List.isEmpty_nil, ↓reduceIte,
          S.decryptAndHashPayload_encryptAndHashPayload hE, hrec]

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
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
      · intro h
        simp only [HandshakePattern.initAvailability] at h
        simp only [ksI₀, ksR₀, inp, HandshakeDHInputs.ofScalars, h, ↓reduceIte]
  obtain ⟨ksIf, ksRf, hrun, _⟩ :=
    S.runMessages_eq_evalMessages hS hE p.isPSK keys p.messages p.initAvailability avF
      ksI₀ ksR₀ st₀ hsync0 havF 0 S.initChainingKey
  simp only [evalPattern, evalPatternWith, evalPatternBy, runPattern]
  dsimp only [ksI₀, ksR₀, st₀, inp] at hrun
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
