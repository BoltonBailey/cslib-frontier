/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.Core
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Beaver–Haber erasing adaptive DH-OTP channel: real/mid hybrid machine

Internal helper module for `UCAdaptiveOTPChannel.ErasingDDH`.
Defines `bhFinishArgs`, `BHMidState`, and the parameterized closed hybrid machine `bhMidMachine`
(`useRand = false` tracks the real execution with ghost flags `earlyCorrupt` and
`bothHonestAtSend`; `useRand = true` replaces the shared key by an independent uniform `z • g` iff
both parties remain honest at sender encryption), and proves `eval_bhReal_eq_bhMid_false` with zero
statistical slack via `Machine.runFrom_intertwine`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.bhFinishArgs`: shared sender-finalization guard returning `(a, m, B)`
  once `!senderSent`, `senderExp`, `pendingMsg`, `deliveredB`, and decodings are available.
* `Cslib.Crypto.Protocols.UC.BHMidState`, `Cslib.Crypto.Protocols.UC.bhMidInit`,
  `Cslib.Crypto.Protocols.UC.bhMidFinishSender`, `Cslib.Crypto.Protocols.UC.bhMidHandle`,
  `Cslib.Crypto.Protocols.UC.bhMidMachine`: real/mid hybrid machine with ghost flags.

## Main results

* `Cslib.Crypto.Protocols.UC.bhStep_preserves_corrupted`: protocol step functions preserve
  `corrupted`.
* `Cslib.Crypto.Protocols.UC.eval_bhReal_eq_bhMid_false`: exact equivalence between the real
  execution and `bhMidMachine false`.
* `Cslib.Crypto.Protocols.UC.mem_support_bhMidHandle_inl_p0`,
  `Cslib.Crypto.Protocols.UC.bhMidHandle_inl_p0_bind`: support and program-level bind equations for
  honest sender activations of `bhMidHandle`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability
open Machine (closeEval closeEval_pure closeEval_bind closeEval_map closeEval_sample
  mem_support_closeEval_pure)

/-- Extracted `(a, m, B)` tuple when sender `0` is unfinalized (`!s.senderSent`), holds
`senderExp = some a`, `pendingMsg = some wM`, and `deliveredB = some wB`, and both words decode.
-/
@[expose] def bhFinishArgs (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (s : BHState) :
    Option (ℕ × F.Carrier desc × F.Carrier desc) :=
  if !s.senderSent then
    match s.senderExp, s.pendingMsg, s.deliveredB with
    | some a, some wM, some wB =>
      match F.decode desc wM, F.decode desc wB with
      | some m, some bElem => some (a, m, bElem)
      | _, _ => none
    | _, _, _ => none
  else none

/-- When `bhFinishArgs F desc s = some (a, m, bElem)`, record the underlying guard components. -/
theorem bhFinishArgs_some_props (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    {s : BHState} {a : ℕ} {m bElem : F.Carrier desc}
    (h : bhFinishArgs F desc s = some (a, m, bElem)) :
    s.senderSent = false ∧ ∃ wM wB, s.senderExp = some a ∧ s.pendingMsg = some wM ∧
      s.deliveredB = some wB ∧ F.decode desc wM = some m ∧ F.decode desc wB = some bElem := by
  dsimp only [bhFinishArgs] at h
  cases hs : s.senderSent
  · simp only [hs, Bool.not_false, ↓reduceIte] at h
    rcases h1 : s.senderExp with _ | a' <;> rcases h2 : s.pendingMsg with _ | wM <;>
      rcases h3 : s.deliveredB with _ | wB <;> simp only [h1, h2, h3] at h <;> try cases h
    cases h4 : F.decode desc wM <;> cases h5 : F.decode desc wB <;> simp_all
  · simp [hs] at h

/-- When `bhFinishArgs F desc s = none`, `bhFinishSender F desc s = s`. -/
private theorem bhFinishSender_eq_none (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    {s : BHState} (h : bhFinishArgs F desc s = none) :
    bhFinishSender F desc s = s := by
  dsimp only [bhFinishArgs] at h
  dsimp only [bhFinishSender]
  cases hs : s.senderSent
  · simp only [hs, Bool.not_false, ↓reduceIte] at h ⊢
    rcases h1 : s.senderExp with _ | a <;> rcases h2 : s.pendingMsg with _ | wM <;>
      rcases h3 : s.deliveredB with _ | wB <;> simp only [h1, h2, h3] at h ⊢
    cases h4 : F.decode desc wM <;> cases h5 : F.decode desc wB <;> simp_all
  · simp

/-- When `bhFinishArgs F desc s = some (a, m, bElem)`, `bhFinishSender` emits `m + a • bElem`. -/
theorem bhFinishSender_eq_some (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    {s : BHState} {a : ℕ} {m bElem : F.Carrier desc}
    (h : bhFinishArgs F desc s = some (a, m, bElem)) :
    bhFinishSender F desc s =
      { s with
        senderExp := none
        pendingMsg := none
        senderSent := true
        pubC := some (F.encode desc (m + (a : ZMod (F.order desc)) • bElem)) } := by
  obtain ⟨hs, wM, wB, hE, hM, hB, hdm, hdb⟩ := bhFinishArgs_some_props F desc h
  simp [bhFinishSender, hs, hE, hM, hB, hdm, hdb]

/-- State of `bhMidMachine`: `BHState` plus ghost flags `earlyCorrupt` and `bothHonestAtSend`. -/
structure BHMidState : Type where
  /-- Inner protocol state. -/
  inner : BHState := {}
  /-- Whether any party was corrupted initially or before `bothHonestAtSend` became `true`. -/
  earlyCorrupt : Bool := false
  /-- Whether sender `0` emitted ciphertext `c` while both `0` and `1` were still honest. -/
  bothHonestAtSend : Bool := false
  deriving DecidableEq

/-- Initial `BHMidState` for initial corruption set `C₀`. -/
@[expose] def bhMidInit (C₀ : Finset (Fin 2)) : BHMidState :=
  { inner := { corrupted := C₀ }, earlyCorrupt := decide (C₀ ≠ ∅), bothHonestAtSend := false }

/-- Sender finishing step of `bhMidMachine`: when `useRand = true` and both parties are honest,
draws uniform `z ← Fin.val <$> ProbComp.unifFin (q - 1)`, sets `K = z • g`, computes `c = m + K`,
and overwrites `recvKey`. -/
@[expose] def bhMidFinishSender (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (st : BHMidState) : ProbOracleComp OracleSpec.empty BHMidState :=
  let s := st.inner
  match bhFinishArgs F desc s with
  | none => pure st
  | some (a, m, bElem) =>
    if (0 : Fin 2) ∉ s.corrupted ∧ (1 : Fin 2) ∉ s.corrupted then
      if useRand then do
        let z ← ProbOracleComp.sample (Fin.val <$> ProbComp.unifFin (F.order desc - 1))
        let kElem : F.Carrier desc := (z : ZMod (F.order desc)) • F.generator desc
        pure { st with
          inner := { s with senderExp := none, pendingMsg := none,
                            senderSent := true, pubC := some (F.encode desc (m + kElem)),
                            recvKey := some (F.encode desc kElem) }
          bothHonestAtSend := true }
      else
        let kElem : F.Carrier desc := (a : ZMod (F.order desc)) • bElem
        pure { st with
          inner := { s with senderExp := none, pendingMsg := none,
                            senderSent := true, pubC := some (F.encode desc (m + kElem)) }
          bothHonestAtSend := true }
    else pure { st with inner := bhFinishSender F desc s }

/-- One activation of `bhMidMachine`. -/
@[expose] def bhMidHandle (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (useRand : Bool) :
    (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ) →
      StateT BHMidState (ProbOracleComp OracleSpec.empty) (BHDummySpec q)
  | .inl (.party i x), st =>
    if i ∈ st.inner.corrupted then pure (none, st)
    else if i = 0 then
      match x with
      | .send w =>
        if st.inner.pendingMsg.isNone && !st.inner.senderSent && F.isElem (desc, w) then do
          let a ← ProbOracleComp.sample (Fin.val <$> ProbComp.unifFin (F.order desc - 1))
          let wA := F.encode desc ((a : ZMod (F.order desc)) • F.generator desc)
          let s₁ : BHState :=
            { st.inner with pubA := some wA, senderExp := some a, pendingMsg := some w,
                            honestSubmitted := true }
          let st₂ ← bhMidFinishSender F desc useRand { st with inner := s₁ }
          pure (none, st₂)
        else do
          let st₂ ← bhMidFinishSender F desc useRand st
          pure (none, st₂)
      | .recv => do
        let st₂ ← bhMidFinishSender F desc useRand st
        pure (none, st₂)
    else do
      let p ← bhRecvStep F desc st.inner
      pure (p.1, { st with inner := p.2 })
  | .inl .status, st => pure (st.inner.corrupted, st)
  | .inr (.party i x), st =>
    if i ∈ st.inner.corrupted then do
      let p ← if i = 0 then bhSenderStep F desc x st.inner else bhRecvStep F desc st.inner
      pure (.party p.1, { st with inner := p.2 })
    else pure (.party none, st)
  | .inr (.corrupt i), st =>
    let inner' := if i ∈ st.inner.corrupted then st.inner
      else { st.inner with corrupted := insert i st.inner.corrupted }
    let early' := st.earlyCorrupt || !st.bothHonestAtSend
    pure (.corrupt (some { current := bhViewOf i inner', history := none }),
      { st with inner := inner', earlyCorrupt := early' })
  | .inr (.net nq), st => do
    let p ← bhNetStep F desc nq st.inner
    pure (.net p.1, { st with inner := p.2 })

/-- Closed real (`useRand = false`) and mid (`useRand = true`) hybrid machines over `BHDummySpec`.
-/
@[expose] def bhMidMachine (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C₀ : Finset (Fin 2)) (useRand : Bool) : Machine OracleSpec.empty BHDummySpec where
  State := BHMidState
  init := pure (bhMidInit C₀)
  handle := bhMidHandle F desc useRand

private theorem bhMidFinishSender_false_eq (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (st : BHMidState) :
    ∃ b', bhMidFinishSender F desc false st =
      pure { st with inner := bhFinishSender F desc st.inner, bothHonestAtSend := b' } := by
  cases h : bhFinishArgs F desc st.inner with
  | none =>
    simp only [bhMidFinishSender, h, bhFinishSender_eq_none F desc h]
    exact ⟨st.bothHonestAtSend, rfl⟩
  | some p =>
    rcases p with ⟨_, _, _⟩
    by_cases hc : (0 : Fin 2) ∉ st.inner.corrupted ∧ (1 : Fin 2) ∉ st.inner.corrupted
    · exact ⟨true, by simp [bhMidFinishSender, h, hc, bhFinishSender_eq_some F desc h]⟩
    · exact ⟨st.bothHonestAtSend, by simp [bhMidFinishSender, h, hc]⟩

private theorem bhFinishSender_corrupted (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (s : BHState) : (bhFinishSender F desc s).corrupted = s.corrupted := by
  cases h : bhFinishArgs F desc s with
  | none => simp only [bhFinishSender_eq_none F desc h]
  | some _ => simp only [bhFinishSender_eq_some F desc h]

private theorem bhRecvDerive_bind_corrupted {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (a : F.Carrier desc) (s : BHState)
    (k₁ k₂ : BHState → ProbOracleComp OracleSpec.empty β)
    (hk : ∀ s', s'.corrupted = s.corrupted → k₁ s' = k₂ s') :
    (bhRecvDerive F desc a s >>= k₁) = (bhRecvDerive F desc a s >>= k₂) := by
  uc_norm [bhRecvDerive]
  exact bind_congr fun _ => hk _ rfl

private theorem bhStep_bind_corrupted (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) :
    (∀ {β : Type} (x : SmtInput) (s : BHState)
      (k₁ k₂ : Option (List Bool) × BHState → ProbOracleComp OracleSpec.empty β),
      (∀ p, p.2.corrupted = s.corrupted → k₁ p = k₂ p) →
      (bhSenderStep F desc x s >>= k₁) = (bhSenderStep F desc x s >>= k₂)) ∧
    (∀ {β : Type} (s : BHState)
      (k₁ k₂ : Option (List Bool) × BHState → ProbOracleComp OracleSpec.empty β),
      (∀ p, p.2.corrupted = s.corrupted → k₁ p = k₂ p) →
      (bhRecvStep F desc s >>= k₁) = (bhRecvStep F desc s >>= k₂)) ∧
    (∀ {β : Type} (q : BHNetQ) (s : BHState)
      (k₁ k₂ : BHNetR × BHState → ProbOracleComp OracleSpec.empty β),
      (∀ p, p.2.corrupted = s.corrupted → k₁ p = k₂ p) →
      (bhNetStep F desc q s >>= k₁) = (bhNetStep F desc q s >>= k₂)) := by
  refine ⟨fun x s k₁ k₂ hk => ?_, fun s k₁ k₂ hk => ?_, fun q s k₁ k₂ hk => ?_⟩
  · cases x with
    | recv => simpa [bhSenderStep] using hk _ (bhFinishSender_corrupted F desc s)
    | send w =>
      dsimp only [bhSenderStep]
      by_cases hc : (s.pendingMsg.isNone && !s.senderSent && F.isElem (desc, w)) = true
      · uc_norm [hc, ↓reduceIte]
        exact bind_congr fun _ => hk _ (bhFinishSender_corrupted F desc _)
      · uc_norm [hc, Bool.false_eq_true, ↓reduceIte]
        exact hk _ (bhFinishSender_corrupted F desc s)
  · dsimp only [bhRecvStep]
    split_ifs
    · cases s.deliveredA.bind (F.decode desc) with
      | none => simpa using hk _ rfl
      | some aElem =>
        simp only [bind_assoc]
        exact bhRecvDerive_bind_corrupted F desc aElem { s with recvActive := true } _ _
          fun _ hs₂ => by simpa using hk _ hs₂
    · simpa using hk _ rfl
  · cases q with
    | leakA | leakB | leakC => simpa [bhNetStep] using hk _ rfl
    | deliverB w =>
      simpa [bhNetStep] using hk _ (by
        dsimp only [bhDeliverB]
        split_ifs <;> rfl)
    | deliverC w =>
      simpa [bhNetStep] using hk _ (by
        dsimp only [bhDeliverC]
        split_ifs <;> try rfl
        cases s.recvKey.bind (F.decode desc) <;> cases F.decode desc w <;> rfl)
    | deliverA w =>
      dsimp only [bhNetStep, bhDeliverA]
      by_cases h1 : (s.deliveredA.isNone &&
          (decide (s.pubA = some w) ||
            (s.pubA.isNone && decide ((0 : Fin 2) ∈ s.corrupted)))) = true
      · simp only [h1, ↓reduceIte]
        cases F.decode desc w with
        | none => simpa using hk _ rfl
        | some aElem =>
          dsimp only
          split_ifs
          · simp only [bind_assoc]
            exact bhRecvDerive_bind_corrupted F desc aElem { s with deliveredA := some w } _ _
              fun _ hs₂ => by simpa using hk _ hs₂
          · simpa using hk _ rfl
      · simpa [h1] using hk _ rfl

private theorem support_of_bind_eq {α : Type} (prog : ProbOracleComp OracleSpec.empty α)
    (P : α → Prop) [DecidablePred P]
    (h : (prog >>= fun a => pure (decide (P a))) = (prog >>= fun _ => pure true))
    {a : α} (ha : a ∈ (closeEval prog).support) : P a := by
  have h1 : (closeEval prog).bind (fun a => PMF.pure (decide (P a))) = PMF.pure true := by
    simpa only [closeEval_bind, closeEval_pure, PMF.bind_const] using congrArg closeEval h
  have hmem : decide (P a) ∈ (PMF.pure true).support := by
    rw [← h1, PMF.mem_support_bind_iff]
    exact ⟨a, ha, by simp⟩
  supp_cases hmem
  exact of_decide_eq_true (by assumption)

/-- Protocol step helpers (`bhSenderStep`, `bhRecvStep`, `bhNetStep`) preserve `corrupted`. -/
theorem bhStep_preserves_corrupted (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) :
    (∀ x s p, p ∈ (closeEval (bhSenderStep F desc x s)).support → p.2.corrupted = s.corrupted) ∧
    (∀ s p, p ∈ (closeEval (bhRecvStep F desc s)).support → p.2.corrupted = s.corrupted) ∧
    (∀ q s p, p ∈ (closeEval (bhNetStep F desc q s)).support → p.2.corrupted = s.corrupted) := by
  have hb := bhStep_bind_corrupted F desc
  refine ⟨fun x s p hp => support_of_bind_eq _ (fun q => q.2.corrupted = s.corrupted)
      (hb.1 x s _ _ fun _ h => by simp [h]) hp,
    fun s p hp => support_of_bind_eq _ (fun q => q.2.corrupted = s.corrupted)
      (hb.2.1 s _ _ fun _ h => by simp [h]) hp,
    fun q s p hp => support_of_bind_eq _ (fun r => r.2.corrupted = s.corrupted)
      (hb.2.2 q s _ _ fun _ h => by simp [h]) hp⟩

private abbrev BHRel (rs : AdaptiveRouterState BHState BHView 2) (st : BHMidState) : Prop :=
  rs.inner = st.inner ∧ rs.corrupted = st.inner.corrupted

private theorem real_mid_step_pure {α β : Type}
    {p₁ : ProbOracleComp OracleSpec.empty (α × AdaptiveRouterState BHState BHView 2)}
    {p₂ : ProbOracleComp OracleSpec.empty (α × BHMidState)}
    {r : α} {s₁ : AdaptiveRouterState BHState BHView 2} {s₂ : BHMidState}
    {k₁ : α × AdaptiveRouterState BHState BHView 2 → ProbOracleComp OracleSpec.empty β}
    {k₂ : α × BHMidState → ProbOracleComp OracleSpec.empty β}
    (h1 : p₁ = pure (r, s₁)) (h2 : p₂ = pure (r, s₂)) (hR : BHRel s₁ s₂)
    (hkeq : ∀ r s₁ s₂, BHRel s₁ s₂ → k₁ (r, s₁) = k₂ (r, s₂)) :
    (p₁ >>= k₁) = (p₂ >>= k₂) := by
  rw [h1, h2, pure_bind, pure_bind]
  exact hkeq r s₁ s₂ hR

private theorem real_mid_step_party0 {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C₀ : Finset (Fin 2)) (x : SmtInput)
    (rs : AdaptiveRouterState BHState BHView 2) (st : BHMidState)
    (hR : BHRel rs st) (hi : (0 : Fin 2) ∉ st.inner.corrupted)
    (k₁ : BHDummySpec (.inl (.party 0 x)) × AdaptiveRouterState BHState BHView 2 →
      ProbOracleComp OracleSpec.empty β)
    (k₂ : BHDummySpec (.inl (.party 0 x)) × BHMidState → ProbOracleComp OracleSpec.empty β)
    (hkeq : ∀ r s₁ s₂, BHRel s₁ s₂ → k₁ (r, s₁) = k₂ (r, s₂)) :
    let R := adaptiveRouter .adaptive (bhOTPChannel F d) κ C₀
    let M := bhMidMachine F (d κ) C₀ false
    ((R.handle (.inl (.party 0 x))).run rs >>= k₁) =
      ((M.handle (.inl (.party 0 x))).run st >>= k₂) := by
  intro R M
  dsimp only [BHDummySpec, adaptiveProtocolSpec, adaptivePartySpec, OracleSpec.sum] at k₁ k₂ hkeq
  have hiR : (0 : Fin 2) ∉ rs.corrupted := hR.2.symm ▸ hi
  have h1 : (R.handle (.inl (.party 0 x))).run rs =
      bhSenderStep F (d κ) x st.inner >>= fun p =>
        pure (p.1, (bhOTPChannel F d).recordSnapshot κ p.2 rs.corrupted rs.trace) := by
    dsimp only [R, adaptiveRouter, StateT.run]
    simp only [hiR, ↓reduceIte, hR.1]
    rfl
  refine (congrArg (· >>= k₁) h1).trans ?_
  have hfin (t : BHMidState) (ht : rs.corrupted = t.inner.corrupted) :
      ((pure (none, bhFinishSender F (d κ) t.inner) >>= fun p =>
          pure (p.1, (bhOTPChannel F d).recordSnapshot κ p.2 rs.corrupted rs.trace)) >>= k₁) =
        ((bhMidFinishSender F (d κ) false t >>= fun st₂ => pure (none, st₂)) >>= k₂) := by
    obtain ⟨b', hb'⟩ := bhMidFinishSender_false_eq F (d κ) t
    uc_norm [bhOTPChannel, BHDummySpec, adaptiveProtocolSpec, adaptivePartySpec,
      OracleSpec.sum, hb']
    exact hkeq none _ _ ⟨rfl, ht.trans (bhFinishSender_corrupted F (d κ) t.inner).symm⟩
  cases x with
  | recv =>
    have h2 : (M.handle (.inl (.party 0 .recv))).run st =
        bhMidFinishSender F (d κ) false st >>= fun st₂ => pure (none, st₂) := by
      simp only [M, bhMidMachine, bhMidHandle, StateT.run, hi, ↓reduceIte]
      rfl
    exact (hfin st hR.2).trans (congrArg (· >>= k₂) h2).symm
  | send w =>
    by_cases hc : (st.inner.pendingMsg.isNone && !st.inner.senderSent && F.isElem (d κ, w)) = true
    · let stOf (a : ℕ) : BHMidState := { st with inner := { st.inner with
        pubA := some (F.encode (d κ) ((a : ZMod (F.order (d κ))) • F.generator (d κ))),
        senderExp := some a, pendingMsg := some w, honestSubmitted := true } }
      have h2 : (M.handle (.inl (.party 0 (.send w)))).run st =
          ProbOracleComp.sample (Fin.val <$> ProbComp.unifFin (F.order (d κ) - 1)) >>= fun a =>
            bhMidFinishSender F (d κ) false (stOf a) >>= fun st₂ => pure (none, st₂) := by
        simp only [M, bhMidMachine, bhMidHandle, StateT.run, hi, hc, ↓reduceIte]
        rfl
      refine Eq.trans ?_ (congrArg (· >>= k₂) h2).symm
      dsimp only [bhSenderStep, bhOTPChannel]
      simp only [hc, ↓reduceIte, hi, not_false_eq_true, decide_true, Bool.or_true, bind_assoc]
      exact bind_congr fun a => by
        simpa only [bhSenderStep, bhOTPChannel, bind_assoc] using hfin (stOf a) hR.2
    · have h2 : (M.handle (.inl (.party 0 (.send w)))).run st =
          bhMidFinishSender F (d κ) false st >>= fun st₂ => pure (none, st₂) := by
        simp only [M, bhMidMachine, bhMidHandle, StateT.run, hi, hc, Bool.false_eq_true, ↓reduceIte]
        rfl
      refine Eq.trans ?_ (congrArg (· >>= k₂) h2).symm
      dsimp only [bhSenderStep]
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact hfin st hR.2

private theorem real_mid_step_corrupt {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C₀ : Finset (Fin 2)) (i : Fin 2)
    (rs : AdaptiveRouterState BHState BHView 2) (st : BHMidState) (hR : BHRel rs st)
    (k₁ : BHDummySpec (.inr (.corrupt i)) × AdaptiveRouterState BHState BHView 2 →
      ProbOracleComp OracleSpec.empty β)
    (k₂ : BHDummySpec (.inr (.corrupt i)) × BHMidState → ProbOracleComp OracleSpec.empty β)
    (hkeq : ∀ r s₁ s₂, BHRel s₁ s₂ → k₁ (r, s₁) = k₂ (r, s₂)) :
    let R := adaptiveRouter .adaptive (bhOTPChannel F d) κ C₀
    let M := bhMidMachine F (d κ) C₀ false
    ((R.handle (.inr (.corrupt i))).run rs >>= k₁) =
      ((M.handle (.inr (.corrupt i))).run st >>= k₂) := by
  intro R M
  by_cases hi : i ∈ st.inner.corrupted
  · have hiR : i ∈ rs.corrupted := hR.2.symm ▸ hi
    exact real_mid_step_pure
      (r := AdaptiveNetR.corrupt (some { current := bhViewOf i st.inner, history := none }))
      (s₂ := { st with earlyCorrupt := st.earlyCorrupt || !st.bothHonestAtSend })
      (by simp [R, adaptiveRouter, AdaptiveProtocol.corruptionReport, bhOTPChannel, StateT.run,
        hiR, hR.1])
      (by simp [M, bhMidMachine, bhMidHandle, StateT.run, hi]) hR hkeq
  · have hiR : i ∉ rs.corrupted := hR.2.symm ▸ hi
    let inn' := { st.inner with corrupted := insert i st.inner.corrupted }
    exact real_mid_step_pure
      (r := AdaptiveNetR.corrupt (some { current := bhViewOf i inn', history := none }))
      (s₁ := AdaptiveRouterState.mk inn' (insert i rs.corrupted) rs.trace)
      (s₂ := { st with inner := inn', earlyCorrupt := st.earlyCorrupt || !st.bothHonestAtSend })
      (by simp [R, adaptiveRouter, AdaptiveProtocol.corruptionReport, bhOTPChannel, StateT.run,
        hiR, hR.1, inn'])
      (by simp [M, bhMidMachine, bhMidHandle, StateT.run, hi, inn'])
      ⟨rfl, congrArg (insert i) hR.2⟩ hkeq

private theorem real_mid_step_lift {α γ β : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (rs : AdaptiveRouterState BHState BHView 2) (st : BHMidState)
    (hR : BHRel rs st) (prog : ProbOracleComp OracleSpec.empty (α × BHState)) (wrap : α → γ)
    (hbind : ∀ (f₁ f₂ : α × BHState → ProbOracleComp OracleSpec.empty β),
      (∀ p, p.2.corrupted = st.inner.corrupted → f₁ p = f₂ p) → (prog >>= f₁) = (prog >>= f₂))
    (k₁ : γ × AdaptiveRouterState BHState BHView 2 → ProbOracleComp OracleSpec.empty β)
    (k₂ : γ × BHMidState → ProbOracleComp OracleSpec.empty β)
    (hkeq : ∀ r s₁ s₂, BHRel s₁ s₂ → k₁ (r, s₁) = k₂ (r, s₂)) :
    ((prog >>= fun p =>
        pure (wrap p.1, (bhOTPChannel F d).recordSnapshot κ p.2 rs.corrupted rs.trace)) >>= k₁) =
      ((prog >>= fun p => pure (wrap p.1, { st with inner := p.2 })) >>= k₂) := by
  uc_norm [bhOTPChannel]
  exact hbind _ _ fun p hp => hkeq (wrap p.1) _ { st with inner := p.2 } ⟨rfl, hR.2.trans hp.symm⟩

private theorem real_mid_step_inr_party {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (κ : ℕ) (C₀ : Finset (Fin 2)) (i : Fin 2) (x : SmtInput)
    (rs : AdaptiveRouterState BHState BHView 2) (st : BHMidState) (hR : BHRel rs st)
    (k₁ : BHDummySpec (.inr (.party i x)) × AdaptiveRouterState BHState BHView 2 →
      ProbOracleComp OracleSpec.empty β)
    (k₂ : BHDummySpec (.inr (.party i x)) × BHMidState → ProbOracleComp OracleSpec.empty β)
    (hkeq : ∀ r s₁ s₂, BHRel s₁ s₂ → k₁ (r, s₁) = k₂ (r, s₂)) :
    let R := adaptiveRouter .adaptive (bhOTPChannel F d) κ C₀
    let M := bhMidMachine F (d κ) C₀ false
    ((R.handle (.inr (.party i x))).run rs >>= k₁) =
      ((M.handle (.inr (.party i x))).run st >>= k₂) := by
  intro R M
  have hbc := bhStep_bind_corrupted F (d κ)
  by_cases hi : i ∈ st.inner.corrupted
  · have hiR : i ∈ rs.corrupted := hR.2.symm ▸ hi
    let sp := if i = 0 then bhSenderStep F (d κ) x st.inner else bhRecvStep F (d κ) st.inner
    have h1 : (R.handle (.inr (.party i x))).run rs =
        sp >>= fun p =>
          pure (.party p.1, (bhOTPChannel F d).recordSnapshot κ p.2 rs.corrupted rs.trace) := by
      dsimp only [R, adaptiveRouter, bhOTPChannel, StateT.run, sp]
      simp only [hiR, ↓reduceIte, hR.1]
    have h2 : (M.handle (.inr (.party i x))).run st =
        sp >>= fun p => pure (.party p.1, { st with inner := p.2 }) := by
      dsimp only [M, bhMidMachine, bhMidHandle, StateT.run, sp]
      simp only [hi, ↓reduceIte]
      split_ifs <;> rfl
    have hpr : ∀ (f₁ f₂ : Option (List Bool) × BHState → ProbOracleComp OracleSpec.empty β),
        (∀ p, p.2.corrupted = st.inner.corrupted → f₁ p = f₂ p) → (sp >>= f₁) = (sp >>= f₂) := by
      intro f₁ f₂ hf
      dsimp only [sp]
      split_ifs
      · exact hbc.1 x st.inner f₁ f₂ hf
      · exact hbc.2.1 st.inner f₁ f₂ hf
    exact (congrArg (· >>= k₁) h1).trans
      ((real_mid_step_lift F d κ rs st hR sp .party hpr k₁ k₂ hkeq).trans
        (congrArg (· >>= k₂) h2).symm)
  · have hiR : i ∉ rs.corrupted := hR.2.symm ▸ hi
    exact real_mid_step_pure (r := AdaptiveNetR.party none)
      (by
        simp only [R, adaptiveRouter, StateT.run, hiR, ↓reduceIte]
        rfl)
      (by simp only [M, bhMidMachine, bhMidHandle, StateT.run, hi, ↓reduceIte]) hR hkeq

private theorem real_mid_step {β : Type} (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (κ : ℕ) (C₀ : Finset (Fin 2))
    (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ)
    (rs : AdaptiveRouterState BHState BHView 2) (st : BHMidState) (hR : BHRel rs st)
    (k₁ : BHDummySpec q × AdaptiveRouterState BHState BHView 2 → ProbOracleComp OracleSpec.empty β)
    (k₂ : BHDummySpec q × BHMidState → ProbOracleComp OracleSpec.empty β)
    (hkeq : ∀ r s₁ s₂, BHRel s₁ s₂ → k₁ (r, s₁) = k₂ (r, s₂)) :
    let R := adaptiveRouter .adaptive (bhOTPChannel F d) κ C₀
    let M := bhMidMachine F (d κ) C₀ false
    ((R.handle q).run rs >>= k₁) = ((M.handle q).run st >>= k₂) := by
  intro R M
  have hbc := bhStep_bind_corrupted F (d κ)
  rcases q with (⟨i, x⟩ | _) | (⟨i, x⟩ | i | nq)
  · by_cases hi : i ∈ st.inner.corrupted
    · have hiR : i ∈ rs.corrupted := hR.2.symm ▸ hi
      exact real_mid_step_pure (r := (none : Option (List Bool)))
        (by
          simp only [R, adaptiveRouter, StateT.run, hiR, ↓reduceIte]
          rfl)
        (by
          simp only [M, bhMidMachine, bhMidHandle, StateT.run, hi, ↓reduceIte]
          rfl) hR hkeq
    · by_cases hi0 : i = 0
      · subst hi0
        exact real_mid_step_party0 F d κ C₀ x rs st hR hi k₁ k₂ hkeq
      · have hiR : i ∉ rs.corrupted := hR.2.symm ▸ hi
        rw [show (R.handle (.inl (.party i x))).run rs = bhRecvStep F (d κ) st.inner >>= fun p =>
              pure (p.1, (bhOTPChannel F d).recordSnapshot κ p.2 rs.corrupted rs.trace) by
            dsimp only [R, adaptiveRouter, bhOTPChannel, StateT.run]
            simp only [hiR, hi0, ↓reduceIte, hR.1]
            rfl,
          show (M.handle (.inl (.party i x))).run st = bhRecvStep F (d κ) st.inner >>= fun p =>
              pure (p.1, { st with inner := p.2 }) by
            dsimp only [M, bhMidMachine, bhMidHandle, StateT.run]
            simp only [hi, hi0, ↓reduceIte]
            rfl]
        exact real_mid_step_lift F d κ rs st hR _ id (hbc.2.1 st.inner) k₁ k₂ hkeq
  · exact real_mid_step_pure (r := st.inner.corrupted)
      (by
        simp only [R, adaptiveRouter, StateT.run, hR.2]
        rfl) rfl hR hkeq
  · exact real_mid_step_inr_party F d κ C₀ i x rs st hR k₁ k₂ hkeq
  · exact real_mid_step_corrupt F d κ C₀ i rs st hR k₁ k₂ hkeq
  · rw [show (R.handle (.inr (.net nq))).run rs = bhNetStep F (d κ) nq st.inner >>= fun p =>
          pure (.net p.1, (bhOTPChannel F d).recordSnapshot κ p.2 rs.corrupted rs.trace) by
        dsimp only [R, adaptiveRouter, bhOTPChannel, StateT.run]
        rw [hR.1]]
    exact real_mid_step_lift F d κ rs st hR _ .net (hbc.2.2 nq st.inner) k₁ k₂ hkeq

/-- `bhMidMachine false` has the exact same output distribution as running `bhOTPChannel` behind
`adaptiveRouter` against the adaptive dummy adversary. -/
theorem eval_bhReal_eq_bhMid_false (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C₀ : ℕ → Finset (Fin 2))
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView))
    (κ : ℕ) (z : List Bool) :
    (adaptiveExec .adaptive (bhOTPChannel F d)
      (adaptiveDummyAdversary C₀ BHNetQ BHNetR) Z κ z).eval =
      ((bhMidMachine F (d κ) (C₀ κ) false).run (Z κ z)).eval := by
  rw [adaptiveExec_dummyAdversary]
  let R := adaptiveRouter .adaptive (bhOTPChannel F d) κ (C₀ κ)
  let M := bhMidMachine F (d κ) (C₀ κ) false
  change closeEval (R.link (Z κ z)) = closeEval (M.link (Z κ z))
  uc_norm [Machine.link]
  let rs₀ : R.State := AdaptiveRouterState.mk { corrupted := C₀ κ } (C₀ κ)
    (fun i => [bhViewOf i { corrupted := C₀ κ }])
  have hinitR : R.init.eval = PMF.pure rs₀ := by
    change ProbComp.eval (pure ({} : BHState) >>= fun s₀ =>
      pure (AdaptiveRouterState.mk ((bhOTPChannel F d).applyInitialCorruptions κ (C₀ κ) s₀)
        (C₀ κ) _ : R.State)) = _
    uc_norm [applyInitialCorruptions_bhOTPChannel]
  have hinitM : M.init.eval = PMF.pure (bhMidInit (C₀ κ)) := ProbComp.eval_pure _
  uc_norm [hinitR, hinitM]
  have hprog : (R.runFrom (Z κ z) rs₀ >>= fun x => pure x.1) =
      (M.runFrom (Z κ z) (bhMidInit (C₀ κ)) >>= fun x => pure x.1) :=
    Machine.runFrom_intertwine R M (fun _ => True) BHRel (Z κ z)
      (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
      rs₀ (bhMidInit (C₀ κ)) ⟨rfl, rfl⟩ (fun x => pure x.1) (fun x => pure x.1)
      (fun _ _ _ _ => rfl)
      fun q s₁ s₂ k₁ k₂ _ hR hcont => real_mid_step F d κ (C₀ κ) q s₁ s₂ hR k₁ k₂ hcont
  have h := congrArg closeEval hprog
  uc_norm [PMF.map] at h
  uc_norm [PMF.map]
  exact h

/-- Support characterization of `bhMidHandle` for an honest sender activation `.inl (.party 0 u)`.
-/
theorem mem_support_bhMidHandle_inl_p0 (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (u : SmtInput) (st : BHMidState) (h0 : (0 : Fin 2) ∉ st.inner.corrupted)
    (x : BHDummySpec (.inl (.party 0 u)) × BHMidState)
    (hx : x ∈ (closeEval (bhMidHandle F desc useRand (.inl (.party 0 u)) st)).support) :
    x.1 = none ∧
      (x.2 ∈ (closeEval (bhMidFinishSender F desc useRand st)).support ∨
        ∃ (w : List Bool) (a : ℕ), u = .send w ∧
          (st.inner.pendingMsg.isNone && !st.inner.senderSent &&
            F.isElem (desc, w)) = true ∧
          x.2 ∈ (closeEval (bhMidFinishSender F desc useRand
            { st with inner := { st.inner with
              pubA := some (F.encode desc ((a : ZMod (F.order desc)) • F.generator desc)),
              senderExp := some a, pendingMsg := some w,
              honestSubmitted := true } })).support) := by
  dsimp only [bhMidHandle] at hx
  simp only [h0, ↓reduceIte] at hx
  cases u with
  | recv =>
    supp_cases hx [closeEval_bind, closeEval_pure] with ⟨y, hy, rfl⟩
    exact ⟨rfl, Or.inl hy⟩
  | send w =>
    by_cases hc : (st.inner.pendingMsg.isNone && !st.inner.senderSent && F.isElem (desc, w)) = true
    · supp_cases hx [hc, closeEval_bind, closeEval_pure] with ⟨a, -, y, hy, rfl⟩
      exact ⟨rfl, Or.inr ⟨w, a, rfl, hc, hy⟩⟩
    · supp_cases hx [hc, Bool.false_eq_true, ↓reduceIte, closeEval_bind, closeEval_pure] with
        ⟨y, hy, rfl⟩
      exact ⟨rfl, Or.inl hy⟩

/-- Program-level bind-expansion of `bhMidHandle` for an honest sender activation
`.inl (.party 0 u)`. -/
theorem bhMidHandle_inl_p0_bind {β : Type} (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (u : SmtInput) (st : BHMidState) (h0 : (0 : Fin 2) ∉ st.inner.corrupted)
    (k : Option (List Bool) × BHMidState → ProbOracleComp OracleSpec.empty β) :
    (bhMidHandle F desc useRand (.inl (.party 0 u)) st >>= k) =
      match u with
      | .send w =>
        if st.inner.pendingMsg.isNone && !st.inner.senderSent && F.isElem (desc, w) then
          ProbOracleComp.sample (Fin.val <$> ProbComp.unifFin (F.order desc - 1)) >>= fun a =>
            (bhMidFinishSender F desc useRand
              { st with inner := { st.inner with
                pubA := some (F.encode desc ((a : ZMod (F.order desc)) • F.generator desc)),
                senderExp := some a, pendingMsg := some w, honestSubmitted := true } } >>=
              fun y => pure ((none : Option (List Bool)), y)) >>= k
        else
          (bhMidFinishSender F desc useRand st >>=
            fun y => pure ((none : Option (List Bool)), y)) >>= k
      | .recv =>
        (bhMidFinishSender F desc useRand st >>=
          fun y => pure ((none : Option (List Bool)), y)) >>= k := by
  dsimp only [bhMidHandle]; simp only [h0, ↓reduceIte]
  cases u with
  | recv => rfl
  | send w =>
    by_cases hc : (st.inner.pendingMsg.isNone && !st.inner.senderSent && F.isElem (desc, w)) = true
    · simp only [hc, ↓reduceIte]
      dsimp only [BHDummySpec, adaptiveProtocolSpec, adaptivePartySpec, OracleSpec.sum]
      rw [bind_assoc]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl

end Cslib.Crypto.Protocols.UC
