/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingMid
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingFlags
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.UnifFinZMod
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Beaver–Haber erasing adaptive DH-OTP channel: pre-sampling kernel

Internal helper module for `UCAdaptiveOTPChannel.ErasingDDH`. Defines the pre-sampled machine
`bhPreMachine` and state kernel `μPre` intertwining `bhPreMachine` with `bhMidMachine` under
invariant `BHMidInv` (`bhMidInv_keep`, `μPre_step`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.BHPreState`, `Cslib.Crypto.Protocols.UC.bhPreFinish`,
  `Cslib.Crypto.Protocols.UC.bhPreHandle`, `Cslib.Crypto.Protocols.UC.bhPreMachine`: pre-sampled
  hybrid machine.
* `Cslib.Crypto.Protocols.UC.BHMidInv`, `Cslib.Crypto.Protocols.UC.μPre`: structural invariant and
  pre-sampling state kernel.

## Main results

* `Cslib.Crypto.Protocols.UC.bhMidInv_keep`: `bhMidHandle` preserves `BHMidInv`.
* `Cslib.Crypto.Protocols.UC.μPre_step`: one-step kernel intertwining between `bhPreMachine` and
  `bhMidMachine`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Probability
open Machine (closeEval closeEval_pure closeEval_bind closeEval_sample
  mem_support_closeEval_pure)

/-! ### Pre-sampled machine (`C₀ = ∅`) and kernel `μPre` -/

/-- State of `bhPreMachine`: pre-sampled exponents `(a, b, z)` paired with `BHMidState`. -/
structure BHPreState (q : ℕ) : Type where
  /-- Pre-sampled sender exponent (zeroed once consumed or on early corruption). -/
  a : ZMod q
  /-- Pre-sampled receiver exponent (zeroed once consumed or on early corruption). -/
  b : ZMod q
  /-- Pre-sampled random-key exponent (zeroed once consumed or on early corruption). -/
  z : ZMod q
  /-- Underlying `BHMidState`. -/
  mid : BHMidState
  deriving DecidableEq

/-- Sender finishing step of `bhPreMachine`. -/
@[expose] def bhPreFinish (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (useRand : Bool)
    (st : BHPreState (F.order desc)) : BHPreState (F.order desc) :=
  let s := st.mid.inner
  match bhFinishArgs F desc s with
  | none => st
  | some (a', m, bElem) =>
    if (0 : Fin 2) ∉ s.corrupted ∧ (1 : Fin 2) ∉ s.corrupted then
      let kElem : F.Carrier desc :=
        if useRand then st.z • F.generator desc else (a' : ZMod (F.order desc)) • bElem
      let rk := if useRand then some (F.encode desc kElem) else s.recvKey
      { st with
        z := 0
        mid := { st.mid with
          inner := { s with senderExp := none, pendingMsg := none,
                            senderSent := true, pubC := some (F.encode desc (m + kElem)),
                            recvKey := rk }
          bothHonestAtSend := true } }
    else { st with mid := { st.mid with inner := bhFinishSender F desc s } }

/-- One activation of `bhPreMachine`. -/
@[expose] def bhPreHandle (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (useRand : Bool) :
    (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ) →
      StateT (BHPreState (F.order desc)) (ProbOracleComp OracleSpec.empty) (BHDummySpec q)
  | q, st =>
    if st.mid.earlyCorrupt then do
      let p ← bhMidHandle F desc useRand q st.mid
      pure (p.1, { st with mid := p.2 })
    else match q with
    | .inl (.party i x) =>
      if i ∈ st.mid.inner.corrupted then pure (none, st)
      else if i = 0 then
        match x with
        | .send w =>
          if st.mid.inner.pendingMsg.isNone && !st.mid.inner.senderSent && F.isElem (desc, w) then
            let wA := F.encode desc (st.a • F.generator desc)
            let s₁ : BHState :=
              { st.mid.inner with pubA := some wA, senderExp := some st.a.val,
                                  pendingMsg := some w, honestSubmitted := true }
            pure (none, bhPreFinish F desc useRand
              { st with a := 0, mid := { st.mid with inner := s₁ } })
          else pure (none, bhPreFinish F desc useRand st)
        | .recv => pure (none, bhPreFinish F desc useRand st)
      else
        let s₁ := { st.mid.inner with recvActive := true }
        if s₁.pubB.isNone then
          match s₁.deliveredA.bind (F.decode desc) with
          | some aElem =>
            let wB := F.encode desc (st.b • F.generator desc)
            let wK := F.encode desc (st.b • aElem)
            pure (s₁.delivered,
              { st with b := 0,
                        mid := { st.mid with inner := { s₁ with pubB := some wB,
                                                                recvKey := some wK } } })
          | none => pure (s₁.delivered, { st with mid := { st.mid with inner := s₁ } })
        else pure (s₁.delivered, { st with mid := { st.mid with inner := s₁ } })
    | .inl .status => pure (st.mid.inner.corrupted, st)
    | .inr (.party i x) =>
      if i ∈ st.mid.inner.corrupted then do
        let p ← if i = 0 then bhSenderStep F desc x st.mid.inner
                else bhRecvStep F desc st.mid.inner
        pure (.party p.1, { st with mid := { st.mid with inner := p.2 } })
      else pure (.party none, st)
    | .inr (.corrupt i) =>
      let inner' := if i ∈ st.mid.inner.corrupted then st.mid.inner
        else { st.mid.inner with corrupted := insert i st.mid.inner.corrupted }
      if !st.mid.bothHonestAtSend then
        pure (.corrupt (some { current := bhViewOf i inner', history := none }),
          { a := 0, b := 0, z := 0,
            mid := { st.mid with inner := inner', earlyCorrupt := true } })
      else
        pure (.corrupt (some { current := bhViewOf i inner', history := none }),
          { st with mid := { st.mid with inner := inner' } })
    | .inr (.net nq) =>
      match nq with
      | .deliverA w =>
        let s := st.mid.inner
        if s.deliveredA.isNone &&
            (decide (s.pubA = some w) || (s.pubA.isNone && decide ((0 : Fin 2) ∈ s.corrupted))) then
          match F.decode desc w with
          | some aElem =>
            let s₁ := { s with deliveredA := some w }
            if s₁.recvActive && decide ((1 : Fin 2) ∉ s₁.corrupted) && s₁.pubB.isNone then
              let wB := F.encode desc (st.b • F.generator desc)
              let wK := F.encode desc (st.b • aElem)
              pure (.net .ack,
                { st with b := 0,
                          mid := { st.mid with inner := { s₁ with pubB := some wB,
                                                                  recvKey := some wK } } })
            else pure (.net .ack, { st with mid := { st.mid with inner := s₁ } })
          | none => pure (.net .ack, st)
        else pure (.net .ack, st)
      | _ => do
        let p ← bhNetStep F desc nq st.mid.inner
        pure (.net p.1, { st with mid := { st.mid with inner := p.2 } })

/-- Closed machine pre-sampling `(a, b, z)` at initialization before running `bhMidMachine`. -/
@[expose] def bhPreMachine (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (useRand : Bool) :
    Machine OracleSpec.empty BHDummySpec where
  State := BHPreState (F.order desc)
  init := do
    let a ← Fin.val <$> ProbComp.unifFin (F.order desc - 1)
    let b ← Fin.val <$> ProbComp.unifFin (F.order desc - 1)
    let z ← Fin.val <$> ProbComp.unifFin (F.order desc - 1)
    pure ⟨a, b, z, bhMidInit ∅⟩
  handle := bhPreHandle F desc useRand

/-- Structural invariant on `BHMidState` when `C₀ = ∅`, tracking which exponents remain unconsumed.
-/
@[expose] def BHMidInv (st : BHMidState) : Prop :=
  st.earlyCorrupt = false →
    (st.bothHonestAtSend = false → st.inner.corrupted = ∅ ∧ st.inner.senderSent = false) ∧
    (st.inner.pubA.isNone = true →
      st.inner.pendingMsg = none ∧ st.inner.deliveredA = none ∧
      st.inner.pubB = none ∧ st.inner.deliveredB = none ∧ st.bothHonestAtSend = false) ∧
    (st.inner.pubA.isSome = true → st.inner.senderSent = false →
      st.inner.pendingMsg.isSome = true) ∧
    (st.inner.pubB.isNone = true → st.inner.deliveredB = none ∧ st.bothHonestAtSend = false) ∧
    (st.bothHonestAtSend = true → st.inner.senderSent = true ∧ st.inner.pubA.isSome = true ∧
      st.inner.pubB.isSome = true)

/-- State kernel drawing uniform exponents in `ZMod q` for the slots not yet consumed. -/
@[expose] noncomputable def μPre (q : ℕ) [NeZero q] (st : BHMidState) : PMF (BHPreState q) :=
  let uA := if !st.earlyCorrupt && st.inner.pubA.isNone then PMF.uniformOfFintype (ZMod q)
            else PMF.pure 0
  let uB := if !st.earlyCorrupt && st.inner.pubB.isNone then PMF.uniformOfFintype (ZMod q)
            else PMF.pure 0
  let uZ := if !st.earlyCorrupt && !st.bothHonestAtSend then PMF.uniformOfFintype (ZMod q)
            else PMF.pure 0
  uA.bind fun a => uB.bind fun b => uZ.bind fun z => PMF.pure ⟨a, b, z, st⟩

private theorem μPre_bind_mid {q : ℕ} [NeZero q] {α : Type} (st : BHMidState)
    (f g : BHPreState q → PMF α) (h : ∀ a b z : ZMod q, f ⟨a, b, z, st⟩ = g ⟨a, b, z, st⟩) :
    (μPre q st).bind f = (μPre q st).bind g := by
  refine PMF.bind_congr_on_support _ _ _ fun ps hps => ?_
  supp_cases hps [μPre] with ⟨a, -, b, -, z, -, rfl⟩
  exact h a b z

private theorem μPre_pure_step (q : ℕ) [NeZero q] {α : Type} (s s' : BHMidState) (r : α)
    (he : s'.earlyCorrupt = s.earlyCorrupt) (hA : s'.inner.pubA.isNone = s.inner.pubA.isNone)
    (hB : s'.inner.pubB.isNone = s.inner.pubB.isNone)
    (hZ : s'.bothHonestAtSend = s.bothHonestAtSend) :
    (μPre q s).bind (fun ps => PMF.pure (r, { ps with mid := s' })) =
      (μPre q s').map fun ps => (r, ps) := by
  dsimp only [μPre, PMF.map]
  simp only [he, hA, hB, hZ, PMF.bind_bind, PMF.pure_bind, Function.comp_apply]

private theorem μPre_step_pure {q : ℕ} [NeZero q] {α : Type}
    {fPre : BHPreState q → ProbOracleComp OracleSpec.empty (α × BHPreState q)}
    {pMid : ProbOracleComp OracleSpec.empty (α × BHMidState)}
    {s : BHMidState} (r : α) (s' : BHMidState)
    (hPre : ∀ a b z : ZMod q, fPre ⟨a, b, z, s⟩ = pure (r, ⟨a, b, z, s'⟩))
    (hMid : pMid = pure (r, s'))
    (he : s'.earlyCorrupt = s.earlyCorrupt := by rfl)
    (hA : s'.inner.pubA.isNone = s.inner.pubA.isNone := by rfl)
    (hB : s'.inner.pubB.isNone = s.inner.pubB.isNone := by rfl)
    (hZ : s'.bothHonestAtSend = s.bothHonestAtSend := by rfl) :
    (μPre q s).bind (fun ps => closeEval (fPre ps)) =
      (closeEval pMid).bind fun y => (μPre q y.2).map fun ps => (y.1, ps) := by
  rw [hMid, closeEval_pure, PMF.pure_bind]
  refine (μPre_bind_mid s _ (fun ps => PMF.pure (r, { ps with mid := s' })) fun a b z => by
    rw [hPre a b z, closeEval_pure]).trans ?_
  exact μPre_pure_step q s s' r he hA hB hZ

private theorem bhMidInv_finish_sent {st : BHMidState} {wM wB : List Bool}
    (hI : BHMidInv st) (hest : st.earlyCorrupt = false)
    (hM : st.inner.pendingMsg = some wM) (hB : st.inner.deliveredB = some wB)
    {wC : List Bool} {rk : Option (List Bool)} :
    BHMidInv { st with
      inner := { st.inner with
        senderExp := none, pendingMsg := none,
        senderSent := true, pubC := some wC, recvKey := rk }
      bothHonestAtSend := true } := by
  intro _
  obtain ⟨_, hA0, _, hB0, _⟩ := hI hest
  have hAs : st.inner.pubA.isSome = true := by
    cases hp : st.inner.pubA <;> [exact absurd (hA0 (by simp [hp])).1 (by simp [hM]); rfl]
  have hBs : st.inner.pubB.isSome = true := by
    cases hp : st.inner.pubB <;> [exact absurd (hB0 (by simp [hp])).1 (by simp [hB]); rfl]
  exact ⟨(fun h => by cases h), (fun h => by simp_all), (fun _ h => by cases h),
    (fun h => by simp_all), fun _ => ⟨rfl, hAs, hBs⟩⟩

private theorem bhMidInv_finish (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (st : BHMidState) (hI : BHMidInv st) (y : BHMidState)
    (hy : y ∈ (closeEval (bhMidFinishSender F desc useRand st)).support) : BHMidInv y := by
  intro he
  have hest : st.earlyCorrupt = false :=
    (bhMidFinish_flags_keep F desc useRand st y hy).1.symm.trans he
  cases h : bhFinishArgs F desc st.inner with
  | none =>
    supp_cases hy [bhMidFinishSender, h, closeEval_pure]
    exact hI hest
  | some p =>
    obtain ⟨hss, _, _, _, hM, hB, _, _⟩ := bhFinishArgs_some_props F desc h
    by_cases hc : (0 : Fin 2) ∉ st.inner.corrupted ∧ (1 : Fin 2) ∉ st.inner.corrupted
    · cases useRand <;>
        supp_cases hy [bhMidFinishSender, h, hc, Bool.false_eq_true, closeEval_bind,
          closeEval_pure] <;>
        exact bhMidInv_finish_sent hI hest hM hB hest
    · supp_cases hy [bhMidFinishSender, h, hc, closeEval_pure]
      obtain ⟨h0, _, _, _, hZ⟩ := hI hest
      cases hbh : st.bothHonestAtSend with
      | false =>
        exact absurd ⟨(h0 hbh).1 ▸ Finset.notMem_empty 0, (h0 hbh).1 ▸ Finset.notMem_empty 1⟩ hc
      | true => simp [(hZ hbh).1] at hss

private theorem bhMidInv_keep_net (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (nq : BHNetQ) (st : BHMidState) (hef : st.earlyCorrupt = false) (hI : BHMidInv st)
    (p : BHNetR × BHState) (hp : p ∈ (closeEval (bhNetStep F desc nq st.inner)).support) :
    BHMidInv { st with inner := p.2 } := by
  obtain ⟨hbh0, hA0, hAs, hB0, hbh1⟩ := hI hef
  cases nq with
  | leakA | leakB | leakC =>
    obtain rfl := mem_support_closeEval_pure.mp hp
    exact hI
  | deliverB w =>
    obtain rfl := mem_support_closeEval_pure.mp hp
    dsimp only [bhDeliverB]
    split_ifs with hc
    · have hBp : st.inner.pubB.isSome = true := by
        cases h : st.inner.pubB <;> [simp [h, (hbh0 (hB0 (by simp [h])).2).1] at hc; rfl]
      have hAp : st.inner.pubA.isSome = true := by
        cases h : st.inner.pubA <;> [simp [(hA0 (by simp [h])).2.2.1] at hBp; rfl]
      exact fun _ => ⟨hbh0, fun h => by simp [← Option.not_isSome, hAp] at h, hAs,
        fun h => by simp [← Option.not_isSome, hBp] at h, fun h => ⟨(hbh1 h).1, hAp, hBp⟩⟩
    · exact hI
  | deliverC w =>
    obtain rfl := mem_support_closeEval_pure.mp hp
    dsimp only [bhDeliverC]
    split_ifs <;> try exact hI
    cases st.inner.recvKey.bind (F.decode desc) <;> try exact hI
    cases F.decode desc w <;> exact fun _ => hI hef
  | deliverA w =>
    dsimp only [bhNetStep, bhDeliverA] at hp
    by_cases hc : (st.inner.deliveredA.isNone && (decide (st.inner.pubA = some w) ||
        (st.inner.pubA.isNone && decide ((0 : Fin 2) ∈ st.inner.corrupted)))) = true
    · have hAp : st.inner.pubA.isSome = true := by
        cases h : st.inner.pubA <;> [simp [h, (hbh0 (hA0 (by simp [h])).2.2.2.2).1] at hc; rfl]
      cases hdw : F.decode desc w
      · supp_cases hp [hc, hdw, closeEval_pure]
        exact hI
      · by_cases hact : (st.inner.recvActive && decide ((1 : Fin 2) ∉ st.inner.corrupted) &&
            st.inner.pubB.isNone) = true
        · supp_cases hp [hc, hdw, hact, closeEval_bind, closeEval_pure, bhRecvDerive]
          exact fun _ => ⟨hbh0, fun h => by simp [← Option.not_isSome, hAp] at h, hAs,
            fun h => by simp at h, fun h => ⟨(hbh1 h).1, hAp, rfl⟩⟩
        · supp_cases hp [hc, hdw, hact, Bool.false_eq_true, closeEval_pure]
          exact fun _ => ⟨hbh0, fun h => by simp [← Option.not_isSome, hAp] at h, hAs,
            hB0, fun h => ⟨(hbh1 h).1, hAp, (hbh1 h).2.2⟩⟩
    · supp_cases hp [hc, Bool.false_eq_true, closeEval_pure]
      exact hI

private theorem bhSenderStep_of_sent (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (u : SmtInput) {s : BHState} (hss : s.senderSent = true) :
    bhSenderStep F desc u s = pure (none, s) := by
  cases u <;> simp [bhSenderStep, bhFinishSender, hss]

private theorem bhRecvStep_of_pubB (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    {s : BHState} (hBp : s.pubB.isSome = true) :
    bhRecvStep F desc s = pure (s.delivered, { s with recvActive := true }) := by
  cases hB : s.pubB <;> simp [bhRecvStep, hB] at hBp ⊢

private theorem bhMidInv_keep_inl (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (i : Fin 2) (u : SmtInput) (st : BHMidState) (hef : st.earlyCorrupt = false)
    (hI : BHMidInv st) (x : BHDummySpec (.inl (.party i u)) × BHMidState)
    (hx : x ∈ (closeEval (bhMidHandle F desc useRand (.inl (.party i u)) st)).support) :
    BHMidInv x.2 := by
  obtain ⟨hbh0, hA0, hAs, hB0, hbh1⟩ := hI hef
  dsimp only [bhMidHandle] at hx
  by_cases hi : i ∈ st.inner.corrupted
  · supp_cases hx [hi, closeEval_pure]
    exact hI
  · by_cases hi0 : i = 0
    · subst hi0
      rcases (mem_support_bhMidHandle_inl_p0 F desc useRand u st hi x hx).2 with hy |
          ⟨_, _, _, _, hy⟩
      · exact bhMidInv_finish F desc useRand st hI x.2 hy
      · refine bhMidInv_finish F desc useRand _ ?_ x.2 hy
        exact fun _ => ⟨hbh0, fun h => by simp at h, fun _ _ => rfl, hB0,
          fun h => ⟨(hbh1 h).1, rfl, (hbh1 h).2.2⟩⟩
    · supp_cases hx [hi, hi0, closeEval_bind, closeEval_pure] with ⟨p, hp, rfl⟩
      dsimp only [bhRecvStep] at hp
      cases hpb : st.inner.pubB.isNone <;> cases hda : st.inner.deliveredA.bind (F.decode desc)
      case true.some aElem =>
        supp_cases hp [hpb, hda, closeEval_bind, closeEval_pure, bhRecvDerive]
        have hAp : st.inner.pubA.isSome = true := by
          cases ha : st.inner.pubA <;> [simp [(hA0 (by simp [ha])).2.1] at hda; rfl]
        exact fun _ => ⟨hbh0, fun h => by simp [← Option.not_isSome, hAp] at h, hAs,
          fun h => by simp at h, fun h => ⟨(hbh1 h).1, hAp, rfl⟩⟩
      all_goals
        supp_cases hp [hpb, hda, Bool.false_eq_true, closeEval_pure]
        exact fun _ => hI hef

/-- `BHMidInv` is preserved by every activation of `bhMidHandle`. -/
theorem bhMidInv_keep (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ)
    (st : BHMidState) (hI : BHMidInv st) (x : BHDummySpec q × BHMidState)
    (hx : x ∈ (closeEval (bhMidHandle F desc useRand q st)).support) : BHMidInv x.2 := by
  by_cases he : st.earlyCorrupt = true
  · intro h
    exact absurd ((bhMid_flags_keep F desc useRand q st x hx).1 he) (by simp [h])
  have hef : st.earlyCorrupt = false := Bool.eq_false_iff.mpr he
  obtain ⟨hbh0, _, _, _, hbh1⟩ := hI hef
  rcases q with (⟨i, u⟩ | _) | (⟨i, u⟩ | i | nq)
  · exact bhMidInv_keep_inl F desc useRand i u st hef hI x hx
  · supp_cases hx [bhMidHandle, closeEval_pure]
    exact hI
  · dsimp only [bhMidHandle] at hx
    by_cases hi : i ∈ st.inner.corrupted
    · have hbt : st.bothHonestAtSend = true := by
        cases h : st.bothHonestAtSend <;>
          [exact absurd ((hbh0 h).1 ▸ hi) (Finset.notMem_empty _); rfl]
      obtain ⟨hss, _, hBp⟩ := hbh1 hbt
      by_cases hi0 : i = 0
      · subst hi0
        supp_cases hx [hi, closeEval_bind, closeEval_pure] with ⟨p, hp, rfl⟩
        supp_cases hp [bhSenderStep_of_sent F desc u hss, closeEval_pure]
        exact fun _ => hI hef
      · supp_cases hx [hi, hi0, closeEval_bind, closeEval_pure] with ⟨p, hp, rfl⟩
        supp_cases hp [bhRecvStep_of_pubB F desc hBp, closeEval_pure]
        exact fun _ => hI hef
    · supp_cases hx [hi, closeEval_pure]
      exact hI
  · supp_cases hx [bhMidHandle, closeEval_pure]
    intro h'
    have hbt : st.bothHonestAtSend = true := by
      simpa only [hef, Bool.false_or, Bool.not_eq_false'] using h'
    obtain ⟨hss, hAp, hBp⟩ := hbh1 hbt
    split_ifs <;>
      exact ⟨fun h => by simp [hbt] at h, fun h => by simp [← Option.not_isSome, hAp] at h,
        fun _ h => by simp [hss] at h, fun h => by simp [← Option.not_isSome, hBp] at h,
        fun _ => ⟨hss, hAp, hBp⟩⟩
  · supp_cases hx [bhMidHandle, closeEval_bind, closeEval_pure] with ⟨p, hp, rfl⟩
    exact bhMidInv_keep_net F desc nq st hef hI p hp

private theorem μPre_finish_step (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (st : BHMidState) (hef : st.earlyCorrupt = false) (hI : BHMidInv st) :
    (μPre (F.order desc) st).bind
        (fun ps => PMF.pure ((none : Option (List Bool)), bhPreFinish F desc useRand ps)) =
      (closeEval (bhMidFinishSender F desc useRand st)).bind fun st₂ =>
        (μPre (F.order desc) st₂).map fun ps => ((none : Option (List Bool)), ps) := by
  obtain ⟨_, hA0, _, hB0, hbh1⟩ := hI hef
  cases h : bhFinishArgs F desc st.inner with
  | none =>
    rw [show bhMidFinishSender F desc useRand st = pure st by simp [bhMidFinishSender, h],
      closeEval_pure, PMF.pure_bind]
    exact (μPre_bind_mid st _ _ fun _ _ _ => by simp [bhPreFinish, h]).trans
      (μPre_pure_step (F.order desc) st st none rfl rfl rfl rfl)
  | some p =>
    obtain ⟨hss, _, _, _, hM, hB, _, _⟩ := bhFinishArgs_some_props F desc h
    have hAn : st.inner.pubA.isNone = false := by
      cases hp : st.inner.pubA <;> [exact absurd (hA0 (by simp [hp])).1 (by simp [hM]); rfl]
    have hBn : st.inner.pubB.isNone = false := by
      cases hp : st.inner.pubB <;> [exact absurd (hB0 (by simp [hp])).1 (by simp [hB]); rfl]
    have hZn : st.bothHonestAtSend = false := by
      cases hb : st.bothHonestAtSend <;> [rfl; simp [(hbh1 hb).1] at hss]
    by_cases hc : (0 : Fin 2) ∉ st.inner.corrupted ∧ (1 : Fin 2) ∉ st.inner.corrupted
    · dsimp only [μPre, bhMidFinishSender, PMF.map]
      cases useRand <;>
        simp only [h, hc, and_self, not_false_eq_true, ↓reduceIte, Bool.false_eq_true,
          closeEval_bind, closeEval_sample, closeEval_pure, ProbComp.eval_map_unifFinVal,
          pmf_norm, hef, hAn, hBn, hZn, Bool.not_false, Bool.not_true, Bool.and_false,
          Bool.and_true, bhPreFinish, ZMod.natCast_zmod_val, PMF.bind_const]
    · rw [show bhMidFinishSender F desc useRand st =
          pure { st with inner := bhFinishSender F desc st.inner } by
        simp [bhMidFinishSender, h, hc], closeEval_pure, PMF.pure_bind]
      exact (μPre_bind_mid st _ _ fun _ _ _ => by simp [bhPreFinish, h, hc]).trans
        (μPre_pure_step (F.order desc) st _ none rfl
          (by simp [bhFinishSender_eq_some F desc h])
          (by simp [bhFinishSender_eq_some F desc h]) rfl)

private theorem μPre_recvDerive_step {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (desc : F.Desc) (st : BHMidState) (s₁ : BHState) (aElem : F.Carrier desc) (r : α)
    (hef : st.earlyCorrupt = false) (hAn : st.inner.pubA.isNone = false)
    (hAn1 : s₁.pubA.isNone = false) (hBn : st.inner.pubB.isNone = true) :
    (μPre (F.order desc) st).bind (fun ps => PMF.pure (r, { ps with
      b := 0
      mid := { st with inner := { s₁ with
        pubB := some (F.encode desc (ps.b • F.generator desc)),
        recvKey := some (F.encode desc (ps.b • aElem)) } } })) =
      (closeEval (bhRecvDerive F desc aElem s₁)).bind fun s₂ =>
        (μPre (F.order desc) { st with inner := s₂ }).map fun ps => (r, ps) := by
  dsimp only [μPre, bhRecvDerive, PMF.map]
  simp only [hef, hAn, hAn1, hBn, Bool.not_false, Bool.and_false, Bool.and_true, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte, Option.isNone_some, closeEval_bind, closeEval_sample,
    closeEval_pure, ProbComp.eval_map_unifFinVal, pmf_norm, ZMod.natCast_zmod_val]

private theorem μPre_step_inl_p0 (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (u : SmtInput) (st : BHMidState) (hef : st.earlyCorrupt = false)
    (hi : (0 : Fin 2) ∉ st.inner.corrupted) (hI : BHMidInv st) :
    (μPre (F.order desc) st).bind
        (fun ps => closeEval (bhPreHandle F desc useRand (.inl (.party 0 u)) ps)) =
      (closeEval (bhMidHandle F desc useRand (.inl (.party 0 u)) st)).bind fun y =>
        (μPre (F.order desc) y.2).map fun ps => (y.1, ps) := by
  obtain ⟨_, hA0, hAs, _, _⟩ := hI hef
  cases u with
  | send w =>
    by_cases hc : (st.inner.pendingMsg.isNone && !st.inner.senderSent && F.isElem (desc, w)) = true
    · have hAn : st.inner.pubA.isNone = true := by
        cases h : st.inner.pubA with
        | none => rfl
        | some _ =>
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          have hpm := hAs (by simp [h]) hc.1.2
          cases hm : st.inner.pendingMsg <;> simp [hm] at hpm hc
      obtain ⟨hpmN, _, hBn', hdB, hZn⟩ := hA0 hAn
      have hvw : F.isElem (desc, w) = true := (Bool.and_eq_true _ _).mp hc |>.2
      have hss : (!st.inner.senderSent) = true := (Bool.and_eq_true _ _ |>.mp
        (Bool.and_eq_true _ _ |>.mp hc).1).2
      dsimp only [μPre, PMF.map]
      rcases st with ⟨sIn, ec, bh⟩
      dsimp only at hef hAn hpmN hBn' hdB hZn hss hi hc hvw ⊢
      subst hef
      subst hZn
      simp only [hAn, hBn', Option.isNone_none, Bool.not_false, Bool.and_true, ↓reduceIte,
        bhPreHandle, bhMidHandle, hi, hpmN, hss, hvw, Bool.false_eq_true, bhPreFinish,
        bhMidFinishSender, bhFinishArgs, hdB, Option.isNone_some, Bool.and_false, closeEval_bind,
        closeEval_sample, closeEval_pure, ProbComp.eval_map_unifFinVal, pmf_norm,
        ZMod.natCast_zmod_val]
    · refine (μPre_bind_mid st _ (fun ps => PMF.pure ((none : Option (List Bool)),
          bhPreFinish F desc useRand ps))
        fun _ _ _ => by
          simp only [bhPreHandle, hef, hi, hc, Bool.false_eq_true, ↓reduceIte, closeEval_pure]
          rfl).trans ?_
      uc_norm [bhMidHandle, hi, hc, Bool.false_eq_true, ↓reduceIte]
      exact μPre_finish_step F desc useRand st hef hI
  | recv =>
    refine (μPre_bind_mid st _ (fun ps => PMF.pure ((none : Option (List Bool)),
        bhPreFinish F desc useRand ps))
      fun _ _ _ => by
        simp only [bhPreHandle, hef, hi, Bool.false_eq_true, ↓reduceIte, closeEval_pure]
        rfl).trans ?_
    uc_norm [bhMidHandle, hi, ↓reduceIte]
    exact μPre_finish_step F desc useRand st hef hI

private theorem μPre_step_inl_party (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (i : Fin 2) (u : SmtInput) (st : BHMidState)
    (hef : st.earlyCorrupt = false) (hI : BHMidInv st) :
    (μPre (F.order desc) st).bind
        (fun ps => closeEval (bhPreHandle F desc useRand (.inl (.party i u)) ps)) =
      (closeEval (bhMidHandle F desc useRand (.inl (.party i u)) st)).bind fun y =>
        (μPre (F.order desc) y.2).map fun ps => (y.1, ps) := by
  obtain ⟨_, hA0, _, _, _⟩ := hI hef
  by_cases hi : i ∈ st.inner.corrupted
  · exact μPre_step_pure none st
      (fun _ _ _ => by simp [bhPreHandle, hef, hi])
      (by simp [bhMidHandle, hi])
  · by_cases hi0 : i = 0
    · subst hi0
      exact μPre_step_inl_p0 F desc useRand u st hef hi hI
    · rcases st with ⟨sIn, ec, bh⟩
      dsimp only at hef hA0 hi ⊢
      subst hef
      cases hpb : sIn.pubB.isNone <;> cases hda : sIn.deliveredA.bind (F.decode desc)
      case true.some aElem =>
        have hAn : sIn.pubA.isNone = false := by
          cases h : sIn.pubA <;> [simp [(hA0 (by simp [h])).2.1] at hda; rfl]
        simp only [bhMidHandle, hi, hi0, ↓reduceIte, bhRecvStep, hpb, hda, closeEval_bind,
          closeEval_pure, PMF.bind_bind, PMF.pure_bind]
        refine (Eq.trans ?_ (μPre_recvDerive_step F desc ⟨sIn, false, bh⟩
          { sIn with recvActive := true } aElem sIn.delivered rfl hAn hAn hpb)).trans ?_
        · exact μPre_bind_mid ⟨sIn, false, bh⟩ _ _ fun _ _ _ => by
            dsimp only [bhPreHandle]
            simp only [hi, hi0, hpb, hda, Bool.false_eq_true, ↓reduceIte, closeEval_pure]
            rfl
        · refine PMF.bind_congr_on_support _ _ _ fun s₂ hs₂ => ?_
          supp_cases hs₂ [bhRecvDerive, closeEval_bind, closeEval_pure]
          rfl
      all_goals
        exact μPre_step_pure sIn.delivered ⟨{ sIn with recvActive := true }, false, bh⟩
          (fun _ _ _ => by simp [bhPreHandle, hi, hi0, hpb, hda])
          (by simp [bhMidHandle, hi, hi0, bhRecvStep, hpb, hda])

private theorem μPre_step_net (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (nq : BHNetQ) (st : BHMidState) (hef : st.earlyCorrupt = false)
    (hI : BHMidInv st) :
    (μPre (F.order desc) st).bind
        (fun ps => closeEval (bhPreHandle F desc useRand (.inr (.net nq)) ps)) =
      (closeEval (bhMidHandle F desc useRand (.inr (.net nq)) st)).bind fun y =>
        (μPre (F.order desc) y.2).map fun ps => (y.1, ps) := by
  obtain ⟨hbh0, hA0, _, _, _⟩ := hI hef
  rcases st with ⟨sIn, ec, bh⟩
  dsimp only at hef hbh0 hA0 ⊢
  subst hef
  let st : BHMidState := ⟨sIn, false, bh⟩
  cases nq with
  | leakA | leakB | leakC =>
    simp only [bhMidHandle, bhNetStep, closeEval_bind, closeEval_pure, PMF.pure_bind]
    exact (μPre_bind_mid st _ (fun ps => PMF.pure (_, ps)) fun _ _ _ => by
      dsimp only [bhPreHandle, bhNetStep]
      simp only [st, Bool.false_eq_true, ↓reduceIte, pure_bind, closeEval_pure]).trans rfl
  | deliverB w =>
    refine μPre_step_pure (.net .ack) { st with inner := bhDeliverB F desc w sIn }
      (fun _ _ _ => by simp [bhPreHandle, bhNetStep, st])
      (by simp [bhMidHandle, bhNetStep, st]) rfl ?_ ?_ rfl <;>
      · dsimp only [bhDeliverB, st]
        split_ifs <;> rfl
  | deliverC w =>
    refine μPre_step_pure (.net .ack) { st with inner := bhDeliverC F desc w sIn }
      (fun _ _ _ => by simp [bhPreHandle, bhNetStep, st])
      (by simp [bhMidHandle, bhNetStep, st]) rfl ?_ ?_ rfl <;>
      · dsimp only [bhDeliverC, st]
        split_ifs <;> try rfl
        cases sIn.recvKey.bind (F.decode desc) <;> try rfl
        cases F.decode desc w <;> rfl
  | deliverA w =>
    cases hc : (sIn.deliveredA.isNone && (decide (sIn.pubA = some w) ||
        (sIn.pubA.isNone && decide ((0 : Fin 2) ∈ sIn.corrupted))))
    case true =>
      have hAn : sIn.pubA.isNone = false := by
        cases h : sIn.pubA <;> [simp [h, (hbh0 (hA0 (by simp [h])).2.2.2.2).1] at hc; rfl]
      cases hdw : F.decode desc w with
      | none =>
        exact μPre_step_pure (.net .ack) st
          (fun _ _ _ => by simp [bhPreHandle, st, hc, hdw])
          (by simp [bhMidHandle, bhNetStep, bhDeliverA, st, hc, hdw])
      | some aElem =>
        cases hact : (sIn.recvActive && decide ((1 : Fin 2) ∉ sIn.corrupted) && sIn.pubB.isNone)
        case true =>
          have hBn : sIn.pubB.isNone = true := (Bool.and_eq_true _ _ |>.mp hact).2
          simp only [bhMidHandle, bhNetStep, bhDeliverA, hc, hdw, hact, ↓reduceIte,
            closeEval_bind, closeEval_pure, PMF.bind_bind, PMF.pure_bind]
          refine (μPre_bind_mid st _ _ fun _ _ _ => by
            dsimp only [bhPreHandle, st]
            simp only [hc, hdw, hact, Bool.false_eq_true, ↓reduceIte, closeEval_pure]).trans
            (μPre_recvDerive_step F desc st { sIn with deliveredA := some w } aElem
              (AdaptiveNetR.net BHNetR.ack) rfl hAn hAn hBn)
        case false =>
          exact μPre_step_pure (.net .ack) { st with inner := { sIn with deliveredA := some w } }
            (fun _ _ _ => by
              dsimp only [bhPreHandle, st]
              simp only [hc, hdw, hact, Bool.false_eq_true, ↓reduceIte])
            (by
              dsimp only [bhMidHandle, bhNetStep, bhDeliverA, st]
              simp only [hc, hdw, hact, Bool.false_eq_true, ↓reduceIte, pure_bind])
    case false =>
      exact μPre_step_pure (.net .ack) st
        (fun _ _ _ => by simp [bhPreHandle, st, hc])
        (by simp [bhMidHandle, bhNetStep, bhDeliverA, st, hc])

private theorem μPre_step_corrupt (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (i : Fin 2) (st : BHMidState) (hef : st.earlyCorrupt = false) :
    (μPre (F.order desc) st).bind
        (fun ps => closeEval (bhPreHandle F desc useRand (.inr (.corrupt i)) ps)) =
      (closeEval (bhMidHandle F desc useRand (.inr (.corrupt i)) st)).bind fun y =>
        (μPre (F.order desc) y.2).map fun ps => (y.1, ps) := by
  cases hbt : st.bothHonestAtSend with
  | false =>
    dsimp only [μPre, PMF.map]
    uc_norm [bhPreHandle, bhMidHandle, hef, hbt, Bool.not_false, Bool.not_true, Bool.false_or,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]
  | true =>
    rcases st with ⟨sIn, ec, bh⟩
    dsimp only at hef hbt ⊢
    subst hef
    subst hbt
    let inner' := if i ∈ sIn.corrupted then sIn
      else { sIn with corrupted := insert i sIn.corrupted }
    have hinner : inner'.pubA = sIn.pubA ∧ inner'.pubB = sIn.pubB := by
      dsimp only [inner']
      split_ifs <;> exact ⟨rfl, rfl⟩
    exact μPre_step_pure
      (AdaptiveNetR.corrupt (some { current := bhViewOf i inner', history := none }))
      ⟨inner', false, true⟩
      (fun _ _ _ => by simp [bhPreHandle, inner'])
      (by simp [bhMidHandle, inner'])
      rfl (congrArg Option.isNone hinner.1) (congrArg Option.isNone hinner.2) rfl

/-- Single-activation kernel intertwining between `bhPreMachine` and `bhMidMachine`. -/
theorem μPre_step (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) (useRand : Bool)
    (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ)
    (st : BHMidState) (hI : BHMidInv st) :
    (μPre (F.order desc) st).bind (fun ps => closeEval (bhPreHandle F desc useRand q ps)) =
      (closeEval (bhMidHandle F desc useRand q st)).bind fun y =>
        (μPre (F.order desc) y.2).map fun ps => (y.1, ps) := by
  by_cases he : st.earlyCorrupt = true
  · dsimp only [μPre, PMF.map]
    uc_norm [he, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bhPreHandle]
    refine PMF.bind_congr_on_support _ _ _ fun y hy => ?_
    have he' := (bhMid_flags_keep F desc useRand q st y hy).1 he
    uc_norm [he', Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hef : st.earlyCorrupt = false := Bool.eq_false_iff.mpr he
  obtain ⟨hbh0, _, _, _, hbh1⟩ := hI hef
  rcases q with (⟨i, u⟩ | _) | (⟨i, u⟩ | i | nq)
  · exact μPre_step_inl_party F desc useRand i u st hef hI
  · exact μPre_step_pure st.inner.corrupted st
      (fun _ _ _ => by simp [bhPreHandle, hef])
      (by simp [bhMidHandle])
  · rcases st with ⟨sIn, ec, bh⟩
    dsimp only at hef hbh0 hbh1 ⊢
    subst hef
    by_cases hi : i ∈ sIn.corrupted
    · have hbt : bh = true := by
        cases h : bh <;> [exact absurd ((hbh0 h).1 ▸ hi) (Finset.notMem_empty _); rfl]
      obtain ⟨hss, _, hBp⟩ := hbh1 hbt
      by_cases hi0 : i = 0
      · subst hi0
        exact μPre_step_pure (.party none) ⟨sIn, false, bh⟩
          (fun _ _ _ => by simp [bhPreHandle, hi, bhSenderStep_of_sent F desc u hss])
          (by simp [bhMidHandle, hi, bhSenderStep_of_sent F desc u hss])
      · exact μPre_step_pure (.party sIn.delivered) ⟨{ sIn with recvActive := true }, false, bh⟩
          (fun _ _ _ => by simp [bhPreHandle, hi, hi0, bhRecvStep_of_pubB F desc hBp])
          (by simp [bhMidHandle, hi, hi0, bhRecvStep_of_pubB F desc hBp])
    · exact μPre_step_pure (.party none) ⟨sIn, false, bh⟩
        (fun _ _ _ => by simp [bhPreHandle, hi])
        (by simp [bhMidHandle, hi])
  · exact μPre_step_corrupt F desc useRand i st hef
  · exact μPre_step_net F desc useRand nq st hef hI

end Cslib.Crypto.Protocols.UC
