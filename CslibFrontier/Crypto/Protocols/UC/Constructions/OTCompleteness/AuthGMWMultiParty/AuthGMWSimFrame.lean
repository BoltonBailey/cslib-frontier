/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimStable

/-!
# Reusable Simulator Frame and Edge-Monotonicity Lemmas for `authGMWProtocol`

Provides concise frame lemmas for single-party `AuthGMWHybridState.updParty` transitions,
`mkRealParty` field projections, `PartyWF` contrapositives and preservation, per-edge write-once
monotonicity `HMEdgeMono`, `mhOpenLin_eq`, `hmOpenLin_eq`, `applyPairPeers` / `updPair` helpers
(including `hmCommit_step_eq`, `hmCommit_bank_of_ne`, `hmReqMul_step_eq`, `hmReqMul_req_of_ne`,
and `applyPairPeers_commit_props`), `simRun` / `step_net_noop` / `step_sac_noop` / `step_sac_det`
shortcuts, `pairMulShare_mkRealHM_nonPivot_nonIn`, single-party invariant frames
(`IdealWF.of_updParty`, `HonestOcc.of_updParty`, `NonPivotBits.of_updParty`,
`syncSac_and_budget_of_updParty`, `PivotStable.of_updParty_coins`,
`PivotStable.of_updParty_no_reveal`), function-level pivot equality lemmas, and
`mkRealSt_updParty_*` snapshots.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.RealPartyFlags`: control-flag and ideal-input view
  equalities for `mkRealParty` at any honest party `i ∉ C`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.HMEdgeMono`: per-edge write-once extension relation.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.mhOpenLin_eq`, `hmOpenLin_eq`, `hmCommit_step_eq`,
  `hmReqMul_step_eq`, `hmReqMul_req_of_ne`: linear-opening and `HComMulState` step helpers.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_sac_noop`, `step_sac_det`: sacrificing-phase
  outer-network `StepOK` wrappers.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.IdealWF.of_updParty`, `HonestOcc.of_updParty`,
  `NonPivotBits.of_updParty`, `syncSac_and_budget_of_updParty`,
  `PivotStable.of_updParty_coins`, `PivotStable.of_updParty_no_reveal`: single-party
  invariant-preservation frame lemmas.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.applyPairPeers_commit_props`: combined edge monotonicity,
  `mulSlots`, `opened`, and non-incident `bits` preservation under `applyPairPeers` commits.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWSim

open Cslib.Probability

/-! ### `updParty`, `simRun`, and `step_net_noop` shortcuts -/

section Basic

variable {n : ℕ}

/-- `updParty` evaluated at the updated party `i`. -/
theorem updParty_self (st : AuthGMWHybridState n) (i : Fin n) (p' : AuthGMWPartyState n) :
    (st.updParty i p').party i = p' := by
  simp [AuthGMWHybridState.updParty]

/-- `updParty` evaluated at any party `j ≠ i`. -/
theorem updParty_of_ne (st : AuthGMWHybridState n) {i j : Fin n} (h : j ≠ i)
    (p' : AuthGMWPartyState n) : (st.updParty i p').party j = st.party j := by
  simp [AuthGMWHybridState.updParty, h]

/-- Any projection preserved on `i` is preserved everywhere by `updParty`. -/
theorem updParty_proj {α : Sort*} (st : AuthGMWHybridState n) (i : Fin n)
    (p' : AuthGMWPartyState n) (f : AuthGMWPartyState n → α)
    (hf : f p' = f (st.party i)) (j : Fin n) :
    f ((st.updParty i p').party j) = f (st.party j) := by
  by_cases h : j = i
  · subst h
    rw [updParty_self, hf]
  · rw [updParty_of_ne st h]

/-- `simRun` of `sample p >>= fun a => pure (f a)`. -/
theorem simRun_sample_pure (cap : ℕ → ℕ) (C : Finset (Fin n)) {α β : Type}
    (p : ProbComp α) (f : α → β) (sF : AuthGMWState n) :
    simRun cap C (ProbOracleComp.sample p >>= fun a => pure (f a)) sF =
      p.eval.map fun a => (f a, sF) := by
  rw [simRun_bind, simRun_sample, PMF.bind_map]
  simp only [Function.comp_def, simRun_pure]
  rfl

/-- `simRun` of `g <$> pure a`. -/
theorem simRun_map_pure (cap : ℕ → ℕ) (C : Finset (Fin n)) {α β : Type}
    (g : α → β) (a : α) (sF : AuthGMWState n) :
    simRun cap C (g <$> pure a) sF = PMF.pure (g a, sF) := by
  rw [simRun_map, simRun_pure, PMF.pure_map]

/-- `simRun` of `g <$> (sample p >>= fun a => pure (f a))`. -/
theorem simRun_map_sample_pure (cap : ℕ → ℕ) (C : Finset (Fin n)) {α β γ : Type}
    (g : β → γ) (p : ProbComp α) (f : α → β) (sF : AuthGMWState n) :
    simRun cap C (g <$> (ProbOracleComp.sample p >>= fun a => pure (f a))) sF =
      p.eval.map fun a => (g (f a), sF) := by
  rw [simRun_map, simRun_sample_pure, PMF.map_comp]
  rfl

/-- No-op outer-network `StepOK` wrapper. -/
theorem step_net_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {q : AuthGMWNetQ n}
    {s : AuthGMWSimState n} {sF : AuthGMWState n} {rep : AuthGMWNetR}
    (hI : Inv κ (cap κ) C hH s sF)
    (hreal : ∀ ω, realNetStep κ (cap κ) C q (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) =
      PMF.pure (rep, mkRealSnap κ (cap κ) C (pivot C hH) s sF ω))
    (hideal : simRun cap C (simNet κ (cap κ) C q s) sF = PMF.pure ((rep, s), sF)) :
    StepOK cap κ C hH (.inr (.inr (.outer q))) s sF :=
  step_net_det hreal hideal hI le_rfl

/-- No-op sacrificing-phase outer-network `StepOK` wrapper dispatching via `realSacStep` and
`simSac`. -/
theorem step_sac_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {s : AuthGMWSimState n} {sF : AuthGMWState n}
    (hI : Inv κ (cap κ) C hH s sF) {i : Fin n} (hi : i ∉ C) {q : AuthGMWNetQ n}
    (hqR : ∀ r, realNetStep κ (cap κ) C q r =
      if i ∈ C then PMF.pure (.ack, r) else (realSacStep κ (cap κ) q r).map (.ack, ·))
    (hqS : simNet κ (cap κ) C q s =
      if i ∈ C then pure (.ack, s) else (.ack, ·) <$> simSac κ (cap κ) C q s)
    (hreal : ∀ ω, realSacStep κ (cap κ) q (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) =
      PMF.pure (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω))
    (hideal : simSac κ (cap κ) C q s = pure s) :
    StepOK cap κ C hH (.inr (.inr (.outer q))) s sF :=
  step_net_noop hI (rep := .ack)
    (fun ω => by rw [hqR, ite_eq_right hi, hreal ω, PMF.pure_map])
    (by rw [hqS, ite_eq_right hi, hideal, simRun_map_pure])

/-- Deterministic sacrificing-phase outer-network `StepOK` wrapper dispatching via `realSacStep`
and `simSac`. -/
theorem step_sac_det {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {s : AuthGMWSimState n} {sF : AuthGMWState n}
    {i : Fin n} (hi : i ∉ C) {q : AuthGMWNetQ n} {s' : AuthGMWSimState n}
    (hqR : ∀ r, realNetStep κ (cap κ) C q r =
      if i ∈ C then PMF.pure (.ack, r) else (realSacStep κ (cap κ) q r).map (.ack, ·))
    (hqS : simNet κ (cap κ) C q s =
      if i ∈ C then pure (.ack, s) else (.ack, ·) <$> simSac κ (cap κ) C q s)
    (hreal : ∀ ω, realSacStep κ (cap κ) q (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) =
      PMF.pure (mkRealSnap κ (cap κ) C (pivot C hH) s' sF ω))
    (hideal : simSac κ (cap κ) C q s = pure s')
    (hInv' : Inv κ (cap κ) C hH s' sF)
    (hbud : totalBudget κ (cap κ) C (pivot C hH) (s', sF) ≤
      totalBudget κ (cap κ) C (pivot C hH) (s, sF)) :
    StepOK cap κ C hH (.inr (.inr (.outer q))) s sF :=
  step_net_det (rep := .ack)
    (fun ω => by rw [hqR, ite_eq_right hi, hreal ω, PMF.pure_map])
    (by rw [hqS, ite_eq_right hi, hideal, simRun_map_pure]) hInv' hbud

/-- `mkRealParty` preserves every control flag and ideal-input view for any honest party `i ∉ C`. -/
structure RealPartyFlags (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c) (i : Fin n) : Prop where
  aborted : (mkRealParty κ c C h₀ s sF ω i).aborted = (s.st.party i).aborted
  zeroCommitted : (mkRealParty κ c C h₀ s sF ω i).zeroCommitted = (s.st.party i).zeroCommitted
  started : (mkRealParty κ c C h₀ s sF ω i).started = (s.st.party i).started
  shareCommitted : (mkRealParty κ c C h₀ s sF ω i).shareCommitted = (s.st.party i).shareCommitted
  ready : (mkRealParty κ c C h₀ s sF ω i).ready = (s.st.party i).ready
  sacStarted : (mkRealParty κ c C h₀ s sF ω i).sacStarted = (s.st.party i).sacStarted
  sacProdCommitted :
    (mkRealParty κ c C h₀ s sF ω i).sacProdCommitted = (s.st.party i).sacProdCommitted
  sacCoinCommitted :
    (mkRealParty κ c C h₀ s sF ω i).sacCoinCommitted = (s.st.party i).sacCoinCommitted
  sacCoinOpened : (mkRealParty κ c C h₀ s sF ω i).sacCoinOpened = (s.st.party i).sacCoinOpened
  sacDOpened : (mkRealParty κ c C h₀ s sF ω i).sacDOpened = (s.st.party i).sacDOpened
  sacVOpened : (mkRealParty κ c C h₀ s sF ω i).sacVOpened = (s.st.party i).sacVOpened
  sacVerified : (mkRealParty κ c C h₀ s sF ω i).sacVerified = (s.st.party i).sacVerified
  sacCoinVal : (mkRealParty κ c C h₀ s sF ω i).sacCoinVal = (s.st.party i).sacCoinVal
  sacDVal : (mkRealParty κ c C h₀ s sF ω i).sacDVal = (s.st.party i).sacDVal
  syncMaskCommitted :
    (mkRealParty κ c C h₀ s sF ω i).syncMaskCommitted = (s.st.party i).syncMaskCommitted
  syncVerified : (mkRealParty κ c C h₀ s sF ω i).syncVerified = (s.st.party i).syncVerified
  openStarted : (mkRealParty κ c C h₀ s sF ω i).openStarted = (s.st.party i).openStarted
  openSent : (mkRealParty κ c C h₀ s sF ω i).openSent = (s.st.party i).openSent
  wireCmd : (mkRealParty κ c C h₀ s sF ω i).wireCmd = fun w => sF.wireCmd w i
  inputVal : (mkRealParty κ c C h₀ s sF ω i).inputVal = fun w => sF.inputVal w i
  openVote : (mkRealParty κ c C h₀ s sF ω i).openVote = fun wr => sF.openVote wr.1 wr.2 i
  opened : (mkRealParty κ c C h₀ s sF ω i).opened =
    fun w => if sF.opened w i then sF.wires w else none

/-- Construct `RealPartyFlags` for any honest party `i ∉ C`. -/
theorem mkRealParty_flags (κ c : ℕ) {C : Finset (Fin n)} (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c) {i : Fin n} (hi : i ∉ C) :
    RealPartyFlags κ c C h₀ s sF ω i := by
  by_cases h0 : i = h₀
  · subst h0
    constructor <;> simp [mkRealParty, hi]
  · constructor <;> simp [mkRealParty, hi, h0]

/-- On a started wire, `mkRealParty`'s `wireCmd` equals `s.st.party i`'s `wireCmd`. -/
theorem IdealWF.mkRealParty_wireCmd_of_started {κ c : ℕ} {C : Finset (Fin n)}
    {s : AuthGMWSimState n} {sF : AuthGMWState n}
    (hId : IdealWF c C s sF) {h₀ : Fin n} {i : Fin n} (hi : i ∉ C) (ω : Coins n κ c) {w : ℕ}
    (hst : (s.st.party i).started w = true) :
    (mkRealParty κ c C h₀ s sF ω i).wireCmd w = (s.st.party i).wireCmd w := by
  rw [(mkRealParty_flags κ c h₀ s sF ω hi).wireCmd]
  exact (hId.wireCmdStarted i hi w hst).1.symm

/-- `mkRealParty`'s `opened w` has the same `isNone` as `(s.st.party i).opened w`. -/
theorem IdealWF.mkRealParty_opened_isNone {κ c : ℕ} {C : Finset (Fin n)}
    {s : AuthGMWSimState n} {sF : AuthGMWState n}
    (hId : IdealWF c C s sF) {h₀ : Fin n} {i : Fin n} (hi : i ∉ C) (ω : Coins n κ c)
    (w : ℕ) :
    ((mkRealParty κ c C h₀ s sF ω i).opened w).isNone =
      ((s.st.party i).opened w).isNone := by
  rw [(mkRealParty_flags κ c h₀ s sF ω hi).opened]
  have hs : (if sF.opened w i then sF.wires w else none).isSome =
      ((s.st.party i).opened w).isSome := by
    rw [hId.openedEq i hi w]
    cases ho : sF.opened w i
    · rfl
    · simpa using hId.openedWire w i ho
  rw [← Option.not_isSome, ← Option.not_isSome, hs]

/-- `realPeerPairBit` is the identity on every in-bounds slot other than `.inShare` and `.pad 1`. -/
theorem realPeerPairBit_of_ne (κ c : ℕ) (h₀ : Fin n) (s : AuthGMWSimState n) (sF : AuthGMWState n)
    (ω : Coins n κ c) (h : Fin n) (w : ℕ) {sl : AuthGMWPairSlot} (hib : sl.inBounds κ)
    (hni : sl ≠ .inShare) (hnp : sl ≠ .pad 1) (b : Bool) :
    realPeerPairBit κ c h₀ s sF ω h (mpGMWPairSlot κ w sl) b = b := by
  dsimp only [realPeerPairBit]
  rw [decodePairSlot_encode hib]
  cases sl with
  | inShare => exact absurd rfl hni
  | pad r =>
    have hr : r ≠ 1 := fun he => hnp (by rw [he])
    simp [hr]
  | _ => rfl

/-- `pairMulShare` on `mkRealHMEdge` agrees with `s.hm` for non-pivot `i ≠ h₀` on any in-bounds
slot other than `.input` and `.pad 1`. -/
theorem pairMulShare_mkRealHM_nonPivot_nonIn {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c) {i j : Fin n}
    (hi0 : i ≠ h₀) (hne : i ≠ j) {w : ℕ} {mid : AuthGMWMulId} (hm : mid.inBounds κ)
    (hni : mid ≠ .input) (hnp : mid ≠ .pad 1) :
    pairMulShare (mkRealHMEdge κ c C h₀ s sF ω) i j hne (mpGMWMulId κ w mid) =
      pairMulShare s.hm i j hne (mpGMWMulId κ w mid) := by
  rcases eq_or_ne j h₀ with rfl | hj0
  · refine pairMulShare_mkRealHM_peer_eq κ c C s sF ω hi0 _ (.inr ?_)
    cases mid with
    | input => exact absurd rfl hni
    | pad r =>
      have hr1 : r ≠ 1 := fun h => hnp (by rw [h])
      simp [decodeMulId_encode (mid := .pad r) trivial, hr1]
    | ab | ba | sacAY t | sacYA t => simp [decodeMulId_encode hm]
  · exact pairMulShare_mkRealHM_of_ne_pivot κ c C s sF ω hne hi0 hj0 _

/-- `authGMWSyncSlotReady` is monotone under monotone `started`, `shareCommitted`, `sacStarted`,
and `wireCmd`. -/
theorem syncSlotReady_mono {p p' : AuthGMWPartyState n}
    (hst : ∀ w, p.started w = true → p'.started w = true)
    (hsc : ∀ w, p.shareCommitted w = true → p'.shareCommitted w = true)
    (hss : ∀ w t, p.sacStarted (w, t) = true → p'.sacStarted (w, t) = true)
    (hwc : ∀ w op, p.wireCmd w = some op → p'.wireCmd w = some op)
    {w : ℕ} {k : AuthGMWSyncKind} (hr : authGMWSyncSlotReady p w k = true) :
    authGMWSyncSlotReady p' w k = true := by
  cases k with
  | share => exact hsc w hr
  | locAnd =>
    dsimp only [authGMWSyncSlotReady] at hr ⊢
    split at hr
    · rename_i _ _ hw
      rw [hwc w _ hw]
      exact hst w hr
    · cases hr
  | cross =>
    dsimp only [authGMWSyncSlotReady] at hr ⊢
    split at hr
    · rename_i _ _ hw
      rw [hwc w _ hw]
      exact hsc w hr
    · cases hr
  | sacMask t =>
    dsimp only [authGMWSyncSlotReady] at hr ⊢
    split at hr
    · rename_i _ _ hw
      rw [hwc w _ hw]
      exact hss w t hr
    · cases hr

end Basic

/-! ### `PartyWF` contrapositives and frame helpers -/

section PartyWFFrame

variable {n κ c : ℕ} {i : Fin n} {p : AuthGMWPartyState n}

/-- Uncommitted share implies not ready. -/
theorem PartyWF.not_ready_of_not_sc (hp : PartyWF κ c i p) {w : ℕ}
    (h : p.shareCommitted w = false) : p.ready w = false :=
  Bool.eq_false_iff.mpr fun hr => by simp [hp.readyShareCom w hr] at h

/-- Unstarted wire implies uncommitted share. -/
theorem PartyWF.not_sc_of_not_started (hp : PartyWF κ c i p) {w : ℕ}
    (h : p.started w = false) : p.shareCommitted w = false :=
  Bool.eq_false_iff.mpr fun hs => by simp [hp.shareComStarted w hs] at h

/-- Unstarted sacrifice round implies `sacDOpened = false`. -/
theorem PartyWF.not_sacDOpen_of_not_ss (hp : PartyWF κ c i p) {w t : ℕ}
    (h : p.sacStarted (w, t) = false) : p.sacDOpened (w, t) = false :=
  Bool.eq_false_iff.mpr fun hd => by
    have hs :=
      hp.sacProdWF w t (hp.sacCoinComWF w t (hp.sacCoinOpenWF w t (hp.sacDOpenWF w t hd))).2
    simp [hs] at h

/-- Uncommitted sacrifice coin implies `sacCoinOpened = false`. -/
theorem PartyWF.not_sacCoinOpen_of_not_cc (hp : PartyWF κ c i p) {w t : ℕ}
    (h : p.sacCoinCommitted (w, t) = false) : p.sacCoinOpened (w, t) = false :=
  Bool.eq_false_iff.mpr fun ho => by simp [hp.sacCoinOpenWF w t ho] at h

/-- Unverified sacrifice round on an AND wire implies `ready w = false`. -/
theorem PartyWF.not_ready_of_not_sacVer (hp : PartyWF κ c i p) {w w₁ w₂ t : ℕ}
    (ht : t < κ + 1) (hwc : p.wireCmd w = some (.gate (.and w₁ w₂)))
    (h : p.sacVerified (w, t) = false) : p.ready w = false :=
  Bool.eq_false_iff.mpr fun hr => by simp [hp.readySacVer w w₁ w₂ hr hwc t ht] at h

/-- `PartyWF` depends only on the 14 lifecycle fields. -/
theorem PartyWF.of_same_flags {p' : AuthGMWPartyState n} (hp : PartyWF κ c i p)
    (h1 : p'.started = p.started) (h2 : p'.wireCmd = p.wireCmd)
    (h3 : p'.shareCommitted = p.shareCommitted) (h4 : p'.ready = p.ready)
    (h5 : p'.sacStarted = p.sacStarted) (h6 : p'.sacProdCommitted = p.sacProdCommitted)
    (h7 : p'.sacCoinCommitted = p.sacCoinCommitted) (h8 : p'.sacCoinOpened = p.sacCoinOpened)
    (h9 : p'.sacDOpened = p.sacDOpened) (h10 : p'.sacVOpened = p.sacVOpened)
    (h11 : p'.sacVerified = p.sacVerified) (h12 : p'.syncMaskCommitted = p.syncMaskCommitted)
    (h13 : p'.openStarted = p.openStarted) (h14 : p'.openSent = p.openSent) :
    PartyWF κ c i p' where
  startedLt := h1.symm ▸ hp.startedLt
  startedDeps := h1.symm ▸ h2.symm ▸ h4.symm ▸ hp.startedDeps
  shareComStarted := h3.symm ▸ h1.symm ▸ hp.shareComStarted
  readyShareCom := h4.symm ▸ h3.symm ▸ hp.readyShareCom
  readySacVer := h4.symm ▸ h2.symm ▸ h11.symm ▸ hp.readySacVer
  sacStartedWF := h5.symm ▸ h1.symm ▸ h2.symm ▸ hp.sacStartedWF
  sacProdWF := h6.symm ▸ h5.symm ▸ hp.sacProdWF
  sacCoinComWF := h7.symm ▸ h3.symm ▸ h6.symm ▸ hp.sacCoinComWF
  sacCoinOpenWF := h8.symm ▸ h7.symm ▸ hp.sacCoinOpenWF
  sacDOpenWF := h9.symm ▸ h8.symm ▸ hp.sacDOpenWF
  sacVOpenWF := h10.symm ▸ h9.symm ▸ hp.sacVOpenWF
  sacVerWF := h11.symm ▸ h10.symm ▸ hp.sacVerWF
  syncMaskWF sk hm := by
    rw [h12] at hm
    obtain ⟨a, b, hr⟩ := hp.syncMaskWF sk hm
    exact ⟨a, b, syncSlotReady_mono (fun _ h => h1.symm ▸ h)
      (fun _ h => h3.symm ▸ h) (fun _ _ h => h5.symm ▸ h)
      (fun _ _ h => h2.symm ▸ h) hr⟩
  openStartedWF := h13.symm ▸ h4.symm ▸ hp.openStartedWF
  openSentWF := h14.symm ▸ h13.symm ▸ hp.openSentWF

/-- Update `∀ j ∉ C, PartyWF` after `updParty i p'`. -/
theorem pwf_updParty {C : Finset (Fin n)} {st : AuthGMWHybridState n} {p' : AuthGMWPartyState n}
    (hall : ∀ j ∉ C, PartyWF κ c j (st.party j)) (hp' : i ∉ C → PartyWF κ c i p') :
    ∀ j ∉ C, PartyWF κ c j ((st.updParty i p').party j) := fun j hj => by
  by_cases h : j = i
  · subst h
    rw [updParty_self]
    exact hp' hj
  · rw [updParty_of_ne st h]
    exact hall j hj

end PartyWFFrame

/-! ### `applyPairPeers`, `updPair`, and `HMEdgeMono` -/

section EdgeMono

variable {n : ℕ}

/-- Evaluate `applyPairPeers` on an edge where `edgeParty e role = i`. -/
theorem applyPairPeers_of_edgeParty {i : Fin n} {e : Fin (pairCount n)} {role : Fin 2}
    (hr : edgeParty e role = i) (g : Fin 2 → Fin n → HComMulState → HComMulState)
    (hm : PairMap n) :
    applyPairPeers i g hm e = g role (edgeParty e (1 - role)) (hm e) := by
  dsimp only [applyPairPeers]
  rw [← hr, pairIndex_edgeParty]

/-- Case-split `applyPairPeers i g hm e` into incident vs non-incident. -/
theorem applyPairPeers_cases (i : Fin n) (g : Fin 2 → Fin n → HComMulState → HComMulState)
    (hm : PairMap n) (e : Fin (pairCount n)) :
    (∃ role, edgeParty e role = i ∧
      applyPairPeers i g hm e = g role (edgeParty e (1 - role)) (hm e)) ∨
    ((∀ r, edgeParty e r ≠ i) ∧ applyPairPeers i g hm e = hm e) := by
  dsimp only [applyPairPeers]
  cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | some role => exact .inl ⟨role, pairEmb_of_pairIndex_eq_some hpi, rfl⟩
  | none =>
    refine .inr ⟨fun r hr => ?_, rfl⟩
    rw [← hr, pairIndex_edgeParty] at hpi
    cases hpi

/-- Compose two `applyPairPeers` calls for the same party `i`. -/
theorem applyPairPeers_comp (i : Fin n)
    (g₁ g₂ : Fin 2 → Fin n → HComMulState → HComMulState) (hm : PairMap n) :
    applyPairPeers i g₂ (applyPairPeers i g₁ hm) =
      applyPairPeers i (fun role peer h => g₂ role peer (g₁ role peer h)) hm := by
  funext e
  dsimp only [applyPairPeers]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i <;> rfl

/-- Per-edge write-once monotonicity of `HComMulState`. -/
structure HMEdgeMono (hs hs' : HComMulState) : Prop where
  bits : ∀ r id b, (hs.hcomAnd.hcom.bank r).bits id = some b →
    (hs'.hcomAnd.hcom.bank r).bits id = some b
  req : ∀ mId r sp, (hs.mulSlots mId).req r = some sp → (hs'.mulSlots mId).req r = some sp
  shares : ∀ mId uv, (hs.mulSlots mId).shares = some uv → (hs'.mulSlots mId).shares = some uv
  deliv : ∀ mId r, (hs.mulSlots mId).delivered r = true → (hs'.mulSlots mId).delivered r = true

/-- `HMEdgeMono` is reflexive. -/
theorem HMEdgeMono.refl (hs : HComMulState) : HMEdgeMono hs hs :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

/-- `HMEdgeMono` is transitive. -/
theorem HMEdgeMono.trans {a b d : HComMulState} (h1 : HMEdgeMono a b) (h2 : HMEdgeMono b d) :
    HMEdgeMono a d :=
  ⟨fun r id v h => h2.bits r id v (h1.bits r id v h),
   fun m r sp h => h2.req m r sp (h1.req m r sp h),
   fun m uv h => h2.shares m uv (h1.shares m uv h),
   fun m r h => h2.deliv m r (h1.deliv m r h)⟩

/-- `hmStep role (.commit id b)` is a no-op when `id` is out of bounds or already committed. -/
theorem hmCommit_eq_self {hs : HComMulState} {role : Fin 2} {id : ℕ} (b : Bool)
    (h : ¬ (id < (hs.hcomAnd.hcom.bank role).cap ∧
      (hs.hcomAnd.hcom.bank role).bits id = none)) :
    hmStep role (.commit id b) hs = hs := by
  dsimp only [hmStep, HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepSender]
  have hf : (decide (id < (hs.hcomAnd.hcom.bank role).cap) &&
      ((hs.hcomAnd.hcom.bank role).bits id).isNone) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Option.isNone_eq_false_iff,
      Option.isSome_iff_ne_none]
    tauto
  simp [hf]

/-- `hmStep role (.commit id b)` is `HMEdgeMono`. -/
theorem HMEdgeMono.commit (hs : HComMulState) (role : Fin 2) (id : ℕ) (b : Bool) :
    HMEdgeMono hs (hmStep role (.commit id b) hs) := by
  by_cases hg : id < (hs.hcomAnd.hcom.bank role).cap ∧ (hs.hcomAnd.hcom.bank role).bits id = none
  · rw [hmStep, HComMulState.stepInput_commit_eq hg.1 hg.2]
    exact ⟨fun _ _ _ h => HComMulState.setBankBit_bits_mono hg.2 h, fun _ _ _ h => h,
      fun _ _ h => h, fun _ _ h => h⟩
  · rw [hmCommit_eq_self b hg]
    exact .refl hs

/-- `hmSetOpened` preserves `bits` on every bank. -/
theorem hmSetOpened_bits (hs : HComMulState) (role : Fin 2) (ids : List ℕ) (v : Bool) (r : Fin 2) :
    ((hmSetOpened hs role ids v).hcomAnd.hcom.bank r).bits = (hs.hcomAnd.hcom.bank r).bits := by
  by_cases h : r = role <;> simp [hmSetOpened, h]

/-- `hmSetOpened` is `HMEdgeMono`. -/
theorem HMEdgeMono.setOpened (hs : HComMulState) (role : Fin 2) (ids : List ℕ) (v : Bool) :
    HMEdgeMono hs (hmSetOpened hs role ids v) :=
  ⟨fun r _ _ h => by rwa [hmSetOpened_bits], fun _ _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

/-- `hmSimProveAnd` leaves `hcom` and `mulSlots` and `corrupt` unchanged. -/
theorem hmSimProveAnd_hcom_mul (role : Fin 2) (a b d : ℕ) (hs : HComMulState) :
    (hmSimProveAnd role a b d hs).hcomAnd.hcom = hs.hcomAnd.hcom ∧
      (hmSimProveAnd role a b d hs).mulSlots = hs.mulSlots ∧
      (hmSimProveAnd role a b d hs).corrupt = hs.corrupt ∧
      (hmSimProveAnd role a b d hs).cap = hs.cap := by
  dsimp only [hmSimProveAnd, HComAndState.setAnd, HComMulState.cap]
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- `hmSimProveAnd` is `HMEdgeMono`. -/
theorem HMEdgeMono.simProveAnd (hs : HComMulState) (role : Fin 2) (a b d : ℕ) :
    HMEdgeMono hs (hmSimProveAnd role a b d hs) := by
  obtain ⟨hh, hm, _, _⟩ := hmSimProveAnd_hcom_mul role a b d hs
  exact ⟨fun _ _ _ h => by rwa [hh], fun _ _ _ h => by rwa [hm],
    fun _ _ h => by rwa [hm], fun _ _ h => by rwa [hm]⟩

/-- `hmStep role (.reqMul mId sp)` is `HMEdgeMono`. -/
theorem HMEdgeMono.reqMul (hs : HComMulState) (role : Fin 2) (mId : ℕ) (sp : MulSpec) :
    HMEdgeMono hs (hmStep role (.reqMul mId sp) hs) := by
  dsimp only [hmStep, HComMulState.stepInput]
  split_ifs with hg
  · have hn := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hg).2
    refine ⟨fun _ _ _ h => h, fun m r sp' h => ?_, fun m uv h => ?_, fun m r h => ?_⟩
    · by_cases hm : m = mId
      · subst hm
        simp only [HComMulState.setMul, Function.update_self]
        exact update_option_mono hn h
      · simpa [HComMulState.setMul, Function.update_of_ne hm] using h
    · by_cases hm : m = mId <;> simpa [HComMulState.setMul, hm] using h
    · by_cases hm : m = mId <;> simpa [HComMulState.setMul, hm] using h
  · exact .refl hs

/-- Build `SubMono` from `mh` bit-monotonicity and pointwise `HMEdgeMono`. -/
theorem SubMono.of_edge {s s' : AuthGMWSimState n}
    (hmh : ∀ k id b, (s.mh.bank k).bits id = some b → (s'.mh.bank k).bits id = some b)
    (hhm : ∀ e, HMEdgeMono (s.hm e) (s'.hm e)) : SubMono s s' :=
  ⟨hmh, fun e => (hhm e).bits, fun e => (hhm e).req, fun e => (hhm e).shares,
    fun e => (hhm e).deliv⟩

/-- `applyPairPeers` is pointwise `HMEdgeMono` when `g` is. -/
theorem hmEdgeMono_applyPairPeers (i : Fin n)
    (g : Fin 2 → Fin n → HComMulState → HComMulState) (hm : PairMap n)
    (hg : ∀ role peer hs, HMEdgeMono hs (g role peer hs)) (e : Fin (pairCount n)) :
    HMEdgeMono (hm e) (applyPairPeers i g hm e) := by
  dsimp only [applyPairPeers]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | none => exact .refl _
  | some role => exact hg role _ _

/-- `updPair` is pointwise `HMEdgeMono` when `g` is. -/
theorem hmEdgeMono_updPair {i j : Fin n} (hne : i ≠ j)
    (g : Fin 2 → HComMulState → HComMulState) (hm : PairMap n)
    (hg : ∀ role hs, HMEdgeMono hs (g role hs)) (e : Fin (pairCount n)) :
    HMEdgeMono (hm e) (updPair i j hne g hm e) := by
  dsimp only [updPair]
  by_cases he : e = findPair i j hne
  · subst he
    rw [Function.update_self]
    exact hg _ _
  · rw [Function.update_of_ne he]
    exact .refl _

/-- `mhCommitCrossAll` is write-once on `bits`. -/
theorem mhCommitCrossAll_bits_mono (κ w : ℕ) (i : Fin n) (cross : Fin n → Bool)
    (mh : MultiHComState n) {k : Fin n} {id : ℕ} {v : Bool}
    (hv : (mh.bank k).bits id = some v) :
    ((mhCommitCrossAll κ w i cross mh).bank k).bits id = some v := by
  have haux : ∀ (l : List (Fin n)) (m : MultiHComState n), (m.bank k).bits id = some v →
      ((l.foldl (fun acc j =>
        if i ≠ j then mhCommit acc i (mpGMWMultiSlot n κ w (.cross j)) (cross j)
        else acc) m).bank k).bits id = some v := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons j rest ih =>
      intro m hm
      simp only [List.foldl_cons]
      by_cases hij : i ≠ j
      · rw [ite_eq_left hij]
        exact ih _ (mhCommit_bits_mono m i _ _ hm)
      · rw [ite_eq_right hij]
        exact ih _ hm
  exact haux (List.finRange n) mh hv

/-- `mhCommit` preserves `opened` on every bank. -/
theorem mhCommit_opened (mh : MultiHComState n) (i : Fin n) (id : ℕ) (b : Bool) (k : Fin n) :
    ((mhCommit mh i id b).bank k).opened = (mh.bank k).opened := by
  dsimp only [mhCommit, MultiHComState.stepInput]
  split_ifs
  · by_cases h : k = i <;> simp [h]
  · rfl

/-- `mhCommit` preserves banks of all `k ≠ i`. -/
theorem mhCommit_bank_of_ne (mh : MultiHComState n) {i k : Fin n} (hk : k ≠ i)
    (id : ℕ) (b : Bool) : (mhCommit mh i id b).bank k = mh.bank k := by
  dsimp only [mhCommit, MultiHComState.stepInput]
  split_ifs
  · exact Function.update_of_ne hk _ _
  · rfl

/-- `mhSetOpened` preserves banks of all `k ≠ i`. -/
theorem mhSetOpened_bank_of_ne (mh : MultiHComState n) {i k : Fin n} (hk : k ≠ i)
    (ids : List ℕ) (v : Bool) : (mhSetOpened mh i ids v).bank k = mh.bank k :=
  Function.update_of_ne hk _ _

/-- Linear opening step on `MultiHComState` equals `mhSetOpened` when `ids` are committed. -/
theorem mhOpenLin_eq {mh : MultiHComState n} {i : Fin n} {ids : List ℕ} {v : Bool}
    (hall : (mh.bank i).allCommitted ids = true) (hv : xorBits (mh.bank i).bits ids = v) :
    (mh.stepInput i (.openLin ids)).2 = mhSetOpened mh i ids v := by
  subst hv
  exact congrArg Prod.snd (MultiHComState.stepInput_openLin_eq hall)

/-- Linear opening step on `HComMulState` equals `hmSetOpened` when `ids` are committed. -/
theorem hmOpenLin_eq {hs : HComMulState} {role : Fin 2} {ids : List ℕ} {v : Bool}
    (hall : (hs.hcomAnd.hcom.bank role).allCommitted ids = true)
    (hv : xorBits (hs.hcomAnd.hcom.bank role).bits ids = v) :
    hmStep role (.openLin ids) hs = hmSetOpened hs role ids v := by
  subst hv
  exact congrArg Prod.snd (HComMulState.stepInput_openLin_eq hall)

/-- `hmSetOpened` preserves `bank r`'s `cap`. -/
theorem hmSetOpened_bank_cap (hs : HComMulState) (role : Fin 2) (ids : List ℕ) (v : Bool)
    (r : Fin 2) :
    ((hmSetOpened hs role ids v).hcomAnd.hcom.bank r).cap = (hs.hcomAnd.hcom.bank r).cap := by
  by_cases h : r = role <;> simp [hmSetOpened, h]

/-- `hmSetOpened` preserves `bank r` on other roles `r ≠ role`. -/
theorem hmSetOpened_bank_of_ne (hs : HComMulState) {role r : Fin 2} (hr : r ≠ role)
    (ids : List ℕ) (v : Bool) :
    (hmSetOpened hs role ids v).hcomAnd.hcom.bank r = hs.hcomAnd.hcom.bank r :=
  Function.update_of_ne hr _ _

/-- `hmStep role (.commit id b)` preserves `opened` on every role. -/
theorem hmCommit_opened (hs : HComMulState) (role : Fin 2) (id : ℕ) (b : Bool) (r : Fin 2) :
    ((hmStep role (.commit id b) hs).hcomAnd.hcom.bank r).opened =
      (hs.hcomAnd.hcom.bank r).opened := by
  by_cases hg : id < (hs.hcomAnd.hcom.bank role).cap ∧ (hs.hcomAnd.hcom.bank role).bits id = none
  · rw [hmStep, HComMulState.stepInput_commit_eq hg.1 hg.2, HComMulState.setBankBit_opened]
  · rw [hmCommit_eq_self b hg]

/-- `hmStep role (.commit id b)` preserves `mulSlots`. -/
theorem hmCommit_mulSlots (hs : HComMulState) (role : Fin 2) (id : ℕ) (b : Bool) :
    (hmStep role (.commit id b) hs).mulSlots = hs.mulSlots := by
  by_cases hg : id < (hs.hcomAnd.hcom.bank role).cap ∧ (hs.hcomAnd.hcom.bank role).bits id = none
  · rw [hmStep, HComMulState.stepInput_commit_eq hg.1 hg.2]
    rfl
  · rw [hmCommit_eq_self b hg]

/-- `hmStep role (.commit id b)` equals `setBankBit role id b` when `id` is in bounds and unset.
-/
theorem hmCommit_step_eq {hs : HComMulState} {role : Fin 2} {id : ℕ} (b : Bool)
    (hlt : id < (hs.hcomAnd.hcom.bank role).cap)
    (hnone : (hs.hcomAnd.hcom.bank role).bits id = none) :
    hmStep role (.commit id b) hs = hs.setBankBit role id b :=
  congrArg Prod.snd (HComMulState.stepInput_commit_eq hlt hnone)

/-- `hmStep role (.commit id b)` leaves the opposite role's bank `r ≠ role` unchanged. -/
theorem hmCommit_bank_of_ne (hs : HComMulState) {role r : Fin 2} (hr : r ≠ role)
    (id : ℕ) (b : Bool) :
    (hmStep role (.commit id b) hs).hcomAnd.hcom.bank r = hs.hcomAnd.hcom.bank r := by
  by_cases h : id < (hs.hcomAnd.hcom.bank role).cap ∧ (hs.hcomAnd.hcom.bank role).bits id = none
  · rw [hmStep, HComMulState.stepInput_commit_eq h.1 h.2, HComMulState.setBankBit_bank_of_ne _ hr]
  · rw [hmCommit_eq_self b h]

/-- Structural frame properties of `applyPairPeers` committing `id` across all peers of `i`:
per-edge `HMEdgeMono`, unchanged `mulSlots`, unchanged `opened`, and unchanged `bits` on
non-incident roles. -/
theorem applyPairPeers_commit_props (i : Fin n) (hm : PairMap n) (id : ℕ) (b : Fin n → Bool) :
    let g : Fin 2 → Fin n → HComMulState → HComMulState :=
      fun rl j h => hmStep rl (.commit id (b j)) h
    (∀ e, HMEdgeMono (hm e) (applyPairPeers i g hm e)) ∧
    (∀ e, (applyPairPeers i g hm e).mulSlots = (hm e).mulSlots) ∧
    (∀ e rl, ((applyPairPeers i g hm e).hcomAnd.hcom.bank rl).opened =
      ((hm e).hcomAnd.hcom.bank rl).opened) ∧
    (∀ e rl, edgeParty e rl ≠ i →
      ((applyPairPeers i g hm e).hcomAnd.hcom.bank rl).bits =
        ((hm e).hcomAnd.hcom.bank rl).bits) := by
  intro g
  refine ⟨hmEdgeMono_applyPairPeers i g hm fun rl _ hs => HMEdgeMono.commit hs rl _ _,
    fun e => ?_, fun e rl => ?_, fun e rl hrl => ?_⟩
  · rcases applyPairPeers_cases i g hm e with ⟨_, _, he⟩ | ⟨_, he⟩
    · exact he ▸ hmCommit_mulSlots _ _ _ _
    · exact congrArg HComMulState.mulSlots he
  · rcases applyPairPeers_cases i g hm e with ⟨_, _, he⟩ | ⟨_, he⟩
    · exact he ▸ hmCommit_opened _ _ _ _ rl
    · exact congrArg (fun x => (x.hcomAnd.hcom.bank rl).opened) he
  · rcases applyPairPeers_cases i g hm e with ⟨role, hrole, he⟩ | ⟨_, he⟩
    · rw [he, hmCommit_bank_of_ne (role := role) (r := rl) _ fun h => hrl (h ▸ hrole)]
    · rw [he]

/-- `hmStep role (.reqMul mId sp)` preserves `hcomAnd`. -/
theorem hmReqMul_hcomAnd (hs : HComMulState) (role : Fin 2) (mId : ℕ) (sp : MulSpec) :
    (hmStep role (.reqMul mId sp) hs).hcomAnd = hs.hcomAnd := by
  dsimp only [hmStep, HComMulState.stepInput]
  split_ifs <;> rfl

/-- `hmStep role (.reqMul mId sp)` preserves `outCommitted` and `shares` and `delivered`. -/
theorem hmReqMul_mulMeta (hs : HComMulState) (role : Fin 2) (mId : ℕ) (sp : MulSpec) (m : ℕ) :
    ((hmStep role (.reqMul mId sp) hs).mulSlots m).shares = (hs.mulSlots m).shares ∧
    ((hmStep role (.reqMul mId sp) hs).mulSlots m).outCommitted = (hs.mulSlots m).outCommitted ∧
    ((hmStep role (.reqMul mId sp) hs).mulSlots m).delivered = (hs.mulSlots m).delivered := by
  dsimp only [hmStep, HComMulState.stepInput]
  split_ifs
  · by_cases hm : m = mId <;> simp [HComMulState.setMul, hm]
  · exact ⟨rfl, rfl, rfl⟩

/-- `hmStep role (.reqMul mId sp)` updates slot `mId`'s `req role` when in bounds and unset. -/
theorem hmReqMul_step_eq {hs : HComMulState} {role : Fin 2} {mId : ℕ} {sp : MulSpec}
    (hlt : mId < hs.cap) (hib : sp.inBounds hs.cap = true)
    (hnone : (hs.mulSlots mId).req role = none) :
    hmStep role (.reqMul mId sp) hs =
      hs.setMul mId { hs.mulSlots mId with
        req := Function.update (hs.mulSlots mId).req role (some sp) } :=
  congrArg Prod.snd (HComMulState.stepInput_reqMul_eq hlt hib hnone)

/-- `hmStep role (.reqMul mId sp)` leaves the opposite role's `req r` (`r ≠ role`) unchanged. -/
theorem hmReqMul_req_of_ne (hs : HComMulState) {role r : Fin 2} (hr : r ≠ role)
    (mId : ℕ) (sp : MulSpec) (m : ℕ) :
    ((hmStep role (.reqMul mId sp) hs).mulSlots m).req r = (hs.mulSlots m).req r := by
  dsimp only [hmStep, HComMulState.stepInput]
  split_ifs
  · by_cases hm : m = mId <;> simp [HComMulState.setMul, hm, hr]
  · rfl

/-- `HMEdgeSound` implies `shares = none` whenever either `req role = none`. -/
theorem HMEdgeSound.shares_none_of_req_none {κ c : ℕ} {C : Finset (Fin n)} {h₀ : Fin n}
    {e : Fin (pairCount n)} {hs : HComMulState} (h : HMEdgeSound κ c C h₀ e hs)
    {mId : ℕ} {role : Fin 2} (hq : (hs.mulSlots mId).req role = none) :
    (hs.mulSlots mId).shares = none := by
  cases huv : (hs.mulSlots mId).shares with
  | none => rfl
  | some uv =>
    obtain ⟨sp, _, _, h0, h1, _⟩ := h.sharesSound mId uv huv
    fin_cases role
    · simp [h0] at hq
    · simp [h1] at hq

/-- `HMSound.cap` specialized to `HComMulState.cap`. -/
theorem HMSound.edgeCap {κ c : ℕ} {C : Finset (Fin n)} {h₀ : Fin n} {hm : PairMap n}
    (h : HMSound κ c C h₀ hm) (e : Fin (pairCount n)) :
    (hm e).cap = 1 + mpGMWPairStride κ * c :=
  h.cap e 0

/-- `applyPairPeers` preserves `opened` on every role not belonging to `i` when `g` only alters
`role`'s `opened`. -/
theorem applyPairPeers_opened_of_ne {i : Fin n}
    {g : Fin 2 → Fin n → HComMulState → HComMulState} {hm : PairMap n}
    (hg : ∀ role peer hs r, r ≠ role →
      ((g role peer hs).hcomAnd.hcom.bank r).opened = (hs.hcomAnd.hcom.bank r).opened)
    {e : Fin (pairCount n)} {r : Fin 2} (hr : edgeParty e r ≠ i) :
    ((applyPairPeers i g hm e).hcomAnd.hcom.bank r).opened =
      ((hm e).hcomAnd.hcom.bank r).opened := by
  rcases applyPairPeers_cases i g hm e with ⟨role, hri, heq⟩ | ⟨_, heq⟩
  · rw [heq]
    exact hg role _ _ r (fun h => hr (h ▸ hri))
  · rw [heq]

/-- `updPair` preserves `opened` on every role not belonging to `i` when `g` only alters `role`. -/
theorem updPair_opened_of_ne {i j : Fin n} (hne : i ≠ j)
    {g : Fin 2 → HComMulState → HComMulState} {hm : PairMap n}
    (hg : ∀ role hs r, r ≠ role →
      ((g role hs).hcomAnd.hcom.bank r).opened = (hs.hcomAnd.hcom.bank r).opened)
    {e : Fin (pairCount n)} {r : Fin 2} (hr : edgeParty e r ≠ i) :
    ((updPair i j hne g hm e).hcomAnd.hcom.bank r).opened =
      ((hm e).hcomAnd.hcom.bank r).opened := by
  dsimp only [updPair]
  by_cases he : e = findPair i j hne
  · subst he
    rw [Function.update_self]
    exact hg _ _ r (fun h => hr (h ▸ edgeParty_findPair_self hne))
  · rw [Function.update_of_ne he]

end EdgeMono

/-! ### Single-party `updParty` invariant frame lemmas -/

section InvFrame

variable {n κ c : ℕ} {C : Finset (Fin n)} {hH : (Finset.univ \ C).Nonempty}
  {s s' : AuthGMWSimState n} {sF : AuthGMWState n}

/-- `IdealWF` frame lemma for `s'.st = s.st.updParty i p'` with unchanged `sF`. -/
theorem IdealWF.of_updParty (h : IdealWF c C s sF) {i : Fin n} {p' : AuthGMWPartyState n}
    (hst : s'.st = s.st.updParty i p')
    (hrd : i ∉ C → p'.ready = (s.st.party i).ready)
    (hab : i ∉ C → p'.aborted = (s.st.party i).aborted)
    (hop : i ∉ C → p'.opened = (s.st.party i).opened)
    (hws : i ∉ C → ∀ w, p'.started w = true →
      p'.wireCmd w = sF.wireCmd w i ∧ (p'.wireCmd w).isSome = true)
    (hwn : i ∉ C → ∀ w, p'.started w = false → p'.wireCmd w = none)
    (hos : i ∉ C → p'.openStarted = (s.st.party i).openStarted) :
    IdealWF c C s' sF where
  capF := h.capF
  cmdInBounds := h.cmdInBounds
  cmdInputVal := h.cmdInputVal
  cmdNoneInputNone := h.cmdNoneInputNone
  openedWire := h.openedWire
  corruptCmdNone := h.corruptCmdNone
  readyEq j hj w := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self, hrd hj]
      exact h.readyEq j hj w
    · rw [hst, updParty_of_ne _ hji]
      exact h.readyEq j hj w
  abortedEq j hj := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self, hab hj]
      exact h.abortedEq j hj
    · rw [hst, updParty_of_ne _ hji]
      exact h.abortedEq j hj
  openedEq j hj w := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self, hop hj]
      exact h.openedEq j hj w
    · rw [hst, updParty_of_ne _ hji]
      exact h.openedEq j hj w
  wireCmdStarted j hj w hs := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self] at hs ⊢
      exact hws hj w hs
    · rw [hst, updParty_of_ne _ hji] at hs ⊢
      exact h.wireCmdStarted j hj w hs
  wireCmdNotStarted j hj w hs := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self] at hs ⊢
      exact hwn hj w hs
    · rw [hst, updParty_of_ne _ hji] at hs ⊢
      exact h.wireCmdNotStarted j hj w hs
  openStartedVote j hj w r ho := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self, hos hj] at ho
      exact h.openStartedVote j hj w r ho
    · rw [hst, updParty_of_ne _ hji] at ho
      exact h.openStartedVote j hj w r ho
  openReadyStarted j hj w r := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self, hos hj]
      exact h.openReadyStarted j hj w r
    · rw [hst, updParty_of_ne _ hji]
      exact h.openReadyStarted j hj w r

/-- `IdealWF` shortcut when `updParty i p'` leaves all six `IdealWF`-tracked fields unchanged. -/
theorem IdealWF.of_updParty_same (h : IdealWF c C s sF) {i : Fin n}
    {p' : AuthGMWPartyState n} (hst : s'.st = s.st.updParty i p')
    (hrd : p'.ready = (s.st.party i).ready) (hab : p'.aborted = (s.st.party i).aborted)
    (hop : p'.opened = (s.st.party i).opened) (hs : p'.started = (s.st.party i).started)
    (hwc : p'.wireCmd = (s.st.party i).wireCmd)
    (hos : p'.openStarted = (s.st.party i).openStarted) :
    IdealWF c C s' sF :=
  h.of_updParty hst (fun _ => hrd) (fun _ => hab) (fun _ => hop)
    (fun hi w hw => hwc.symm ▸ h.wireCmdStarted i hi w (hs ▸ hw))
    (fun hi w hw => hwc.symm ▸ h.wireCmdNotStarted i hi w (hs ▸ hw))
    (fun _ => hos)

/-- `HonestOcc` frame lemma for `s'.st = s.st.updParty i p'` under `SubMono s s'`. -/
theorem HonestOcc.of_updParty {h₀ : Fin n} (ho : HonestOcc κ C h₀ s) (hm : SubMono s s')
    {i : Fin n} {p' : AuthGMWPartyState n} (hst : s'.st = s.st.updParty i p')
    (hmhOther : ∀ j ∉ C, j ≠ i → (s'.mh.bank j).bits = (s.mh.bank j).bits)
    (hmhSelf : i ∉ C → ∀ w sl, sl.inBounds κ →
      ((s'.mh.bank i).bits (mpGMWMultiSlot n κ w sl)).isSome = honMHOcc i p' w sl)
    (hpzOther : ∀ e r, edgeParty e r ∉ C → edgeParty e r ≠ i →
      ((s'.hm e).hcomAnd.hcom.bank r).bits = ((s.hm e).hcomAnd.hcom.bank r).bits)
    (hpzSelf : i ∉ C → ∀ e r, edgeParty e r = i →
      (((s'.hm e).hcomAnd.hcom.bank r).bits mpGMWPairZero).isSome = p'.zeroCommitted)
    (hocOther : ∀ e r, edgeParty e r ∉ C → edgeParty e r ≠ i → ∀ mId,
      ((s'.hm e).mulSlots mId).outCommitted r = ((s.hm e).mulSlots mId).outCommitted r)
    (hpSelf : i ∉ C → ∀ e r, edgeParty e r = i → ∀ w sl, sl.inBounds κ →
      (((s'.hm e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl)).isSome =
        honPairOcc κ i (edgeParty e (1 - r)) p' (s'.hm e) r w sl)
    (hmrOther : ∀ e r, edgeParty e r ∉ C → edgeParty e r ≠ i → ∀ mId,
      ((s'.hm e).mulSlots mId).req r = ((s.hm e).mulSlots mId).req r)
    (hmrSelf : i ∉ C → ∀ e r, edgeParty e r = i → ∀ w mid, mid.inBounds κ →
      ((s'.hm e).mulSlots (mpGMWMulId κ w mid)).req r =
        honMulReq κ i (edgeParty e (1 - r)) r p' w mid)
    (hinOwn : i ∉ C → ∀ w, p'.shareCommitted w = true → p'.wireCmd w = some (.input i) →
      ∀ j (hne : i ≠ j),
        ((s'.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w .input)).delivered
          (pairRoleOf i j) = true)
    (hinOth : i ∉ C → ∀ w owner, p'.shareCommitted w = true → p'.wireCmd w = some (.input owner) →
      ∀ hne : i ≠ owner,
        ((s'.hm (findPair i owner hne)).mulSlots (mpGMWMulId κ w .input)).delivered
          (pairRoleOf i owner) = true)
    (handD : i ∉ C → ∀ w w₁ w₂, p'.shareCommitted w = true →
      p'.wireCmd w = some (.gate (.and w₁ w₂)) →
      ∀ j (hne : i ≠ j),
        ((s'.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w .ab)).delivered
          (pairRoleOf i j) = true ∧
        ((s'.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w .ba)).delivered
          (pairRoleOf i j) = true)
    (hsacD : i ∉ C → ∀ w t, p'.sacProdCommitted (w, t) = true → ∀ j (hne : i ≠ j),
      ((s'.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w (.sacAY t))).delivered
        (pairRoleOf i j) = true ∧
      ((s'.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w (.sacYA t))).delivered
        (pairRoleOf i j) = true)
    (hosD : i ∉ C → ∀ w r (hne : i ≠ r), p'.openSent (w, r) = true →
      ((s'.hm (findPair i r hne)).mulSlots (mpGMWMulId κ w (.pad (pairRoleOf r i)))).delivered
        (pairRoleOf i r) = true)
    (hlin : ∀ e r, edgeParty e r ∉ C → ∀ w rRole d,
      ((s'.hm e).hcomAnd.hcom.bank r).opened (mpGMWPairLinOpen κ w rRole) = some d →
        rRole = 1 - r ∧ (s'.st.party (edgeParty e r)).openSent (w, edgeParty e (1 - r)) = true ∧
          (edgeParty e r = h₀ → edgeParty e (1 - r) ∉ C →
            d = s'.pivotOpenD (w, edgeParty e (1 - r))))
    (hsmMono : i ∉ C → ∀ sk, (s.st.party i).syncMaskCommitted sk = true →
      p'.syncMaskCommitted sk = true) :
    HonestOcc κ C h₀ s' where
  mhOcc j hj w sl hib := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self]
      exact hmhSelf hj w sl hib
    · rw [hst, updParty_of_ne _ hji, hmhOther j hj hji]
      exact ho.mhOcc j hj w sl hib
  pairZeroOcc e r hr := by
    by_cases hri : edgeParty e r = i
    · rw [hst, hri, updParty_self]
      exact hpzSelf (hri ▸ hr) e r hri
    · rw [hst, updParty_of_ne _ hri, hpzOther e r hr hri]
      exact ho.pairZeroOcc e r hr
  pairOcc e r hr w sl hib := by
    by_cases hri : edgeParty e r = i
    · rw [hst, hri, updParty_self]
      exact hpSelf (hri ▸ hr) e r hri w sl hib
    · rw [hst, updParty_of_ne _ hri, hpzOther e r hr hri, ho.pairOcc e r hr w sl hib]
      cases sl <;> simp [honPairOcc, hocOther e r hr hri]
  mulReq e r hr w mid hib := by
    by_cases hri : edgeParty e r = i
    · rw [hst, hri, updParty_self]
      exact hmrSelf (hri ▸ hr) e r hri w mid hib
    · rw [hst, updParty_of_ne _ hri, hmrOther e r hr hri]
      exact ho.mulReq e r hr w mid hib
  inOwnerDeliv j hj w hsc hwc k hne := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self] at hsc hwc
      exact hinOwn hj w hsc hwc k hne
    · rw [hst, updParty_of_ne _ hji] at hsc hwc
      exact hm.hmDeliv _ _ _ (ho.inOwnerDeliv j hj w hsc hwc k hne)
  inOtherDeliv j hj w ow hsc hwc hne := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self] at hsc hwc
      exact hinOth hj w ow hsc hwc hne
    · rw [hst, updParty_of_ne _ hji] at hsc hwc
      exact hm.hmDeliv _ _ _ (ho.inOtherDeliv j hj w ow hsc hwc hne)
  andDeliv j hj w w₁ w₂ hsc hwc k hne := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self] at hsc hwc
      exact handD hj w w₁ w₂ hsc hwc k hne
    · rw [hst, updParty_of_ne _ hji] at hsc hwc
      exact (ho.andDeliv j hj w w₁ w₂ hsc hwc k hne).imp (hm.hmDeliv _ _ _) (hm.hmDeliv _ _ _)
  sacProdDeliv j hj w t hsp k hne := by
    rcases eq_or_ne j i with rfl | hji
    · exact hsacD hj w t (by rwa [hst, updParty_self] at hsp) k hne
    · rw [hst, updParty_of_ne _ hji] at hsp
      exact (ho.sacProdDeliv j hj w t hsp k hne).imp (hm.hmDeliv _ _ _) (hm.hmDeliv _ _ _)
  openSentDeliv j hj w r hne hos := by
    rcases eq_or_ne j i with rfl | hji
    · exact hosD hj w r hne (by rwa [hst, updParty_self] at hos)
    · rw [hst, updParty_of_ne _ hji] at hos
      exact hm.hmDeliv _ _ _ (ho.openSentDeliv j hj w r hne hos)
  linOpenInv := hlin
  respHon sk z hs hr := by
    rw [hst] at hr ⊢
    refine (ho.respHon sk z hs hr).imp id fun hsm => ?_
    by_cases hsi : sk.sender = i
    · rw [hsi, updParty_self]
      exact hsmMono (hsi ▸ hs) sk (hsi ▸ hsm)
    · rwa [updParty_of_ne _ hsi]

/-- `linOpenInv` preservation when `mpGMWPairLinOpen` entries, `openSent`, and `pivotOpenD` are
unchanged. -/
theorem HonestOcc.linOpenInv_of_same {h₀ : Fin n} (ho : HonestOcc κ C h₀ s)
    {i : Fin n} {p' : AuthGMWPartyState n} (hst : s'.st = s.st.updParty i p')
    (hos : i ∉ C → p'.openSent = (s.st.party i).openSent)
    (hpO : s'.pivotOpenD = s.pivotOpenD)
    (hop : ∀ e r, edgeParty e r ∉ C → ∀ w rRole,
      ((s'.hm e).hcomAnd.hcom.bank r).opened (mpGMWPairLinOpen κ w rRole) =
        ((s.hm e).hcomAnd.hcom.bank r).opened (mpGMWPairLinOpen κ w rRole)) :
    ∀ e r, edgeParty e r ∉ C → ∀ w rRole d,
      ((s'.hm e).hcomAnd.hcom.bank r).opened (mpGMWPairLinOpen κ w rRole) = some d →
        rRole = 1 - r ∧ (s'.st.party (edgeParty e r)).openSent (w, edgeParty e (1 - r)) = true ∧
          (edgeParty e r = h₀ → edgeParty e (1 - r) ∉ C →
            d = s'.pivotOpenD (w, edgeParty e (1 - r))) := fun e r hr w rRole d hd => by
  rw [hop e r hr w rRole] at hd
  have hos' : (s'.st.party (edgeParty e r)).openSent =
      (s.st.party (edgeParty e r)).openSent := by
    rw [hst]
    by_cases hri : edgeParty e r = i
    · rw [hri, updParty_self, hos (hri ▸ hr)]
    · rw [updParty_of_ne _ hri]
  rw [hos', hpO]
  exact ho.linOpenInv e r hr w rRole d hd

/-- `HonestOcc` shortcut when `updParty i p'` preserves `mh.bits`, `hm`, `pivotOpenD`, and all
occupancy/delivery flags. -/
theorem HonestOcc.of_updParty_same_occ {h₀ : Fin n} (ho : HonestOcc κ C h₀ s)
    {i : Fin n} {p' : AuthGMWPartyState n} (hst : s'.st = s.st.updParty i p')
    (hmh : ∀ k, (s'.mh.bank k).bits = (s.mh.bank k).bits) (hhm : s'.hm = s.hm)
    (hpO : s'.pivotOpenD = s.pivotOpenD)
    (hz : p'.zeroCommitted = (s.st.party i).zeroCommitted)
    (hs : p'.started = (s.st.party i).started)
    (hwc : p'.wireCmd = (s.st.party i).wireCmd)
    (hsc : p'.shareCommitted = (s.st.party i).shareCommitted)
    (hss : p'.sacStarted = (s.st.party i).sacStarted)
    (hsp : p'.sacProdCommitted = (s.st.party i).sacProdCommitted)
    (hcc : p'.sacCoinCommitted = (s.st.party i).sacCoinCommitted)
    (hsm : p'.syncMaskCommitted = (s.st.party i).syncMaskCommitted)
    (hos : p'.openStarted = (s.st.party i).openStarted)
    (hsn : p'.openSent = (s.st.party i).openSent) :
    HonestOcc κ C h₀ s' :=
  have hm : SubMono s s' :=
    ⟨fun k _ _ h => by rwa [hmh k], fun _ _ _ _ h => by rwa [hhm],
     fun _ _ _ _ h => by rwa [hhm], fun _ _ _ h => by rwa [hhm], fun _ _ _ h => by rwa [hhm]⟩
  ho.of_updParty hm hst (fun j _ _ => hmh j)
    (fun hi w sl hib => by
      rw [hmh i, ho.mhOcc i hi w sl hib]
      cases sl <;> simp [honMHOcc, hs, hwc, hsc, hss, hsp, hcc, hsm])
    (fun _ _ _ _ => by rw [hhm])
    (fun hi e r hr => by
      rw [hhm, hz, ← hr]
      exact ho.pairZeroOcc e r (hr.symm ▸ hi))
    (fun _ _ _ _ _ => by rw [hhm])
    (fun hi e r hr w sl hib => by
      rw [hhm, ho.pairOcc e r (hr.symm ▸ hi) w sl hib, hr]
      cases sl <;> simp [honPairOcc, hs, hwc, hsc, hss, hsm])
    (fun _ _ _ _ _ => by rw [hhm])
    (fun hi e r hr w mid hib => by
      rw [hhm, ho.mulReq e r (hr.symm ▸ hi) w mid hib, hr]
      cases mid <;> simp [honMulReq, hs, hwc, hss, hos])
    (fun hi w a b j hne => by
      rw [hhm]
      exact ho.inOwnerDeliv i hi w (hsc ▸ a) (hwc ▸ b) j hne)
    (fun hi w ow a b hne => by
      rw [hhm]
      exact ho.inOtherDeliv i hi w ow (hsc ▸ a) (hwc ▸ b) hne)
    (fun hi w w₁ w₂ a b j hne => by
      rw [hhm]
      exact ho.andDeliv i hi w w₁ w₂ (hsc ▸ a) (hwc ▸ b) j hne)
    (fun hi w t a j hne => by
      rw [hhm]
      exact ho.sacProdDeliv i hi w t (hsp ▸ a) j hne)
    (fun hi w r hne a => by
      rw [hhm]
      exact ho.openSentDeliv i hi w r hne (hsn ▸ a))
    (ho.linOpenInv_of_same hst (fun _ => hsn) hpO fun _ _ _ _ _ => by rw [hhm])
    (fun _ _ h => hsm.symm ▸ h)

/-- Helper: `SubMono` preserves `pairMulShare` on any delivered session. -/
theorem SubMono.pairMulShare_eq_of_deliv (hm : SubMono s s')
    {h₀ : Fin n} (hHM : HMSound κ c C h₀ s.hm)
    {i j : Fin n} (hne : i ≠ j) {mId : ℕ}
    (hd : ((s.hm (findPair i j hne)).mulSlots mId).delivered (pairRoleOf i j) = true) :
    pairMulShare s'.hm i j hne mId = pairMulShare s.hm i j hne mId := by
  obtain ⟨_, uv, _, huv, _⟩ := hHM.delivSound _ _ _ hd
  exact hm.pairMulShare_eq hne (by simp [huv])

/-- `NonPivotBits` frame lemma for `s'.st = s.st.updParty i p'` under `SubMono s s'`. -/
theorem NonPivotBits.of_updParty (hI : Inv κ c C hH s sF) (hm : SubMono s s')
    {i : Fin n} {p' : AuthGMWPartyState n} (hst : s'.st = s.st.updParty i p')
    (hmhOther : ∀ j ∉ C, j ≠ pivot C hH → j ≠ i → (s'.mh.bank j).bits = (s.mh.bank j).bits)
    (hhmOther : ∀ e r, edgeParty e r ∉ C → edgeParty e r ≠ pivot C hH → edgeParty e r ≠ i →
      ((s'.hm e).hcomAnd.hcom.bank r).bits = ((s.hm e).hcomAnd.hcom.bank r).bits)
    (hpzSelf : i ∉ C → ∀ e r, edgeParty e r = i → p'.zeroCommitted = true →
      ((s'.hm e).hcomAnd.hcom.bank r).bits mpGMWPairZero = some false)
    (hmhSelf : i ∉ C → i ≠ pivot C hH → ∀ w sl, sl.inBounds κ →
      ((s'.mh.bank i).bits (mpGMWMultiSlot n κ w sl)).isSome = true →
        (s'.mh.bank i).bits (mpGMWMultiSlot n κ w sl) = some (honMHVal i p' w sl))
    (hpvSelf : i ∉ C → i ≠ pivot C hH → ∀ e r, edgeParty e r = i → ∀ w sl, sl.inBounds κ →
      ∀ b, honPairDirectVal i (edgeParty e (1 - r)) p' w sl = some b →
      (((s'.hm e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl)).isSome = true →
        ((s'.hm e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl) = some b)
    (hinOwn : i ∉ C → i ≠ pivot C hH → ∀ w, p'.shareCommitted w = true →
      p'.wireCmd w = some (.input i) →
      p'.share w = xorPeers i fun j =>
        if h : i ≠ j then pairMulShare s'.hm i j h (mpGMWMulId κ w .input) else false)
    (hloc : i ∉ C → i ≠ pivot C hH → ∀ w w₁ w₂, p'.started w = true →
      p'.wireCmd w = some (.gate (.and w₁ w₂)) → p'.locAnd w = (p'.share w₁ && p'.share w₂))
    (hand : i ∉ C → i ≠ pivot C hH → ∀ w w₁ w₂, p'.shareCommitted w = true →
      p'.wireCmd w = some (.gate (.and w₁ w₂)) →
      p'.share w = ((p'.share w₁ && p'.share w₂) ^^ xorPeers i fun j =>
        if h : i ≠ j then
          pairMulShare s'.hm i j h (mpGMWMulId κ w .ab) ^^
            pairMulShare s'.hm i j h (mpGMWMulId κ w .ba)
        else false))
    (hsac : i ∉ C → i ≠ pivot C hH → ∀ w w₁ w₂ t, p'.sacProdCommitted (w, t) = true →
      p'.wireCmd w = some (.gate (.and w₁ w₂)) →
      p'.sacProd (w, t) = ((p'.sacMask (w, t) && p'.share w₂) ^^ xorPeers i fun j =>
        if h : i ≠ j then
          pairMulShare s'.hm i j h (mpGMWMulId κ w (.sacAY t)) ^^
            pairMulShare s'.hm i j h (mpGMWMulId κ w (.sacYA t))
        else false)) :
    NonPivotBits κ C (pivot C hH) s' where
  mhVal j hj hj0 w sl hib hs := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self]
      exact hmhSelf hj hj0 w sl hib hs
    · rw [hst, updParty_of_ne _ hji, hmhOther j hj hj0 hji]
      exact hI.np.mhVal j hj hj0 w sl hib (by rwa [← hmhOther j hj hj0 hji])
  pairZeroVal e r hr hz := by
    by_cases hri : edgeParty e r = i
    · rw [hst, hri, updParty_self] at hz
      exact hpzSelf (hri ▸ hr) e r hri hz
    · rw [hst, updParty_of_ne _ hri] at hz
      exact hm.hmBits e r mpGMWPairZero false (hI.np.pairZeroVal e r hr hz)
  pairVal e r hr hr0 w sl hib b hdv hs := by
    by_cases hri : edgeParty e r = i
    · rw [hst, hri, updParty_self] at hdv
      exact hpvSelf (hri ▸ hr) (hri ▸ hr0) e r hri w sl hib b hdv hs
    · rw [hst, updParty_of_ne _ hri] at hdv
      rw [hhmOther e r hr hr0 hri]
      exact hI.np.pairVal e r hr hr0 w sl hib b hdv (by rwa [← hhmOther e r hr hr0 hri])
  inOwnerShare j hj hj0 w hsc hwc := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self] at hsc hwc ⊢
      exact hinOwn hj hj0 w hsc hwc
    · rw [hst, updParty_of_ne _ hji] at hsc hwc ⊢
      rw [hI.np.inOwnerShare j hj hj0 w hsc hwc]
      refine xorPeers_congr fun k hk => ?_
      simp only [dite_eq_left hk.symm]
      exact (hm.pairMulShare_eq_of_deliv hI.hm hk.symm
        (hI.occ.inOwnerDeliv j hj w hsc hwc k hk.symm)).symm
  locAndEq j hj hj0 w w₁ w₂ hs hwc := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self] at hs hwc ⊢
      exact hloc hj hj0 w w₁ w₂ hs hwc
    · rw [hst, updParty_of_ne _ hji] at hs hwc ⊢
      exact hI.np.locAndEq j hj hj0 w w₁ w₂ hs hwc
  andShare j hj hj0 w w₁ w₂ hsc hwc := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self] at hsc hwc ⊢
      exact hand hj hj0 w w₁ w₂ hsc hwc
    · rw [hst, updParty_of_ne _ hji] at hsc hwc ⊢
      rw [hI.np.andShare j hj hj0 w w₁ w₂ hsc hwc]
      congr 1
      refine xorPeers_congr fun k hk => ?_
      obtain ⟨d1, d2⟩ := hI.occ.andDeliv j hj w w₁ w₂ hsc hwc k hk.symm
      simp only [dite_eq_left hk.symm, hm.pairMulShare_eq_of_deliv hI.hm hk.symm d1,
        hm.pairMulShare_eq_of_deliv hI.hm hk.symm d2]
  sacProdEq j hj hj0 w w₁ w₂ t hsp hwc := by
    rcases eq_or_ne j i with rfl | hji
    · rw [hst, updParty_self] at hsp hwc ⊢
      exact hsac hj hj0 w w₁ w₂ t hsp hwc
    · rw [hst, updParty_of_ne _ hji] at hsp hwc ⊢
      rw [hI.np.sacProdEq j hj hj0 w w₁ w₂ t hsp hwc]
      congr 1
      refine xorPeers_congr fun k hk => ?_
      obtain ⟨d1, d2⟩ := hI.occ.sacProdDeliv j hj w t hsp k hk.symm
      simp only [dite_eq_left hk.symm, hm.pairMulShare_eq_of_deliv hI.hm hk.symm d1,
        hm.pairMulShare_eq_of_deliv hI.hm hk.symm d2]

/-- `NonPivotBits` shortcut when non-pivot honest `mh.bits`, `hm.bits`, `hm.shares`, and all
non-pivot value/share fields are unchanged (for either pivot or non-pivot `i`). -/
theorem NonPivotBits.of_updParty_same_vals (hI : Inv κ c C hH s sF) (hm : SubMono s s')
    {i : Fin n} {p' : AuthGMWPartyState n} (hst : s'.st = s.st.updParty i p')
    (hmh : ∀ k ∉ C, k ≠ pivot C hH → (s'.mh.bank k).bits = (s.mh.bank k).bits)
    (hhm : ∀ e r, edgeParty e r ∉ C → edgeParty e r ≠ pivot C hH →
      ((s'.hm e).hcomAnd.hcom.bank r).bits = ((s.hm e).hcomAnd.hcom.bank r).bits)
    (hz : p'.zeroCommitted = (s.st.party i).zeroCommitted)
    (hs : i ≠ pivot C hH → p'.started = (s.st.party i).started)
    (hwc : i ≠ pivot C hH → p'.wireCmd = (s.st.party i).wireCmd)
    (hsc : i ≠ pivot C hH → p'.shareCommitted = (s.st.party i).shareCommitted)
    (hsp : i ≠ pivot C hH → p'.sacProdCommitted = (s.st.party i).sacProdCommitted)
    (hsh : i ≠ pivot C hH → p'.share = (s.st.party i).share)
    (hla : i ≠ pivot C hH → p'.locAnd = (s.st.party i).locAnd)
    (hcr : i ≠ pivot C hH → p'.crossShare = (s.st.party i).crossShare)
    (hsmk : i ≠ pivot C hH → p'.sacMask = (s.st.party i).sacMask)
    (hspr : i ≠ pivot C hH → p'.sacProd = (s.st.party i).sacProd)
    (hscb : i ≠ pivot C hH → p'.sacCoinBit = (s.st.party i).sacCoinBit)
    (hsmb : i ≠ pivot C hH → p'.syncMaskBit = (s.st.party i).syncMaskBit) :
    NonPivotBits κ C (pivot C hH) s' :=
  NonPivotBits.of_updParty hI hm hst (fun j hj hj0 _ => hmh j hj hj0)
    (fun e r hr hr0 _ => hhm e r hr hr0)
    (fun hi e r hr hzt =>
      hm.hmBits e r mpGMWPairZero false
        (hI.np.pairZeroVal e r (hr.symm ▸ hi) (by rw [hr, ← hz]; exact hzt)))
    (fun hi hi0 w sl hib _ => by
      rw [hmh i hi hi0, hI.np.mhVal i hi hi0 w sl hib (by rwa [← hmh i hi hi0])]
      cases sl <;> simp [honMHVal, hsh hi0, hla hi0, hcr hi0, hsmk hi0, hspr hi0, hscb hi0,
        hsmb hi0])
    (fun hi hi0 e r hr w sl hib b hdv _ => by
      rw [hhm e r (hr.symm ▸ hi) (hr.symm ▸ hi0)]
      refine hI.np.pairVal e r (hr.symm ▸ hi) (hr.symm ▸ hi0) w sl hib b ?_
        (by rwa [← hhm e r (hr.symm ▸ hi) (hr.symm ▸ hi0)])
      rw [hr]
      cases sl with
      | share | locAnd | cross | sacMask _ | mask _ _ =>
        simpa [honPairDirectVal, hsh hi0, hla hi0, hcr hi0, hsmk hi0, hsmb hi0] using hdv
      | _ => cases hdv)
    (fun hi hi0 w a b => by
      rw [hsh hi0, hI.np.inOwnerShare i hi hi0 w (hsc hi0 ▸ a) (hwc hi0 ▸ b)]
      refine xorPeers_congr fun k hk => ?_
      simp only [dite_eq_left hk.symm]
      exact (hm.pairMulShare_eq_of_deliv hI.hm hk.symm
        (hI.occ.inOwnerDeliv i hi w (hsc hi0 ▸ a) (hwc hi0 ▸ b) k hk.symm)).symm)
    (fun hi hi0 w w₁ w₂ a b => by
      rw [hla hi0, hsh hi0]
      exact hI.np.locAndEq i hi hi0 w w₁ w₂ (hs hi0 ▸ a) (hwc hi0 ▸ b))
    (fun hi hi0 w w₁ w₂ a b => by
      rw [hsh hi0, hI.np.andShare i hi hi0 w w₁ w₂ (hsc hi0 ▸ a) (hwc hi0 ▸ b)]
      congr 1
      refine xorPeers_congr fun k hk => ?_
      obtain ⟨d1, d2⟩ := hI.occ.andDeliv i hi w w₁ w₂ (hsc hi0 ▸ a) (hwc hi0 ▸ b) k hk.symm
      simp only [dite_eq_left hk.symm, hm.pairMulShare_eq_of_deliv hI.hm hk.symm d1,
        hm.pairMulShare_eq_of_deliv hI.hm hk.symm d2])
    (fun hi hi0 w w₁ w₂ t a b => by
      rw [hspr hi0, hsmk hi0, hsh hi0,
        hI.np.sacProdEq i hi hi0 w w₁ w₂ t (hsp hi0 ▸ a) (hwc hi0 ▸ b)]
      congr 1
      refine xorPeers_congr fun k hk => ?_
      obtain ⟨d1, d2⟩ := hI.occ.sacProdDeliv i hi w t (hsp hi0 ▸ a) k hk.symm
      simp only [dite_eq_left hk.symm, hm.pairMulShare_eq_of_deliv hI.hm hk.symm d1,
        hm.pairMulShare_eq_of_deliv hI.hm hk.symm d2])

private theorem updParty_proj_notMem {n : ℕ} {α : Sort*} {st : AuthGMWHybridState n}
    {i : Fin n} {p' : AuthGMWPartyState n} {C : Finset (Fin n)}
    (f : AuthGMWPartyState n → α) (hf : i ∉ C → f p' = f (st.party i))
    {j : Fin n} (hj : j ∉ C) : f ((st.updParty i p').party j) = f (st.party j) := by
  by_cases h : j = i
  · subst h
    rw [updParty_self, hf hj]
  · rw [updParty_of_ne st h]

private theorem updParty_proj_at {n : ℕ} {α : Sort*} {st : AuthGMWHybridState n}
    {i j : Fin n} {p' : AuthGMWPartyState n}
    (f : AuthGMWPartyState n → α) (hf : i = j → f p' = f (st.party i)) :
    f ((st.updParty i p').party j) = f (st.party j) := by
  by_cases h : i = j
  · subst h
    rw [updParty_self, hf rfl]
  · rw [updParty_of_ne st (Ne.symm h)]

/-- Preserve `SyncSacWF.sacCoinComInv` under `updParty i p'` when `p'.sacCoinCommitted` is
unchanged for honest `i`. -/
theorem SyncSacWF.sacCoinComInv_of_updParty (hss : SyncSacWF κ c C (pivot C hH) s)
    (hm : SubMono s s') {i : Fin n} {p' : AuthGMWPartyState n}
    (hst : s'.st = s.st.updParty i p')
    (hscc : i ∉ C → p'.sacCoinCommitted = (s.st.party i).sacCoinCommitted) :
    ∀ j ∉ C, ∀ w t, (s'.st.party j).sacCoinCommitted (w, t) = true → ∀ k ∈ C,
      ((s'.mh.bank k).bits (mpGMWMultiSlot n κ w .share)).isSome = true ∧
      ((s'.mh.bank k).bits (mpGMWMultiSlot n κ w (.sacMask t))).isSome = true ∧
      ((s'.mh.bank k).bits (mpGMWMultiSlot n κ w (.sacProd t))).isSome = true ∧
      ∀ hne : k ≠ j, ∃ b, (s'.mh.bank k).bits (mpGMWMultiSlot n κ w (.sacMask t)) = some b ∧
        pairBit s'.hm k j hne (mpGMWPairSlot κ w (.sacMask t)) = some b :=
  hss.sacCoinComInv_of_mono hm fun _ hj w t => by
    rw [hst]
    exact congrFun (updParty_proj_notMem AuthGMWPartyState.sacCoinCommitted hscc hj) (w, t)

/-- `syncSac_and_budget_of_mono` specialized to `s'.st = s.st.updParty i p'` with unchanged
`pivotSacD`, `pivotSacV`, monotone corrupt openings, and caller-supplied `sacCoinComInv`. -/
theorem syncSac_and_budget_of_updParty {sF' : AuthGMWState n}
    (hI : Inv κ c C hH s sF) (hm : SubMono s s')
    {i : Fin n} {p' : AuthGMWPartyState n} (hst : s'.st = s.st.updParty i p')
    (hmhOp : ∀ k ∈ C, ∀ ids v, (s.mh.bank k).opened ids = some v →
      (s'.mh.bank k).opened ids = some v)
    (hhmOp : ∀ e r, edgeParty e r ∈ C → ∀ ids v,
      ((s.hm e).hcomAnd.hcom.bank r).opened ids = some v →
      ((s'.hm e).hcomAnd.hcom.bank r).opened ids = some v)
    (hsv : i ∉ C → p'.syncVerified = (s.st.party i).syncVerified)
    (hrd : i = pivot C hH → p'.ready = (s.st.party i).ready)
    (hscc : ∀ j ∉ C, ∀ w t, (s'.st.party j).sacCoinCommitted (w, t) = true → ∀ k ∈ C,
      ((s'.mh.bank k).bits (mpGMWMultiSlot n κ w .share)).isSome = true ∧
      ((s'.mh.bank k).bits (mpGMWMultiSlot n κ w (.sacMask t))).isSome = true ∧
      ((s'.mh.bank k).bits (mpGMWMultiSlot n κ w (.sacProd t))).isSome = true ∧
      ∀ hne : k ≠ j, ∃ b, (s'.mh.bank k).bits (mpGMWMultiSlot n κ w (.sacMask t)) = some b ∧
        pairBit s'.hm k j hne (mpGMWPairSlot κ w (.sacMask t)) = some b)
    (hwc : i = pivot C hH → ∀ w op, (s.st.party i).wireCmd w = some op → p'.wireCmd w = some op)
    (hco : i = pivot C hH → p'.sacCoinOpened = (s.st.party i).sacCoinOpened)
    (hdo : i = pivot C hH → p'.sacDOpened = (s.st.party i).sacDOpened)
    (hvo : i = pivot C hH → p'.sacVOpened = (s.st.party i).sacVOpened)
    (hvr : i = pivot C hH → p'.sacVerified = (s.st.party i).sacVerified)
    (hcb : i = pivot C hH → ∀ w t, (s.st.party i).sacCoinOpened (w, t) = true →
      p'.sacCoinBit (w, t) = (s.st.party i).sacCoinBit (w, t))
    (hcv : i = pivot C hH → ∀ w t, (s.st.party i).sacDOpened (w, t) = true →
      p'.sacCoinVal (w, t) = (s.st.party i).sacCoinVal (w, t))
    (hdv : i = pivot C hH → ∀ w t, (s.st.party i).sacVOpened (w, t) = true →
      p'.sacDVal (w, t) = (s.st.party i).sacDVal (w, t))
    (hpD : s'.pivotSacD = s.pivotSacD) (hpV : s'.pivotSacV = s.pivotSacV) :
    SyncSacWF κ c C (pivot C hH) s' ∧
      totalBudget κ c C (pivot C hH) (s', sF') ≤ totalBudget κ c C (pivot C hH) (s, sF) :=
  syncSac_and_budget_of_mono hI hm hmhOp hhmOp
    (fun _ _ _ => by rw [hst]; rfl) (fun _ _ _ h => hst ▸ h)
    (fun _ hv sk => by
      rw [hst]
      exact congrFun (updParty_proj_notMem AuthGMWPartyState.syncVerified hsv hv) sk)
    (fun w => by
      rw [hst]
      exact congrFun (updParty_proj_at AuthGMWPartyState.ready hrd) w)
    hscc
    (fun w op h => by
      rw [hst]
      by_cases h0 : i = pivot C hH
      · subst h0
        rw [updParty_self]
        exact hwc rfl w op h
      · rwa [updParty_of_ne _ (Ne.symm h0)])
    (fun w t => by
      rw [hst]
      exact congrFun (updParty_proj_at AuthGMWPartyState.sacCoinOpened hco) (w, t))
    (fun w t => by
      rw [hst]
      exact congrFun (updParty_proj_at AuthGMWPartyState.sacDOpened hdo) (w, t))
    (fun w t => by
      rw [hst]
      exact congrFun (updParty_proj_at AuthGMWPartyState.sacVOpened hvo) (w, t))
    (fun w t => by
      rw [hst]
      exact congrFun (updParty_proj_at AuthGMWPartyState.sacVerified hvr) (w, t))
    (fun w t ho => by
      rw [hst]
      exact updParty_proj_at (fun p => p.sacCoinBit (w, t)) (fun h0 => hcb h0 w t (h0 ▸ ho)))
    (fun w t hd => ⟨by
      rw [hst]
      exact updParty_proj_at (fun p => p.sacCoinVal (w, t)) (fun h0 => hcv h0 w t (h0 ▸ hd)),
      by rw [hpD]⟩)
    (fun w t hv => ⟨by
      rw [hst]
      exact updParty_proj_at (fun p => p.sacDVal (w, t)) (fun h0 => hdv h0 w t (h0 ▸ hv)),
      by rw [hpV]⟩)

/-- `inShift` is unchanged on `updParty i p'` when `wireCmd` is monotone and `sF` is unchanged
(since any `shares.isSome` on `.input` forces `h` to have already started `w`). -/
theorem inShift_eq_of_updParty_wcMono (hI : Inv κ c C hH s sF)
    {i : Fin n} {p' : AuthGMWPartyState n} (hst : s'.st = s.st.updParty i p')
    (hwc : i ∉ C → i ≠ pivot C hH → ∀ w op,
      (s.st.party i).wireCmd w = some op → p'.wireCmd w = some op)
    (w : ℕ) (h : Fin n) (hh : h ∉ C) (hne : pivot C hH ≠ h)
    (hsh : ((s.hm (findPair (pivot C hH) h hne)).mulSlots (mpGMWMulId κ w .input)).shares.isSome =
      true) : inShift s' sF w h = inShift s sF w h := by
  dsimp only [inShift]
  rw [hst]
  by_cases hhi : h = i
  · subst hhi
    rw [updParty_self]
    obtain ⟨uv, huv⟩ := Option.isSome_iff_exists.mp hsh
    obtain ⟨sp, _, _, hq0, hq1, _⟩ := hI.hm.sharesSound _ _ uv huv
    have hrh : ((s.hm (findPair (pivot C hH) h hne)).mulSlots (mpGMWMulId κ w .input)).req
        (1 - pairRoleOf (pivot C hH) h) = some sp := by
      cases 1 - pairRoleOf (pivot C hH) h using Fin.cases with
      | zero => exact hq0
      | succ r =>
        fin_cases r
        exact hq1
    have heh : edgeParty (findPair (pivot C hH) h hne) (1 - pairRoleOf (pivot C hH) h) = h :=
      edgeParty_findPair_other hne
    rw [hI.occ.mulReq _ _ (heh.symm ▸ hh) w .input trivial, heh] at hrh
    dsimp only [honMulReq] at hrh
    split_ifs at hrh with hg
    have hsth : (s.st.party h).started w = true := (Bool.and_eq_true_iff.mp hg).1
    obtain ⟨op, hop⟩ := Option.isSome_iff_exists.mp (hI.ideal.wireCmdStarted h hh w hsth).2
    rw [hop, hwc hh hne.symm w op hop]
  · rw [updParty_of_ne _ hhi]

/-- Build `PivotStable` for `s'.st = s.st.updParty i p'` over arbitrary coin assignments
`{ω ω'}` given `openPad`/`syncMask` coin agreement and explicit `realSacMask0`/`realSacCoin0`
preservation. -/
theorem PivotStable.of_updParty_coins {ω ω' : Coins n κ c} (hI : Inv κ c C hH s sF)
    (hm : SubMono s s') {i : Fin n} {p' : AuthGMWPartyState n} (hst : s'.st = s.st.updParty i p')
    (hpO : s'.pivotOpenD = s.pivotOpenD)
    (hwc : i ∉ C → ∀ w op, (s.st.party i).wireCmd w = some op → p'.wireCmd w = some op)
    (hs : i = pivot C hH → ∀ w, (s.st.party i).started w = true → p'.started w = true)
    (hsc : i = pivot C hH → ∀ w,
      (s.st.party i).shareCommitted w = true → p'.shareCommitted w = true)
    (hrd : i = pivot C hH → p'.ready = (s.st.party i).ready)
    (hsp : i = pivot C hH → ∀ w t,
      (s.st.party i).sacProdCommitted (w, t) = true → p'.sacProdCommitted (w, t) = true)
    (hsn : i = pivot C hH → p'.openSent = (s.st.party i).openSent)
    (hsm : i = pivot C hH → ∀ sk,
      (s.st.party i).syncMaskCommitted sk = true → p'.syncMaskCommitted sk = true)
    (hωP : ∀ w r, ω' (.openPad w r) = ω (.openPad w r))
    (hωS : ∀ v k w r, ω' (.syncMask v k w r) = ω (.syncMask v k w r))
    (hsacMask : ∀ w t, (s.st.party (pivot C hH)).sacStarted (w, t) = true →
      realSacMask0 κ c (pivot C hH) s' sF ω' w t = realSacMask0 κ c (pivot C hH) s sF ω w t)
    (hsacCoin : ∀ w t, (s.st.party (pivot C hH)).sacCoinCommitted (w, t) = true →
      realSacCoin0 κ c (pivot C hH) s' ω' w t = realSacCoin0 κ c (pivot C hH) s ω w t) :
    PivotStable κ c C (pivot C hH) s s' sF sF ω ω' := by
  have hmono : ∀ {P : AuthGMWPartyState n → Prop},
      (i = pivot C hH → P (s.st.party i) → P p') →
      P (s.st.party (pivot C hH)) → P (s'.st.party (pivot C hH)) := fun hP h => by
    rw [hst]
    by_cases hi0 : i = pivot C hH
    · subst hi0
      rw [updParty_self]
      exact hP rfl h
    · rwa [updParty_of_ne _ (Ne.symm hi0)]
  refine
    { sub := hm, wiresMono := fun _ _ h => h, inVal0Mono := fun _ _ _ => rfl
      inShiftEq := inShift_eq_of_updParty_wcMono hI hst fun hi _ => hwc hi
      wc0Mono := fun w op => hmono (P := fun q => q.wireCmd w = some op)
        (fun h0 => hwc (h0 ▸ pivot_notMem hH) w op)
      started0Mono := fun w => hmono (P := fun q => q.started w = true) (fun h0 => hs h0 w)
      sc0Mono := fun w => hmono (P := fun q => q.shareCommitted w = true) (fun h0 => hsc h0 w)
      ready0Mono := fun w h => by rwa [hst, updParty_proj_at AuthGMWPartyState.ready hrd]
      ready0Jump := fun w h0 h1 => by
        rw [hst, updParty_proj_at AuthGMWPartyState.ready hrd, h0] at h1
        cases h1
      sacProd0Mono := fun w t =>
        hmono (P := fun q => q.sacProdCommitted (w, t) = true) (fun h0 => hsp h0 w t)
      sacMaskEq := hsacMask
      padEq := fun w h _ _ _ => by
        have hos : (s'.st.party (pivot C hH)).openSent = (s.st.party (pivot C hH)).openSent :=
          hst ▸ updParty_proj_at AuthGMWPartyState.openSent hsn
        simp only [realPad0, hpO, hos]
        by_cases ho : (s.st.party (pivot C hH)).openSent (w, h) = true
        · rw [ite_eq_left ho, ite_eq_left ho, realReadyShare0_eq_of_mono hI hm (fun _ _ h => h)
            (hI.pwf0.openStartedWF w h (hI.pwf0.openSentWF w h ho).1)]
        · rw [ite_eq_right ho, ite_eq_right ho]
          split_ifs with hu
          · exact hωP ⟨w, hu⟩ h
          · rfl
      sacCoinEq := hsacCoin
      syncMaskMatch := fun sk hsm0 hloc => by
        have hpub : s'.st.pub = s.st.pub := hst ▸ rfl
        have hsm' := hmono (P := fun q => q.syncMaskCommitted sk = true) (fun h0 => hsm h0 sk) hsm0
        simp only [realSyncMask0, hpub, hloc, hsm0, hsm', true_and]
        split_ifs
        · cases s.st.pub.syncChallenge sk <;> cases s.st.pub.syncResponse sk <;> simp [hωS]
        · rfl }

/-- Build `PivotStable` for `s'.st = s.st.updParty i p'` when `sF`, `pivotSacD`, `pivotOpenD`,
`ready`, `sacDOpened`, `openSent`, `sacCoinOpened`, `sacCoinVal` (on opened rounds),
`sacCoinBit` (on opened rounds), and active `ω` coins are preserved. -/
theorem PivotStable.of_updParty_no_reveal {ω ω' : Coins n κ c} (hI : Inv κ c C hH s sF)
    (hm : SubMono s s') {i : Fin n} {p' : AuthGMWPartyState n} (hst : s'.st = s.st.updParty i p')
    (hpD : s'.pivotSacD = s.pivotSacD) (hpO : s'.pivotOpenD = s.pivotOpenD)
    (hwc : i ∉ C → ∀ w op, (s.st.party i).wireCmd w = some op → p'.wireCmd w = some op)
    (hs : i = pivot C hH → ∀ w, (s.st.party i).started w = true → p'.started w = true)
    (hsc : i = pivot C hH → ∀ w,
      (s.st.party i).shareCommitted w = true → p'.shareCommitted w = true)
    (hrd : i = pivot C hH → p'.ready = (s.st.party i).ready)
    (hss : i = pivot C hH → ∀ w t,
      (s.st.party i).sacStarted (w, t) = true → p'.sacStarted (w, t) = true)
    (hsp : i = pivot C hH → ∀ w t,
      (s.st.party i).sacProdCommitted (w, t) = true → p'.sacProdCommitted (w, t) = true)
    (hcc : i = pivot C hH → ∀ w t,
      (s.st.party i).sacCoinCommitted (w, t) = true → p'.sacCoinCommitted (w, t) = true)
    (hco : i = pivot C hH → p'.sacCoinOpened = (s.st.party i).sacCoinOpened)
    (hcb : i = pivot C hH → ∀ w t, (s.st.party i).sacCoinOpened (w, t) = true →
      p'.sacCoinBit (w, t) = (s.st.party i).sacCoinBit (w, t))
    (hdo : i = pivot C hH → p'.sacDOpened = (s.st.party i).sacDOpened)
    (hcv : i = pivot C hH → ∀ w t, (s.st.party i).sacDOpened (w, t) = true →
      p'.sacCoinVal (w, t) = (s.st.party i).sacCoinVal (w, t))
    (hsn : i = pivot C hH → p'.openSent = (s.st.party i).openSent)
    (hsm : i = pivot C hH → ∀ sk,
      (s.st.party i).syncMaskCommitted sk = true → p'.syncMaskCommitted sk = true)
    (hωP : ∀ w r, ω' (.openPad w r) = ω (.openPad w r))
    (hωS : ∀ v k w r, ω' (.syncMask v k w r) = ω (.syncMask v k w r))
    (hωM : ∀ u t, (s.st.party (pivot C hH)).sacStarted (u, t) = true → ∀ hu ht,
      ω' (.sacMask ⟨u, hu⟩ ⟨t, ht⟩) = ω (.sacMask ⟨u, hu⟩ ⟨t, ht⟩))
    (hωC : ∀ u t, (s.st.party (pivot C hH)).sacCoinCommitted (u, t) = true → ∀ hu ht,
      ω' (.sacCoin ⟨u, hu⟩ ⟨t, ht⟩) = ω (.sacCoin ⟨u, hu⟩ ⟨t, ht⟩)) :
    PivotStable κ c C (pivot C hH) s s' sF sF ω ω' :=
  PivotStable.of_updParty_coins hI hm hst hpO hwc hs hsc hrd hsp hsn hsm hωP hωS
    (fun w t hss0 => by
      have hdo' : (s'.st.party (pivot C hH)).sacDOpened = (s.st.party (pivot C hH)).sacDOpened :=
        hst ▸ updParty_proj_at AuthGMWPartyState.sacDOpened hdo
      simp only [realSacMask0, hpD, hdo']
      by_cases hd : (s.st.party (pivot C hH)).sacDOpened (w, t) = true
      · obtain ⟨hst0, _, w₁, w₂, hw⟩ := hI.pwf0.sacStartedWF w t hss0
        have hr1 := hI.pwf0.startedDeps w _ hst0 hw w₁ (by simp [AuthGMWWireOp.deps])
        have hw' : (s'.st.party (pivot C hH)).wireCmd w = some (.gate (.and w₁ w₂)) := by
          rw [hst]
          by_cases h0 : i = pivot C hH
          · subst h0
            rw [updParty_self]
            exact hwc (pivot_notMem hH) w _ hw
          · rwa [updParty_of_ne _ (Ne.symm h0)]
        have hcv' : (s'.st.party (pivot C hH)).sacCoinVal (w, t) =
            (s.st.party (pivot C hH)).sacCoinVal (w, t) :=
          hst ▸ updParty_proj_at (fun p => p.sacCoinVal (w, t)) (fun h0 => hcv h0 w t (h0 ▸ hd))
        simp only [hd, ↓reduceIte, hw, hw', hcv',
          realReadyShare0_eq_of_mono hI hm (fun _ _ h => h) hr1]
      · rw [ite_eq_right hd, ite_eq_right hd]
        have hss' : (s'.st.party (pivot C hH)).sacStarted (w, t) = true := by
          rw [hst]
          by_cases h0 : i = pivot C hH
          · subst h0
            rw [updParty_self]
            exact hss rfl w t hss0
          · rwa [updParty_of_ne _ (Ne.symm h0)]
        by_cases hb : w < c ∧ t < κ + 1
        · rw [dite_eq_left ⟨hss', hb⟩, dite_eq_left ⟨hss0, hb⟩, hωM w t hss0 hb.1 hb.2]
        · rw [dite_eq_right (fun h => hb h.2), dite_eq_right (fun h => hb h.2)])
    (fun w t hcc0 => by
      have hco' : (s'.st.party (pivot C hH)).sacCoinOpened =
          (s.st.party (pivot C hH)).sacCoinOpened :=
        hst ▸ updParty_proj_at AuthGMWPartyState.sacCoinOpened hco
      simp only [realSacCoin0, hco']
      by_cases hco0 : (s.st.party (pivot C hH)).sacCoinOpened (w, t) = true
      · have hcb' : (s'.st.party (pivot C hH)).sacCoinBit (w, t) =
            (s.st.party (pivot C hH)).sacCoinBit (w, t) :=
          hst ▸ updParty_proj_at (fun p => p.sacCoinBit (w, t)) (fun h0 => hcb h0 w t (h0 ▸ hco0))
        simp [hco0, hcb']
      · have hcc' : (s'.st.party (pivot C hH)).sacCoinCommitted (w, t) = true := by
          rw [hst]
          by_cases h0 : i = pivot C hH
          · subst h0
            rw [updParty_self]
            exact hcc rfl w t hcc0
          · rwa [updParty_of_ne _ (Ne.symm h0)]
        simp only [hco0, Bool.false_eq_true, ↓reduceIte]
        by_cases hb : w < c ∧ t < κ + 1
        · rw [dite_eq_left ⟨hcc', hb⟩, dite_eq_left ⟨hcc0, hb⟩, hωC w t hcc0 hb.1 hb.2]
        · rw [dite_eq_right (fun h => hb h.2), dite_eq_right (fun h => hb h.2)])

/-- `realShare0` is globally equal when `shareCommitted` is unchanged on `h₀` and `ready` remains
`false` on uncommitted shares. -/
theorem PivotStable.share0_fun_eq {sF' : AuthGMWState n} {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω') (hI : Inv κ c C hH s sF)
    (hsc : (s'.st.party (pivot C hH)).shareCommitted = (s.st.party (pivot C hH)).shareCommitted)
    (hrd : ∀ w, (s.st.party (pivot C hH)).shareCommitted w = false →
      (s'.st.party (pivot C hH)).ready w = false) :
    realShare0 κ c C (pivot C hH) s' sF' ω' = realShare0 κ c C (pivot C hH) s sF ω :=
  funext fun u => by
    cases h : (s.st.party (pivot C hH)).shareCommitted u
    · simp [realShare0, hsc, hrd u h, h, hI.pwf0.not_ready_of_not_sc h]
    · exact hS.share0_eq hI h

/-- `realLocAnd0` is globally equal when `started` is unchanged on `h₀`. -/
theorem PivotStable.locAnd0_fun_eq {sF' : AuthGMWState n} {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω') (hI : Inv κ c C hH s sF)
    (hst : (s'.st.party (pivot C hH)).started = (s.st.party (pivot C hH)).started) :
    realLocAnd0 κ (pivot C hH) s' sF' = realLocAnd0 κ (pivot C hH) s sF :=
  funext fun u => by
    cases h : (s.st.party (pivot C hH)).started u
    · simp [realLocAnd0, hst, h]
    · exact hS.locAnd0_eq hI h

/-- `realCross0` is globally equal when `shareCommitted` is unchanged on `h₀`. -/
theorem PivotStable.cross0_fun_eq {sF' : AuthGMWState n} {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω') (hI : Inv κ c C hH s sF)
    (hsc : (s'.st.party (pivot C hH)).shareCommitted = (s.st.party (pivot C hH)).shareCommitted) :
    (fun wk : ℕ × Fin n => realCross0 κ c C (pivot C hH) s' sF' ω' wk.1 wk.2) =
      (fun wk => realCross0 κ c C (pivot C hH) s sF ω wk.1 wk.2) :=
  funext fun ⟨u, k⟩ => by
    cases h : (s.st.party (pivot C hH)).shareCommitted u
    · simp [realCross0, hsc, h]
    · exact hS.cross0_eq hI h k

/-- `realSyncMask0` is globally equal when `syncMaskCommitted` is unchanged on `h₀`. -/
theorem PivotStable.syncMask0_fun_eq {sF' : AuthGMWState n} {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω') (hI : Inv κ c C hH s sF)
    (hsm : (s'.st.party (pivot C hH)).syncMaskCommitted =
      (s.st.party (pivot C hH)).syncMaskCommitted) :
    realSyncMask0 κ c C (pivot C hH) s' sF' ω' = realSyncMask0 κ c C (pivot C hH) s sF ω :=
  funext fun sk => by
    cases h : (s.st.party (pivot C hH)).syncMaskCommitted sk
    · simp [realSyncMask0, hsm, h]
    · exact hS.syncMask0_eq hI h

/-- `realSacMask0` is globally equal when `sacStarted` is unchanged on `h₀` and `sacDOpened`
remains `false` on unstarted rounds. -/
theorem PivotStable.sacMask0_fun_eq {sF' : AuthGMWState n} {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω') (hI : Inv κ c C hH s sF)
    (hss : (s'.st.party (pivot C hH)).sacStarted = (s.st.party (pivot C hH)).sacStarted)
    (hdo : ∀ w t, (s.st.party (pivot C hH)).sacStarted (w, t) = false →
      (s'.st.party (pivot C hH)).sacDOpened (w, t) = false) :
    (fun wt : ℕ × ℕ => realSacMask0 κ c (pivot C hH) s' sF' ω' wt.1 wt.2) =
      (fun wt => realSacMask0 κ c (pivot C hH) s sF ω wt.1 wt.2) :=
  funext fun ⟨u, t⟩ => by
    cases h : (s.st.party (pivot C hH)).sacStarted (u, t)
    · simp [realSacMask0, hss, hdo u t h, h, hI.pwf0.not_sacDOpen_of_not_ss h]
    · exact hS.sacMaskEq u t h

/-- `realSacProd0` is globally equal when `sacProdCommitted` is unchanged on `h₀`. -/
theorem PivotStable.sacProd0_fun_eq {sF' : AuthGMWState n} {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω') (hI : Inv κ c C hH s sF)
    (hsp : (s'.st.party (pivot C hH)).sacProdCommitted =
      (s.st.party (pivot C hH)).sacProdCommitted) :
    (fun wt : ℕ × ℕ => realSacProd0 κ c C (pivot C hH) s' sF' ω' wt.1 wt.2) =
      (fun wt => realSacProd0 κ c C (pivot C hH) s sF ω wt.1 wt.2) :=
  funext fun ⟨u, t⟩ => by
    cases h : (s.st.party (pivot C hH)).sacProdCommitted (u, t)
    · simp [realSacProd0, hsp, h]
    · exact hS.sacProd0_eq hI h

/-- `realSacCoin0` is globally equal when `sacCoinCommitted` is unchanged on `h₀` and
`sacCoinOpened` remains `false` on uncommitted rounds. -/
theorem PivotStable.sacCoin0_fun_eq {sF' : AuthGMWState n} {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω') (hI : Inv κ c C hH s sF)
    (hcc : (s'.st.party (pivot C hH)).sacCoinCommitted =
      (s.st.party (pivot C hH)).sacCoinCommitted)
    (hco : ∀ w t, (s.st.party (pivot C hH)).sacCoinCommitted (w, t) = false →
      (s'.st.party (pivot C hH)).sacCoinOpened (w, t) = false) :
    (fun wt : ℕ × ℕ => realSacCoin0 κ c (pivot C hH) s' ω' wt.1 wt.2) =
      (fun wt => realSacCoin0 κ c (pivot C hH) s ω wt.1 wt.2) :=
  funext fun ⟨u, t⟩ => by
    cases h : (s.st.party (pivot C hH)).sacCoinCommitted (u, t)
    · simp [realSacCoin0, hcc, hco u t h, h, hI.pwf0.not_sacCoinOpen_of_not_cc h]
    · exact hS.sacCoinEq u t h

/-- `mkRealSnap.st` after `updParty i p'` on a non-pivot honest party `i ≠ h₀` (same `sF`). -/
theorem PivotStable.mkRealSt_updParty_other {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω') (hI : Inv κ c C hH s sF)
    {i : Fin n} (hi : i ∉ C) (hi0 : i ≠ pivot C hH) {p' pR : AuthGMWPartyState n}
    (hst : s'.st = s.st.updParty i p')
    (hpR : { p' with
        wireCmd := fun w => sF.wireCmd w i
        inputVal := fun w => sF.inputVal w i
        openVote := fun wr => sF.openVote wr.1 wr.2 i
        opened := fun w => if sF.opened w i then sF.wires w else none } = pR) :
    (mkRealSnap κ c C (pivot C hH) s' sF ω').st =
      (mkRealSnap κ c C (pivot C hH) s sF ω).st.updParty i pR := by
  refine AuthGMWHybridState.ext (funext fun j => ?_)
    (by simp [mkRealSnap, hst, AuthGMWHybridState.updParty])
  dsimp only [mkRealSnap]
  by_cases hji : j = i
  · subst hji
    rw [updParty_self]
    simpa only [mkRealParty, hi, hi0, ↓reduceIte, hst, updParty_self] using hpR
  · rw [updParty_of_ne _ hji]
    by_cases hj0 : j = pivot C hH
    · subst hj0
      exact hS.mkRealParty_pivot_eq hI (by rw [hst, updParty_of_ne _ hji])
        (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    · by_cases hjC : j ∈ C
      · simp [mkRealParty, hjC]
      · simp [mkRealParty, hjC, hj0, hst, updParty_of_ne _ hji]

/-- `mkRealSnap.st` after `updParty h₀ p'` on `h₀` (same `sF`). -/
theorem mkRealSt_updParty_pivot {h₀ : Fin n} {ω ω' : Coins n κ c}
    {p' pR : AuthGMWPartyState n} (hst : s'.st = s.st.updParty h₀ p')
    (hpR : mkRealParty κ c C h₀ s' sF ω' h₀ = pR) :
    (mkRealSnap κ c C h₀ s' sF ω').st =
      (mkRealSnap κ c C h₀ s sF ω).st.updParty h₀ pR := by
  refine AuthGMWHybridState.ext (funext fun j => ?_)
    (by simp [mkRealSnap, hst, AuthGMWHybridState.updParty])
  dsimp only [mkRealSnap]
  by_cases hj0 : j = h₀
  · subst hj0
    rw [updParty_self]
    exact hpR
  · rw [updParty_of_ne _ hj0]
    by_cases hjC : j ∈ C
    · simp [mkRealParty, hjC]
    · simp [mkRealParty, hjC, hj0, hst, updParty_of_ne _ hj0]

end InvFrame

section Witnesses

/-- Concrete `n = 2`, `C = {1}` witness instantiating `HMEdgeMono`, `hmCommit_bank_of_ne`,
`hmCommit_step_eq`, `hmReqMul_step_eq`, `hmReqMul_req_of_ne`, `hmOpenLin_eq`,
`applyPairPeers_commit_props`, `pairMulShare_mkRealHM_nonPivot_nonIn`, `step_sac_noop`,
`step_sac_det`, `RealPartyFlags`, `IdealWF.mkRealParty_*`, `of_updParty`,
`syncSac_and_budget_of_updParty`, and `PivotStable.of_updParty_no_reveal`. -/
private example :
    let C : Finset (Fin 2) := {1}
    let hH : (Finset.univ \ C).Nonempty := ⟨0, by decide⟩
    let s := initState 2 0 1 C
    let sF : AuthGMWState 2 := { cap := 1 }
    let ω : Coins 2 0 1 := fun _ => false
    let e : Fin (pairCount 2) := ⟨0, by decide⟩
    let hs := s.hm e
    let hm' := applyPairPeers (0 : Fin 2)
      (fun rl j => hmStep rl (.commit 0 (![true, false] j))) s.hm
    let pCoin : AuthGMWPartyState 2 :=
      { s.st.party 0 with sacCoinBit := Function.update (s.st.party 0).sacCoinBit (0, 0) true }
    let sCoin : AuthGMWSimState 2 := { s with st := s.st.updParty 0 pCoin }
    HMEdgeMono hs (hmStep 0 (.commit 0 true) hs) ∧
    (hmStep 0 (.commit 0 true) hs).hcomAnd.hcom.bank 1 = hs.hcomAnd.hcom.bank 1 ∧
    ((hmStep 0 (.commit 0 true) hs).hcomAnd.hcom.bank 0).bits 0 = some true ∧
    hmStep 0 (.openLin [0]) (hmStep 0 (.commit 0 true) hs) =
      hmSetOpened (hmStep 0 (.commit 0 true) hs) 0 [0] true ∧
    HMEdgeMono (s.hm e) (hm' e) ∧
    (hm' e).mulSlots = (s.hm e).mulSlots ∧
    (mkRealParty 0 1 C (pivot C hH) s sF ω 0).wireCmd = (fun w => sF.wireCmd w 0) ∧
    ((mkRealParty 0 1 C (pivot C hH) s sF ω 0).opened 0).isNone = true ∧
    IdealWF 1 C sCoin sF ∧
    SyncSacWF 0 1 C (pivot C hH) sCoin ∧
    PivotStable 0 1 C (pivot C hH) s sCoin sF sF ω ω := by
  intro C hH s sF ω e hs hm' pCoin sCoin
  have hI := Inv.init (n := 2) 0 1 C hH
  have hcap : 0 < (hs.hcomAnd.hcom.bank 0).cap :=
    (hI.hm.cap e 0).symm ▸ Nat.add_pos_left Nat.zero_lt_one _
  have hnone : (hs.hcomAnd.hcom.bank 0).bits 0 = none := rfl
  have hstep : hmStep 0 (.commit 0 true) hs = hs.setBankBit 0 0 true := by
    rw [hmStep, HComMulState.stepInput_commit_eq hcap hnone]
  have hflags := mkRealParty_flags 0 1 (pivot C hH) s sF ω (show (0 : Fin 2) ∉ C by decide)
  have hprops := applyPairPeers_commit_props (0 : Fin 2) s.hm 0 ![true, false]
  have hsub : SubMono s sCoin := .of_eq rfl rfl
  have hss := (syncSac_and_budget_of_updParty (sF' := sF) hI hsub rfl (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ h => h) (fun _ => rfl) (fun _ => rfl)
    (hI.ss.sacCoinComInv_of_updParty hsub rfl fun _ => rfl) (fun _ _ _ h => h)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ h => by cases h)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) rfl rfl).1
  have hps := PivotStable.of_updParty_no_reveal (ω := ω) (ω' := ω) hI hsub rfl rfl rfl
    (fun _ _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ => rfl) (fun _ _ _ h => h)
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ => rfl) (fun _ _ _ h => by cases h) (fun _ => rfl)
    (fun _ _ _ h => by cases h) (fun _ => rfl) (fun _ _ h => h)
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
  have hbit0 : ((hmStep 0 (.commit 0 true) hs).hcomAnd.hcom.bank 0).bits 0 = some true := by
    simp [hstep, HComMulState.setBankBit]
  refine ⟨HMEdgeMono.commit hs 0 0 true, hmCommit_bank_of_ne hs (by decide) 0 true, hbit0,
    hmOpenLin_eq (by simp [HComState.allCommitted, hbit0]) (by simp [xorBits, hbit0]),
    hprops.1 e, hprops.2.1 e, hflags.wireCmd, ?_,
    hI.ideal.of_updParty_same rfl rfl rfl rfl rfl rfl rfl, hss, hps⟩
  · rw [hI.ideal.mkRealParty_opened_isNone (by decide) ω 0]
    rfl

/-- Empty-corruption (`C = ∅`), zero-edge (`n = 1`, `pairCount 1 = 0`), and `n = 0` boundary
witness for `IdealWF.of_updParty_same`, `RealPartyFlags`, `applyPairPeers_commit_props`,
`mkRealSt_updParty_pivot`, and `HMEdgeMono.refl`. -/
private example :
    let hH : (Finset.univ \ (∅ : Finset (Fin 1))).Nonempty := ⟨0, by decide⟩
    let s := initState 1 0 1 ∅
    let sF : AuthGMWState 1 := { cap := 1 }
    let ω : Coins 1 0 1 := fun _ => false
    let p' : AuthGMWPartyState 1 := { s.st.party 0 with zeroCommitted := true }
    let s' := { s with st := s.st.updParty 0 p' }
    let hm1 := applyPairPeers (0 : Fin 1) (fun rl j => hmStep rl (.commit 0 ((fun _ => true) j)))
      s.hm
    IdealWF 1 ∅ s' sF ∧
    (mkRealParty 0 1 ∅ (pivot ∅ hH) s sF ω 0).started = (s.st.party 0).started ∧
    (mkRealSnap 0 1 ∅ (0 : Fin 1) s' sF ω).st =
      (mkRealSnap 0 1 ∅ (0 : Fin 1) s sF ω).st.updParty 0 (mkRealParty 0 1 ∅ 0 s' sF ω 0) ∧
    (∀ e, HMEdgeMono (s.hm e) (hm1 e)) ∧
    (∀ i : Fin 0, ∀ (hm : PairMap 0) e, HMEdgeMono (hm e)
      (applyPairPeers i (fun rl j => hmStep rl (.commit 0 ((fun _ => false) j))) hm e)) ∧
    HMEdgeMono (HComMulState.init 1 ∅) (HComMulState.init 1 ∅) := by
  intro hH s sF ω p' s' hm1
  have hI := Inv.init (n := 1) 0 1 ∅ hH
  have hflags := mkRealParty_flags 0 1 (pivot ∅ hH) s sF ω (i := 0) (Finset.notMem_empty 0)
  refine ⟨hI.ideal.of_updParty_same rfl rfl rfl rfl rfl rfl rfl,
    hflags.started, mkRealSt_updParty_pivot rfl rfl,
    (applyPairPeers_commit_props (0 : Fin 1) s.hm 0 (fun _ => true)).1,
    fun i hm => (applyPairPeers_commit_props i hm 0 (fun _ => false)).1, HMEdgeMono.refl _⟩

/-- Witness exercising `hmCommit_step_eq`, `hmReqMul_step_eq`, `hmReqMul_req_of_ne`,
`pairMulShare_mkRealHM_nonPivot_nonIn`, `step_sac_noop`, `step_sac_det`, and
`PivotStable.of_updParty_coins` on `n = 2`, `C = {1}`. -/
private example (w : ℕ) :
    let C : Finset (Fin 2) := {1}
    let hH : (Finset.univ \ C).Nonempty := ⟨0, by decide⟩
    let s := initState 2 0 1 C
    let sF : AuthGMWState 2 := { cap := 1 }
    let ω : Coins 2 0 1 := fun _ => false
    let hs := s.hm ⟨0, by decide⟩
    hmStep 0 (.commit 0 true) hs = hs.setBankBit 0 0 true ∧
    hmStep 0 (.reqMul 0 (mpGMWSpecIn 0 0)) hs =
      hs.setMul 0 { hs.mulSlots 0 with
        req := Function.update (hs.mulSlots 0).req 0 (some (mpGMWSpecIn 0 0)) } ∧
    ((hmStep 0 (.reqMul 0 (mpGMWSpecIn 0 0)) hs).mulSlots 0).req 1 = (hs.mulSlots 0).req 1 ∧
    pairMulShare (mkRealHMEdge 0 1 C (pivot C hH) s sF ω) (1 : Fin 2) 0 (by decide)
      (mpGMWMulId 0 0 .ab) = pairMulShare s.hm (1 : Fin 2) 0 (by decide) (mpGMWMulId 0 0 .ab) ∧
    StepOK (fun _ => 1) 0 C hH (.inr (.inr (.outer (.sacStart 0 w 0)))) s sF ∧
    StepOK (fun _ => 1) 0 C hH (.inr (.inr (.outer (.sacFinishProd 0 w 0)))) s sF ∧
    PivotStable 0 1 C (pivot C hH) s s sF sF ω ω := by
  intro C hH s sF ω hs
  have hI := Inv.init (n := 2) 0 1 C hH
  have hcap : 0 < (hs.hcomAnd.hcom.bank 0).cap :=
    (hI.hm.cap ⟨0, by decide⟩ 0).symm ▸ Nat.add_pos_left Nat.zero_lt_one _
  have hmcap : 0 < hs.cap :=
    (hI.hm.edgeCap ⟨0, by decide⟩).symm ▸ Nat.add_pos_left Nat.zero_lt_one _
  have hib : (mpGMWSpecIn 0 0).inBounds hs.cap = true := by
    rw [hI.hm.edgeCap ⟨0, by decide⟩]
    exact mpGMWSpecIn_inBounds Nat.zero_lt_one
  have hstEq : s.st = s.st.updParty 0 (s.st.party 0) := AuthGMWHybridState.ext
    (funext fun j => by by_cases h : j = 0 <;> simp [AuthGMWHybridState.updParty, h]) rfl
  have hs0 : (s.st.party 0).started w = false := rfl
  have hss0 : (s.st.party 0).sacStarted (w, 0) = false := rfl
  refine ⟨hmCommit_step_eq true hcap rfl, hmReqMul_step_eq hmcap hib rfl,
    hmReqMul_req_of_ne hs (by decide) 0 _ 0,
    pairMulShare_mkRealHM_nonPivot_nonIn 0 1 C (pivot C hH) s sF ω (by decide) (by decide)
      trivial (by simp) (by simp),
    step_sac_det (s' := s) (show (0 : Fin 2) ∉ C by decide) (fun _ => rfl) rfl
      (fun ω' => by
        have hf := mkRealParty_flags 0 1 (pivot C hH) s sF ω' (show (0 : Fin 2) ∉ C by decide)
        simp [realSacStep, mkRealSnap, hf.started, hs0])
      (by simp [simSac, hs0]) hI le_rfl,
    step_sac_noop hI (show (0 : Fin 2) ∉ C by decide) (fun _ => rfl) rfl
      (fun ω' => by
        have hf := mkRealParty_flags 0 1 (pivot C hH) s sF ω' (show (0 : Fin 2) ∉ C by decide)
        simp [realSacStep, mkRealSnap, hf.sacStarted, hss0])
      (by simp [simSac, hss0]),
    PivotStable.of_updParty_coins hI (.of_eq rfl rfl) hstEq rfl
      (fun _ _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ => rfl) (fun _ _ _ h => h)
      (fun _ => rfl) (fun _ _ h => h) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)⟩

end Witnesses

end Cslib.Crypto.Protocols.UC.AuthGMWSim

end
