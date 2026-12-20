/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSteps
import CslibFrontier.Languages.Probabilistic.Oracle.Lens.Uniform

/-!
# Outer-Network Scheduling Step Discharges (Part 1) for `multiHComProtocol`

This module discharges the first six outer `MultiHComNetQ` scheduling activations for
`Machine.closeTo_eval_run_of_kernel`: `commitData`, `commitMask` (uniform mask-coin update),
`ackMask`, `verifyCheck`, `respondCheck` (uniform mask-coin XOR relabeling), and `abort`.
The remaining four activations (`deliverCommit`, `execOpen`, `deliverOpen`, `sampleChallenge`)
and top-level UC assembly are not proved here and remain open under `#1212`.

## Main results

* `Cslib.Crypto.Protocols.UC.closeTo_step_outer_of_det`: deterministic outer-step combinator.
* `Cslib.Crypto.Protocols.UC.applySenderAllPeers_bank_of_ne`,
  `applySenderAllPeers_bank_of_eq`, `setOpenedAllPeers_bank_of_ne`,
  `setOpenedAllPeers_bank_of_eq`, `pairSubBit_of_corrupt_eq`,
  `totalBudget_congr_corrupt`, `noBadEquiv_congr_corrupt`: pairwise-bank and
  corruption-congruence helpers.
* `Cslib.Crypto.Protocols.UC.closeTo_step_multiHCom_outer_commitData`,
  `closeTo_step_multiHCom_outer_commitMask`, `closeTo_step_multiHCom_outer_ackMask`,
  `closeTo_step_multiHCom_outer_verifyCheck`, `closeTo_step_multiHCom_outer_respondCheck`,
  `closeTo_step_multiHCom_outer_abort`: step discharges for the first six outer actions.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3: simulation-based UC
  security adapted to this library's call-bounded static-corruption port model.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

private abbrev MaskIdx (n κ c : ℕ) : Type :=
  Fin n × Fin c × Fin n × Fin (κ + 1)

/-! ### Outer-step combinators and honest-sender bank helpers -/

/-- Discharge a deterministic outer-network step directly from `multiHComRealNetStep` and
`multiHComIdealNetStep`. -/
theorem closeTo_step_outer_of_det {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (q : MultiHComNetQ n)
    {s s' : MultiHComSimState n} {sF sF' : MultiHComState n} {r : MultiHComNetR}
    {k₁ : MultiHComRealR n × MultiHComRealState n → PMF β}
    {k₂ : MultiHComRealR n × MultiHComIdealState n → PMF β}
    (hreal : ∀ ω,
      multiHComRealNetStep κ (cap κ) C q
          (mkRealMultiHCom κ (cap κ) C ω (s, sF)).1
          (mkRealMultiHCom κ (cap κ) C ω (s, sF)).2 =
        PMF.pure (r, mkRealMultiHCom κ (cap κ) C ω (s', sF')))
    (hideal : multiHComIdealNetStep κ (cap κ) C q s sF = PMF.pure (r, (s', sF')))
    (hInv' : MultiHComInv κ (cap κ) C s' sF')
    (hbud : multiHComTotalBudget κ (cap κ) C (s', sF') ≤
      multiHComTotalBudget κ (cap κ) C (s, sF))
    (hk : ∀ r₀ st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r₀, t)) (k₂ (r₀, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inr (.inr (.outer q)))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle (.inr (.inr (.outer q)))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) :=
  closeTo_step_of_det (r := .inr (.inl r)) (s' := s') (sF' := sF')
    (fun ω => by
      dsimp only [mkRealMultiHCom]
      erw [closeEval_multiHComReal_net]
      dsimp only [mkRealMultiHCom] at hreal
      rw [hreal ω, PMF.pure_map])
    (by
      erw [closeEval_multiHComIdeal_net]
      rw [hideal, PMF.pure_map])
    hInv' hbud hk

/-- `applySenderAllPeers` leaves every bank whose endpoint is not `sender` unchanged. -/
theorem applySenderAllPeers_bank_of_ne {n : ℕ} (sender : Fin n) (x : HComInput)
    (hm : MultiHComSubState n) (e : Fin (pairCount n)) (role : Fin 2)
    (hne : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ≠ sender) :
    ((applySenderAllPeers sender x hm) e).bank role = (hm e).bank role := by
  dsimp only [applySenderAllPeers]
  cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) sender with
  | none => rfl
  | some r0 =>
    have hrr : role ≠ r0 := fun h => hne (h ▸ pairEmb_of_pairIndex_eq_some hpi)
    cases x <;> simp [HCom2State.stepInput, hrr]

/-- `applySenderAllPeers` applies `stepSender` to every bank whose endpoint equals `sender`. -/
theorem applySenderAllPeers_bank_of_eq {n : ℕ} (sender : Fin n) (x : HComInput)
    (hm : MultiHComSubState n) (e : Fin (pairCount n)) (role : Fin 2)
    (heq : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender) :
    ((applySenderAllPeers sender x hm) e).bank role = (((hm e).bank role).stepSender x).2 := by
  have hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) sender = some role :=
    heq ▸ pairIndex_pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role
  dsimp only [applySenderAllPeers]
  rw [hpi]
  cases x with
  | commit _ _ | openLin _ => simp [HCom2State.stepInput]
  | queryCommit _ | queryOpen _ => simp [HCom2State.stepInput, HComState.stepSender]

/-- `setOpenedAllPeers` leaves every bank whose endpoint is not `sender` unchanged. -/
theorem setOpenedAllPeers_bank_of_ne {n : ℕ} (sender : Fin n) (ids : List ℕ) (v : Bool)
    (hm : MultiHComSubState n) (e : Fin (pairCount n)) (role : Fin 2)
    (hne : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ≠ sender) :
    ((setOpenedAllPeers sender ids v hm) e).bank role = (hm e).bank role := by
  dsimp only [setOpenedAllPeers]
  cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) sender with
  | none => rfl
  | some r0 =>
    have hrr : role ≠ r0 := fun h => hne (h ▸ pairEmb_of_pairIndex_eq_some hpi)
    simp [hrr]

/-- `setOpenedAllPeers` marks `ids` as opened with `v` on every bank whose endpoint is `sender`. -/
theorem setOpenedAllPeers_bank_of_eq {n : ℕ} (sender : Fin n) (ids : List ℕ) (v : Bool)
    (hm : MultiHComSubState n) (e : Fin (pairCount n)) (role : Fin 2)
    (heq : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender) :
    ((setOpenedAllPeers sender ids v hm) e).bank role =
      { (hm e).bank role with
        opened := Function.update ((hm e).bank role).opened ids (some v) } := by
  have hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) sender = some role := by
    rw [← heq]
    exact pairIndex_pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role
  dsimp only [setOpenedAllPeers]
  rw [hpi]
  simp

private theorem setOpenedAllPeers_opened {n : ℕ} (sender : Fin n) (ids : List ℕ) (v : Bool)
    (hm : MultiHComSubState n) (e : Fin (pairCount n)) (r : Fin 2) (sl : List ℕ) :
    ((setOpenedAllPeers sender ids v hm e).bank r).opened sl =
      if pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) r = sender ∧ sl = ids then some v
      else ((hm e).bank r).opened sl := by
  by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) r = sender
  · by_cases hsl : sl = ids <;>
      simp [setOpenedAllPeers_bank_of_eq sender ids v hm e r ho, ho, hsl]
  · simp [setOpenedAllPeers_bank_of_ne sender ids v hm e r ho, ho]

/-- Agreeing corrupt pairwise banks yield identical `pairSubBit` values. -/
theorem pairSubBit_of_corrupt_eq {n : ℕ} {C : Finset (Fin n)} {hm₁ hm₂ : MultiHComSubState n}
    (hcor : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∈ C →
      (hm₁ e).bank role = (hm₂ e).bank role)
    {sender : Fin n} (hs : sender ∈ C) (j : Fin n) (hne : sender ≠ j) (slot : ℕ) :
    pairSubBit hm₁ sender j hne slot = pairSubBit hm₂ sender j hne slot := by
  have hmem : pairEmb (pair0 (findPair sender j hne)) (pair1 (findPair sender j hne))
      (pair0_ne_pair1 _) (pairRoleOf sender j) ∈ C := by
    simpa only [pairEmb_findPair_self hne] using hs
  dsimp only [pairSubBit]
  rw [hcor _ _ hmem]

/-- `multiHComTotalBudget` depends only on `pub.challenge` and corrupt pairwise banks. -/
theorem totalBudget_congr_corrupt {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s₁ s₂ : MultiHComSimState n} {sF₁ sF₂ : MultiHComState n}
    (hchal : s₁.pub.challenge = s₂.pub.challenge)
    (hcor : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∈ C →
      (s₁.hm e).bank role = (s₂.hm e).bank role) :
    multiHComTotalBudget κ c C (s₁, sF₁) = multiHComTotalBudget κ c C (s₂, sF₂) := by
  by_cases hcard : (Finset.univ \ C).card ≤ 1
  · simp only [multiHComTotalBudget, hcard, ↓reduceIte]
  · simp only [multiHComTotalBudget, hcard, ↓reduceIte]
    refine Finset.sum_congr rfl fun sender hs => Finset.sum_congr rfl fun id _ => ?_
    have heq : equivocating κ C s₁.hm sender id ↔ equivocating κ C s₂.hm sender id := by
      simp only [equivocating, pairSubBit_of_corrupt_eq hcor hs]
    have hal : alive κ C s₁ sender id ↔ alive κ C s₂ sender id := by
      simp only [alive, hchal, pairSubBit_of_corrupt_eq hcor hs]
    have hkr : kRem κ C s₁ sender id = kRem κ C s₂ sender id := by
      simp only [kRem, hchal]
    dsimp only [slotBudget]
    by_cases ha : alive κ C s₁ sender id
    · have ha2 : alive κ C s₂ sender id := hal.mp ha
      simp only [ha, ha2, not_true_eq_false, ↓reduceIte]
      by_cases he : equivocating κ C s₁.hm sender id
      · have he2 : equivocating κ C s₂.hm sender id := heq.mp he
        simp only [he, he2, ↓reduceIte, hkr]
      · have he2 : ¬ equivocating κ C s₂.hm sender id := fun h => he (heq.mpr h)
        simp only [he, he2, ↓reduceIte]
    · have ha2 : ¬ alive κ C s₂ sender id := fun h => ha (hal.mpr h)
      simp only [ha, ha2, not_false_eq_true, ↓reduceIte]

/-- Absence of unbudgeted equivocations is preserved under `pub.challenge` and corrupt bank
congruence. -/
theorem noBadEquiv_congr_corrupt {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s₁ s₂ : MultiHComSimState n}
    (hchal : s₁.pub.challenge = s₂.pub.challenge)
    (hcor : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∈ C →
      (s₁.hm e).bank role = (s₂.hm e).bank role)
    (hno : ∀ sender ∈ C, ∀ id < c,
      equivocating κ C s₁.hm sender id → alive κ C s₁ sender id → 0 < kRem κ C s₁ sender id) :
    ∀ sender ∈ C, ∀ id < c,
      equivocating κ C s₂.hm sender id → alive κ C s₂ sender id → 0 < kRem κ C s₂ sender id := by
  intro sender hs id hid heq ha
  have heq1 : equivocating κ C s₁.hm sender id := by
    simpa only [equivocating, pairSubBit_of_corrupt_eq hcor hs] using heq
  have ha1 : alive κ C s₁ sender id := by
    simpa only [alive, hchal, pairSubBit_of_corrupt_eq hcor hs] using ha
  have hkr : kRem κ C s₁ sender id = kRem κ C s₂ sender id := by simp only [kRem, hchal]
  exact hkr ▸ hno sender hs id hid heq1 ha1

private theorem mkRealMultiHCom_eq {n κ c : ℕ} {C : Finset (Fin n)}
    {st : MultiHComHybridState n} {hm : MultiHComSubState n}
    {ω : MaskCoins n κ c} {s' : MultiHComSimState n} {sF' : MultiHComState n}
    (hpub : st.pub = s'.pub)
    (hcorP : ∀ j ∈ C, st.party j = {})
    (hhonP : ∀ j ∉ C, st.party j = mkRealParty κ c C s' sF' ω j)
    (hhm : hm = mkRealHm κ c C s' sF' ω) :
    (st, hm) = mkRealMultiHCom κ c C ω (s', sF') := by
  refine Prod.ext (MultiHComHybridState.ext (funext fun j => ?_) hpub) hhm
  by_cases hj : j ∈ C
  · dsimp only [mkRealMultiHCom, mkRealParty]
    rw [hcorP j hj, ite_eq_left hj]
  · exact hhonP j hj

private theorem realBits_congr_maskBit {n κ c : ℕ} {C : Finset (Fin n)}
    {s₁ s₂ : MultiHComSimState n} {sF : MultiHComState n} {ω₁ ω₂ : MaskCoins n κ c}
    (hdc : s₁.dataCommitted = s₂.dataCommitted) (hmc : s₁.maskCommitted = s₂.maskCommitted)
    (hmb : ∀ ck' : CheckKey n, ck'.sender ∉ C →
      realMaskBit κ c s₁ sF ω₁ ck' = realMaskBit κ c s₂ sF ω₂ ck')
    {owner : Fin n} (ho : owner ∉ C) (slot : ℕ) :
    realBits κ c s₁ sF ω₁ owner slot = realBits κ c s₂ sF ω₂ owner slot := by
  dsimp only [realBits]
  by_cases hrem : slot % (n * (κ + 1) + 1) = 0
  · simp only [hrem, ↓reduceIte, hdc]
  · simp only [hrem, ↓reduceIte]
    by_cases hk : (slot % (n * (κ + 1) + 1) - 1) / (κ + 1) < n
    · simp only [hk, ↓reduceDIte, hmc]
      split_ifs
      · exact congrArg some (hmb _ ho)
      · rfl
    · simp only [hk, ↓reduceDIte]

private theorem mkRealHm_congr_maskBit {n κ c : ℕ} {C : Finset (Fin n)}
    {s₁ s₂ : MultiHComSimState n} {sF : MultiHComState n} {ω₁ ω₂ : MaskCoins n κ c}
    (hhm : s₁.hm = s₂.hm) (hdc : s₁.dataCommitted = s₂.dataCommitted)
    (hmc : s₁.maskCommitted = s₂.maskCommitted)
    (hmb : ∀ ck' : CheckKey n, ck'.sender ∉ C →
      realMaskBit κ c s₁ sF ω₁ ck' = realMaskBit κ c s₂ sF ω₂ ck') :
    mkRealHm κ c C s₁ sF ω₁ = mkRealHm κ c C s₂ sF ω₂ := by
  funext e
  refine congrArg HCom2State.mk (funext fun role => ?_)
  dsimp only [mkRealHm, mkRealBank]
  by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∈ C
  · simp only [ho, ↓reduceIte, hhm]
  · simp only [ho, ↓reduceIte, hhm]
    congr 1
    funext sl
    exact realBits_congr_maskBit hdc hmc hmb ho sl

private theorem mkRealParty_congr_maskBit {n κ c : ℕ} {C : Finset (Fin n)}
    {s₁ s₂ : MultiHComSimState n} {sF : MultiHComState n} {ω₁ ω₂ : MaskCoins n κ c}
    (hdc : s₁.dataCommitted = s₂.dataCommitted) (hmc : s₁.maskCommitted = s₂.maskCommitted)
    (hos : s₁.openSent = s₂.openSent)
    (hmb : ∀ ck' : CheckKey n, ck'.sender ∉ C →
      realMaskBit κ c s₁ sF ω₁ ck' = realMaskBit κ c s₂ sF ω₂ ck')
    {j : Fin n} (hj : j ∉ C) :
    mkRealParty κ c C s₁ sF ω₁ j = mkRealParty κ c C s₂ sF ω₂ j := by
  simp only [mkRealParty, hj, ↓reduceIte]
  exact MultiHComPartyState.ext rfl rfl (by rw [hdc]) (by rw [hmc])
    (funext fun x => hmb ⟨j, x.1, x.2.1, x.2.2⟩ hj) (by rw [hos]) rfl rfl rfl

private theorem mkRealMultiHCom_congr_maskBit {n κ c : ℕ} {C : Finset (Fin n)}
    {s₁ s₂ : MultiHComSimState n} {sF : MultiHComState n} {ω₁ ω₂ : MaskCoins n κ c}
    (hhm : s₁.hm = s₂.hm) (hdc : s₁.dataCommitted = s₂.dataCommitted)
    (hmc : s₁.maskCommitted = s₂.maskCommitted) (hos : s₁.openSent = s₂.openSent)
    (hmb : ∀ ck' : CheckKey n, ck'.sender ∉ C →
      realMaskBit κ c s₁ sF ω₁ ck' = realMaskBit κ c s₂ sF ω₂ ck') :
    ({ party := mkRealParty κ c C s₁ sF ω₁, pub := s₂.pub }, mkRealHm κ c C s₁ sF ω₁) =
      mkRealMultiHCom κ c C ω₂ (s₂, sF) :=
  mkRealMultiHCom_eq rfl (fun j hj => by simp [mkRealParty, hj])
    (fun j hj => mkRealParty_congr_maskBit hdc hmc hos hmb hj)
    (mkRealHm_congr_maskBit hhm hdc hmc hmb)

private theorem mkRealMultiHCom_updParty {n κ c : ℕ} {C : Finset (Fin n)}
    {s s' : MultiHComSimState n} {sF : MultiHComState n} {ω ω' : MaskCoins n κ c}
    {sender : Fin n} (hs : sender ∉ C) {p : MultiHComPartyState n}
    {hm : MultiHComSubState n} (hpub : s'.pub = s.pub)
    (hself : p = mkRealParty κ c C s' sF ω' sender)
    (hother : ∀ j ∉ C, j ≠ sender → mkRealParty κ c C s sF ω j = mkRealParty κ c C s' sF ω' j)
    (hhm : hm = mkRealHm κ c C s' sF ω') :
    (({ party := mkRealParty κ c C s sF ω, pub := s.pub } : MultiHComHybridState n).updParty
        sender p, hm) = mkRealMultiHCom κ c C ω' (s', sF) :=
  mkRealMultiHCom_eq hpub.symm
    (fun j hj => by
      simp [MultiHComHybridState.updParty, show j ≠ sender from fun h => hs (h ▸ hj),
        mkRealParty, hj])
    (fun j hj => by
      dsimp only [MultiHComHybridState.updParty]
      by_cases hjs : j = sender
      · subst hjs
        simpa only [Function.update_self] using hself
      · simpa only [Function.update_of_ne hjs] using hother j hj hjs)
    hhm

private theorem maskIdx_ne {n κ c : ℕ} {ck1 ck2 : CheckKey n}
    (hne : ck1 ≠ ck2) (hi1 : ck1.id < c) (ht1 : ck1.round < κ + 1)
    (hi2 : ck2.id < c) (ht2 : ck2.round < κ + 1) :
    ((ck1.sender, ⟨ck1.id, hi1⟩, ck1.challenger, ⟨ck1.round, ht1⟩) : MaskIdx n κ c) ≠
      (ck2.sender, ⟨ck2.id, hi2⟩, ck2.challenger, ⟨ck2.round, ht2⟩) := fun he =>
  hne (by
    rcases ck1 with ⟨s1, i1, k1, t1⟩
    rcases ck2 with ⟨s2, i2, k2, t2⟩
    simp only [Prod.mk.injEq, Fin.mk.injEq] at he
    rcases he with ⟨rfl, rfl, rfl, rfl⟩
    rfl)

/-! ### Honest-sender commitment and mask steps (`commitData`, `commitMask`) -/

private theorem realBits_update_dataCommitted {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n)
    (sF : MultiHComState n) (ω : MaskCoins n κ c) (sender : Fin n) (id : ℕ) (b : Bool)
    (hb : (sF.bank sender).bits id = some b) (owner : Fin n) (slot : ℕ) :
    let s' := { s with dataCommitted := Function.update s.dataCommitted (sender, id) true }
    realBits κ c s' sF ω owner slot =
      if owner = sender then
        Function.update (realBits κ c s sF ω owner) (multiHComDataSlot n κ id) (some b) slot
      else realBits κ c s sF ω owner slot := by
  intro s'
  by_cases ho : owner = sender
  · subst ho
    simp only [↓reduceIte]
    by_cases hsl : slot = multiHComDataSlot n κ id
    · subst hsl
      simp [realBits_dataSlot, s', hb]
    · rw [Function.update_of_ne hsl]
      dsimp only [realBits]
      by_cases hrem : slot % (n * (κ + 1) + 1) = 0
      · have hdiv : slot / (n * (κ + 1) + 1) ≠ id := fun hd => hsl (by
          have hdm := Nat.div_add_mod slot (n * (κ + 1) + 1)
          rw [hd, hrem, add_zero, Nat.mul_comm] at hdm
          exact hdm.symm)
        have hpair : (owner, slot / (n * (κ + 1) + 1)) ≠ (owner, id) :=
          fun h => hdiv (Prod.mk.inj h).2
        simp only [hrem, ↓reduceIte, s', Function.update_of_ne hpair]
      · simp only [hrem, ↓reduceIte]
        rfl
  · simp only [ho, ↓reduceIte]
    dsimp only [realBits]
    by_cases hrem : slot % (n * (κ + 1) + 1) = 0
    · simp only [hrem, ↓reduceIte, s', Function.update_of_ne (fun h => ho (Prod.mk.inj h).1)]
    · simp only [hrem, ↓reduceIte]
      rfl

private theorem realMaskBit_update_maskCommitted_self {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n)
    (sF : MultiHComState n) (ω : MaskCoins n κ c) (ck : CheckKey n)
    (hid : ck.id < c) (ht : ck.round < κ + 1) (hresp : s.pub.response ck = none) (r : Bool)
    (hm' : MultiHComSubState n) :
    let idx : MaskIdx n κ c := (ck.sender, ⟨ck.id, hid⟩, ck.challenger, ⟨ck.round, ht⟩)
    let s' := { s with maskCommitted := Function.update s.maskCommitted ck true, hm := hm' }
    realMaskBit κ c s' sF (Function.update ω idx r) ck = r := by
  intro idx s'
  dsimp only [realMaskBit]
  rw [dite_eq_left ⟨hid, ht, by simp [s']⟩]
  cases s.pub.challenge ck <;> simp [s', hresp, idx]

private theorem realMaskBit_update_maskCommitted_ne {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n)
    (sF : MultiHComState n) (ω : MaskCoins n κ c) (ck : CheckKey n)
    (hid : ck.id < c) (ht : ck.round < κ + 1) (r : Bool) (hm' : MultiHComSubState n)
    {ck' : CheckKey n} (hne : ck' ≠ ck) :
    let idx : MaskIdx n κ c := (ck.sender, ⟨ck.id, hid⟩, ck.challenger, ⟨ck.round, ht⟩)
    let s' := { s with maskCommitted := Function.update s.maskCommitted ck true, hm := hm' }
    realMaskBit κ c s' sF (Function.update ω idx r) ck' = realMaskBit κ c s sF ω ck' := by
  intro idx s'
  dsimp only [realMaskBit]
  simp only [s', Function.update_of_ne hne]
  split_ifs with h
  · have hidx := maskIdx_ne hne h.1 h.2.1 hid ht
    cases s.pub.challenge ck' <;> cases s.pub.response ck' <;>
      first | rfl | exact Function.update_of_ne hidx r ω
  · rfl

private theorem realBits_update_maskCommitted {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n)
    (sF : MultiHComState n) (ω : MaskCoins n κ c) (ck : CheckKey n)
    (hid : ck.id < c) (ht : ck.round < κ + 1) (hresp : s.pub.response ck = none) (r : Bool)
    (owner : Fin n) (slot : ℕ) :
    let idx : MaskIdx n κ c := (ck.sender, ⟨ck.id, hid⟩, ck.challenger, ⟨ck.round, ht⟩)
    let s' := { s with maskCommitted := Function.update s.maskCommitted ck true }
    realBits κ c s' sF (Function.update ω idx r) owner slot =
      if owner = ck.sender then
        Function.update (realBits κ c s sF ω owner)
          (multiHComMaskSlot κ ck.id ck.challenger ck.round) (some r) slot
      else realBits κ c s sF ω owner slot := by
  intro idx s'
  by_cases hsl : owner = ck.sender ∧ slot = multiHComMaskSlot κ ck.id ck.challenger ck.round
  · rcases hsl with ⟨rfl, rfl⟩
    simp only [realBits_maskSlot _ _ _ _ _ _ _ _ ht, s', Function.update_self, ↓reduceIte]
    exact congrArg some (realMaskBit_update_maskCommitted_self κ c s sF ω ck hid ht hresp r s.hm)
  · have hneTarget : owner = ck.sender →
        slot ≠ multiHComMaskSlot κ ck.id ck.challenger ck.round := fun h1 h2 => hsl ⟨h1, h2⟩
    have hupd : (if owner = ck.sender then
        Function.update (realBits κ c s sF ω owner)
          (multiHComMaskSlot κ ck.id ck.challenger ck.round) (some r) slot
      else realBits κ c s sF ω owner slot) = realBits κ c s sF ω owner slot := by
      split_ifs with ho
      · exact Function.update_of_ne (hneTarget ho) ..
      · rfl
    rw [hupd]
    dsimp only [realBits]
    by_cases hrem : slot % (n * (κ + 1) + 1) = 0
    · simp only [hrem, ↓reduceIte]
      rfl
    · simp only [hrem, ↓reduceIte]
      by_cases hk : (slot % (n * (κ + 1) + 1) - 1) / (κ + 1) < n
      · rw [dite_eq_left hk, dite_eq_left hk]
        let ck' : CheckKey n := ⟨owner, slot / (n * (κ + 1) + 1),
          ⟨(slot % (n * (κ + 1) + 1) - 1) / (κ + 1), hk⟩,
          (slot % (n * (κ + 1) + 1) - 1) % (κ + 1)⟩
        have hneCk : ck' ≠ ck := fun he => by
          apply hneTarget (congrArg CheckKey.sender he)
          have hdm1 := Nat.div_add_mod slot (n * (κ + 1) + 1)
          have hdm2 := Nat.div_add_mod (slot % (n * (κ + 1) + 1) - 1) (κ + 1)
          have hpos : 1 ≤ slot % (n * (κ + 1) + 1) := Nat.pos_of_ne_zero hrem
          have hidEq : slot / (n * (κ + 1) + 1) = ck.id := congrArg CheckKey.id he
          have hkEq : (slot % (n * (κ + 1) + 1) - 1) / (κ + 1) = ck.challenger.val :=
            congrArg (Fin.val ∘ CheckKey.challenger) he
          have htEq : (slot % (n * (κ + 1) + 1) - 1) % (κ + 1) = ck.round :=
            congrArg CheckKey.round he
          have hremEq : slot % (n * (κ + 1) + 1) = (κ + 1) * ck.challenger.val + ck.round + 1 := by
            rw [← hkEq, ← htEq, hdm2, Nat.sub_add_cancel hpos]
          unfold multiHComMaskSlot
          rw [← hdm1, hidEq, hremEq]
          ring
        change (if s'.maskCommitted ck' = true then
            some (realMaskBit κ c s' sF (Function.update ω idx r) ck') else none) =
          (if s.maskCommitted ck' = true then some (realMaskBit κ c s sF ω ck') else none)
        simp only [s', Function.update_of_ne hneCk]
        split_ifs
        · exact congrArg some (by
            simpa only [s', idx] using
              realMaskBit_update_maskCommitted_ne κ c s sF ω ck hid ht r s.hm hneCk)
        · rfl
      · rw [dite_eq_right hk, dite_eq_right hk]

private theorem stepSender_commit_fields (bk : HComState) (slot : ℕ) (b : Bool) :
    let bk' := (bk.stepSender (.commit slot b)).2
    bk'.comDelivered = bk.comDelivered ∧ bk'.opened = bk.opened ∧
      bk'.openDelivered = bk.openDelivered := by
  dsimp only [HComState.stepSender]
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private theorem applySenderAllPeers_commit_preserves_bank {n : ℕ} (sender : Fin n) (slot : ℕ)
    (hm : MultiHComSubState n) (e : Fin (pairCount n)) (role : Fin 2) :
    let bk := (hm e).bank role
    let bk' := ((applySenderAllPeers sender (.commit slot false) hm) e).bank role
    bk'.cap = bk.cap ∧ (∀ sl b0, bk.bits sl = some b0 → bk'.bits sl = some b0) ∧
      bk'.opened = bk.opened ∧
      ((∀ sl, bk.comDelivered sl = true → (bk.bits sl).isSome = true) →
        ∀ sl, bk'.comDelivered sl = true → (bk'.bits sl).isSome = true) ∧
      ((∀ ids, bk.openDelivered ids = true → (bk.opened ids).isSome = true) →
        ∀ ids, bk'.openDelivered ids = true → (bk'.opened ids).isSome = true) := by
  by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender
  · rw [applySenderAllPeers_bank_of_eq sender _ hm e role ho]
    have hps := stepSender_preserves_bank ((hm e).bank role) (.commit slot false)
    exact ⟨hps.1, hps.2.1, (stepSender_commit_fields _ _ _).2.1, hps.2.2.2.1, hps.2.2.2.2⟩
  · rw [applySenderAllPeers_bank_of_ne sender _ hm e role ho]
    exact ⟨rfl, fun _ _ h => h, rfl, id, id⟩

private theorem inv_applySender_commit {n κ c : ℕ} {C : Finset (Fin n)}
    {s s1 : MultiHComSimState n} {sF : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    {sender : Fin n} (hs : sender ∉ C) {slot : ℕ}
    (hslot : slot < (n * (κ + 1) + 1) * c)
    (hmEq : s1.hm = s.hm) (hpub : s1.pub = s.pub) (hab : s1.aborted = s.aborted)
    (hos : s1.openSent = s.openSent) (hcd : s1.comDelivered = s.comDelivered)
    (hod : s1.openDelivered = s.openDelivered)
    (hdataCom : ∀ sender' id', sender' ∉ C → s1.dataCommitted (sender', id') = true →
      id' < c ∧ ((sF.bank sender').bits id').isSome = true)
    (hmaskCom : ∀ ck, ck.sender ∉ C → s1.maskCommitted ck = true →
      ck.valid κ c = true ∧ s1.dataCommitted (ck.sender, ck.id) = true)
    (hrespHon : ∀ ck z, ck.sender ∉ C → s1.pub.response ck = some z →
      ck.valid κ c = true ∧ (s1.pub.challenge ck).isSome = true ∧
        s1.dataCommitted (ck.sender, ck.id) = true ∧ s1.maskCommitted ck = true)
    (hopenSent : ∀ sender' ids, sender' ∉ C → s1.openSent (sender', ids) = true →
      ((sF.bank sender').opened ids).isSome = true ∧
        ids.all (fun id => s1.dataCommitted (sender', id)) = true)
    (hnoneRB : (realBits κ c s sF (fun _ => false) sender slot).isNone = true)
    (hhonBits : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∉ C → ∀ sl,
      ((if pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender then
          Function.update (realBits κ c s sF (fun _ => false) sender) slot (some false) sl
        else realBits κ c s sF (fun _ => false)
          (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role) sl).isSome) =
        (realBits κ c s1 sF (fun _ => false)
          (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role) sl).isSome) :
    MultiHComInv κ c C
      { s1 with hm := applySenderAllPeers sender (.commit slot false) s.hm } sF := by
  let s' : MultiHComSimState n :=
    { s1 with hm := applySenderAllPeers sender (.commit slot false) s.hm }
  have hcor : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∈ C →
      (s'.hm e).bank role = (s.hm e).bank role := fun e role hrole =>
    applySenderAllPeers_bank_of_ne sender _ s.hm e role (fun h => hs (h ▸ hrole))
  have hpb := applySenderAllPeers_commit_preserves_bank sender slot s.hm
  refine { hInv with
    capHm := fun e role => (hpb e role).1.trans (hInv.capHm e role)
    hmCorruptOpen := fun e role hr sl v hv => by
      rw [hcor e role hr] at hv ⊢
      exact hInv.hmCorruptOpen e role hr sl v hv
    hmComDel := fun e role sl hc => (hpb e role).2.2.2.1 (hInv.hmComDel e role) sl hc
    hmOpenDel := fun e role ids ho => (hpb e role).2.2.2.2 (hInv.hmOpenDel e role) ids ho
    abortedSync := fun j => hab ▸ hInv.abortedSync j
    comDelSync := fun r j id' hr => hcd ▸ hInv.comDelSync r j id' hr
    openDelSync := fun r j ids hr => hod ▸ hInv.openDelSync r j ids hr
    dataCom := hdataCom, maskCom := hmaskCom
    respHon := fun ck z hs' hr => hrespHon ck z hs' (hpub ▸ hr)
    openSent := fun s' ids hs' ho => hopenSent s' ids hs' (hos ▸ ho)
    honBits := fun e role hrole sl => by
      rw [show realBits κ c s' sF (fun _ => false) _ sl = realBits κ c s1 sF (fun _ => false) _ sl
        from rfl, ← hhonBits e role hrole sl]
      by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender
      · have hlt : slot < ((s.hm e).bank role).cap := (hInv.capHm e role).symm ▸ hslot
        have his := hInv.honBits e role hrole slot
        rw [ho, Option.isNone_iff_eq_none.mp hnoneRB] at his
        have hnoneS : (((s.hm e).bank role).bits slot).isNone = true := by
          cases hb : ((s.hm e).bank role).bits slot <;> simp [hb] at his ⊢
        rw [applySenderAllPeers_bank_of_eq sender _ s.hm e role ho, ho]
        simp only [↓reduceIte, HComState.stepSender, hlt, hnoneS, decide_true, Bool.and_self]
        by_cases hsl : sl = slot
        · simp [hsl]
        · simpa [hsl, ho] using hInv.honBits e role hrole sl
      · rw [applySenderAllPeers_bank_of_ne sender _ s.hm e role ho, ite_eq_right ho]
        exact hInv.honBits e role hrole sl
    honOpened := fun e role hrole slots v hv => by
      rw [(hpb e role).2.2.1] at hv
      simpa [s', hpub, hos] using hInv.honOpened e role hrole slots v hv
    ackMaskInv := fun vk hv hne ha => by
      obtain ⟨hval, hne', h1, h2⟩ := hInv.ackMaskInv vk hv hne (hpub ▸ ha)
      obtain ⟨b1, hb1⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨b2, hb2⟩ := Option.isSome_iff_exists.mp h2
      exact ⟨hval, hne', Option.isSome_iff_exists.mpr ⟨b1, (hpb _ _).2.1 _ _ hb1⟩,
        Option.isSome_iff_exists.mpr ⟨b2, (hpb _ _).2.1 _ _ hb2⟩⟩
    verCheckInv := fun vk hv hne hve => by
      obtain ⟨hval, ch, z, hch, hz, hne', hop⟩ := hInv.verCheckInv vk hv hne (hpub ▸ hve)
      exact ⟨hval, ch, z, hpub ▸ hch, hpub ▸ hz, hne', ((hpb _ _).2.2.1).symm ▸ hop⟩
    chalAck := fun ck hch => by
      simpa only [s', hpub] using hInv.chalAck ck (by simpa only [s', hpub] using hch)
    corruptBitWitness := fun s0 hs0 id0 b0 hb0 => by
      obtain ⟨r0, hr0, hne, hbit⟩ := hInv.corruptBitWitness s0 hs0 id0 b0 hb0
      exact ⟨r0, hr0, hne, (pairSubBit_of_corrupt_eq hcor hs0 r0 hne _).trans hbit⟩
    corruptComMatch := fun s0 hs0 id0 r hr hc => by
      obtain ⟨hid0, hne, hbit⟩ := hInv.corruptComMatch s0 hs0 id0 r hr hc
      exact ⟨hid0, hne, hbit.trans (pairSubBit_of_corrupt_eq hcor hs0 r hne _).symm⟩
    noBadEquiv := noBadEquiv_congr_corrupt (s₁ := s) (s₂ := s') (c := c)
      (congrArg MultiHComPubState.challenge hpub.symm) (fun e r h => (hcor e r h).symm)
      (hmEq ▸ hInv.noBadEquiv) }

private theorem mkRealHm_applySender_commit {n κ c : ℕ} {C : Finset (Fin n)}
    {s s1 : MultiHComSimState n} {sF : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    {sender : Fin n} (hs : sender ∉ C) {slot : ℕ} (hslot : slot < (n * (κ + 1) + 1) * c)
    (ω ω' : MaskCoins n κ c) (b : Bool)
    (hnoneR : (realBits κ c s sF ω sender slot).isNone = true)
    (hrb : ∀ owner sl, realBits κ c s1 sF ω' owner sl =
      if owner = sender then Function.update (realBits κ c s sF ω owner) slot (some b) sl
      else realBits κ c s sF ω owner sl) :
    applySenderAllPeers sender (.commit slot b) (mkRealHm κ c C s sF ω) =
      mkRealHm κ c C
        { s1 with hm := applySenderAllPeers sender (.commit slot false) s.hm } sF ω' := by
  funext e
  refine congrArg HCom2State.mk (funext fun role => ?_)
  by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender
  · erw [applySenderAllPeers_bank_of_eq sender _ _ e role ho]
    dsimp only [mkRealHm, mkRealBank]
    rw [ite_eq_right (ho ▸ hs), ite_eq_right (ho ▸ hs), ho]
    have hlt : slot < ((s.hm e).bank role).cap := (hInv.capHm e role).symm ▸ hslot
    have hnoneS : (((s.hm e).bank role).bits slot).isNone = true := by
      have his := hInv.honBits e role (ho ▸ hs) slot
      rw [ho, ← realBits_isSome_congr_coins κ c s sF ω (fun _ => false),
        Option.isNone_iff_eq_none.mp hnoneR] at his
      cases hbit : ((s.hm e).bank role).bits slot <;> simp [hbit] at his ⊢
    erw [applySenderAllPeers_bank_of_eq sender _ s.hm e role ho]
    simp only [HComState.stepSender, hlt, hnoneR, hnoneS, decide_true, Bool.and_self, ↓reduceIte]
    congr 1
    funext sl
    exact ((hrb sender sl).trans (by simp)).symm
  · erw [applySenderAllPeers_bank_of_ne sender _ _ e role ho]
    dsimp only [mkRealHm, mkRealBank]
    erw [applySenderAllPeers_bank_of_ne sender _ s.hm e role ho]
    split_ifs
    · rfl
    · congr 1
      funext sl
      exact ((hrb _ sl).trans (by simp [ho])).symm

/-- Step discharge for `.outer (.commitData sender id)`. -/
theorem closeTo_step_multiHCom_outer_commitData {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (sender : Fin n) (id : ℕ)
    (s : MultiHComSimState n) (sF : MultiHComState n) (hInv : MultiHComInv κ (cap κ) C s sF)
    (k₁ : MultiHComRealR n × MultiHComRealState n → PMF β)
    (k₂ : MultiHComRealR n × MultiHComIdealState n → PMF β)
    (hk : ∀ r st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r, t)) (k₂ (r, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inr (.inr (.outer (.commitData sender id))))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle
          (.inr (.inr (.outer (.commitData sender id))))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) := by
  by_cases hcond : (sender ∉ C && id < cap κ && !s.dataCommitted (sender, id)) = true
  · rcases (by simpa only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] using hcond :
        (sender ∉ C ∧ id < cap κ) ∧ s.dataCommitted (sender, id) = false) with ⟨⟨hs, hid⟩, hdc⟩
    cases hb : (sF.bank sender).bits id with
    | none =>
      exact closeTo_step_outer_of_det cap κ C (.commitData sender id) (r := .ack) (s' := s)
        (sF' := sF)
        (fun ω => by simp [multiHComRealNetStep, mkRealMultiHCom, mkRealParty, hs, hid, hdc, hb])
        (by simp [multiHComIdealNetStep, MultiHComState.stepBackdoor, hb]) hInv le_rfl hk
    | some b =>
      let ds := multiHComDataSlot n κ id
      let s1 := { s with dataCommitted := Function.update s.dataCommitted (sender, id) true }
      let s' := { s1 with hm := applySenderAllPeers sender (.commit ds false) s.hm }
      have hInv' : MultiHComInv κ (cap κ) C s' sF :=
        inv_applySender_commit hInv hs (multiHComDataSlot_lt hid) rfl rfl rfl rfl rfl rfl
          (fun s0 id0 hs0 hd => by
            by_cases he : (s0, id0) = (sender, id)
            · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
              exact ⟨hid, by simp [hb]⟩
            · exact hInv.dataCom s0 id0 hs0 (by simpa [s1, he] using hd))
          (fun ck hs0 hm => by
            have h0 := hInv.maskCom ck hs0 hm
            by_cases he : (ck.sender, ck.id) = (sender, id) <;> simp [s1, h0.1, h0.2, he])
          (fun ck z hs0 hr => by
            have h0 := hInv.respHon ck z hs0 hr
            by_cases he : (ck.sender, ck.id) = (sender, id) <;>
              simp [s1, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, he])
          (fun s0 ids hs0 hos => ⟨(hInv.openSent s0 ids hs0 hos).1,
            List.all_eq_true.mpr fun j hj => by
              by_cases he : (s0, j) = (sender, id) <;>
                simp [s1, List.all_eq_true.mp (hInv.openSent s0 ids hs0 hos).2 j hj, he]⟩)
          (by simp [ds, realBits_dataSlot, hdc])
          (fun e role _ sl => by
            rw [realBits_update_dataCommitted κ (cap κ) s sF (fun _ => false) sender id b hb]
            split_ifs with ho <;> by_cases hsl : sl = ds <;> simp [ho, hsl, ds])
      refine closeTo_step_outer_of_det cap κ C (.commitData sender id) (r := .ack) (s' := s')
        (sF' := sF) (fun ω => ?_)
        (by simp [multiHComIdealNetStep, MultiHComState.stepBackdoor, hs, hid, hdc, hb, s', s1, ds])
        hInv' (le_of_eq (totalBudget_congr_corrupt rfl fun e role h =>
          applySenderAllPeers_bank_of_ne sender _ s.hm e role (fun ho => hs (ho ▸ h)))) hk
      dsimp only [multiHComRealNetStep, mkRealMultiHCom]
      simp only [show (sender ∉ C && id < cap κ &&
          !(mkRealParty κ (cap κ) C s sF ω sender).dataCommitted id) = true by
            simp [mkRealParty, hs, hid, hdc], ↓reduceIte,
        show (mkRealParty κ (cap κ) C s sF ω sender).localBit id = some b by
          simpa [mkRealParty, hs] using hb]
      refine congrArg PMF.pure (Prod.ext rfl (mkRealMultiHCom_updParty hs rfl
        (by
          simp only [mkRealParty, hs, ↓reduceIte]
          exact MultiHComPartyState.ext rfl rfl
            (funext fun x => by by_cases hx : x = id <;> simp [s1, hx])
            rfl rfl rfl rfl rfl rfl)
        (fun j hj hjs => by
          simp only [mkRealParty, hj, ↓reduceIte]
          exact MultiHComPartyState.ext rfl rfl
            (funext fun x => by simp [s1, show (j, x) ≠ (sender, id) from
              fun h => hjs (Prod.mk.inj h).1])
            rfl rfl rfl rfl rfl rfl)
        (mkRealHm_applySender_commit hInv hs (multiHComDataSlot_lt hid) ω ω b
          (by simp [realBits_dataSlot, hdc])
          (realBits_update_dataCommitted κ (cap κ) s sF ω sender id b hb))))
  · refine closeTo_step_outer_of_det cap κ C (.commitData sender id) (r := .ack) (s' := s)
      (sF' := sF) (fun ω => ?_)
      (by
        dsimp only [multiHComIdealNetStep]
        exact ite_eq_right hcond)
      hInv le_rfl hk
    by_cases hs : sender ∈ C
    · simp [multiHComRealNetStep, mkRealMultiHCom, hs]
    · dsimp only [multiHComRealNetStep, mkRealMultiHCom]
      rw [ite_eq_right]
      simpa [mkRealParty, hs] using hcond

/-- Step discharge for `.outer (.commitMask ck)` using uniform mask-coin update invariance. -/
theorem closeTo_step_multiHCom_outer_commitMask {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (ck : CheckKey n)
    (s : MultiHComSimState n) (sF : MultiHComState n) (hInv : MultiHComInv κ (cap κ) C s sF)
    (k₁ : MultiHComRealR n × MultiHComRealState n → PMF β)
    (k₂ : MultiHComRealR n × MultiHComIdealState n → PMF β)
    (hk : ∀ r st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r, t)) (k₂ (r, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inr (.inr (.outer (.commitMask ck))))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle
          (.inr (.inr (.outer (.commitMask ck))))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) := by
  by_cases hcond : (ck.sender ∉ C && ck.valid κ (cap κ) &&
      s.dataCommitted (ck.sender, ck.id) && !s.maskCommitted ck) = true
  · rcases (by simpa only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        CheckKey.valid] using hcond :
        (((ck.sender ∉ C ∧ ((ck.id < cap κ ∧ ck.challenger ≠ ck.sender) ∧ ck.round < κ + 1)) ∧
          s.dataCommitted (ck.sender, ck.id) = true) ∧ s.maskCommitted ck = false)) with
      ⟨⟨⟨hs, ⟨hid, hne⟩, ht⟩, hdc⟩, hmc⟩
    have hval : ck.valid κ (cap κ) = true := by simp [CheckKey.valid, hid, hne, ht]
    have hresp : s.pub.response ck = none := by
      cases hr : s.pub.response ck with
      | none => rfl
      | some z => exact absurd ((hInv.respHon ck z hs hr).2.2.2) (by simp [hmc])
    let idx : MaskIdx n κ (cap κ) := (ck.sender, ⟨ck.id, hid⟩, ck.challenger, ⟨ck.round, ht⟩)
    let ms := multiHComMaskSlot κ ck.id ck.challenger ck.round
    let s1 := { s with maskCommitted := Function.update s.maskCommitted ck true }
    let s' := { s1 with hm := applySenderAllPeers ck.sender (.commit ms false) s.hm }
    have hInv' : MultiHComInv κ (cap κ) C s' sF :=
      inv_applySender_commit hInv hs (multiHComMaskSlot_lt hid ck.challenger ht)
        rfl rfl rfl rfl rfl rfl hInv.dataCom
        (fun ck' hs' hm => if he : ck' = ck then ⟨he ▸ hval, he ▸ hdc⟩
          else hInv.maskCom ck' hs' (by simpa [s1, he] using hm))
        (fun ck' z hs' hr => if he : ck' = ck then
            False.elim (by cases (hresp.symm.trans (he ▸ hr)))
          else by simpa [s1, he] using hInv.respHon ck' z hs' hr)
        hInv.openSent
        (by simp [ms, realBits_maskSlot _ _ _ _ _ _ _ _ ht, hmc])
        (fun e role _ sl => by
          have hrb := realBits_update_maskCommitted κ (cap κ) s sF (fun _ => false) ck hid ht
            hresp false (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role) sl
          dsimp only at hrb
          rw [Function.update_eq_self idx (fun _ => false)] at hrb
          rw [hrb]
          split_ifs with ho <;> simp [ms, ho])
    have hstep : ∀ ω, multiHComRealNetStep κ (cap κ) C (.commitMask ck)
          (mkRealMultiHCom κ (cap κ) C ω (s, sF)).1
          (mkRealMultiHCom κ (cap κ) C ω (s, sF)).2 =
        (PMF.uniformOfFintype Bool).map fun r =>
          (.ack, mkRealMultiHCom κ (cap κ) C (Function.update ω idx r) (s', sF)) := fun ω => by
      dsimp only [multiHComRealNetStep, mkRealMultiHCom]
      rw [ite_eq_left (by simpa [mkRealParty, hs] using hcond), eval_unifBool]
      refine congrArg (PMF.map · (PMF.uniformOfFintype Bool)) (funext fun r =>
        Prod.ext rfl (mkRealMultiHCom_updParty hs rfl ?_ ?_
          (mkRealHm_applySender_commit hInv hs (multiHComMaskSlot_lt hid ck.challenger ht) ω
            (Function.update ω idx r) r
            (by simp [realBits_maskSlot _ _ _ _ _ _ _ _ ht, hmc])
            (realBits_update_maskCommitted κ (cap κ) s sF ω ck hid ht hresp r))))
      · have hneOf : ∀ x : ℕ × Fin n × ℕ, x ≠ (ck.id, ck.challenger, ck.round) →
            CheckKey.mk ck.sender x.1 x.2.1 x.2.2 ≠ ck := fun x hx he =>
          hx (Prod.ext (congrArg CheckKey.id he)
            (Prod.ext (congrArg CheckKey.challenger he) (congrArg CheckKey.round he)))
        simp only [mkRealParty, hs, ↓reduceIte]
        refine MultiHComPartyState.ext rfl rfl rfl (funext fun x => by
            by_cases hx : x = (ck.id, ck.challenger, ck.round) <;> simp [s1, hx, hneOf x])
          (funext fun x => by
            dsimp only
            by_cases hx : x = (ck.id, ck.challenger, ck.round)
            · rw [hx, Function.update_self]
              exact (realMaskBit_update_maskCommitted_self κ (cap κ) s sF ω ck hid ht
                hresp r _).symm
            · rw [Function.update_of_ne hx]
              exact (realMaskBit_update_maskCommitted_ne κ (cap κ) s sF ω ck hid ht r _
                (hneOf x hx)).symm)
          rfl rfl rfl rfl
      · intro j hj hjs
        have hneJ : ∀ x : ℕ × Fin n × ℕ, CheckKey.mk j x.1 x.2.1 x.2.2 ≠ ck :=
          fun x he => hjs (congrArg CheckKey.sender he)
        simp only [mkRealParty, hj, ↓reduceIte]
        exact MultiHComPartyState.ext rfl rfl rfl (funext fun x => by simp [s1, hneJ x])
          (funext fun x =>
            (realMaskBit_update_maskCommitted_ne κ (cap κ) s sF ω ck hid ht r _ (hneJ x)).symm)
          rfl rfl rfl rfl
    rw [show (multiHComKernel κ (cap κ) C (s, sF)).bind (fun t => (Machine.closeEval
          (((corruptRouter C (multiHComProtocol n cap κ C)).handle
            (.inr (.inr (.outer (.commitMask ck))))).run t)).bind k₁) =
        (multiHComKernel κ (cap κ) C (s', sF)).bind fun t => k₁ (.inr (.inl .ack), t) by
      simp only [multiHComKernel, PMF.bind_map, Function.comp_def]
      refine (congrArg _ (funext fun ω => ?_)).trans ((StateLens.funUpdate idx).uniform_bind_set
        fun ω => k₁ (.inr (.inl .ack), mkRealMultiHCom κ (cap κ) C ω (s', sF)))
      dsimp only [mkRealMultiHCom]
      erw [closeEval_multiHComReal_net, hstep ω]
      simp only [PMF.map_comp, Function.comp_def]
      erw [PMF.bind_map]
      rfl]
    erw [closeEval_multiHComIdeal_net]
    simp only [multiHComIdealNetStep, hcond, ↓reduceIte, PMF.pure_map]
    erw [PMF.pure_bind]
    rw [totalBudget_congr_corrupt (s₁ := s) (s₂ := s') rfl fun e r h =>
      (applySenderAllPeers_bank_of_ne ck.sender _ s.hm e r (fun ho => hs (ho ▸ h))).symm]
    exact hk (.inr (.inl .ack)) (s', sF) hInv'
  · refine closeTo_step_outer_of_det cap κ C (.commitMask ck) (r := .ack) (s' := s) (sF' := sF)
      (fun ω => ?_)
      (by
        dsimp only [multiHComIdealNetStep]
        exact ite_eq_right hcond)
      hInv le_rfl hk
    by_cases hs : ck.sender ∈ C
    · simp [multiHComRealNetStep, mkRealMultiHCom, hs]
    · dsimp only [multiHComRealNetStep, mkRealMultiHCom]
      rw [ite_eq_right]
      simpa [mkRealParty, hs] using hcond

/-! ### Public transcript steps (`ackMask`, `verifyCheck`, `respondCheck`, `abort`) -/

private theorem pairSubQueryReply_queryCommit_isSome {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    {v sender : Fin n} (hne : v ≠ sender) {slot : ℕ}
    (hq : pairSubQueryReply s.hm v sender hne (.queryCommit slot) = some (.committed slot)) :
    (pairSubBit s.hm sender v hne.symm slot).isSome = true := by
  dsimp only [pairSubQueryReply, HCom2State.stepInput, HComState.stepReceiver] at hq
  have hcd : ((s.hm (findPair v sender hne)).bank (1 - pairRoleOf v sender)).comDelivered slot =
      true := by split_ifs at hq with hc <;> [exact hc; cases hq]
  have hbit := hInv.hmComDel (findPair v sender hne) (1 - pairRoleOf v sender) slot hcd
  dsimp only [pairSubBit]
  rwa [findPair_comm hne, pairRoleOf_comm hne]

private theorem pairSubQueryReply_queryOpen_eq {n : ℕ} {hm : MultiHComSubState n}
    {v sender : Fin n} (hne : v ≠ sender) {ids : List ℕ} {z : Bool}
    (hq : pairSubQueryReply hm v sender hne (.queryOpen ids) = some (.openedLin ids z)) :
    ((hm (findPair sender v hne.symm)).bank (pairRoleOf sender v)).opened ids = some z := by
  dsimp only [pairSubQueryReply, HCom2State.stepInput, HComState.stepReceiver] at hq
  rw [findPair_comm hne, pairRoleOf_comm hne]
  split_ifs at hq with hc
  · cases h : ((hm (findPair v sender hne)).bank (1 - pairRoleOf v sender)).opened ids with
    | none => simp [h] at hq
    | some w =>
      rw [h] at hq
      cases hq
      rfl
  · cases hq

private theorem mkRealMultiHCom_setPub {n κ c : ℕ} {C : Finset (Fin n)}
    (s : MultiHComSimState n) (sF : MultiHComState n) (ω : MaskCoins n κ c)
    {p' : MultiHComPubState n} (hch : p'.challenge = s.pub.challenge)
    (hr : ∀ ck', ck'.sender ∉ C → p'.response ck' = s.pub.response ck') :
    ({ party := mkRealParty κ c C s sF ω, pub := p' }, mkRealHm κ c C s sF ω) =
      mkRealMultiHCom κ c C ω ({ s with pub := p' }, sF) :=
  mkRealMultiHCom_congr_maskBit (s₁ := s) (s₂ := { s with pub := p' }) rfl rfl rfl rfl
    fun ck' hs' => by
      dsimp only [realMaskBit]
      rw [hch, hr ck' hs']

/-- Step discharge for `.outer (.ackMask vk)`. -/
theorem closeTo_step_multiHCom_outer_ackMask {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (vk : VerKey n)
    (s : MultiHComSimState n) (sF : MultiHComState n) (hInv : MultiHComInv κ (cap κ) C s sF)
    (k₁ : MultiHComRealR n × MultiHComRealState n → PMF β)
    (k₂ : MultiHComRealR n × MultiHComIdealState n → PMF β)
    (hk : ∀ r st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r, t)) (k₂ (r, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inr (.inr (.outer (.ackMask vk))))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle
          (.inr (.inr (.outer (.ackMask vk))))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) := by
  let ds := multiHComDataSlot n κ vk.check.id
  let ms := multiHComMaskSlot κ vk.check.id vk.check.challenger vk.check.round
  by_cases heq : vk.verifier = vk.check.sender
  · exact closeTo_step_outer_of_det cap κ C (.ackMask vk) (r := .ack) (s' := s) (sF' := sF)
      (fun ω => by simp [multiHComRealNetStep, mkRealMultiHCom, heq])
      (by simp [multiHComIdealNetStep, heq]) hInv le_rfl hk
  · have hne : vk.verifier ≠ vk.check.sender := heq
    by_cases hcond : (vk.check.valid κ (cap κ) && !s.pub.pubAckMask vk) = true
    · by_cases hgo : vk.verifier ∈ C ∨
          (pairSubQueryReply s.hm vk.verifier vk.check.sender hne (.queryCommit ds) =
              some (.committed ds) &&
            pairSubQueryReply s.hm vk.verifier vk.check.sender hne (.queryCommit ms) =
              some (.committed ms)) = true
      · have hval : vk.check.valid κ (cap κ) = true := (Bool.and_eq_true _ _).mp hcond |>.1
        let s' : MultiHComSimState n := { s with pub := s.pub.setAckMask vk }
        have hInv' : MultiHComInv κ (cap κ) C s' sF :=
          { hInv with
            ackMaskInv := fun vk' hv' hne' ha => by
              by_cases he : vk' = vk
              · subst he
                have hq := (Bool.and_eq_true _ _).mp (hgo.resolve_left hv')
                exact ⟨hval, hne.symm,
                  pairSubQueryReply_queryCommit_isSome hInv hne (of_decide_eq_true hq.1),
                  pairSubQueryReply_queryCommit_isSome hInv hne (of_decide_eq_true hq.2)⟩
              · exact hInv.ackMaskInv vk' hv' hne'
                  (by simpa [s', MultiHComPubState.setAckMask, he] using ha)
            chalAck := fun ck' hch => by
              have h0 := hInv.chalAck ck' hch
              refine ⟨h0.1, (allAckMask_eq_true_iff _ _).mpr fun j hj => ?_⟩
              by_cases he : (⟨j, ck'⟩ : VerKey n) = vk <;>
                simp [s', MultiHComPubState.setAckMask, he,
                  ((allAckMask_eq_true_iff _ _).mp h0.2) j hj] }
        refine closeTo_step_outer_of_det cap κ C (.ackMask vk) (r := .ack) (s' := s') (sF' := sF)
          (fun ω => ?_) ?_ hInv' le_rfl hk
        · by_cases hv : vk.verifier ∈ C
          · dsimp only [multiHComRealNetStep, mkRealMultiHCom]
            rw [dite_eq_left hne]
            simp only [hcond, hv, ↓reduceIte]
            exact congrArg (fun x => PMF.pure (MultiHComNetR.ack, x))
              (mkRealMultiHCom_setPub (C := C) s sF ω (p' := s'.pub) rfl fun _ _ => rfl)
          · have hq := hgo.resolve_left hv
            dsimp only [multiHComRealNetStep, mkRealMultiHCom]
            rw [dite_eq_left hne]
            simp only [hcond, hv, pairSubQueryReply_mkRealHm, ds, ms, hq, ↓reduceIte]
            exact congrArg (fun x => PMF.pure (MultiHComNetR.ack, x))
              (mkRealMultiHCom_setPub (C := C) s sF ω (p' := s'.pub) rfl fun _ _ => rfl)
        · by_cases hv : vk.verifier ∈ C <;>
            simp [multiHComIdealNetStep, hne, hcond, hv, s', ds, ms, hgo.resolve_left]
      · refine closeTo_step_outer_of_det cap κ C (.ackMask vk) (r := .ack) (s' := s) (sF' := sF)
          (fun ω => by simp [multiHComRealNetStep, mkRealMultiHCom, hne, hcond, not_or.mp hgo,
            pairSubQueryReply_mkRealHm, ds, ms])
          (by simp [multiHComIdealNetStep, hne, hcond, not_or.mp hgo, ds, ms]) hInv le_rfl hk
    · exact closeTo_step_outer_of_det cap κ C (.ackMask vk) (r := .ack) (s' := s) (sF' := sF)
        (fun ω => by
          dsimp only [multiHComRealNetStep, mkRealMultiHCom]
          rw [dite_eq_left hne, ite_eq_right]
          exact hcond)
        (by simp [multiHComIdealNetStep, hne, hcond])
        hInv le_rfl hk

/-- Step discharge for `.outer (.verifyCheck vk)`. -/
theorem closeTo_step_multiHCom_outer_verifyCheck {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (vk : VerKey n)
    (s : MultiHComSimState n) (sF : MultiHComState n) (hInv : MultiHComInv κ (cap κ) C s sF)
    (k₁ : MultiHComRealR n × MultiHComRealState n → PMF β)
    (k₂ : MultiHComRealR n × MultiHComIdealState n → PMF β)
    (hk : ∀ r st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r, t)) (k₂ (r, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inr (.inr (.outer (.verifyCheck vk))))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle
          (.inr (.inr (.outer (.verifyCheck vk))))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) := by
  by_cases hne : vk.verifier ≠ vk.check.sender
  · by_cases hcond : (vk.check.valid κ (cap κ) && !s.pub.pubVer vk) = true
    · cases hch : s.pub.challenge vk.check with
      | none =>
        refine closeTo_step_outer_of_det cap κ C (.verifyCheck vk) (r := .ack) (s' := s) (sF' := sF)
          (fun ω => by simp [multiHComRealNetStep, mkRealMultiHCom, hne, hcond, hch])
          (by simp [multiHComIdealNetStep, hne, hcond, hch]) hInv le_rfl hk
      | some ch =>
        cases hresp : s.pub.response vk.check with
        | none =>
          refine closeTo_step_outer_of_det cap κ C (.verifyCheck vk) (r := .ack)
            (s' := s) (sF' := sF)
            (fun ω => by simp [multiHComRealNetStep, mkRealMultiHCom, hne, hcond, hch, hresp])
            (by simp [multiHComIdealNetStep, hne, hcond, hch, hresp]) hInv le_rfl hk
        | some z =>
          let ids := multiHComCheckIds κ vk.check.id vk.check.challenger vk.check.round ch
          by_cases hgo : vk.verifier ∈ C ∨
              pairSubQueryReply s.hm vk.verifier vk.check.sender hne (.queryOpen ids) =
                some (.openedLin ids z)
          · have hval : vk.check.valid κ (cap κ) = true := (Bool.and_eq_true _ _).mp hcond |>.1
            let s' : MultiHComSimState n := { s with pub := s.pub.setVer vk }
            have hInv' : MultiHComInv κ (cap κ) C s' sF :=
              { hInv with
                verCheckInv := fun vk' hv' hne' hve => by
                  rcases eq_or_ne vk' vk with rfl | he
                  · exact ⟨hval, ch, z, hch, hresp, hne.symm,
                      pairSubQueryReply_queryOpen_eq hne (hgo.resolve_left hv')⟩
                  · exact hInv.verCheckInv vk' hv' hne'
                      (by simpa [s', MultiHComPubState.setVer, he] using hve) }
            refine closeTo_step_outer_of_det cap κ C (.verifyCheck vk) (r := .ack) (s' := s')
              (sF' := sF) (fun ω => ?_) ?_ hInv' le_rfl hk
            · dsimp only [multiHComRealNetStep, mkRealMultiHCom]
              rw [dite_eq_left hne]
              by_cases hv : vk.verifier ∈ C
              · simp only [hcond, hch, hresp, hv, ↓reduceIte]
                exact congrArg (fun x => PMF.pure (MultiHComNetR.ack, x))
                  (mkRealMultiHCom_setPub (C := C) s sF ω (p' := s'.pub) rfl fun _ _ => rfl)
              · simp only [hcond, hch, hresp, hv, pairSubQueryReply_mkRealHm, ids,
                  hgo.resolve_left hv, ↓reduceIte]
                exact congrArg (fun x => PMF.pure (MultiHComNetR.ack, x))
                  (mkRealMultiHCom_setPub (C := C) s sF ω (p' := s'.pub) rfl fun _ _ => rfl)
            · by_cases hv : vk.verifier ∈ C <;>
                simp [multiHComIdealNetStep, hne, hcond, hch, hresp, hv, s', ids, hgo.resolve_left]
          · refine closeTo_step_outer_of_det cap κ C (.verifyCheck vk) (r := .ack) (s' := s)
              (sF' := sF) (fun ω => by simp [multiHComRealNetStep, mkRealMultiHCom, hne, hcond,
                hch, hresp, not_or.mp hgo, pairSubQueryReply_mkRealHm, ids])
              (by simp [multiHComIdealNetStep, hne, hcond, hch, hresp, not_or.mp hgo, ids])
              hInv le_rfl hk
    · refine closeTo_step_outer_of_det cap κ C (.verifyCheck vk) (r := .ack) (s' := s) (sF' := sF)
        (fun ω => by
          dsimp only [multiHComRealNetStep, mkRealMultiHCom]
          rw [dite_eq_left hne, ite_eq_right]
          exact hcond)
        (by simp [multiHComIdealNetStep, hne, hcond]) hInv le_rfl hk
  · refine closeTo_step_outer_of_det cap κ C (.verifyCheck vk) (r := .ack) (s' := s) (sF' := sF)
      (fun ω => by simp [multiHComRealNetStep, mkRealMultiHCom, hne])
      (by simp [multiHComIdealNetStep, hne]) hInv le_rfl hk

private theorem realMaskBit_setResponse_indep {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n)
    (sF : MultiHComState n) (ck : CheckKey n) (hid : ck.id < c) (ht : ck.round < κ + 1)
    (ch z : Bool) (hch : s.pub.challenge ck = some ch) (hm' : MultiHComSubState n)
    (ω : MaskCoins n κ c) (r : Bool) (ck' : CheckKey n) :
    let idx : MaskIdx n κ c := (ck.sender, ⟨ck.id, hid⟩, ck.challenger, ⟨ck.round, ht⟩)
    let s' := { s with pub := s.pub.setResponse ck z, hm := hm' }
    realMaskBit κ c s' sF (Function.update ω idx r) ck' = realMaskBit κ c s' sF ω ck' := by
  intro idx s'
  dsimp only [realMaskBit]
  split_ifs with h
  · by_cases he : ck' = ck
    · subst he
      simp [s', MultiHComPubState.setResponse, hch]
    · have hidx := maskIdx_ne he h.1 h.2.1 hid ht
      cases s'.pub.challenge ck' <;> cases s'.pub.response ck' <;>
        first | rfl | exact Function.update_of_ne hidx r ω
  · rfl

private theorem realMaskBit_setResponse_of_xor {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n)
    (sF : MultiHComState n) (ck : CheckKey n) (hid : ck.id < c) (ht : ck.round < κ + 1)
    (ch b : Bool) (hch : s.pub.challenge ck = some ch) (hresp : s.pub.response ck = none)
    (hmc : s.maskCommitted ck = true) (hb : (sF.bank ck.sender).bits ck.id = some b)
    (hm' : MultiHComSubState n) (ω : MaskCoins n κ c) (ck' : CheckKey n) :
    let idx : MaskIdx n κ c := (ck.sender, ⟨ck.id, hid⟩, ck.challenger, ⟨ck.round, ht⟩)
    let s' := { s with pub := s.pub.setResponse ck (ω idx ^^ (ch && b)), hm := hm' }
    realMaskBit κ c s' sF ω ck' = realMaskBit κ c s sF ω ck' := by
  intro idx s'
  dsimp only [realMaskBit]
  split_ifs with h
  · by_cases he : ck' = ck
    · subst he
      simp [s', MultiHComPubState.setResponse, hch, hresp, hb, idx]
    · simp [s', MultiHComPubState.setResponse, he]
  · rfl

private theorem setOpenedAllPeers_preserves_bank {n : ℕ} (sender : Fin n) (ids : List ℕ) (v : Bool)
    (hm : MultiHComSubState n) (e : Fin (pairCount n)) (role : Fin 2) :
    let bk := (hm e).bank role
    let bk' := ((setOpenedAllPeers sender ids v hm) e).bank role
    bk'.cap = bk.cap ∧ bk'.bits = bk.bits ∧ bk'.comDelivered = bk.comDelivered ∧
      ((∀ sl, bk.openDelivered sl = true → (bk.opened sl).isSome = true) →
        ∀ sl, bk'.openDelivered sl = true → (bk'.opened sl).isSome = true) := by
  by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender
  · rw [setOpenedAllPeers_bank_of_eq sender ids v hm e role ho]
    refine ⟨rfl, rfl, rfl, fun hod sl h => ?_⟩
    by_cases hsl : sl = ids <;> simp [hsl, hod sl h]
  · rw [setOpenedAllPeers_bank_of_ne sender ids v hm e role ho]
    exact ⟨rfl, rfl, rfl, id⟩

private theorem multiHComCheckIds_ne_of_ck_ne {n κ : ℕ} {ck1 ck2 : CheckKey n}
    (hneCk : ck1 ≠ ck2) (hsEq : ck1.sender = ck2.sender) (ht1 : ck1.round < κ + 1)
    (ht2 : ck2.round < κ + 1) (ch0 ch : Bool) :
    multiHComCheckIds κ ck1.id ck1.challenger ck1.round ch0 ≠
      multiHComCheckIds κ ck2.id ck2.challenger ck2.round ch := fun h =>
  hneCk (by
    have hinv := multiHComCheckIds_inj ht1 ht2 h
    rcases ck1 with ⟨s1, i1, k1, t1⟩
    rcases ck2 with ⟨s2, i2, k2, t2⟩
    dsimp only at hsEq hinv
    rcases hinv with ⟨rfl, rfl, rfl, _⟩
    subst hsEq
    rfl)

private theorem realBits_isSome_setResponse {n κ c : ℕ} (s : MultiHComSimState n)
    (sF : MultiHComState n) (ω : MaskCoins n κ c) (ck : CheckKey n) (z : Bool)
    (hm' : MultiHComSubState n) (owner : Fin n) (slot : ℕ) :
    (realBits κ c { s with pub := s.pub.setResponse ck z, hm := hm' } sF ω owner slot).isSome =
      (realBits κ c s sF ω owner slot).isSome := by
  dsimp only [realBits]
  split_ifs <;> rfl

/-- Step discharge for `.outer (.respondCheck ck zCorrupt)` via XOR coin-relabeling invariance. -/
theorem closeTo_step_multiHCom_outer_respondCheck {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (ck : CheckKey n) (zCorrupt : Bool)
    (s : MultiHComSimState n) (sF : MultiHComState n) (hInv : MultiHComInv κ (cap κ) C s sF)
    (k₁ : MultiHComRealR n × MultiHComRealState n → PMF β)
    (k₂ : MultiHComRealR n × MultiHComIdealState n → PMF β)
    (hk : ∀ r st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r, t)) (k₂ (r, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inr (.inr (.outer (.respondCheck ck zCorrupt))))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle
          (.inr (.inr (.outer (.respondCheck ck zCorrupt))))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) := by
  by_cases hcond : (ck.valid κ (cap κ) && (s.pub.response ck).isNone) = true
  · rcases (by simpa only [Bool.and_eq_true, Option.isNone_iff_eq_none, CheckKey.valid,
        decide_eq_true_eq] using hcond :
        ((ck.id < cap κ ∧ ck.challenger ≠ ck.sender) ∧ ck.round < κ + 1) ∧
          s.pub.response ck = none) with ⟨⟨⟨hid, _hne⟩, ht⟩, hresp⟩
    have hval : ck.valid κ (cap κ) = true := (Bool.and_eq_true _ _).mp hcond |>.1
    cases hch : s.pub.challenge ck with
    | none =>
      exact closeTo_step_outer_of_det cap κ C (.respondCheck ck zCorrupt) (r := .pubBit none)
        (s' := s) (sF' := sF) (fun ω => by simp [multiHComRealNetStep, mkRealMultiHCom, hcond, hch])
        (by simp [multiHComIdealNetStep, hcond, hch]) hInv le_rfl hk
    | some ch =>
      by_cases hs : ck.sender ∈ C
      · let s' : MultiHComSimState n := { s with pub := s.pub.setResponse ck zCorrupt }
        exact closeTo_step_outer_of_det cap κ C (.respondCheck ck zCorrupt)
          (r := .pubBit (some zCorrupt)) (s' := s') (sF' := sF)
          (fun ω => by
            dsimp only [multiHComRealNetStep, mkRealMultiHCom]
            simp only [hcond, hch, hs, ↓reduceIte]
            exact congrArg (fun x => PMF.pure (MultiHComNetR.pubBit (some zCorrupt), x))
              (mkRealMultiHCom_setPub (C := C) s sF ω (p' := s'.pub) rfl fun ck' hs' => by
                simp [s', MultiHComPubState.setResponse,
                  show ck' ≠ ck from fun h => hs' (h ▸ hs)]))
          (by simp [multiHComIdealNetStep, hcond, hch, hs, s'])
          { hInv with
            respHon := fun ck' z' hs' hr => hInv.respHon ck' z' hs' (by
              simpa [s', MultiHComPubState.setResponse,
                show ck' ≠ ck from fun h => hs' (h ▸ hs)] using hr)
            honBits := fun e r hr sl =>
              (hInv.honBits e r hr sl).trans (realBits_isSome_setResponse s sF _ ck _ s.hm _ _).symm
            honOpened := fun e r hr slots v hv =>
              (hInv.honOpened e r hr slots v hv).imp (fun ⟨c0, ch0, hc0⟩ => ⟨c0, ch0,
                hc0.1, hc0.2.1, hc0.2.2.1, by
                  simpa [s', MultiHComPubState.setResponse,
                    show c0 ≠ ck from fun he => hr (hc0.1 ▸ (he ▸ hs))] using hc0.2.2.2.1,
                hc0.2.2.2.2⟩) id
            verCheckInv := fun vk hv hne hve => by
              obtain ⟨hv', ch0, z0, hch0, hz0, hne', hop⟩ := hInv.verCheckInv vk hv hne hve
              exact ⟨hv', ch0, z0, hch0, by simpa [s', MultiHComPubState.setResponse,
                show vk.check ≠ ck from fun he => by cases hresp.symm.trans (he ▸ hz0)] using hz0,
                hne', hop⟩ }
          le_rfl hk
      · by_cases hready : (s.dataCommitted (ck.sender, ck.id) && s.maskCommitted ck) = true
        · obtain ⟨hdc, hmc⟩ := (Bool.and_eq_true _ _).mp hready
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hInv.dataCom ck.sender ck.id hs hdc).2
          let idx : MaskIdx n κ (cap κ) := (ck.sender, ⟨ck.id, hid⟩, ck.challenger, ⟨ck.round, ht⟩)
          let ids := multiHComCheckIds κ ck.id ck.challenger ck.round ch
          let sNext : Bool → MultiHComSimState n := fun z =>
            { s with pub := s.pub.setResponse ck z, hm := setOpenedAllPeers ck.sender ids z s.hm }
          have hstep : ∀ ω, multiHComRealNetStep κ (cap κ) C (.respondCheck ck zCorrupt)
                (mkRealMultiHCom κ (cap κ) C ω (s, sF)).1
                (mkRealMultiHCom κ (cap κ) C ω (s, sF)).2 =
              PMF.pure (.pubBit (some (ω idx ^^ (ch && b))),
                mkRealMultiHCom κ (cap κ) C ω (sNext (ω idx ^^ (ch && b)), sF)) := fun ω => by
            let z := ω idx ^^ (ch && b)
            have hmb0 : realMaskBit κ (cap κ) s sF ω ck = ω idx := by
              simp [realMaskBit, hid, ht, hmc, hch, hresp, idx]
            have hmbX := realMaskBit_setResponse_of_xor κ (cap κ) s sF ck hid ht ch b hch hresp
              hmc hb (setOpenedAllPeers ck.sender ids z s.hm) ω
            dsimp only [multiHComRealNetStep, mkRealMultiHCom]
            simp only [hcond, hch, hs, ↓reduceIte, mkRealParty, hdc, hmc, Bool.and_self, hb,
              Option.getD_some, hmb0]
            refine congrArg PMF.pure (Prod.ext rfl (mkRealMultiHCom_eq rfl
              (fun j hj => by simp [mkRealParty, hj])
              (fun j hj => mkRealParty_congr_maskBit (s₁ := s) (s₂ := sNext z) rfl rfl rfl
                (fun ck' _ => (hmbX ck').symm) hj)
              (funext fun e => congrArg HCom2State.mk (funext fun role => ?_))))
            by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = ck.sender
            · erw [applySenderAllPeers_bank_of_eq ck.sender _ _ e role ho]
              dsimp only [mkRealHm, mkRealBank]
              simp only [ho, hs, ↓reduceIte]
              rw [setOpenedAllPeers_bank_of_eq ck.sender ids z s.hm e role ho]
              have hAll : ({ (s.hm e).bank role with
                  bits := realBits κ (cap κ) s sF ω ck.sender } : HComState).allCommitted ids =
                  true := by
                cases ch <;> simp [ids, multiHComCheckIds, HComState.allCommitted,
                  realBits_maskSlot _ _ _ _ _ _ _ _ ht, realBits_dataSlot, hdc, hmc, hb]
              have hXor : xorBits (realBits κ (cap κ) s sF ω ck.sender) ids = z := by
                cases ch <;> simp [ids, multiHComCheckIds, xorBits,
                  realBits_maskSlot _ _ _ _ _ _ _ _ ht, realBits_dataSlot, hdc, hmc, hb, hmb0, z]
              dsimp only [HComState.stepSender]
              dsimp only at hAll
              rw [ite_eq_left hAll, hXor]
              dsimp only
              congr 1
              funext sl
              exact (ho ▸ realBits_congr_maskBit (s₁ := sNext z) (s₂ := s) rfl rfl
                (fun ck' _ => hmbX ck') (ho ▸ hs) sl).symm
            · erw [applySenderAllPeers_bank_of_ne ck.sender _ _ e role ho]
              dsimp only [mkRealHm, mkRealBank]
              rw [setOpenedAllPeers_bank_of_ne ck.sender ids z s.hm e role ho]
              split_ifs with hrole
              · rfl
              · exact congrArg (fun bits => { (s.hm e).bank role with bits := bits })
                  (funext fun sl => (realBits_congr_maskBit (s₁ := sNext z) (s₂ := s) rfl rfl
                    (fun ck' _ => hmbX ck') hrole sl).symm)
          have h1 : ∀ ω, (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
                (.inr (.inr (.outer (.respondCheck ck zCorrupt))))).run
                (mkRealMultiHCom κ (cap κ) C ω (s, sF)))).bind k₁ =
              k₁ (.inr (.inl (.pubBit (some (ω idx ^^ (ch && b))))),
                mkRealMultiHCom κ (cap κ) C ω (sNext (ω idx ^^ (ch && b)), sF)) := fun ω => by
            dsimp only [mkRealMultiHCom]
            erw [closeEval_multiHComReal_net, hstep ω]
            simp only [PMF.pure_map]
            erw [PMF.pure_bind]
            rfl
          rw [show (multiHComKernel κ (cap κ) C (s, sF)).bind (fun t => (Machine.closeEval
                (((corruptRouter C (multiHComProtocol n cap κ C)).handle
                  (.inr (.inr (.outer (.respondCheck ck zCorrupt))))).run t)).bind k₁) =
              unifBool.eval.bind fun z => (multiHComKernel κ (cap κ) C (sNext z, sF)).bind fun t =>
                k₁ (.inr (.inl (.pubBit (some z))), t) by
            dsimp only [multiHComKernel]
            erw [PMF.bind_map]
            refine (congrArg (PMF.bind (PMF.uniformOfFintype (MaskCoins n κ (cap κ))))
              (funext h1)).trans ?_
            rw [eval_unifBool]
            refine ((StateLens.funUpdate idx).uniform_expose (fun ω => ω idx ^^ (ch && b))
              (fun _ => Function.Involutive.bijective fun a => by
                cases a <;> cases (ch && b) <;> simp [StateLens.funUpdate])
              (fun z ω =>
                k₁ (.inr (.inl (.pubBit (some z))), mkRealMultiHCom κ (cap κ) C ω (sNext z, sF)))
              (fun z ω r => congrArg (fun t => k₁ (.inr (.inl (.pubBit (some z))), t))
                (mkRealMultiHCom_congr_maskBit (s₁ := sNext z) (s₂ := sNext z) rfl rfl rfl rfl
                  fun ck' _ =>
                    realMaskBit_setResponse_indep κ (cap κ) s sF ck hid ht ch z hch _ ω r ck')))
              |>.trans (by simp only [PMF.bind_map, Function.comp_def]),
            show (Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
                (multiHComSim n cap) κ C).handle
                (.inr (.inr (.outer (.respondCheck ck zCorrupt))))).run (s, sF))).bind k₂ =
              unifBool.eval.bind fun z => k₂ (.inr (.inl (.pubBit (some z))), (sNext z, sF)) by
            erw [closeEval_multiHComIdeal_net]
            simp only [multiHComIdealNetStep, hcond, hch, hs, hready, ↓reduceIte, PMF.map_comp,
              eval_unifBool, sNext, ids]
            exact PMF.bind_map _ _ _]
          refine CloseTo.bind_right unifBool.eval fun z _ => ?_
          have hpb := setOpenedAllPeers_preserves_bank ck.sender ids z s.hm
          have hcor : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∈ C →
              ((sNext z).hm e).bank role = (s.hm e).bank role := fun e role h =>
            setOpenedAllPeers_bank_of_ne ck.sender ids z s.hm e role (fun ho => hs (ho ▸ h))
          have hp : ∀ a b h sl, pairSubBit (sNext z).hm a b h sl = pairSubBit s.hm a b h sl :=
            fun a b h sl => congrFun (hpb _ _).2.1 sl
          rw [totalBudget_congr_corrupt (s₁ := s) (s₂ := sNext z) rfl
            (fun e r h => (hcor e r h).symm)]
          exact hk (.inr (.inl (.pubBit (some z)))) (sNext z, sF)
            { hInv with
              capHm := fun e r => (hpb e r).1.trans (hInv.capHm e r)
              hmCorruptOpen := fun e r hr sl v hv =>
                (hcor e r hr).symm ▸ hInv.hmCorruptOpen e r hr sl v (hcor e r hr ▸ hv)
              hmComDel := fun e r sl hc =>
                (hpb e r).2.1 ▸ hInv.hmComDel e r sl ((hpb e r).2.2.1 ▸ hc)
              hmOpenDel := fun e r sl ho => (hpb e r).2.2.2 (hInv.hmOpenDel e r) sl ho
              respHon := fun ck' z' hs' hr => if he : ck' = ck then
                  ⟨he ▸ hval, by simp [sNext, he, MultiHComPubState.setResponse, hch],
                    he ▸ hdc, he ▸ hmc⟩
                else hInv.respHon ck' z' hs'
                  (by simpa [sNext, MultiHComPubState.setResponse, he] using hr)
              honBits := fun e r hr sl => ((hpb e r).2.1.symm ▸ hInv.honBits e r hr sl).trans
                (realBits_isSome_setResponse s sF _ ck z _ _ _).symm
              honOpened := fun e r hr slots v hv => by
                change ((setOpenedAllPeers ck.sender ids z s.hm e).bank r).opened slots = some v
                  at hv
                rw [setOpenedAllPeers_opened] at hv
                split_ifs at hv with hhit
                · cases hv
                  exact Or.inl ⟨ck, ch, hhit.1.symm, hval,
                    by simp [sNext, MultiHComPubState.setResponse, hch],
                    by simp [sNext, MultiHComPubState.setResponse], hhit.2⟩
                · exact (hInv.honOpened e r hr slots v hv).imp (fun ⟨c0, ch0, h1, h2, h3, h4, h5⟩ =>
                    ⟨c0, ch0, h1, h2, h3, by simpa [sNext, MultiHComPubState.setResponse,
                      show c0 ≠ ck from fun he => by cases hresp.symm.trans (he ▸ h4)] using h4,
                      h5⟩) id
              ackMaskInv := fun vk hv hne ha => by
                simpa only [hp] using hInv.ackMaskInv vk hv hne ha
              verCheckInv := fun vk hv hne hve => by
                obtain ⟨hv', ch0, z0, hch0, hz0, hne', hop⟩ := hInv.verCheckInv vk hv hne hve
                have hneCk : vk.check ≠ ck := fun he => by cases hresp.symm.trans (he ▸ hz0)
                refine ⟨hv', ch0, z0, hch0,
                  by simpa [sNext, MultiHComPubState.setResponse, hneCk] using hz0, hne', ?_⟩
                change ((setOpenedAllPeers ck.sender ids z s.hm _).bank _).opened _ = some z0
                rw [setOpenedAllPeers_opened, ite_eq_right (fun h => multiHComCheckIds_ne_of_ck_ne
                  hneCk ((pairEmb_findPair_self hne').symm.trans h.1)
                  (of_decide_eq_true ((Bool.and_eq_true _ _).mp hv').2) ht ch0 ch h.2)]
                exact hop
              corruptBitWitness := fun s0 hs0 id0 b0 hb0 => by
                simpa only [hp] using hInv.corruptBitWitness s0 hs0 id0 b0 hb0
              corruptComMatch := fun s0 hs0 id0 r hr hc => by
                simpa only [hp] using hInv.corruptComMatch s0 hs0 id0 r hr hc
              noBadEquiv := noBadEquiv_congr_corrupt (s₁ := s) (s₂ := sNext z) (c := cap κ) rfl
                (fun e r h => (hcor e r h).symm) hInv.noBadEquiv }
        · exact closeTo_step_outer_of_det cap κ C (.respondCheck ck zCorrupt) (r := .pubBit none)
            (s' := s) (sF' := sF) (fun ω => by
              simp [multiHComRealNetStep, mkRealMultiHCom, mkRealParty, hcond, hch, hs, hready])
            (by simp [multiHComIdealNetStep, hcond, hch, hs, hready]) hInv le_rfl hk
  · exact closeTo_step_outer_of_det cap κ C (.respondCheck ck zCorrupt)
      (r := .pubBit (s.pub.response ck)) (s' := s) (sF' := sF)
      (fun ω => by simp [multiHComRealNetStep, mkRealMultiHCom, hcond])
      (by simp [multiHComIdealNetStep, hcond]) hInv le_rfl hk

/-- Step discharge for `.outer (.abort sender)`. -/
theorem closeTo_step_multiHCom_outer_abort {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (sender : Fin n)
    (s : MultiHComSimState n) (sF : MultiHComState n) (hInv : MultiHComInv κ (cap κ) C s sF)
    (k₁ : MultiHComRealR n × MultiHComRealState n → PMF β)
    (k₂ : MultiHComRealR n × MultiHComIdealState n → PMF β)
    (hk : ∀ r st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r, t)) (k₂ (r, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inr (.inr (.outer (.abort sender))))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle
          (.inr (.inr (.outer (.abort sender))))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) := by
  let s' : MultiHComSimState n := { s with aborted := Function.update s.aborted sender true }
  let sF' : MultiHComState n := (sF.stepBackdoor (.abort sender)).2
  have hcap : ∀ j, (sF'.bank j).cap = (sF.bank j).cap := fun j => by
    by_cases hj : j = sender <;> simp [sF', MultiHComState.stepBackdoor, hj]
  have hbits : ∀ j, (sF'.bank j).bits = (sF.bank j).bits := fun j => by
    by_cases hj : j = sender <;> simp [sF', MultiHComState.stepBackdoor, hj]
  have hcd : ∀ j, (sF'.bank j).comDelivered = (sF.bank j).comDelivered := fun j => by
    by_cases hj : j = sender <;> simp [sF', MultiHComState.stepBackdoor, hj]
  have hop : ∀ j, (sF'.bank j).opened = (sF.bank j).opened := fun j => by
    by_cases hj : j = sender <;> simp [sF', MultiHComState.stepBackdoor, hj]
  have hod : ∀ j, (sF'.bank j).openDelivered = (sF.bank j).openDelivered := fun j => by
    by_cases hj : j = sender <;> simp [sF', MultiHComState.stepBackdoor, hj]
  have hInv' : MultiHComInv κ (cap κ) C s' sF' :=
    { hInv with
      capF := fun j => hcap j ▸ hInv.capF j
      idealComDel := fun j r id hc => hbits j ▸ hInv.idealComDel j r id (hcd j ▸ hc)
      idealOpen := fun j ids v hv => by
        have h0 := hInv.idealOpen j ids v (hop j ▸ hv)
        exact ⟨by simpa [MultiHComBank.allCommitted, hbits] using h0.1, hbits j ▸ h0.2⟩
      idealOpenDel := fun j r ids ho => hop j ▸ hInv.idealOpenDel j r ids (hod j ▸ ho)
      dataCom := fun j id hj hdc => hbits j ▸ hInv.dataCom j id hj hdc
      openSent := fun j ids hj hos => hop j ▸ hInv.openSent j ids hj hos
      comDelSync := fun r j id hr => hcd j ▸ hInv.comDelSync r j id hr
      openDelSync := fun r j ids hr => hod j ▸ hInv.openDelSync r j ids hr
      abortedSync := fun j => by
        by_cases hjs : j = sender <;>
          simp [s', sF', MultiHComState.stepBackdoor, hjs, hInv.abortedSync j]
      honBits := fun e role hrole slot => by
        change (((s.hm e).bank role).bits slot).isSome =
          (realBits κ (cap κ) s sF' (fun _ => false) _ slot).isSome
        rw [realBits_congr_f_meta κ (cap κ) s hbits]
        exact hInv.honBits e role hrole slot
      honOpened := fun e role hrole slots v hv => by
        simpa [hop] using hInv.honOpened e role hrole slots v hv
      corruptBitWitness := fun j hj id b hb => hInv.corruptBitWitness j hj id b (hbits j ▸ hb)
      corruptComMatch := fun j hj id r hr hc =>
        hbits j ▸ hInv.corruptComMatch j hj id r hr (hcd j ▸ hc) }
  refine closeTo_step_outer_of_det cap κ C (.abort sender)
    (r := .ack) (s' := s') (sF' := sF') (fun ω => ?_) (by rfl) hInv' le_rfl hk
  dsimp only [multiHComRealNetStep, mkRealMultiHCom]
  refine congrArg PMF.pure (Prod.ext rfl (mkRealMultiHCom_eq rfl
    (fun j hj => by simp [setAbortAll, mkRealParty, hj])
    (fun j hj => by
      dsimp only [setAbortAll, mkRealParty]
      simp only [hj, ↓reduceIte]
      refine MultiHComPartyState.ext (hbits j).symm
        (funext fun x => congrArg Option.isSome (congrFun (hop j).symm x)) rfl rfl
        (funext fun x => (realMaskBit_congr_f_meta κ (cap κ) s hbits ω _).symm) rfl
        (funext fun x => congrFun (hcd x.1).symm (x.2, j))
        (funext fun x => by
          dsimp only [sF'] at *
          simp [← hop x.1, ← hod x.1])
        (funext fun x => by by_cases hx : x = sender <;> simp [MultiHComState.stepBackdoor, hx]))
    (funext fun e => congrArg HCom2State.mk (funext fun role => by
      dsimp only [mkRealHm, mkRealBank]
      split_ifs with hrole
      · rfl
      · exact congrArg (fun bits => { (s.hm e).bank role with bits := bits })
          (funext fun sl => (realBits_congr_f_meta κ (cap κ) s hbits ω _ sl).symm)))))

end Cslib.Crypto.Protocols.UC
