/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComKernel
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSteps
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Lens.Uniform

/-!
# Outer-Network Scheduling Step Discharges (Part 1) for `multiHComProtocol`

This module discharges the first six outer `MultiHComNetQ` scheduling activations for
`Machine.closeTo_eval_run_of_kernel`: `commitData`, `commitMask` (uniform mask-coin update),
`ackMask`, `verifyCheck`, `respondCheck` (uniform mask-coin XOR relabeling), and `abort`.
The remaining four activations (`deliverCommit`, `execOpen`, `deliverOpen`, `sampleChallenge`)
and top-level step dispatch are proved in `MultiHComDeliverySteps` and `MultiHComChallengeSteps`;
top-level UC assembly remains open under `#1212`.

## Main results

* `Cslib.Crypto.Protocols.UC.closeTo_step_outer_of_det`: deterministic outer-step combinator.
* `Cslib.Crypto.Protocols.UC.applySenderAllPeers_bank_of_ne`,
  `applySenderAllPeers_bank_of_eq`, `setOpenedAllPeers_bank_of_ne`,
  `setOpenedAllPeers_bank_of_eq`, `pairSubBit_of_corrupt_eq`,
  `totalBudget_congr_corrupt`, `noBadEquiv_congr_corrupt`,
  `realMaskBit_congr`, `realBits_congr`, `mkRealHm_congr`, `mkRealMultiHCom_congr_maskBit`,
  `pairSubQueryReply_queryOpen_eq`, `mkRealHm_applySender_openLin`,
  `inv_setOpenedAllPeers`: pairwise-bank, state-congruence, honest-opening, and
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
      refine (closeEval_multiHComReal_net cap κ C q _ _).trans ?_
      dsimp only [mkRealMultiHCom] at hreal
      rw [hreal ω, PMF.pure_map])
    ((closeEval_multiHComIdeal_net cap κ C q s sF).trans (by rw [hideal, PMF.pure_map]))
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
  have hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) sender = some role :=
    heq ▸ pairIndex_pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role
  simp [setOpenedAllPeers, hpi]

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
    pairSubBit hm₁ sender j hne slot = pairSubBit hm₂ sender j hne slot :=
  congrArg (·.bits slot) (hcor _ _ (by simpa only [pairEmb_findPair_self hne] using hs))

/-- `multiHComTotalBudget` depends only on `pub.challenge` and corrupt pairwise banks. -/
theorem totalBudget_congr_corrupt {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s₁ s₂ : MultiHComSimState n} {sF₁ sF₂ : MultiHComState n}
    (hchal : s₁.pub.challenge = s₂.pub.challenge)
    (hcor : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∈ C →
      (s₁.hm e).bank role = (s₂.hm e).bank role) :
    multiHComTotalBudget κ c C (s₁, sF₁) = multiHComTotalBudget κ c C (s₂, sF₂) := by
  dsimp only [multiHComTotalBudget]
  split_ifs
  · rfl
  · refine Finset.sum_congr rfl fun sender hs => Finset.sum_congr rfl fun id _ => ?_
    have heq : equivocating κ C s₁.hm sender id ↔ equivocating κ C s₂.hm sender id := by
      simp only [equivocating, pairSubBit_of_corrupt_eq hcor hs]
    have hal : alive κ C s₁ sender id ↔ alive κ C s₂ sender id := by
      simp only [alive, hchal, pairSubBit_of_corrupt_eq hcor hs]
    dsimp only [slotBudget]
    by_cases ha : alive κ C s₁ sender id
    · have ha₂ := hal.mp ha
      by_cases he : equivocating κ C s₁.hm sender id
      · simp [ha, ha₂, he, heq.mp he, kRem, hchal]
      · simp [ha, ha₂, he, mt heq.mpr he]
    · simp [ha, mt hal.mpr ha]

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
      equivocating κ C s₂.hm sender id → alive κ C s₂ sender id → 0 < kRem κ C s₂ sender id :=
  fun sender hs id hid => by
    simpa only [equivocating, alive, kRem, hchal, pairSubBit_of_corrupt_eq hcor hs] using
      hno sender hs id hid

private theorem mkRealMultiHCom_eq {n κ c : ℕ} {C : Finset (Fin n)}
    {st : MultiHComHybridState n} {hm : MultiHComSubState n}
    {ω : MaskCoins n κ c} {s' : MultiHComSimState n} {sF' : MultiHComState n}
    (hpub : st.pub = s'.pub)
    (hcorP : ∀ j ∈ C, st.party j = {})
    (hhonP : ∀ j ∉ C, st.party j = mkRealParty κ c C s' sF' ω j)
    (hhm : hm = mkRealHm κ c C s' sF' ω) :
    (st, hm) = mkRealMultiHCom κ c C ω (s', sF') :=
  Prod.ext (MultiHComHybridState.ext (funext fun j => by
    by_cases hj : j ∈ C <;> simp [mkRealMultiHCom, mkRealParty, hj, hcorP, hhonP]) hpub) hhm

/-- Owner-scoped congruence for `realMaskBit` when mask commitment, public challenge/response, and
ideal data bit agree at `ck`. -/
theorem realMaskBit_congr {n κ c : ℕ} {s₁ s₂ : MultiHComSimState n}
    {sF₁ sF₂ : MultiHComState n} {ω : MaskCoins n κ c} {ck : CheckKey n}
    (hmc : s₁.maskCommitted ck = s₂.maskCommitted ck)
    (hch : s₁.pub.challenge ck = s₂.pub.challenge ck)
    (hre : s₁.pub.response ck = s₂.pub.response ck)
    (hbits : (sF₁.bank ck.sender).bits ck.id = (sF₂.bank ck.sender).bits ck.id) :
    realMaskBit κ c s₁ sF₁ ω ck = realMaskBit κ c s₂ sF₂ ω ck := by
  simp only [realMaskBit, hmc, hch, hre]
  split_ifs <;> simp [hbits]

/-- Owner-scoped congruence for `realBits` when data/mask commitments, ideal bank bits, and
reconstructed mask bits agree for `owner`. -/
theorem realBits_congr {n κ c : ℕ} {s₁ s₂ : MultiHComSimState n}
    {sF₁ sF₂ : MultiHComState n} {ω₁ ω₂ : MaskCoins n κ c} {owner : Fin n}
    (hdc : ∀ id, s₁.dataCommitted (owner, id) = s₂.dataCommitted (owner, id))
    (hmc : ∀ id k t, s₁.maskCommitted ⟨owner, id, k, t⟩ = s₂.maskCommitted ⟨owner, id, k, t⟩)
    (hbits : (sF₁.bank owner).bits = (sF₂.bank owner).bits)
    (hmb : ∀ id k t,
      realMaskBit κ c s₁ sF₁ ω₁ ⟨owner, id, k, t⟩ = realMaskBit κ c s₂ sF₂ ω₂ ⟨owner, id, k, t⟩)
    (slot : ℕ) :
    realBits κ c s₁ sF₁ ω₁ owner slot = realBits κ c s₂ sF₂ ω₂ owner slot := by
  dsimp only [realBits]
  by_cases hrem : slot % (n * (κ + 1) + 1) = 0
  · simp [hrem, hdc, hbits]
  · by_cases hk : (slot % (n * (κ + 1) + 1) - 1) / (κ + 1) < n <;> simp [hrem, hk, hmc, hmb]

/-- Congruence for `mkRealHm` when `s.hm` and honest `realBits` agree. -/
theorem mkRealHm_congr {n κ c : ℕ} {C : Finset (Fin n)}
    {s₁ s₂ : MultiHComSimState n} {sF₁ sF₂ : MultiHComState n} {ω₁ ω₂ : MaskCoins n κ c}
    (hhm : s₁.hm = s₂.hm)
    (hrb : ∀ o ∉ C, ∀ sl, realBits κ c s₁ sF₁ ω₁ o sl = realBits κ c s₂ sF₂ ω₂ o sl) :
    mkRealHm κ c C s₁ sF₁ ω₁ = mkRealHm κ c C s₂ sF₂ ω₂ :=
  funext fun e => congrArg HCom2State.mk (funext fun role => by
    simp only [mkRealBank, hhm]
    split_ifs with ho
    · rfl
    · exact congrArg (fun b => { (s₂.hm e).bank role with bits := b }) (funext (hrb _ ho)))

private theorem mkRealParty_congr_maskBit {n κ c : ℕ} {C : Finset (Fin n)}
    {s₁ s₂ : MultiHComSimState n} {sF : MultiHComState n} {ω₁ ω₂ : MaskCoins n κ c} {j : Fin n}
    (hdc : ∀ id, s₁.dataCommitted (j, id) = s₂.dataCommitted (j, id))
    (hmc : ∀ id k t, s₁.maskCommitted ⟨j, id, k, t⟩ = s₂.maskCommitted ⟨j, id, k, t⟩)
    (hos : ∀ ids, s₁.openSent (j, ids) = s₂.openSent (j, ids))
    (hmb : ∀ id k t,
      realMaskBit κ c s₁ sF ω₁ ⟨j, id, k, t⟩ = realMaskBit κ c s₂ sF ω₂ ⟨j, id, k, t⟩)
    (hj : j ∉ C) :
    mkRealParty κ c C s₁ sF ω₁ j = mkRealParty κ c C s₂ sF ω₂ j := by
  simp only [mkRealParty, hj, ↓reduceIte]
  exact MultiHComPartyState.ext rfl rfl (funext hdc)
    (funext fun x => hmc x.1 x.2.1 x.2.2)
    (funext fun x => hmb x.1 x.2.1 x.2.2) (funext hos) rfl rfl rfl

/-- Congruence for `mkRealMultiHCom` when `s.hm`, honest commitments/openings, and reconstructed
mask bits agree (with `s₂.pub` on the left). -/
theorem mkRealMultiHCom_congr_maskBit {n κ c : ℕ} {C : Finset (Fin n)}
    {s₁ s₂ : MultiHComSimState n} {sF : MultiHComState n} {ω₁ ω₂ : MaskCoins n κ c}
    (hhm : s₁.hm = s₂.hm)
    (hdc : ∀ j ∉ C, ∀ id, s₁.dataCommitted (j, id) = s₂.dataCommitted (j, id))
    (hmc : ∀ ck : CheckKey n, ck.sender ∉ C → s₁.maskCommitted ck = s₂.maskCommitted ck)
    (hos : ∀ j ∉ C, ∀ ids, s₁.openSent (j, ids) = s₂.openSent (j, ids))
    (hmb : ∀ ck : CheckKey n, ck.sender ∉ C →
      realMaskBit κ c s₁ sF ω₁ ck = realMaskBit κ c s₂ sF ω₂ ck) :
    ({ party := mkRealParty κ c C s₁ sF ω₁, pub := s₂.pub }, mkRealHm κ c C s₁ sF ω₁) =
      mkRealMultiHCom κ c C ω₂ (s₂, sF) :=
  mkRealMultiHCom_eq rfl (fun j hj => by simp [mkRealParty, hj])
    (fun j hj => mkRealParty_congr_maskBit (hdc j hj) (fun _ _ _ => hmc _ hj) (hos j hj)
      (fun _ _ _ => hmb _ hj) hj)
    (mkRealHm_congr hhm fun o ho sl =>
      realBits_congr (hdc o ho) (fun _ _ _ => hmc _ ho) rfl (fun _ _ _ => hmb _ ho) sl)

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
      by_cases hjs : j = sender <;>
        simp [MultiHComHybridState.updParty, hjs, hself, hother, hj])
    hhm

private theorem maskIdx_ne {n κ c : ℕ} {ck1 ck2 : CheckKey n}
    (hne : ck1 ≠ ck2) (hi1 : ck1.id < c) (ht1 : ck1.round < κ + 1)
    (hi2 : ck2.id < c) (ht2 : ck2.round < κ + 1) :
    ((ck1.sender, ⟨ck1.id, hi1⟩, ck1.challenger, ⟨ck1.round, ht1⟩) : MaskIdx n κ c) ≠
      (ck2.sender, ⟨ck2.id, hi2⟩, ck2.challenger, ⟨ck2.round, ht2⟩) := fun he =>
  hne (by
    rcases ck1 with ⟨_, _, _, _⟩
    rcases ck2 with ⟨_, _, _, _⟩
    simp_all [Fin.ext_iff])

/-! ### Honest-sender commitment and mask steps (`commitData`, `commitMask`) -/

private theorem realBits_update_dataCommitted {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n)
    (sF : MultiHComState n) (ω : MaskCoins n κ c) (sender : Fin n) (id : ℕ) (b : Bool)
    (hb : (sF.bank sender).bits id = some b) (owner : Fin n) (slot : ℕ) :
    let s' := { s with dataCommitted := Function.update s.dataCommitted (sender, id) true }
    realBits κ c s' sF ω owner slot =
      if owner = sender then
        Function.update (realBits κ c s sF ω owner) (multiHComDataSlot n κ id) (some b) slot
      else realBits κ c s sF ω owner slot := by
  by_cases hsl : owner = sender ∧ slot = multiHComDataSlot n κ id
  · rcases hsl with ⟨rfl, rfl⟩
    simp [realBits_dataSlot, hb]
  · rw [show (if owner = sender then Function.update (realBits κ c s sF ω owner)
        (multiHComDataSlot n κ id) (some b) slot else realBits κ c s sF ω owner slot) =
        realBits κ c s sF ω owner slot by grind [Function.update_apply]]
    dsimp only [realBits]
    by_cases hrem : slot % (n * (κ + 1) + 1) = 0
    · have hpair : (owner, slot / (n * (κ + 1) + 1)) ≠ (sender, id) := fun h => hsl
        ⟨(Prod.mk.inj h).1, by
          have := Nat.div_add_mod slot (n * (κ + 1) + 1)
          rw [(Prod.mk.inj h).2, hrem, Nat.mul_comm] at this
          dsimp only [multiHComDataSlot]
          omega⟩
      simp [hrem, Function.update_of_ne hpair]
    · simp only [hrem, ↓reduceIte, realMaskBit]

private theorem realMaskBit_update_maskCommitted_self {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n)
    (sF : MultiHComState n) (ω : MaskCoins n κ c) (ck : CheckKey n)
    (hid : ck.id < c) (ht : ck.round < κ + 1) (hresp : s.pub.response ck = none) (r : Bool)
    (hm' : MultiHComSubState n) :
    let idx : MaskIdx n κ c := (ck.sender, ⟨ck.id, hid⟩, ck.challenger, ⟨ck.round, ht⟩)
    let s' := { s with maskCommitted := Function.update s.maskCommitted ck true, hm := hm' }
    realMaskBit κ c s' sF (Function.update ω idx r) ck = r := by
  dsimp only [realMaskBit]
  rw [dite_eq_left ⟨hid, ht, by simp⟩]
  cases s.pub.challenge ck <;> simp [hresp]

private theorem realMaskBit_update_maskCommitted_ne {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n)
    (sF : MultiHComState n) (ω : MaskCoins n κ c) (ck : CheckKey n)
    (hid : ck.id < c) (ht : ck.round < κ + 1) (r : Bool) (hm' : MultiHComSubState n)
    {ck' : CheckKey n} (hne : ck' ≠ ck) :
    let idx : MaskIdx n κ c := (ck.sender, ⟨ck.id, hid⟩, ck.challenger, ⟨ck.round, ht⟩)
    let s' := { s with maskCommitted := Function.update s.maskCommitted ck true, hm := hm' }
    realMaskBit κ c s' sF (Function.update ω idx r) ck' = realMaskBit κ c s sF ω ck' := by
  dsimp only [realMaskBit]
  simp only [Function.update_of_ne hne]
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
  by_cases hsl : owner = ck.sender ∧ slot = multiHComMaskSlot κ ck.id ck.challenger ck.round
  · rcases hsl with ⟨rfl, rfl⟩
    simp only [realBits_maskSlot _ _ _ _ _ _ _ _ ht, Function.update_self, ↓reduceIte]
    exact congrArg some (realMaskBit_update_maskCommitted_self κ c s sF ω ck hid ht hresp r s.hm)
  · rw [show (if owner = ck.sender then Function.update (realBits κ c s sF ω owner)
        (multiHComMaskSlot κ ck.id ck.challenger ck.round) (some r) slot
      else realBits κ c s sF ω owner slot) = realBits κ c s sF ω owner slot by
        grind [Function.update_apply]]
    dsimp only [realBits]
    by_cases hrem : slot % (n * (κ + 1) + 1) = 0
    · simp [hrem]
    · simp only [hrem, ↓reduceIte]
      by_cases hk : (slot % (n * (κ + 1) + 1) - 1) / (κ + 1) < n
      · simp only [hk, ↓reduceDIte]
        let ck' : CheckKey n := ⟨owner, slot / (n * (κ + 1) + 1),
          ⟨(slot % (n * (κ + 1) + 1) - 1) / (κ + 1), hk⟩,
          (slot % (n * (κ + 1) + 1) - 1) % (κ + 1)⟩
        have hneCk : ck' ≠ ck := fun he => by
          rcases ck with ⟨s0, i0, ⟨k0, hk0⟩, t0⟩
          simp only [ck', CheckKey.mk.injEq, Fin.mk.injEq] at he
          rcases he with ⟨rfl, rfl, rfl, rfl⟩
          have h1 := Nat.div_add_mod slot (n * (κ + 1) + 1)
          have h2 := Nat.div_add_mod (slot % (n * (κ + 1) + 1) - 1) (κ + 1)
          exact hsl ⟨rfl, by
            dsimp only [multiHComMaskSlot]
            rw [Nat.mul_comm (slot / (n * (κ + 1) + 1)),
              Nat.mul_comm ((slot % (n * (κ + 1) + 1) - 1) / (κ + 1))]
            omega⟩
        change (if Function.update s.maskCommitted ck true ck' = true then
            some (realMaskBit κ c
              { s with maskCommitted := Function.update s.maskCommitted ck true }
              sF (Function.update ω _ r) ck') else none) = _
        rw [Function.update_of_ne hneCk]
        split_ifs
        · exact congrArg some
            (realMaskBit_update_maskCommitted_ne κ c s sF ω ck hid ht r s.hm hneCk)
        · rfl
      · simp [hk]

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
    {s : MultiHComSimState n} {sF : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    {sender : Fin n} (hs : sender ∉ C) {slot : ℕ} (hslot : slot < (n * (κ + 1) + 1) * c)
    (dc' : Fin n × ℕ → Bool) (mc' : CheckKey n → Bool)
    (hdataCom : ∀ sender' id', sender' ∉ C → dc' (sender', id') = true →
      id' < c ∧ ((sF.bank sender').bits id').isSome = true)
    (hmaskCom : ∀ ck, ck.sender ∉ C → mc' ck = true →
      ck.valid κ c = true ∧ dc' (ck.sender, ck.id) = true)
    (hrespHon : ∀ ck z, ck.sender ∉ C → s.pub.response ck = some z →
      ck.valid κ c = true ∧ (s.pub.challenge ck).isSome = true ∧
        dc' (ck.sender, ck.id) = true ∧ mc' ck = true)
    (hopenSent : ∀ sender' ids, sender' ∉ C → s.openSent (sender', ids) = true →
      ((sF.bank sender').opened ids).isSome = true ∧
        ids.all (fun id => dc' (sender', id)) = true)
    (hnoneRB : (realBits κ c s sF (fun _ => false) sender slot).isNone = true)
    (hhonBits : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∉ C → ∀ sl,
      ((if pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender then
          Function.update (realBits κ c s sF (fun _ => false) sender) slot (some false) sl
        else realBits κ c s sF (fun _ => false)
          (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role) sl).isSome) =
        (realBits κ c { s with dataCommitted := dc', maskCommitted := mc' } sF (fun _ => false)
          (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role) sl).isSome) :
    MultiHComInv κ c C
      { s with
        dataCommitted := dc', maskCommitted := mc',
        hm := applySenderAllPeers sender (.commit slot false) s.hm } sF := by
  let s' : MultiHComSimState n :=
    { s with
      dataCommitted := dc', maskCommitted := mc',
      hm := applySenderAllPeers sender (.commit slot false) s.hm }
  have hcor : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∈ C →
      ((applySenderAllPeers sender (.commit slot false) s.hm) e).bank role = (s.hm e).bank role :=
    fun e role hrole =>
      applySenderAllPeers_bank_of_ne sender _ s.hm e role (fun h => hs (h ▸ hrole))
  have hpb := applySenderAllPeers_commit_preserves_bank sender slot s.hm
  exact { hInv with
    capHm := fun e role => (hpb e role).1.trans (hInv.capHm e role)
    hmCorruptOpen := fun e role hr sl v hv =>
      (hcor e role hr).symm ▸ hInv.hmCorruptOpen e role hr sl v (hcor e role hr ▸ hv)
    hmComDel := fun e role sl hc => (hpb e role).2.2.2.1 (hInv.hmComDel e role) sl hc
    hmOpenDel := fun e role ids ho => (hpb e role).2.2.2.2 (hInv.hmOpenDel e role) ids ho
    dataCom := hdataCom, maskCom := hmaskCom, respHon := hrespHon, openSent := hopenSent
    honBits := fun e role hrole sl => by
      rw [show realBits κ c s' sF (fun _ => false) _ sl =
          realBits κ c { s with dataCommitted := dc', maskCommitted := mc' } sF (fun _ => false)
            _ sl from rfl, ← hhonBits e role hrole sl]
      by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender
      · have hnoneS : (((s.hm e).bank role).bits slot).isNone = true := by
          have := hInv.honBits e role hrole slot
          cases h : ((s.hm e).bank role).bits slot <;> simp_all
        rw [applySenderAllPeers_bank_of_eq sender _ s.hm e role ho, ho]
        simp only [↓reduceIte, HComState.stepSender, (hInv.capHm e role).symm ▸ hslot, hnoneS,
          decide_true, Bool.and_self]
        by_cases hsl : sl = slot <;> simp [hsl, ho, hInv.honBits e role hrole sl]
      · rw [applySenderAllPeers_bank_of_ne sender _ s.hm e role ho, ite_eq_right ho]
        exact hInv.honBits e role hrole sl
    honOpened := fun e role hrole slots v hv =>
      hInv.honOpened e role hrole slots v ((hpb e role).2.2.1 ▸ hv)
    ackMaskInv := fun vk hv hne ha =>
      let ⟨hval, hne', h1, h2⟩ := hInv.ackMaskInv vk hv hne ha
      let mono {sl} (h : (pairSubBit s.hm vk.check.sender vk.verifier hne' sl).isSome = true) :=
        Option.isSome_iff_exists.mpr
          ⟨_, (hpb _ _).2.1 sl _ (Option.isSome_iff_exists.mp h).choose_spec⟩
      ⟨hval, hne', mono h1, mono h2⟩
    verCheckInv := fun vk hv hne hve =>
      let ⟨hval, ch, z, hch, hz, hne', hop⟩ := hInv.verCheckInv vk hv hne hve
      ⟨hval, ch, z, hch, hz, hne', ((hpb _ _).2.2.1).symm ▸ hop⟩
    corruptBitWitness := fun s0 hs0 id0 b0 hb0 => by
      simpa only [pairSubBit_of_corrupt_eq hcor hs0] using hInv.corruptBitWitness s0 hs0 id0 b0 hb0
    corruptComMatch := fun s0 hs0 id0 r hr hc => by
      simpa only [pairSubBit_of_corrupt_eq hcor hs0] using hInv.corruptComMatch s0 hs0 id0 r hr hc
    noBadEquiv := noBadEquiv_congr_corrupt (s₁ := s) (s₂ := s') (c := c) rfl
      (fun e r h => (hcor e r h).symm) hInv.noBadEquiv }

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
  · refine (applySenderAllPeers_bank_of_eq sender _ _ e role ho).trans ?_
    have hnoneS : (((s.hm e).bank role).bits slot).isNone = true := by
      have his := hInv.honBits e role (ho ▸ hs) slot
      rw [ho, ← realBits_isSome_congr_coins κ c s sF ω (fun _ => false),
        Option.isNone_iff_eq_none.mp hnoneR] at his
      cases hbit : ((s.hm e).bank role).bits slot <;> simp_all
    simp only [mkRealHm, mkRealBank, ho, hs, ↓reduceIte,
      applySenderAllPeers_bank_of_eq sender _ s.hm e role ho,
      HComState.stepSender, (hInv.capHm e role).symm ▸ hslot, hnoneR, hnoneS,
      decide_true, Bool.and_self]
    congr 1
    funext sl
    exact ((hrb sender sl).trans (by simp)).symm
  · refine (applySenderAllPeers_bank_of_ne sender _ _ e role ho).trans ?_
    simp only [mkRealHm, mkRealBank, applySenderAllPeers_bank_of_ne sender _ s.hm e role ho]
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
        inv_applySender_commit hInv hs (multiHComDataSlot_lt hid) _ _
          (fun s0 id0 hs0 hd => by
            rcases eq_or_ne (s0, id0) (sender, id) with h | hne
            · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
              simp [hid, hb]
            · exact hInv.dataCom s0 id0 hs0 (by simpa [s1, hne] using hd))
          (fun ck hs0 hm => by grind [Function.update_apply, hInv.maskCom])
          (fun ck z hs0 hr => by grind [Function.update_apply, hInv.respHon])
          (fun s0 ids hs0 hos => ⟨(hInv.openSent s0 ids hs0 hos).1, List.all_eq_true.mpr fun j hj =>
            by grind [Function.update_apply, List.all_eq_true.mp (hInv.openSent s0 ids hs0 hos).2]⟩)
          (by simp [realBits_dataSlot, hdc])
          (fun e role _ sl => by
            rw [realBits_update_dataCommitted κ (cap κ) s sF (fun _ => false) sender id b hb]
            split_ifs with ho <;> by_cases hsl : sl = ds <;> simp [ho, hsl, ds])
      refine closeTo_step_outer_of_det cap κ C (.commitData sender id) (r := .ack) (s' := s')
        (sF' := sF) (fun ω => ?_)
        (by simp [multiHComIdealNetStep, MultiHComState.stepBackdoor, hs, hid, hdc, hb, s', s1, ds])
        hInv' (le_of_eq (totalBudget_congr_corrupt rfl fun e role h =>
          applySenderAllPeers_bank_of_ne sender _ s.hm e role (fun ho => hs (ho ▸ h)))) hk
      simp only [multiHComRealNetStep, mkRealMultiHCom, mkRealParty, hs, hid, hdc, hb,
        Bool.not_false, decide_true, ↓reduceIte]
      refine congrArg PMF.pure (Prod.ext rfl (mkRealMultiHCom_updParty hs rfl
        (by
          simp only [mkRealParty, hs, ↓reduceIte]
          exact MultiHComPartyState.ext rfl rfl (funext fun _ => by grind [Function.update_apply])
            rfl rfl rfl rfl rfl rfl)
        (fun j hj hjs => by
          simp only [mkRealParty, hj, ↓reduceIte]
          exact MultiHComPartyState.ext rfl rfl (funext fun _ => by grind [Function.update_apply])
            rfl rfl rfl rfl rfl rfl)
        (mkRealHm_applySender_commit hInv hs (multiHComDataSlot_lt hid) ω ω b
          (by simp [realBits_dataSlot, hdc])
          (realBits_update_dataCommitted κ (cap κ) s sF ω sender id b hb))))
  · exact closeTo_step_outer_of_det cap κ C (.commitData sender id) (r := .ack) (s' := s)
      (sF' := sF)
      (fun ω => by
        dsimp only [multiHComRealNetStep, mkRealMultiHCom]
        by_cases hs : sender ∈ C
        · simp [hs]
        · rw [ite_eq_right (by simpa [mkRealParty, hs] using hcond)])
      (by
        dsimp only [multiHComIdealNetStep]
        rw [ite_eq_right hcond]) hInv le_rfl hk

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
    have hresp : s.pub.response ck = none := by
      cases hr : s.pub.response ck with
      | none => rfl
      | some z => exact absurd ((hInv.respHon ck z hs hr).2.2.2) (by simp [hmc])
    let idx : MaskIdx n κ (cap κ) := (ck.sender, ⟨ck.id, hid⟩, ck.challenger, ⟨ck.round, ht⟩)
    let ms := multiHComMaskSlot κ ck.id ck.challenger ck.round
    let s1 := { s with maskCommitted := Function.update s.maskCommitted ck true }
    let s' := { s1 with hm := applySenderAllPeers ck.sender (.commit ms false) s.hm }
    have hInv' : MultiHComInv κ (cap κ) C s' sF :=
      inv_applySender_commit hInv hs (multiHComMaskSlot_lt hid ck.challenger ht) _ _ hInv.dataCom
        (fun ck' hs' hm => by grind [Function.update_apply, CheckKey.valid, hInv.maskCom])
        (fun ck' z hs' hr => by grind [Function.update_apply, hInv.respHon]) hInv.openSent
        (by simp [realBits_maskSlot _ _ _ _ _ _ _ _ ht, hmc])
        (fun e role _ sl => by
          have hrb := realBits_update_maskCommitted κ (cap κ) s sF (fun _ => false) ck hid ht
            hresp false (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role) sl
          dsimp only at hrb
          rw [Function.update_eq_self idx (fun _ => false)] at hrb
          rw [hrb]
          split_ifs with ho <;> simp [ho])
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
      · simp only [mkRealParty, hs, ↓reduceIte]
        exact MultiHComPartyState.ext rfl rfl rfl
          (funext fun x => by
            by_cases hx : x = (ck.id, ck.challenger, ck.round) <;>
              simp [s1, hx, show x ≠ (ck.id, ck.challenger, ck.round) →
                CheckKey.mk ck.sender x.1 x.2.1 x.2.2 ≠ ck from by grind])
          (funext fun x => by
            dsimp only
            by_cases hx : x = (ck.id, ck.challenger, ck.round)
            · rw [hx, Function.update_self]
              exact (realMaskBit_update_maskCommitted_self κ (cap κ) s sF ω ck hid ht hresp r
                _).symm
            · rw [Function.update_of_ne hx]
              exact (realMaskBit_update_maskCommitted_ne κ (cap κ) s sF ω ck hid ht r _
                (by grind)).symm)
          rfl rfl rfl rfl
      · intro j hj hjs
        simp only [mkRealParty, hj, ↓reduceIte]
        exact MultiHComPartyState.ext rfl rfl rfl (funext fun _ => by grind [Function.update_apply])
          (funext fun _ => (realMaskBit_update_maskCommitted_ne κ (cap κ) s sF ω ck hid ht r _
            (by grind)).symm) rfl rfl rfl rfl
    rw [show (multiHComKernel κ (cap κ) C (s, sF)).bind (fun t => (Machine.closeEval
          (((corruptRouter C (multiHComProtocol n cap κ C)).handle
            (.inr (.inr (.outer (.commitMask ck))))).run t)).bind k₁) =
        (multiHComKernel κ (cap κ) C (s', sF)).bind fun t => k₁ (.inr (.inl .ack), t) by
      simp only [multiHComKernel, PMF.bind_map, Function.comp_def]
      refine (congrArg _ (funext fun ω => by
        dsimp only [mkRealMultiHCom]
        uc_norm! [closeEval_multiHComReal_net, hstep ω])).trans
        ((StateLens.funUpdate idx).uniform_bind_set
          fun ω => k₁ (.inr (.inl .ack), mkRealMultiHCom κ (cap κ) C ω (s', sF)))]
    uc_norm! [closeEval_multiHComIdeal_net, multiHComIdealNetStep, hcond, ↓reduceIte]
    rw [totalBudget_congr_corrupt (s₁ := s) (s₂ := s') rfl fun e r h =>
      (applySenderAllPeers_bank_of_ne ck.sender _ s.hm e r (fun ho => hs (ho ▸ h))).symm]
    exact hk (.inr (.inl .ack)) (s', sF) hInv'
  · exact closeTo_step_outer_of_det cap κ C (.commitMask ck) (r := .ack) (s' := s) (sF' := sF)
      (fun ω => by
        dsimp only [multiHComRealNetStep, mkRealMultiHCom]
        by_cases hs : ck.sender ∈ C
        · simp [hs]
        · rw [ite_eq_right (by simpa [mkRealParty, hs] using hcond)])
      (by
        dsimp only [multiHComIdealNetStep]
        rw [ite_eq_right hcond]) hInv le_rfl hk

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

/-- A `some (.openedLin ids z)` reply to `.queryOpen ids` implies `opened ids = some z` on the
sender's pairwise bank. -/
theorem pairSubQueryReply_queryOpen_eq {n : ℕ} {hm : MultiHComSubState n}
    {v sender : Fin n} (hne : v ≠ sender) {ids : List ℕ} {z : Bool}
    (hq : pairSubQueryReply hm v sender hne (.queryOpen ids) = some (.openedLin ids z)) :
    ((hm (findPair sender v hne.symm)).bank (pairRoleOf sender v)).opened ids = some z := by
  dsimp only [pairSubQueryReply, HCom2State.stepInput, HComState.stepReceiver] at hq
  rw [findPair_comm hne, pairRoleOf_comm hne]
  split_ifs at hq with hc
  · cases h : ((hm (findPair sender v hne.symm)).bank (pairRoleOf sender v)).opened ids <;>
      simp_all
  · cases hq

private theorem mkRealMultiHCom_setPub {n κ c : ℕ} {C : Finset (Fin n)}
    (s : MultiHComSimState n) (sF : MultiHComState n) (ω : MaskCoins n κ c)
    {p' : MultiHComPubState n} (hch : p'.challenge = s.pub.challenge)
    (hr : ∀ ck', ck'.sender ∉ C → p'.response ck' = s.pub.response ck') :
    ({ party := mkRealParty κ c C s sF ω, pub := p' }, mkRealHm κ c C s sF ω) =
      mkRealMultiHCom κ c C ω ({ s with pub := p' }, sF) :=
  mkRealMultiHCom_congr_maskBit (s₁ := s) (s₂ := { s with pub := p' }) rfl
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    fun ck' hs' => realMaskBit_congr rfl (congrFun hch.symm ck') (hr ck' hs').symm rfl

private theorem closeTo_step_outer_pubUpd {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (q : MultiHComNetQ n) {r : MultiHComNetR}
    {s : MultiHComSimState n} {sF : MultiHComState n} {p' : MultiHComPubState n}
    {k₁ : MultiHComRealR n × MultiHComRealState n → PMF β}
    {k₂ : MultiHComRealR n × MultiHComIdealState n → PMF β}
    (hch : p'.challenge = s.pub.challenge)
    (hr : ∀ ck', ck'.sender ∉ C → p'.response ck' = s.pub.response ck')
    (hreal : ∀ ω, multiHComRealNetStep κ (cap κ) C q
        (mkRealMultiHCom κ (cap κ) C ω (s, sF)).1 (mkRealMultiHCom κ (cap κ) C ω (s, sF)).2 =
      PMF.pure (r, { party := mkRealParty κ (cap κ) C s sF ω, pub := p' },
        mkRealHm κ (cap κ) C s sF ω))
    (hideal : multiHComIdealNetStep κ (cap κ) C q s sF = PMF.pure (r, ({ s with pub := p' }, sF)))
    (hInv' : MultiHComInv κ (cap κ) C { s with pub := p' } sF)
    (hk : ∀ r₀ st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r₀, t)) (k₂ (r₀, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inr (.inr (.outer q)))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle (.inr (.inr (.outer q)))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) :=
  closeTo_step_outer_of_det cap κ C q (r := r) (s' := { s with pub := p' }) (sF' := sF)
    (fun ω => (hreal ω).trans (congrArg (fun x => PMF.pure (r, x))
      (mkRealMultiHCom_setPub (C := C) s sF ω hch hr)))
    hideal hInv' (le_of_eq (totalBudget_congr_corrupt hch fun _ _ _ => rfl)) hk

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
  by_cases hact : ∃ hne : vk.verifier ≠ vk.check.sender,
      (vk.check.valid κ (cap κ) && !s.pub.pubAckMask vk) = true ∧
      (vk.verifier ∈ C ∨ (pairSubQueryReply s.hm vk.verifier vk.check.sender hne (.queryCommit ds) =
          some (.committed ds) &&
        pairSubQueryReply s.hm vk.verifier vk.check.sender hne (.queryCommit ms) =
          some (.committed ms)) = true)
  · rcases hact with ⟨hne, hcond, hgo⟩
    have hval : vk.check.valid κ (cap κ) = true := (Bool.and_eq_true _ _).mp hcond |>.1
    exact closeTo_step_outer_pubUpd cap κ C (.ackMask vk) (r := .ack) (p' := s.pub.setAckMask vk)
      rfl (fun _ _ => rfl)
      (fun ω => by by_cases hv : vk.verifier ∈ C <;>
        simp [multiHComRealNetStep, mkRealMultiHCom, hne, hcond, hv,
          pairSubQueryReply_mkRealHm, ds, ms, hgo.resolve_left])
      (by by_cases hv : vk.verifier ∈ C <;>
        simp [multiHComIdealNetStep, hne, hcond, hv, ds, ms, hgo.resolve_left])
      { hInv with
        ackMaskInv := fun vk' hv' hne' ha => by
          rcases eq_or_ne vk' vk with rfl | he
          · have hq := (Bool.and_eq_true _ _).mp (hgo.resolve_left hv')
            exact ⟨hval, hne.symm,
              pairSubQueryReply_queryCommit_isSome hInv hne (of_decide_eq_true hq.1),
              pairSubQueryReply_queryCommit_isSome hInv hne (of_decide_eq_true hq.2)⟩
          · exact hInv.ackMaskInv vk' hv' hne'
              (by simpa [MultiHComPubState.setAckMask, he] using ha)
        chalAck := fun ck' hch =>
          have h0 := hInv.chalAck ck' hch
          ⟨h0.1, (allAckMask_eq_true_iff _ _).mpr fun j hj => by
            by_cases he : (⟨j, ck'⟩ : VerKey n) = vk <;>
              simp [MultiHComPubState.setAckMask, he,
                (allAckMask_eq_true_iff _ _).mp h0.2 j hj]⟩ } hk
  · exact closeTo_step_outer_of_det cap κ C (.ackMask vk) (r := .ack) (s' := s) (sF' := sF)
      (fun ω => by grind [multiHComRealNetStep, mkRealMultiHCom, pairSubQueryReply_mkRealHm])
      (by grind [multiHComIdealNetStep]) hInv le_rfl hk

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
  by_cases hact : ∃ hne : vk.verifier ≠ vk.check.sender,
      (vk.check.valid κ (cap κ) && !s.pub.pubVer vk) = true ∧
      ∃ ch z, s.pub.challenge vk.check = some ch ∧ s.pub.response vk.check = some z ∧
      (vk.verifier ∈ C ∨
        pairSubQueryReply s.hm vk.verifier vk.check.sender hne
          (.queryOpen (multiHComCheckIds κ vk.check.id vk.check.challenger vk.check.round ch)) =
          some (.openedLin (multiHComCheckIds κ vk.check.id vk.check.challenger vk.check.round ch)
            z))
  · rcases hact with ⟨hne, hcond, ch, z, hch, hresp, hgo⟩
    exact closeTo_step_outer_pubUpd cap κ C (.verifyCheck vk) (r := .ack) (p' := s.pub.setVer vk)
      rfl (fun _ _ => rfl)
      (fun ω => by by_cases hv : vk.verifier ∈ C <;>
        simp [multiHComRealNetStep, mkRealMultiHCom, hne, hcond, hch, hresp, hv,
          pairSubQueryReply_mkRealHm, hgo.resolve_left])
      (by by_cases hv : vk.verifier ∈ C <;>
        simp [multiHComIdealNetStep, hne, hcond, hch, hresp, hv, hgo.resolve_left])
      { hInv with
        verCheckInv := fun vk' hv' hne' hve => by
          rcases eq_or_ne vk' vk with rfl | he
          · exact ⟨(Bool.and_eq_true _ _).mp hcond |>.1, ch, z, hch, hresp, hne.symm,
              pairSubQueryReply_queryOpen_eq hne (hgo.resolve_left hv')⟩
          · exact hInv.verCheckInv vk' hv' hne'
              (by simpa [MultiHComPubState.setVer, he] using hve) } hk
  · exact closeTo_step_outer_of_det cap κ C (.verifyCheck vk) (r := .ack) (s' := s) (sF' := sF)
      (fun ω => by grind [multiHComRealNetStep, mkRealMultiHCom, pairSubQueryReply_mkRealHm])
      (by grind [multiHComIdealNetStep]) hInv le_rfl hk

private theorem realMaskBit_setResponse_indep {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n)
    (sF : MultiHComState n) (ck : CheckKey n) (hid : ck.id < c) (ht : ck.round < κ + 1)
    (ch z : Bool) (hch : s.pub.challenge ck = some ch) (hm' : MultiHComSubState n)
    (ω : MaskCoins n κ c) (r : Bool) (ck' : CheckKey n) :
    let idx : MaskIdx n κ c := (ck.sender, ⟨ck.id, hid⟩, ck.challenger, ⟨ck.round, ht⟩)
    let s' := { s with pub := s.pub.setResponse ck z, hm := hm' }
    realMaskBit κ c s' sF (Function.update ω idx r) ck' = realMaskBit κ c s' sF ω ck' := by
  dsimp only [realMaskBit]
  split_ifs with h
  · by_cases he : ck' = ck
    · subst he
      simp [MultiHComPubState.setResponse, hch]
    · have hidx := maskIdx_ne he h.1 h.2.1 hid ht
      cases (s.pub.setResponse ck z).challenge ck' <;>
        cases (s.pub.setResponse ck z).response ck' <;>
        first | rfl | exact Function.update_of_ne hidx r ω
  · rfl

private theorem realMaskBit_setResponse_of_xor {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n)
    (sF : MultiHComState n) (ck : CheckKey n) (hid : ck.id < c) (ht : ck.round < κ + 1)
    (ch b : Bool) (hch : s.pub.challenge ck = some ch) (hresp : s.pub.response ck = none)
    (_hmc : s.maskCommitted ck = true) (hb : (sF.bank ck.sender).bits ck.id = some b)
    (hm' : MultiHComSubState n) (ω : MaskCoins n κ c) (ck' : CheckKey n) :
    let idx : MaskIdx n κ c := (ck.sender, ⟨ck.id, hid⟩, ck.challenger, ⟨ck.round, ht⟩)
    let s' := { s with pub := s.pub.setResponse ck (ω idx ^^ (ch && b)), hm := hm' }
    realMaskBit κ c s' sF ω ck' = realMaskBit κ c s sF ω ck' := by
  dsimp only [realMaskBit]
  split_ifs
  · by_cases he : ck' = ck <;> simp [he, MultiHComPubState.setResponse, hch, hresp, hb]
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
    exact ⟨rfl, rfl, rfl, fun hod sl h => by by_cases hsl : sl = ids <;> simp [hsl, hod sl h]⟩
  · rw [setOpenedAllPeers_bank_of_ne sender ids v hm e role ho]
    exact ⟨rfl, rfl, rfl, id⟩

/-- `applySenderAllPeers sender (.openLin ids)` on `mkRealHm` matches `setOpenedAllPeers` when
honest `sender ∉ C` has all `ids` committed in `realBits` with XOR value `v`. -/
theorem mkRealHm_applySender_openLin {n κ c : ℕ} {C : Finset (Fin n)}
    {s s1 : MultiHComSimState n} {sF : MultiHComState n}
    {sender : Fin n} (hs : sender ∉ C) {ids : List ℕ} {v : Bool} (ω : MaskCoins n κ c)
    (hAll : (ids.all fun sl => (realBits κ c s sF ω sender sl).isSome) = true)
    (hXor : xorBits (realBits κ c s sF ω sender) ids = v)
    (hrb : ∀ owner ∉ C, ∀ sl, realBits κ c s1 sF ω owner sl = realBits κ c s sF ω owner sl) :
    applySenderAllPeers sender (.openLin ids) (mkRealHm κ c C s sF ω) =
      mkRealHm κ c C { s1 with hm := setOpenedAllPeers sender ids v s.hm } sF ω :=
  funext fun e => congrArg HCom2State.mk (funext fun role => by
    by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = sender
    · refine (applySenderAllPeers_bank_of_eq sender _ _ e role ho).trans ?_
      simp only [mkRealHm, mkRealBank, ho, hs, ↓reduceIte,
        setOpenedAllPeers_bank_of_eq sender ids v s.hm e role ho,
        HComState.stepSender, HComState.allCommitted, hAll, hXor]
      exact congrArg (fun b => { (s.hm e).bank role with
          bits := b, opened := Function.update ((s.hm e).bank role).opened ids (some v) })
        (funext fun sl => (hrb sender hs sl).symm)
    · refine (applySenderAllPeers_bank_of_ne sender _ _ e role ho).trans ?_
      simp only [mkRealHm, mkRealBank, setOpenedAllPeers_bank_of_ne sender ids v s.hm e role ho]
      split_ifs with hrole
      · rfl
      · exact congrArg (fun b => { (s.hm e).bank role with bits := b })
          (funext fun sl => (hrb _ hrole sl).symm))

private theorem realBits_isSome_congr_meta {n κ c : ℕ} {s₁ s₂ : MultiHComSimState n}
    {sF : MultiHComState n} {ω : MaskCoins n κ c}
    (hdc : s₁.dataCommitted = s₂.dataCommitted) (hmc : s₁.maskCommitted = s₂.maskCommitted)
    (owner : Fin n) (slot : ℕ) :
    (realBits κ c s₁ sF ω owner slot).isSome = (realBits κ c s₂ sF ω owner slot).isSome := by
  simp only [realBits, hdc, hmc]
  split_ifs <;> rfl

/-- `MultiHComInv` preservation under updating `pub.response`, `openSent`, and
`setOpenedAllPeers sender slots v s.hm` for an honest `sender ∉ C`. -/
theorem inv_setOpenedAllPeers {n κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    {sender : Fin n} (hs : sender ∉ C) {slots : List ℕ} {v : Bool}
    (resp' : CheckKey n → Option Bool) (openSent' : Fin n × List ℕ → Bool)
    (hrespMono : ∀ ck z, s.pub.response ck = some z → resp' ck = some z)
    (hosMono : ∀ j ids, j ∉ C → s.openSent (j, ids) = true → openSent' (j, ids) = true)
    (hrespHon : ∀ ck z, ck.sender ∉ C → resp' ck = some z →
      ck.valid κ c = true ∧ (s.pub.challenge ck).isSome = true ∧
        s.dataCommitted (ck.sender, ck.id) = true ∧ s.maskCommitted ck = true)
    (hopenSent : ∀ j ids, j ∉ C → openSent' (j, ids) = true →
      ((sF.bank j).opened ids).isSome = true ∧
        ids.all (fun id => s.dataCommitted (j, id)) = true)
    (hnewOpen : (∃ ck : CheckKey n, ∃ ch,
        ck.sender = sender ∧ ck.valid κ c = true ∧ s.pub.challenge ck = some ch ∧
        resp' ck = some v ∧ slots = multiHComCheckIds κ ck.id ck.challenger ck.round ch) ∨
      (∃ ids, openSent' (sender, ids) = true ∧ (sF.bank sender).opened ids = some v ∧
        slots = ids.map (multiHComDataSlot n κ))) :
    MultiHComInv κ c C
      { s with pub := { s.pub with response := resp' }, openSent := openSent',
               hm := setOpenedAllPeers sender slots v s.hm } sF := by
  let s' : MultiHComSimState n :=
    { s with pub := { s.pub with response := resp' }, openSent := openSent',
             hm := setOpenedAllPeers sender slots v s.hm }
  have hpb := setOpenedAllPeers_preserves_bank sender slots v s.hm
  have hcor : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∈ C →
      (s'.hm e).bank role = (s.hm e).bank role := fun e role h =>
    setOpenedAllPeers_bank_of_ne sender slots v s.hm e role (fun ho => hs (ho ▸ h))
  have hp : ∀ a b h sl,
      pairSubBit (setOpenedAllPeers sender slots v s.hm) a b h sl = pairSubBit s.hm a b h sl :=
    fun a b h sl => congrFun (hpb _ _).2.1 sl
  exact { hInv with
    capHm := fun e r => (hpb e r).1.trans (hInv.capHm e r)
    hmCorruptOpen := fun e r hr sl w hw =>
      (hcor e r hr).symm ▸ hInv.hmCorruptOpen e r hr sl w (hcor e r hr ▸ hw)
    hmComDel := fun e r sl hc => (hpb e r).2.1 ▸ hInv.hmComDel e r sl ((hpb e r).2.2.1 ▸ hc)
    hmOpenDel := fun e r sl ho => (hpb e r).2.2.2 (hInv.hmOpenDel e r) sl ho
    respHon := hrespHon, openSent := hopenSent
    honBits := fun e r hr sl => by
      rw [(hpb e r).2.1, realBits_isSome_congr_meta (s₁ := s') (s₂ := s) rfl rfl]
      exact hInv.honBits e r hr sl
    honOpened := fun e r hr sl w hw => by
      change ((setOpenedAllPeers sender slots v s.hm e).bank r).opened sl = some w at hw
      rw [setOpenedAllPeers_opened] at hw
      split_ifs at hw with hhit
      · rcases hhit with ⟨hse, rfl⟩
        cases hw
        simpa only [s', hse] using hnewOpen
      · exact (hInv.honOpened e r hr sl w hw).imp
          (fun ⟨c0, ch0, h1, h2, h3, h4, h5⟩ => ⟨c0, ch0, h1, h2, h3, hrespMono c0 w h4, h5⟩)
          (fun ⟨ids', hos, hop, hmap⟩ => ⟨ids', hosMono _ ids' hr hos, hop, hmap⟩)
    ackMaskInv := fun vk hv hne ha => by simpa only [hp] using hInv.ackMaskInv vk hv hne ha
    verCheckInv := fun vk hv hne hve => by
      obtain ⟨hv', ch0, z0, hch0, hz0, hne', hop⟩ := hInv.verCheckInv vk hv hne hve
      refine ⟨hv', ch0, z0, hch0, hrespMono vk.check z0 hz0, hne', ?_⟩
      change ((setOpenedAllPeers sender slots v s.hm _).bank _).opened _ = some z0
      rw [setOpenedAllPeers_opened]
      split_ifs with hhit
      · rcases hhit with ⟨hse, hsl⟩
        have hvkS : vk.check.sender = sender := (pairEmb_findPair_self hne').symm.trans hse
        have ht0 : vk.check.round < κ + 1 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hv').2
        rcases hnewOpen with ⟨ck, ch, hcks, hval, _, hrck, hslot⟩ | ⟨ids, _, _, hslot⟩
        · have hinv := multiHComCheckIds_inj ht0
            (of_decide_eq_true ((Bool.and_eq_true _ _).mp hval).2) (hsl.trans hslot)
          have hckEq : vk.check = ck := by
            rcases vk with ⟨_, ⟨_, _, _, _⟩⟩
            rcases ck with ⟨_, _, _, _⟩
            simp_all
          exact hrck.symm.trans (hckEq ▸ hrespMono vk.check z0 hz0)
        · exact absurd (hsl.trans hslot)
            (multiHComCheckIds_ne_map_dataSlot vk.check.challenger ht0 ch0 ids)
      · exact hop
    corruptBitWitness := fun s0 hs0 id0 b0 hb0 => by
      simpa only [hp] using hInv.corruptBitWitness s0 hs0 id0 b0 hb0
    corruptComMatch := fun s0 hs0 id0 r hr hc => by
      simpa only [hp] using hInv.corruptComMatch s0 hs0 id0 r hr hc
    noBadEquiv := noBadEquiv_congr_corrupt (s₁ := s) (s₂ := s') (c := c) rfl
      (fun e r h => (hcor e r h).symm) hInv.noBadEquiv }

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
      · have hneC : ∀ {ck' : CheckKey n}, ck'.sender ∉ C → ck' ≠ ck := fun hs' h => hs' (h ▸ hs)
        exact closeTo_step_outer_pubUpd cap κ C (.respondCheck ck zCorrupt)
          (r := .pubBit (some zCorrupt)) (p' := s.pub.setResponse ck zCorrupt) rfl
          (fun ck' hs' => by simp [MultiHComPubState.setResponse, hneC hs'])
          (fun ω => by simp [multiHComRealNetStep, mkRealMultiHCom, hcond, hch, hs])
          (by simp [multiHComIdealNetStep, hcond, hch, hs])
          { hInv with
            respHon := fun ck' z' hs' hr => hInv.respHon ck' z' hs'
              (by simpa [MultiHComPubState.setResponse, hneC hs'] using hr)
            honBits := fun e r hr sl => (hInv.honBits e r hr sl).trans
              (realBits_isSome_congr_meta (s₁ := { s with pub := s.pub.setResponse ck zCorrupt })
                (s₂ := s) rfl rfl _ _).symm
            honOpened := fun e r hr slots v hv =>
              (hInv.honOpened e r hr slots v hv).imp (fun ⟨c0, ch0, h1, h2, h3, h4, h5⟩ =>
                ⟨c0, ch0, h1, h2, h3,
                  by simpa [MultiHComPubState.setResponse, hneC (h1.symm ▸ hr)] using h4, h5⟩) id
            verCheckInv := fun vk hv hne hve =>
              let ⟨hv', ch0, z0, hch0, hz0, hne', hop⟩ := hInv.verCheckInv vk hv hne hve
              ⟨hv', ch0, z0, hch0, by simpa [MultiHComPubState.setResponse,
                show vk.check ≠ ck from fun h => absurd (h ▸ hz0) (by simp [hresp])] using hz0,
                hne', hop⟩ } hk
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
            simp only [multiHComRealNetStep, mkRealMultiHCom, hcond, hch, hs, ↓reduceIte,
              mkRealParty, hdc, hmc, Bool.and_self, hb, Option.getD_some, hmb0]
            refine congrArg PMF.pure (Prod.ext rfl (mkRealMultiHCom_eq rfl
              (fun j hj => by simp [mkRealParty, hj])
              (fun j hj => mkRealParty_congr_maskBit (s₁ := s) (s₂ := sNext z)
                (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
                (fun _ _ _ => (hmbX _).symm) hj)
              (mkRealHm_applySender_openLin (s1 := { s with pub := s.pub.setResponse ck z }) hs ω
                (by cases ch <;> simp [multiHComCheckIds,
                  realBits_maskSlot _ _ _ _ _ _ _ _ ht, realBits_dataSlot, hdc, hmc, hb])
                (by cases ch <;> simp [multiHComCheckIds, xorBits,
                  realBits_maskSlot _ _ _ _ _ _ _ _ ht, realBits_dataSlot, hdc, hmc, hb, hmb0])
                (fun _ _ sl => realBits_congr (s₁ := sNext z) (s₂ := s)
                  (fun _ => rfl) (fun _ _ _ => rfl) rfl (fun _ _ _ => hmbX _) sl))))
          rw [show (multiHComKernel κ (cap κ) C (s, sF)).bind (fun t => (Machine.closeEval
                (((corruptRouter C (multiHComProtocol n cap κ C)).handle
                  (.inr (.inr (.outer (.respondCheck ck zCorrupt))))).run t)).bind k₁) =
              unifBool.eval.bind fun z => (multiHComKernel κ (cap κ) C (sNext z, sF)).bind fun t =>
                k₁ (.inr (.inl (.pubBit (some z))), t) by
            have h1 : ∀ ω, (Machine.closeEval (((corruptRouter C
                  (multiHComProtocol n cap κ C)).handle
                  (.inr (.inr (.outer (.respondCheck ck zCorrupt))))).run
                  (mkRealMultiHCom κ (cap κ) C ω (s, sF)))).bind k₁ =
                k₁ (.inr (.inl (.pubBit (some (ω idx ^^ (ch && b))))),
                  mkRealMultiHCom κ (cap κ) C ω (sNext (ω idx ^^ (ch && b)), sF)) := fun ω => by
              rw [show Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
                    (.inr (.inr (.outer (.respondCheck ck zCorrupt))))).run
                    (mkRealMultiHCom κ (cap κ) C ω (s, sF))) =
                  (multiHComRealNetStep κ (cap κ) C (.respondCheck ck zCorrupt)
                    (mkRealMultiHCom κ (cap κ) C ω (s, sF)).1
                    (mkRealMultiHCom κ (cap κ) C ω (s, sF)).2).map (fun p => (.inr (.inl p.1), p.2))
                from closeEval_multiHComReal_net .., hstep ω]
              uc_norm!
            simp only [multiHComKernel, PMF.bind_map, Function.comp_def, h1, eval_unifBool]
            exact (StateLens.funUpdate idx).uniform_expose (fun ω => ω idx ^^ (ch && b))
              (fun _ => Function.Involutive.bijective fun a => by
                cases a <;> cases (ch && b) <;> simp [StateLens.funUpdate])
              (fun z ω =>
                k₁ (.inr (.inl (.pubBit (some z))), mkRealMultiHCom κ (cap κ) C ω (sNext z, sF)))
              (fun z ω r => congrArg (fun t => k₁ (.inr (.inl (.pubBit (some z))), t))
                (mkRealMultiHCom_congr_maskBit (s₁ := sNext z) (s₂ := sNext z) rfl
                  (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
                  fun ck' _ =>
                    realMaskBit_setResponse_indep κ (cap κ) s sF ck hid ht ch z hch _ ω r ck')),
            show (Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
                (multiHComSim n cap) κ C).handle
                (.inr (.inr (.outer (.respondCheck ck zCorrupt))))).run (s, sF))).bind k₂ =
              unifBool.eval.bind fun z => k₂ (.inr (.inl (.pubBit (some z))), (sNext z, sF)) by
            uc_norm! [closeEval_multiHComIdeal_net, multiHComIdealNetStep, hcond, hch, hs, hready,
              ↓reduceIte, eval_unifBool, sNext, ids]]
          refine CloseTo.bind_right unifBool.eval fun z _ => ?_
          rw [totalBudget_congr_corrupt (s₁ := s) (s₂ := sNext z) rfl fun e r h =>
            (setOpenedAllPeers_bank_of_ne ck.sender ids z s.hm e r (fun ho => hs (ho ▸ h))).symm]
          exact hk (.inr (.inl (.pubBit (some z)))) (sNext z, sF)
            (inv_setOpenedAllPeers hInv hs (Function.update s.pub.response ck (some z)) s.openSent
              (fun ck' z' h' => by grind [Function.update_apply]) (fun _ _ _ h => h)
              (fun ck' z' hs' hr => by grind [Function.update_apply, hInv.respHon])
              hInv.openSent (Or.inl ⟨ck, ch, rfl, hval, hch, by simp, rfl⟩))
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
  have hbk : ∀ j, sF'.bank j =
      if j = sender then { sF.bank sender with aborted := true } else sF.bank j := fun j => by
    by_cases hj : j = sender <;> simp [sF', MultiHComState.stepBackdoor, hj]
  have hbits : ∀ j, (sF'.bank j).bits = (sF.bank j).bits := fun j => by grind
  have hop : ∀ j, (sF'.bank j).opened = (sF.bank j).opened := fun j => by grind
  have hcd : ∀ j, (sF'.bank j).comDelivered = (sF.bank j).comDelivered := fun j => by grind
  have hod : ∀ j, (sF'.bank j).openDelivered = (sF.bank j).openDelivered := fun j => by grind
  have hInv' : MultiHComInv κ (cap κ) C s' sF' :=
    { hInv with
      capF := fun j => by grind [hInv.capF]
      idealComDel := fun j r id hc => hbits j ▸ hInv.idealComDel j r id (hcd j ▸ hc)
      idealOpen := fun j ids v hv =>
        have h0 := hInv.idealOpen j ids v (hop j ▸ hv)
        ⟨by simpa [MultiHComBank.allCommitted, hbits] using h0.1, hbits j ▸ h0.2⟩
      idealOpenDel := fun j r ids ho => hop j ▸ hInv.idealOpenDel j r ids (hod j ▸ ho)
      dataCom := fun j id hj hdc => hbits j ▸ hInv.dataCom j id hj hdc
      openSent := fun j ids hj hos => hop j ▸ hInv.openSent j ids hj hos
      comDelSync := fun r j id hr => by grind [hInv.comDelSync]
      openDelSync := fun r j ids hr => by grind [hInv.openDelSync]
      abortedSync := fun j => by grind [Function.update_apply, hInv.abortedSync]
      honBits := fun e role hrole slot => (hInv.honBits e role hrole slot).trans
        (congrArg Option.isSome (realBits_congr_f_meta κ (cap κ) s hbits _ _ slot)).symm
      honOpened := fun e role hrole slots v hv => by
        simpa [hop] using hInv.honOpened e role hrole slots v hv
      corruptBitWitness := fun j hj id b hb => hInv.corruptBitWitness j hj id b (hbits j ▸ hb)
      corruptComMatch := fun j hj id r hr hc =>
        hbits j ▸ hInv.corruptComMatch j hj id r hr (hcd j ▸ hc) }
  exact closeTo_step_outer_of_det cap κ C (.abort sender) (r := .ack) (s' := s') (sF' := sF')
    (fun ω => by
      dsimp only [multiHComRealNetStep, mkRealMultiHCom]
      dsimp only [sF'] at hop hcd hod
      exact congrArg PMF.pure (Prod.ext rfl (mkRealMultiHCom_eq rfl
        (fun j hj => by simp [setAbortAll, mkRealParty, hj])
        (fun j hj => by
          simp only [setAbortAll, mkRealParty, hj, ↓reduceIte]
          exact MultiHComPartyState.ext (hbits j).symm (funext fun _ => by simp [hop]) rfl rfl
            (funext fun _ => (realMaskBit_congr_f_meta κ (cap κ) s hbits ω _).symm) rfl
            (funext fun _ => by simp [hcd]) (funext fun _ => by simp [hod, hop])
            (funext fun _ => by grind [Function.update_apply]))
        (mkRealHm_congr rfl fun _ _ sl => (realBits_congr_f_meta κ (cap κ) s hbits ω _ sl).symm))))
    rfl hInv' le_rfl hk

end Cslib.Crypto.Protocols.UC
