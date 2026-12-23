/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComKernel
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComNetSteps
import CslibFrontier.Tactic.UpdateSimp

/-!
# Outer-Network Delivery and Opening Steps for `multiHComProtocol`

This module discharges the deterministic outer `MultiHComNetQ` delivery and honest opening steps
for `Machine.closeTo_eval_run_of_kernel` (`deliverCommit`, `execOpen`, and `deliverOpen`). The
adaptive Markov halving step (`sampleChallenge`) and top-level dispatch sit in
`MultiHComChallengeSteps`; top-level UC assembly remains open under `#1212`.

## Main results

* `Cslib.Crypto.Protocols.UC.closeTo_step_multiHCom_outer_deliverCommit`: commitment delivery step
  discharge.
* `Cslib.Crypto.Protocols.UC.closeTo_step_multiHCom_outer_execOpen`: honest opening step
  discharge.
* `Cslib.Crypto.Protocols.UC.closeTo_step_multiHCom_outer_deliverOpen`: opening delivery step
  discharge.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3: simulation-based UC
  security adapted to this library's call-bounded static-corruption port model.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

/-! ### Private shared state-congruence and ideal-update helpers -/

private theorem triple_pair_sync {n : ℕ} {α : Type} [DecidableEq α]
    {r sender r' j : Fin n} {x x' : α}
    (sim : Fin n × Fin n × α → Bool) (bank : Fin n → α × Fin n → Bool)
    (hsync : sim (r', j, x') = bank j (x', r')) :
    Function.update sim (r, sender, x) true (r', j, x') =
      (if j = sender then Function.update (bank sender) (x, r) true else bank j) (x', r') := by
  grind [Function.update_apply]

private theorem mkRealParty_notMem_ext {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (s s' : MultiHComSimState n) (sF sF' : MultiHComState n) (ω : MaskCoins n κ c)
    {j : Fin n} (hj : j ∉ C) (hpub : s'.pub = s.pub) (hdc : s'.dataCommitted = s.dataCommitted)
    (hmc : s'.maskCommitted = s.maskCommitted) (hopenReq : (sF'.bank j).opened = (sF.bank j).opened)
    (hbits : (sF'.bank j).bits = (sF.bank j).bits)
    (hab : ∀ j', (sF'.bank j').aborted = (sF.bank j').aborted)
    {p : MultiHComPartyState n}
    (hos : ∀ ids', p.openSent ids' = s'.openSent (j, ids'))
    (hcd : ∀ j' id', p.comDelivered (j', id') = (sF'.bank j').comDelivered (id', j))
    (hop : ∀ j' ids', p.opened (j', ids') =
      if (sF'.bank j').openDelivered (ids', j) then (sF'.bank j').opened ids' else none)
    (hlb : p.localBit = (mkRealParty κ c C s sF ω j).localBit := by rfl)
    (hor : p.openReq = (mkRealParty κ c C s sF ω j).openReq := by rfl)
    (hdc' : p.dataCommitted = (mkRealParty κ c C s sF ω j).dataCommitted := by rfl)
    (hmc' : p.maskCommitted = (mkRealParty κ c C s sF ω j).maskCommitted := by rfl)
    (hmb' : p.maskBit = (mkRealParty κ c C s sF ω j).maskBit := by rfl)
    (hab' : p.aborted = (mkRealParty κ c C s sF ω j).aborted := by rfl) :
    p = mkRealParty κ c C s' sF' ω j := by
  dsimp only [mkRealParty] at hlb hor hdc' hmc' hmb' hab' ⊢
  rw [ite_eq_right hj] at hlb hor hdc' hmc' hmb' hab' ⊢
  exact MultiHComPartyState.ext (hlb.trans hbits.symm)
    (hor.trans (funext fun _ => by rw [hopenReq]))
    (hdc'.trans (funext fun _ => by rw [hdc]))
    (hmc'.trans (funext fun _ => by rw [hmc]))
    (hmb'.trans (funext fun _ =>
      realMaskBit_congr (by rw [hmc]) (by rw [hpub]) (by rw [hpub]) (congrFun hbits.symm _)))
    (funext hos) (funext fun ⟨j', id'⟩ => hcd j' id') (funext fun ⟨j', ids'⟩ => hop j' ids')
    (hab'.trans (funext fun j' => (hab j').symm))

private theorem mkRealParty_updParty_eq {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    {s s' : MultiHComSimState n} {sF sF' : MultiHComState n} (ω : MaskCoins n κ c)
    {u : Fin n} (hu : u ∉ C) {os' : List ℕ → Bool} {cd' : Fin n × ℕ → Bool}
    {op' : Fin n × List ℕ → Option Bool}
    (hpub : s'.pub = s.pub) (hdc : s'.dataCommitted = s.dataCommitted)
    (hmc : s'.maskCommitted = s.maskCommitted)
    (hopen : ∀ j ∉ C, (sF'.bank j).opened = (sF.bank j).opened)
    (hbits : ∀ j ∉ C, (sF'.bank j).bits = (sF.bank j).bits)
    (hab : ∀ j', (sF'.bank j').aborted = (sF.bank j').aborted)
    (hosSelf : ∀ ids', os' ids' = s'.openSent (u, ids'))
    (hcdSelf : ∀ j' id', cd' (j', id') = (sF'.bank j').comDelivered (id', u))
    (hopSelf : ∀ j' ids', op' (j', ids') =
      if (sF'.bank j').openDelivered (ids', u) then (sF'.bank j').opened ids' else none)
    (hos : ∀ j ∉ C, j ≠ u → ∀ ids', s.openSent (j, ids') = s'.openSent (j, ids'))
    (hcd : ∀ j ∉ C, j ≠ u → ∀ j' id',
      (sF.bank j').comDelivered (id', j) = (sF'.bank j').comDelivered (id', j))
    (hop : ∀ j ∉ C, j ≠ u → ∀ j' ids',
      (if (sF.bank j').openDelivered (ids', j) then (sF.bank j').opened ids' else none) =
      (if (sF'.bank j').openDelivered (ids', j) then (sF'.bank j').opened ids' else none)) :
    ({ party := mkRealParty κ c C s sF ω, pub := s.pub } : MultiHComHybridState n).updParty u
        { mkRealParty κ c C s sF ω u with openSent := os', comDelivered := cd', opened := op' } =
      { party := mkRealParty κ c C s' sF' ω, pub := s'.pub } := by
  refine MultiHComHybridState.ext (funext fun j => ?_) hpub.symm
  by_cases hj : j ∈ C
  · simp [MultiHComHybridState.updParty, show j ≠ u from fun h => hu (h ▸ hj), mkRealParty, hj]
  · by_cases hju : j = u
    · subst hju
      simp only [MultiHComHybridState.updParty, Function.update_self]
      exact mkRealParty_notMem_ext κ c C s s' sF sF' ω hj hpub hdc hmc (hopen j hj) (hbits j hj)
        hab hosSelf hcdSelf hopSelf
    · simp only [MultiHComHybridState.updParty, Function.update_of_ne hju]
      exact mkRealParty_notMem_ext κ c C s s' sF sF' ω hj hpub hdc hmc (hopen j hj) (hbits j hj)
        hab (fun ids' => by simp only [mkRealParty, hj, ↓reduceIte, hos j hj hju ids'])
        (fun j' id' => by simp only [mkRealParty, hj, ↓reduceIte, hcd j hj hju j' id'])
        (fun j' ids' => by simp only [mkRealParty, hj, ↓reduceIte, hop j hj hju j' ids'])

private theorem mkRealMultiHCom_updReceiver_bank {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    {s : MultiHComSimState n} {cd' : Fin n × Fin n × ℕ → Bool}
    {od' : Fin n × Fin n × List ℕ → Bool} {sF sF' : MultiHComState n} (ω : MaskCoins n κ c)
    {r sender : Fin n} (hr : r ∉ C)
    {pcd' : Fin n × ℕ → Bool} {pop' : Fin n × List ℕ → Option Bool}
    {bcd' : ℕ × Fin n → Bool} {bod' : List ℕ × Fin n → Bool}
    (hbank : ∀ j, sF'.bank j = if j = sender then
      { sF.bank sender with comDelivered := bcd', openDelivered := bod' } else sF.bank j)
    (hcdSelf : ∀ j' id', pcd' (j', id') = (sF'.bank j').comDelivered (id', r))
    (hopSelf : ∀ j' ids', pop' (j', ids') =
      if (sF'.bank j').openDelivered (ids', r) then (sF'.bank j').opened ids' else none)
    (hcdOther : ∀ j, j ≠ r → ∀ id', bcd' (id', j) = (sF.bank sender).comDelivered (id', j))
    (hodOther : ∀ j, j ≠ r → ∀ ids', bod' (ids', j) = (sF.bank sender).openDelivered (ids', j)) :
    PMF.pure (MultiHComNetR.ack,
        ({ party := mkRealParty κ c C s sF ω, pub := s.pub } : MultiHComHybridState n).updParty r
          { mkRealParty κ c C s sF ω r with comDelivered := pcd', opened := pop' },
        mkRealHm κ c C s sF ω) =
      PMF.pure (MultiHComNetR.ack, mkRealMultiHCom κ c C ω
        ({ s with comDelivered := cd', openDelivered := od' }, sF')) :=
  congrArg PMF.pure (Prod.ext rfl (Prod.ext (mkRealParty_updParty_eq κ c C ω hr
    rfl rfl rfl (fun j _ => by grind) (fun j _ => by grind) (fun j => by grind)
    (fun _ => by simp [mkRealParty, hr]) hcdSelf hopSelf (fun _ _ _ _ => rfl)
    (fun j _ hjr j' id' => by grind) (fun j _ hjr j' ids' => by grind))
    (mkRealHm_congr rfl fun o _ sl =>
      have hbo : (sF'.bank o).bits = (sF.bank o).bits := by grind
      realBits_congr (fun _ => rfl) (fun _ _ _ => rfl) hbo
        (fun _ _ _ => realMaskBit_congr rfl rfl rfl (congrFun hbo _)) sl).symm))

private theorem mkRealMultiHCom_corrupt_bank_eq {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    {s : MultiHComSimState n} {sF sF' : MultiHComState n} {sender : Fin n} (hs : sender ∈ C)
    {bits' : ℕ → Option Bool} {opened' : List ℕ → Option Bool}
    (hbank : ∀ j, sF'.bank j = if j = sender then
      { sF.bank sender with bits := bits', opened := opened' } else sF.bank j)
    (hop : ∀ ids j, (sF.bank sender).openDelivered (ids, j) = true →
      opened' ids = (sF.bank sender).opened ids)
    (ω : MaskCoins n κ c) :
    mkRealMultiHCom κ c C ω (s, sF') = mkRealMultiHCom κ c C ω (s, sF) := by
  have hne : ∀ j, j ≠ sender → sF'.bank j = sF.bank j := fun j hj => by grind
  have hbo : ∀ o ∉ C, (sF'.bank o).bits = (sF.bank o).bits := fun o ho =>
    congrArg MultiHComBank.bits (hne o fun h => ho (h ▸ hs))
  dsimp only [mkRealMultiHCom]
  refine Prod.ext (MultiHComHybridState.ext (funext fun j => ?_) rfl)
    (mkRealHm_congr rfl fun o ho sl =>
      realBits_congr (fun _ => rfl) (fun _ _ _ => rfl) (hbo o ho)
        (fun _ _ _ => realMaskBit_congr rfl rfl rfl (congrFun (hbo o ho) _)) sl)
  by_cases hj : j ∈ C
  · simp [mkRealParty, hj]
  · exact (mkRealParty_notMem_ext κ c C s s sF sF' ω hj rfl rfl rfl
      (congrArg MultiHComBank.opened (hne j fun h => hj (h ▸ hs))) (hbo j hj)
      (fun j' => by grind) (p := mkRealParty κ c C s sF ω j) (fun _ => by simp [mkRealParty, hj])
      (fun j' id' => by grind [mkRealParty]) (fun j' ids' => by grind [mkRealParty])).symm

private theorem inv_of_corrupt_bank_update {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF sF' : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    {sender : Fin n} (hs : sender ∈ C) {bits' : ℕ → Option Bool} {opened' : List ℕ → Option Bool}
    (hbank : ∀ j, sF'.bank j = if j = sender then
      { sF.bank sender with bits := bits', opened := opened' } else sF.bank j)
    (hidealOpen : ∀ ids v, opened' ids = some v →
      ({ sF.bank sender with bits := bits', opened := opened' } :
        MultiHComBank n).allCommitted ids = true ∧ v = xorBits bits' ids)
    (hidealComDel : ∀ r' id', (sF.bank sender).comDelivered (id', r') = true →
      (bits' id').isSome = true)
    (hidealOpenDel : ∀ r' ids, (sF.bank sender).openDelivered (ids, r') = true →
      (opened' ids).isSome = true)
    (hcbw : ∀ id' b', bits' id' = some b' →
      ∃ r₀ ∉ C, ∃ hne₀ : sender ≠ r₀,
        pairSubBit s.hm sender r₀ hne₀ (multiHComDataSlot n κ id') = some b')
    (hccm : ∀ id' r', r' ∉ C → (sF.bank sender).comDelivered (id', r') = true →
      id' < c ∧ ∃ hne' : sender ≠ r',
        bits' id' = pairSubBit s.hm sender r' hne' (multiHComDataSlot n κ id')) :
    MultiHComInv κ c C s sF' :=
  have hne : ∀ o ∉ C, sF'.bank o = sF.bank o := fun o ho => by grind
  { hInv with
    capF := fun j => by grind [hInv.capF]
    idealOpen := fun j ids v hv => by grind [hInv.idealOpen]
    idealComDel := fun j r' id' hc => by grind [hInv.idealComDel]
    idealOpenDel := fun j r' ids ho => by grind [hInv.idealOpenDel]
    abortedSync := fun j => by grind [hInv.abortedSync]
    comDelSync := fun r' j id' hr' => by grind [hInv.comDelSync]
    openDelSync := fun r' j ids hr' => by grind [hInv.openDelSync]
    dataCom := fun j id' hj hdc => hne j hj ▸ hInv.dataCom j id' hj hdc
    openSent := fun j ids hj hos => hne j hj ▸ hInv.openSent j ids hj hos
    honBits := fun e role hrole slot => by
      have hbo := congrArg MultiHComBank.bits (hne _ hrole)
      rw [realBits_congr (fun _ => rfl) (fun _ _ _ => rfl) hbo
        (fun _ _ _ => realMaskBit_congr rfl rfl rfl (congrFun hbo _)) slot]
      exact hInv.honBits e role hrole slot
    honOpened := fun e role hrole slots v hw => hne _ hrole ▸ hInv.honOpened e role hrole slots v hw
    corruptBitWitness := fun j hj id' b' hb' => by
      rcases eq_or_ne j sender with rfl | hjs
      · exact hcbw id' b' (by simpa [hbank j] using hb')
      · exact hInv.corruptBitWitness j hj id' b' (by simpa [hbank j, hjs] using hb')
    corruptComMatch := fun j hj id' r' hr' hc => by
      rcases eq_or_ne j sender with rfl | hjs
      · simpa [hbank j] using hccm id' r' hr' (by simpa [hbank j] using hc)
      · simpa [hbank j, hjs] using hInv.corruptComMatch j hj id' r' hr'
          (by simpa [hbank j, hjs] using hc) }

private theorem inv_of_backdoor_del_update {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {cd' : Fin n × Fin n × ℕ → Bool}
    {od' : Fin n × Fin n × List ℕ → Bool} {sF sF' : MultiHComState n}
    (hInv : MultiHComInv κ c C s sF) {sender : Fin n}
    {bcd' : ℕ × Fin n → Bool} {bod' : List ℕ × Fin n → Bool}
    (hbank : ∀ j, sF'.bank j = if j = sender then
      { sF.bank sender with comDelivered := bcd', openDelivered := bod' } else sF.bank j)
    (hidealComDel : ∀ r' id', bcd' (id', r') = true → ((sF.bank sender).bits id').isSome = true)
    (hidealOpenDel : ∀ r' ids, bod' (ids, r') = true → ((sF.bank sender).opened ids).isSome = true)
    (hcomDelSync : ∀ r' j id', r' ∉ C → cd' (r', j, id') = (sF'.bank j).comDelivered (id', r'))
    (hopenDelSync : ∀ r' j ids, r' ∉ C → od' (r', j, ids) = (sF'.bank j).openDelivered (ids, r'))
    (hccm : sender ∈ C → ∀ id' r', r' ∉ C → bcd' (id', r') = true →
      id' < c ∧ ∃ hne' : sender ≠ r',
        (sF.bank sender).bits id' = pairSubBit s.hm sender r' hne' (multiHComDataSlot n κ id')) :
    MultiHComInv κ c C { s with comDelivered := cd', openDelivered := od' } sF' :=
  have hbEq : ∀ j, (sF'.bank j).bits = (sF.bank j).bits := fun j => by grind
  have hoEq : ∀ j, (sF'.bank j).opened = (sF.bank j).opened := fun j => by grind
  { hInv with
    capF := fun j => by grind [hInv.capF]
    idealOpen := fun j ids v hv =>
      have h0 := hInv.idealOpen j ids v (hoEq j ▸ hv)
      ⟨by simpa [MultiHComBank.allCommitted, hbEq j] using h0.1, (hbEq j).symm ▸ h0.2⟩
    idealComDel := fun j r' id' hc => by grind [hInv.idealComDel]
    idealOpenDel := fun j r' ids ho => by grind [hInv.idealOpenDel]
    abortedSync := fun j => by grind [hInv.abortedSync]
    comDelSync := hcomDelSync, openDelSync := hopenDelSync
    dataCom := fun j id' hj hdc' => (hbEq j).symm ▸ hInv.dataCom j id' hj hdc'
    openSent := fun j ids hj hos' => (hoEq j).symm ▸ hInv.openSent j ids hj hos'
    honBits := fun e role hrole slot => by
      rw [realBits_congr (fun _ => rfl) (fun _ _ _ => rfl) (hbEq _)
        (fun _ _ _ => realMaskBit_congr rfl rfl rfl (congrFun (hbEq _) _)) slot]
      exact hInv.honBits e role hrole slot
    honOpened := fun e role hrole slots v hw =>
      (hoEq _).symm ▸ hInv.honOpened e role hrole slots v hw
    corruptBitWitness := fun j hj id' b' hb' => hInv.corruptBitWitness j hj id' b' (hbEq j ▸ hb')
    corruptComMatch := fun j hj id' r' hr' hc => by
      rcases eq_or_ne j sender with rfl | hjs
      · simpa [hbEq j] using hccm hj id' r' hr' (by simpa [hbank j] using hc)
      · simpa [hbEq j] using hInv.corruptComMatch j hj id' r' hr'
          (by simpa [hbank j, hjs] using hc) }

/-! ### Commitment delivery step (`deliverCommit`) -/

/-- Step discharge for `.outer (.deliverCommit r sender id)`. -/
theorem closeTo_step_multiHCom_outer_deliverCommit {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (r sender : Fin n) (id : ℕ)
    (s : MultiHComSimState n) (sF : MultiHComState n) (hInv : MultiHComInv κ (cap κ) C s sF)
    (k₁ : MultiHComRealR n × MultiHComRealState n → PMF β)
    (k₂ : MultiHComRealR n × MultiHComIdealState n → PMF β)
    (hk : ∀ r₀ st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r₀, t)) (k₂ (r₀, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inr (.inr (.outer (.deliverCommit r sender id))))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle
          (.inr (.inr (.outer (.deliverCommit r sender id))))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) := by
  let condI := r ∉ C && id < cap κ && !s.aborted sender && !s.comDelivered (r, sender, id) &&
    canDeliverCommit κ s.pub sender id
  have hcondEq : ∀ sF0, MultiHComInv κ (cap κ) C s sF0 → ∀ ω,
      (r ∉ C && r ≠ sender && id < cap κ &&
        !(mkRealParty κ (cap κ) C s sF0 ω r).aborted sender &&
        !(mkRealParty κ (cap κ) C s sF0 ω r).comDelivered (sender, id) &&
        canDeliverCommit κ s.pub sender id) = (decide (r ≠ sender) && condI) := fun sF0 hI0 ω => by
    by_cases hr : r ∈ C
    · simp [condI, hr]
    · simp [condI, mkRealParty, hr, ← hI0.abortedSync sender, ← hI0.comDelSync r sender id hr,
        Bool.and_assoc]
  by_cases hact : r ≠ sender ∧ condI = true
  · rcases hact with ⟨hne, hcondI⟩
    have ⟨⟨⟨⟨hr, hid⟩, hab⟩, hcd⟩, hcan⟩ :
        (((r ∉ C ∧ id < cap κ) ∧ s.aborted sender = false) ∧ s.comDelivered (r, sender, id) = false)
          ∧ canDeliverCommit κ s.pub sender id = true := by
      simpa only [condI, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] using hcondI
    have hall := (canDeliverCommit_eq_true_iff κ s.pub sender id).mp hcan
    have hsome : (pairSubBit s.hm sender r hne.symm (multiHComDataSlot n κ id)).isSome = true :=
      (hInv.ackMaskInv ⟨r, ⟨sender, id, r, 0⟩⟩ hr hne
        (hall r hne r hne 0 (Nat.succ_pos κ)).1).2.choose_spec.1
    obtain ⟨bw, hbw⟩ := Option.isSome_iff_exists.mp hsome
    let s' := { s with comDelivered := Function.update s.comDelivered (r, sender, id) true }
    let sF1 := if sender ∈ C then (sF.stepInput sender (.commit id bw)).2 else sF
    have hstep1 : MultiHComInv κ (cap κ) C s sF1 ∧ ((sF1.bank sender).bits id).isSome = true ∧
        (sender ∈ C → (sF1.bank sender).bits id = some bw) ∧
        ∀ ω, mkRealMultiHCom κ (cap κ) C ω (s, sF1) = mkRealMultiHCom κ (cap κ) C ω (s, sF) := by
      by_cases hs : sender ∈ C
      · have hcap : id < (sF.bank sender).cap := (hInv.capF sender).symm ▸ hid
        cases hcur : (sF.bank sender).bits id with
        | some b₀ =>
          have hsF1 : sF1 = sF := by simp [sF1, hs, MultiHComState.stepInput, hcap, hcur]
          have hbeq : b₀ = bw := by
            obtain ⟨r₀, hr₀, hne₀, hb₀⟩ := hInv.corruptBitWitness sender hs id b₀ hcur
            by_contra hdiff
            have hH : (Finset.univ \ C).Nonempty := ⟨r₀, by simp [hr₀]⟩
            have hh0s : firstHonest C hH ≠ sender := fun he => by
              have hm : firstHonest C hH ∉ C := (Finset.mem_sdiff.mp (Finset.min'_mem _ hH)).2
              exact hm (he.symm ▸ hs)
            have halive : alive κ C s sender id := fun _ t ht ⟨ch, hch, k₁, k₂, hk₁, hk₂, hne₁,
                hne₂, a₁, a₂, r₁, r₂, ha₁, ha₂, hr₁, hr₂, hneq⟩ => by
              have hvalOf : ∀ k (hk : k ∉ C) (hnek : sender ≠ k) a r',
                  pairSubBit s.hm sender k hnek (multiHComDataSlot n κ id) = some a →
                  pairSubBit s.hm sender k hnek
                    (multiHComMaskSlot κ id (firstHonest C hH) t) = some r' →
                  ∃ z, s.pub.response ⟨sender, id, firstHonest C hH, t⟩ = some z ∧
                    z = (r' ^^ (ch && a)) := fun k hk hnek a r' ha hr' => by
                obtain ⟨_, ch', z, hch', hz, _, hop⟩ := hInv.verCheckInv
                  ⟨k, ⟨sender, id, firstHonest C hH, t⟩⟩ hk hnek.symm
                  (hall k hnek.symm (firstHonest C hH) hh0s t ht).2
                rw [Option.some.inj (hch'.symm.trans hch)] at hop
                have hv := (hInv.hmCorruptOpen _ _
                  (by simpa only [pairEmb_findPair_self hnek] using hs) _ _ hop).2
                simp only [pairSubBit] at ha hr'
                exact ⟨z, hz, by cases ch <;> cases a <;> cases r' <;>
                  simpa [multiHComCheckIds, xorBits, ha, hr'] using hv⟩
              obtain ⟨z₁, hz₁, h1⟩ := hvalOf k₁ hk₁ hne₁ a₁ r₁ ha₁ hr₁
              obtain ⟨z₂, hz₂, h2⟩ := hvalOf k₂ hk₂ hne₂ a₂ r₂ ha₂ hr₂
              exact hneq ((Option.some.inj (hz₁.symm.trans hz₂) ▸ h1).symm.trans h2)
            have hkpos := hInv.noBadEquiv sender hs id hid
              ⟨r₀, r, hr₀, hr, hne₀, hne.symm, b₀, bw, hb₀, hbw, hdiff⟩ halive
            simp only [kRem, dite_eq_left hH] at hkpos
            obtain ⟨t, htmem⟩ := Finset.card_pos.mp hkpos
            rw [Finset.mem_filter, Finset.mem_range] at htmem
            obtain ⟨_, _, _, hch, _, _⟩ := hInv.verCheckInv
              ⟨r₀, ⟨sender, id, firstHonest C hH, t⟩⟩ hr₀ hne₀.symm
              (hall r₀ hne₀.symm (firstHonest C hH) hh0s t htmem.1).2
            simp [hch] at htmem
          exact ⟨hsF1 ▸ hInv, by simp [hsF1, hcur], fun _ => by simp [hsF1, hcur, hbeq],
            fun _ => hsF1 ▸ rfl⟩
        | none =>
          have hbank : ∀ j, sF1.bank j = if j = sender then
              { sF.bank sender with bits := Function.update (sF.bank sender).bits id (some bw) }
            else sF.bank j := fun j => by
            simp [sF1, hs, MultiHComState.stepInput, hcap, hcur, Function.update_apply]
          refine ⟨inv_of_corrupt_bank_update hInv hs hbank
              (fun ids v hv =>
                have h0 := hInv.idealOpen sender ids v hv
                have hnb : ((sF.bank sender).bits id).isNone = true := by simp [hcur]
                ⟨allCommitted_update_of_allCommitted h0.1,
                  by simpa [xorBits_update_of_allCommitted (v := bw) h0.1 hnb] using h0.2⟩)
              (fun r' id' hc => by grind [Function.update_apply, hInv.idealComDel])
              (hInv.idealOpenDel sender)
              (fun id' b' hb' => by
                rcases eq_or_ne id' id with rfl | hid'
                · exact ⟨r, hr, hne.symm, (Option.some.inj (by simpa using hb')).symm ▸ hbw⟩
                · exact hInv.corruptBitWitness sender hs id' b' (by simpa [hid'] using hb'))
              (fun id' r' hr' hc =>
                let ⟨hid', hne', hbit'⟩ := hInv.corruptComMatch sender hs id' r' hr' hc
                ⟨hid', hne', (Function.update_of_ne (fun h => by
                  simpa [h, hcur] using hInv.idealComDel sender r' id' hc) _ _).trans hbit'⟩),
            by simp [hbank sender], fun _ => by simp [hbank sender],
            mkRealMultiHCom_corrupt_bank_eq κ (cap κ) C hs hbank (fun _ _ _ => rfl)⟩
      · have hbit : ((sF.bank sender).bits id).isSome = true := by
          have hmem := hInv.honBits (findPair sender r hne.symm) (pairRoleOf sender r)
            (by simpa [pairEmb_findPair_self] using hs) (multiHComDataSlot n κ id)
          simp only [pairSubBit, hmem, pairEmb_findPair_self, realBits_dataSlot] at hsome
          split_ifs at hsome <;> [exact hsome; simp at hsome]
        exact ⟨by simpa [sF1, hs] using hInv, by simpa [sF1, hs] using hbit,
          fun h => absurd h hs, fun _ => by simp [sF1, hs]⟩
    obtain ⟨hInv1, hbit1, hcor1, hmk1⟩ := hstep1
    let sF2 := (sF1.stepBackdoor (.deliverCommit sender id r)).2
    have hbank2 : ∀ j, sF2.bank j = if j = sender then
        { sF1.bank sender with
          comDelivered := Function.update (sF1.bank sender).comDelivered (id, r) true }
      else sF1.bank j := fun j => by
      simp [sF2, MultiHComState.stepBackdoor, hne, (hInv1.abortedSync sender).symm.trans hab,
        hbit1, Function.update_apply]
    have hInv2 : MultiHComInv κ (cap κ) C s' sF2 :=
      inv_of_backdoor_del_update hInv1 hbank2
        (fun r' id' hc => by grind [Function.update_apply, hInv1.idealComDel])
        (hInv1.idealOpenDel sender)
        (fun r' j id' hr' => by
          rw [hbank2 j, apply_ite MultiHComBank.comDelivered]
          exact triple_pair_sync s.comDelivered (fun k => (sF1.bank k).comDelivered)
            (hInv1.comDelSync r' j id' hr'))
        (fun r' j ids hr' => by grind [hInv1.openDelSync])
        (fun hs id' r' hr' hc => by
          rcases eq_or_ne (id', r') (id, r) with hp | hp
          · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
            exact ⟨hid, hne.symm, (hcor1 hs).trans hbw.symm⟩
          · exact hInv1.corruptComMatch sender hs id' r' hr' (by simpa [hp] using hc))
    refine closeTo_step_outer_of_det cap κ C (.deliverCommit r sender id) (r := .ack) (s' := s')
      (sF' := sF2) (fun ω => ?_)
      (by dsimp only [multiHComIdealNetStep]
          rw [dite_eq_left hne, ite_eq_left hcondI]
          by_cases hs : sender ∈ C <;> simp [s', sF2, sF1, hs, hbw])
      hInv2 (le_of_eq (totalBudget_congr_corrupt rfl fun _ _ _ => rfl)) hk
    rw [← hmk1 ω]
    dsimp only [multiHComRealNetStep, mkRealMultiHCom]
    rw [hcondEq sF1 hInv1 ω, ite_eq_left (by simp [hne, hcondI])]
    exact mkRealMultiHCom_updReceiver_bank κ (cap κ) C ω hr (sF' := sF2) hbank2
      (fun j' id' => by
        simp only [mkRealParty, hr, ↓reduceIte, hbank2 j']
        by_cases hj : j' = sender <;> by_cases hi : id' = id <;> simp [hj, hi])
      (fun j' ids' => by grind [mkRealParty])
      (fun j hjr id' => Function.update_of_ne (fun h => hjr (Prod.mk.inj h).2) _ _)
      (fun _ _ _ => rfl)
  · exact closeTo_step_outer_of_det cap κ C (.deliverCommit r sender id) (r := .ack) (s' := s)
      (sF' := sF)
      (fun ω => by
        dsimp only [multiHComRealNetStep, mkRealMultiHCom]
        rw [hcondEq sF hInv ω, ite_eq_right fun h => hact (by simpa using h)])
      (by dsimp only [multiHComIdealNetStep]
          by_cases hne : r ≠ sender
          · rw [dite_eq_left hne, ite_eq_right fun hc => hact ⟨hne, hc⟩]
          · simp [hne])
      hInv le_rfl hk

/-! ### Honest opening execution step (`execOpen`) -/

/-- Step discharge for `.outer (.execOpen sender ids)`. -/
theorem closeTo_step_multiHCom_outer_execOpen {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (sender : Fin n) (ids : List ℕ)
    (s : MultiHComSimState n) (sF : MultiHComState n) (hInv : MultiHComInv κ (cap κ) C s sF)
    (k₁ : MultiHComRealR n × MultiHComRealState n → PMF β)
    (k₂ : MultiHComRealR n × MultiHComIdealState n → PMF β)
    (hk : ∀ r₀ st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r₀, t)) (k₂ (r₀, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inr (.inr (.outer (.execOpen sender ids))))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle
          (.inr (.inr (.outer (.execOpen sender ids))))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) := by
  by_cases hact : sender ∉ C ∧ s.openSent (sender, ids) = false ∧
      ids.all (fun id => s.dataCommitted (sender, id)) = true
  · rcases hact with ⟨hs, hnos, hall⟩
    cases hop : (sF.bank sender).opened ids with
    | none =>
      exact closeTo_step_outer_of_det cap κ C (.execOpen sender ids) (r := .ack) (s' := s)
        (sF' := sF)
        (fun ω => by simp [multiHComRealNetStep, mkRealMultiHCom, mkRealParty, hs, hop])
        (by simp only [multiHComIdealNetStep, MultiHComState.stepBackdoor, hs, hnos, hall, hop,
              Bool.not_false]
            cases (sF.bank sender).aborted <;> rfl) hInv le_rfl hk
    | some v =>
      let mapped := ids.map (multiHComDataSlot n κ)
      let s1 : MultiHComSimState n :=
        { s with openSent := Function.update s.openSent (sender, ids) true }
      let s' : MultiHComSimState n := { s1 with hm := setOpenedAllPeers sender mapped v s.hm }
      have hInv' : MultiHComInv κ (cap κ) C s' sF :=
        inv_setOpenedAllPeers hInv hs s.pub.response
          (Function.update s.openSent (sender, ids) true) (fun _ _ h => h)
          (fun _ _ _ _ => by grind [Function.update_apply]) hInv.respHon
          (fun _ _ _ _ => by grind [Function.update_apply, hInv.openSent])
          (Or.inr ⟨ids, by simp, hop, rfl⟩)
      refine closeTo_step_outer_of_det cap κ C (.execOpen sender ids) (r := .ack) (s' := s')
        (sF' := sF) (fun ω => ?_)
        (by simp [multiHComIdealNetStep, MultiHComState.stepBackdoor, s', s1, mapped, hs, hnos,
          hall, hop])
        hInv' (le_of_eq (totalBudget_congr_corrupt rfl fun e role hrole =>
          setOpenedAllPeers_bank_of_ne sender mapped v s.hm e role fun h => hs (h ▸ hrole))) hk
      obtain ⟨hcom, hxor⟩ := hInv.idealOpen sender ids v hop
      have hcongr : ∀ id ∈ ids,
          realBits κ (cap κ) s sF ω sender (multiHComDataSlot n κ id) = (sF.bank sender).bits id :=
        fun id hid => by rw [realBits_dataSlot, ite_eq_left (List.all_eq_true.mp hall id hid)]
      dsimp only [multiHComRealNetStep, mkRealMultiHCom]
      rw [ite_eq_left (by simp [mkRealParty, hs, hop, hnos, hall])]
      exact congrArg PMF.pure (Prod.ext rfl (Prod.ext (mkRealParty_updParty_eq κ (cap κ) C ω hs
          rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
          (fun _ => by grind [mkRealParty, Function.update_apply])
          (fun _ _ => by simp [mkRealParty, hs]) (fun _ _ => by simp [mkRealParty, hs])
          (fun _ _ _ _ => by grind [Function.update_apply]) (fun _ _ _ _ _ => rfl)
          (fun _ _ _ _ _ => rfl))
        (mkRealHm_applySender_openLin (s1 := s1) hs ω
          (List.all_eq_true.mpr fun sl hsl => by
            rcases List.mem_map.mp hsl with ⟨id, hid, rfl⟩
            exact hcongr id hid ▸ List.all_eq_true.mp hcom id hid)
          (by simpa only [mapped, xorBits, List.foldl_map] using
            (xorBits_congr (b₁ := fun id =>
              realBits κ (cap κ) s sF ω sender (multiHComDataSlot n κ id)) hcongr).trans hxor.symm)
          (fun _ _ _ => rfl))))
  · exact closeTo_step_outer_of_det cap κ C (.execOpen sender ids) (r := .ack) (s' := s)
      (sF' := sF)
      (fun ω => by
        dsimp only [multiHComRealNetStep, mkRealMultiHCom]
        by_cases hs : sender ∈ C
        · simp [hs]
        · rw [ite_eq_right fun h => by
            simp only [mkRealParty, hs, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true'] at h
            exact hact ⟨hs, h.1.2, h.2⟩])
      (by grind [multiHComIdealNetStep]) hInv le_rfl hk

/-! ### Opening delivery step (`deliverOpen`) -/

private theorem eq_some_openedLin_of_extractPairOpened {ids : List ℕ} {res : Option HComOutput}
    {v : Bool} (h : extractPairOpened ids res = some v) : res = some (.openedLin ids v) := by
  rcases res with _ | (_ | ⟨ids', b⟩ | _) <;> simp_all [extractPairOpened]

/-- Step discharge for `.outer (.deliverOpen r sender ids)`. -/
theorem closeTo_step_multiHCom_outer_deliverOpen {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (r sender : Fin n) (ids : List ℕ)
    (s : MultiHComSimState n) (sF : MultiHComState n) (hInv : MultiHComInv κ (cap κ) C s sF)
    (k₁ : MultiHComRealR n × MultiHComRealState n → PMF β)
    (k₂ : MultiHComRealR n × MultiHComIdealState n → PMF β)
    (hk : ∀ r₀ st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r₀, t)) (k₂ (r₀, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inr (.inr (.outer (.deliverOpen r sender ids))))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle
          (.inr (.inr (.outer (.deliverOpen r sender ids))))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) := by
  let condI := r ∉ C && !s.aborted sender && !s.openDelivered (r, sender, ids) &&
    ids.all (fun id => s.comDelivered (r, sender, id))
  have hcondEq : ∀ sF0, MultiHComInv κ (cap κ) C s sF0 → ∀ ω,
      (r ∉ C && !(mkRealParty κ (cap κ) C s sF0 ω r).aborted sender &&
        ((mkRealParty κ (cap κ) C s sF0 ω r).opened (sender, ids)).isNone &&
        ids.all (fun id => (mkRealParty κ (cap κ) C s sF0 ω r).comDelivered (sender, id))) =
        condI := fun sF0 hI0 ω => by
    by_cases hr : r ∈ C
    · simp [condI, hr]
    · have hodEq : ((mkRealParty κ (cap κ) C s sF0 ω r).opened (sender, ids)).isNone =
          !s.openDelivered (r, sender, ids) := by
        simp only [mkRealParty, hr, ↓reduceIte, ← hI0.openDelSync r sender ids hr]
        cases hod0 : s.openDelivered (r, sender, ids)
        · rfl
        · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
            (hI0.idealOpenDel sender r ids ((hI0.openDelSync r sender ids hr).symm.trans hod0))
          simp [hw]
      rw [hodEq]
      simp [condI, mkRealParty, hr, ← hI0.abortedSync sender,
        fun id => (hI0.comDelSync r sender id hr).symm]
  by_cases hact : r ≠ sender ∧ condI = true
  · rcases hact with ⟨hne, hcondI⟩
    have ⟨⟨⟨hr, hab⟩, _⟩, hcom⟩ :
        ((r ∉ C ∧ s.aborted sender = false) ∧ s.openDelivered (r, sender, ids) = false) ∧
          ids.all (fun id => s.comDelivered (r, sender, id)) = true := by
      simpa only [condI, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] using hcondI
    let mapped := ids.map (multiHComDataSlot n κ)
    cases hex : extractPairOpened mapped
        (pairSubQueryReply s.hm r sender hne (.queryOpen mapped)) with
    | none =>
      exact closeTo_step_outer_of_det cap κ C (.deliverOpen r sender ids) (r := .ack) (s' := s)
        (sF' := sF)
        (fun ω => by
          dsimp only [multiHComRealNetStep, mkRealMultiHCom]
          rw [dite_eq_left hne, hcondEq sF hInv ω, ite_eq_left hcondI,
            pairSubQueryReply_mkRealHm, hex])
        (by dsimp only [multiHComIdealNetStep]
            rw [dite_eq_left hne, ite_eq_left hcondI, hex]) hInv le_rfl hk
    | some v =>
      have hop : ((s.hm (findPair sender r hne.symm)).bank (pairRoleOf sender r)).opened
          mapped = some v :=
        pairSubQueryReply_queryOpen_eq hne (eq_some_openedLin_of_extractPairOpened hex)
      let s' := { s with openDelivered := Function.update s.openDelivered (r, sender, ids) true }
      let sF1 := if sender ∈ C then (sF.stepInput sender (.openLin ids)).2 else sF
      have hstep1 : MultiHComInv κ (cap κ) C s sF1 ∧ (sF1.bank sender).opened ids = some v ∧
          ∀ ω, mkRealMultiHCom κ (cap κ) C ω (s, sF1) =
            mkRealMultiHCom κ (cap κ) C ω (s, sF) := by
        by_cases hs : sender ∈ C
        · have hhmOpen := hInv.hmCorruptOpen _ _
            (by simpa [pairEmb_findPair_self] using hs) _ _ hop
          have hdel : ∀ id ∈ ids, (sF.bank sender).comDelivered (id, r) = true := fun id hid =>
            (hInv.comDelSync r sender id hr).symm.trans (List.all_eq_true.mp hcom id hid)
          have hall : (sF.bank sender).allCommitted ids = true :=
            List.all_eq_true.mpr fun id hid => hInv.idealComDel sender r id (hdel id hid)
          have hxor : xorBits (sF.bank sender).bits ids = v := by
            rw [hhmOpen.2]
            simpa only [mapped, xorBits, List.foldl_map] using (xorBits_congr (b₁ := fun id =>
              ((s.hm (findPair sender r hne.symm)).bank (pairRoleOf sender r)).bits
                (multiHComDataSlot n κ id)) fun id hid =>
              (hInv.corruptComMatch sender hs id r hr (hdel id hid)).2.choose_spec.symm).symm
          have hbank : ∀ j, sF1.bank j = if j = sender then
              { sF.bank sender with opened := Function.update (sF.bank sender).opened ids (some v) }
            else sF.bank j := fun j => by
            simp [sF1, hs, MultiHComState.stepInput, hall, hxor, Function.update_apply]
          refine ⟨inv_of_corrupt_bank_update hInv hs hbank
              (fun ids' w hw => by
                rcases eq_or_ne ids' ids with rfl | hids
                · exact ⟨hall, (Option.some.inj (by simpa using hw)).symm.trans hxor.symm⟩
                · exact hInv.idealOpen sender ids' w (by simpa [hids] using hw))
              (hInv.idealComDel sender)
              (fun r' ids' ho => by grind [Function.update_apply, hInv.idealOpenDel])
              (hInv.corruptBitWitness sender hs) (hInv.corruptComMatch sender hs),
            by simp [hbank sender],
            mkRealMultiHCom_corrupt_bank_eq κ (cap κ) C hs hbank fun ids' j ho => by
              rcases eq_or_ne ids' ids with rfl | hids
              · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hInv.idealOpenDel sender j ids' ho)
                simpa [hw] using hxor.symm.trans (hInv.idealOpen sender ids' w hw).2.symm
              · update_simp⟩
        · have hopF : (sF.bank sender).opened ids = some v := by
            rcases hInv.honOpened _ _ (by simpa [pairEmb_findPair_self] using hs) _ _ hop with
                ⟨ck, ch, _, hval, _, _, hbad⟩ | ⟨ids', _, hop', hmap⟩
            · exact absurd hbad.symm (multiHComCheckIds_ne_map_dataSlot ck.challenger
                (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp hval).2) ch ids)
            · rw [pairEmb_findPair_self] at hop'
              rwa [List.map_injective_iff.mpr (fun _ _ => multiHComDataSlot_inj) hmap]
          exact ⟨by simpa [sF1, hs] using hInv, by simpa [sF1, hs] using hopF,
            fun _ => by simp [sF1, hs]⟩
      obtain ⟨hInv1, hop1, hmk1⟩ := hstep1
      let sF2 := (sF1.stepBackdoor (.deliverOpen sender ids r)).2
      have hbank2 : ∀ j, sF2.bank j = if j = sender then
          { sF1.bank sender with
            openDelivered := Function.update (sF1.bank sender).openDelivered (ids, r) true }
        else sF1.bank j := fun j => by
        simp [sF2, MultiHComState.stepBackdoor, hne, (hInv1.abortedSync sender).symm.trans hab,
          hop1, Function.update_apply]
      have hInv2 : MultiHComInv κ (cap κ) C s' sF2 :=
        inv_of_backdoor_del_update hInv1 hbank2 (hInv1.idealComDel sender)
          (fun r' ids' ho => by grind [Function.update_apply, hInv1.idealOpenDel])
          (fun r' j id' hr' => by grind [hInv1.comDelSync])
          (fun r' j ids' hr' => by
            rw [hbank2 j, apply_ite MultiHComBank.openDelivered]
            exact triple_pair_sync s.openDelivered (fun k => (sF1.bank k).openDelivered)
              (hInv1.openDelSync r' j ids' hr'))
          (fun hs => hInv1.corruptComMatch sender hs)
      refine closeTo_step_outer_of_det cap κ C (.deliverOpen r sender ids) (r := .ack) (s' := s')
        (sF' := sF2) (fun ω => ?_)
        (by dsimp only [multiHComIdealNetStep]
            rw [dite_eq_left hne, ite_eq_left hcondI]
            dsimp only [mapped] at hex
            rw [hex]
            by_cases hs : sender ∈ C <;> simp [s', sF2, sF1, hs])
        hInv2 (le_of_eq (totalBudget_congr_corrupt rfl fun _ _ _ => rfl)) hk
      rw [← hmk1 ω]
      dsimp only [multiHComRealNetStep, mkRealMultiHCom]
      rw [dite_eq_left hne, hcondEq sF1 hInv1 ω, ite_eq_left hcondI, pairSubQueryReply_mkRealHm,
        hex]
      exact mkRealMultiHCom_updReceiver_bank κ (cap κ) C ω hr (sF' := sF2) hbank2
        (fun j' id' => by grind [mkRealParty])
        (fun j' ids' => by
          simp only [mkRealParty, hr, ↓reduceIte, hbank2 j']
          by_cases hj : j' = sender <;> by_cases hi : ids' = ids <;> simp [hj, hi, hop1])
        (fun _ _ _ => rfl)
        (fun j hjr ids' => Function.update_of_ne (fun h => hjr (Prod.mk.inj h).2) _ _)
  · exact closeTo_step_outer_of_det cap κ C (.deliverOpen r sender ids) (r := .ack) (s' := s)
      (sF' := sF)
      (fun ω => by
        dsimp only [multiHComRealNetStep, mkRealMultiHCom]
        by_cases hne : r ≠ sender
        · rw [dite_eq_left hne, hcondEq sF hInv ω, ite_eq_right fun h => hact ⟨hne, h⟩]
        · rw [dite_eq_right hne])
      (by dsimp only [multiHComIdealNetStep]
          by_cases hne : r ≠ sender
          · rw [dite_eq_left hne, ite_eq_right fun h => hact ⟨hne, h⟩]
          · rw [dite_eq_right hne]) hInv le_rfl hk

end Cslib.Crypto.Protocols.UC

end
