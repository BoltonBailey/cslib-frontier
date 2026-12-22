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

private theorem bank_update_congr_eq {n : ℕ} {sF sF' : MultiHComState n} {sender : Fin n}
    {b : MultiHComBank n} (hF : ∀ j, sF'.bank j = if j = sender then b else sF.bank j)
    {α : Type*} (f : MultiHComBank n → α) (hf : f b = f (sF.bank sender)) (j : Fin n) :
    f (sF'.bank j) = f (sF.bank j) := by
  rw [hF j]
  split_ifs with hjs
  · subst hjs
    exact hf
  · rfl

private theorem triple_pair_sync {n : ℕ} {α : Type} [DecidableEq α]
    {r sender r' j : Fin n} {x x' : α}
    (sim : Fin n × Fin n × α → Bool) (bank : Fin n → α × Fin n → Bool)
    (hsync : sim (r', j, x') = bank j (x', r')) :
    Function.update sim (r, sender, x) true (r', j, x') =
      (if j = sender then Function.update (bank sender) (x, r) true else bank j) (x', r') := by
  by_cases hjs : j = sender
  · subst hjs
    by_cases hp : (r', x') = (r, x)
    · cases hp
      update_simp
    · have hp1 : (r', j, x') ≠ (r, j, x) :=
        fun h => hp (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2)
      have hp2 : (x', r') ≠ (x, r) := fun h => hp (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      simp only [↓reduceIte]
      update_simp
      exact hsync
  · have hp1 : (r', j, x') ≠ (r, sender, x) := fun h => hjs (Prod.mk.inj (Prod.mk.inj h).2).1
    simp only [hjs, ↓reduceIte]
    update_simp
    exact hsync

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
  refine MultiHComPartyState.ext (hlb.trans hbits.symm)
    (hor.trans (funext fun ids => by rw [hopenReq]))
    (hdc'.trans (funext fun id' => by rw [hdc]))
    (hmc'.trans (funext fun ⟨id', k', t'⟩ => by rw [hmc]))
    (hmb'.trans (funext fun ⟨id', k', t'⟩ =>
      realMaskBit_congr (by rw [hmc]) (by rw [hpub]) (by rw [hpub]) (congrFun hbits.symm _)))
    (funext hos) (funext fun ⟨j', id'⟩ => hcd j' id') (funext fun ⟨j', ids'⟩ => hop j' ids')
    (hab'.trans (funext fun j' => (hab j').symm))

private theorem mkRealParty_updParty_eq {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    {s s' : MultiHComSimState n} {sF sF' : MultiHComState n} (ω : MaskCoins n κ c)
    {u : Fin n} (hu : u ∉ C) (p' : MultiHComPartyState n)
    (hpub : s'.pub = s.pub) (hdc : s'.dataCommitted = s.dataCommitted)
    (hmc : s'.maskCommitted = s.maskCommitted)
    (hopen : ∀ j ∉ C, (sF'.bank j).opened = (sF.bank j).opened)
    (hbits : ∀ j ∉ C, (sF'.bank j).bits = (sF.bank j).bits)
    (hab : ∀ j', (sF'.bank j').aborted = (sF.bank j').aborted)
    (hosSelf : ∀ ids', p'.openSent ids' = s'.openSent (u, ids'))
    (hcdSelf : ∀ j' id', p'.comDelivered (j', id') = (sF'.bank j').comDelivered (id', u))
    (hopSelf : ∀ j' ids', p'.opened (j', ids') =
      if (sF'.bank j').openDelivered (ids', u) then (sF'.bank j').opened ids' else none)
    (hos : ∀ j ∉ C, j ≠ u → ∀ ids', s.openSent (j, ids') = s'.openSent (j, ids'))
    (hcd : ∀ j ∉ C, j ≠ u → ∀ j' id',
      (sF.bank j').comDelivered (id', j) = (sF'.bank j').comDelivered (id', j))
    (hop : ∀ j ∉ C, j ≠ u → ∀ j' ids',
      (if (sF.bank j').openDelivered (ids', j) then (sF.bank j').opened ids' else none) =
      (if (sF'.bank j').openDelivered (ids', j) then (sF'.bank j').opened ids' else none))
    (hlb : p'.localBit = (mkRealParty κ c C s sF ω u).localBit := by rfl)
    (hor : p'.openReq = (mkRealParty κ c C s sF ω u).openReq := by rfl)
    (hdc' : p'.dataCommitted = (mkRealParty κ c C s sF ω u).dataCommitted := by rfl)
    (hmc' : p'.maskCommitted = (mkRealParty κ c C s sF ω u).maskCommitted := by rfl)
    (hmb' : p'.maskBit = (mkRealParty κ c C s sF ω u).maskBit := by rfl)
    (hab' : p'.aborted = (mkRealParty κ c C s sF ω u).aborted := by rfl) :
    ({ party := mkRealParty κ c C s sF ω, pub := s.pub } : MultiHComHybridState n).updParty u p' =
      { party := mkRealParty κ c C s' sF' ω, pub := s'.pub } := by
  refine MultiHComHybridState.ext (funext fun j => ?_) hpub.symm
  by_cases hj : j ∈ C
  · have hju : j ≠ u := fun h => hu (h ▸ hj)
    simp [MultiHComHybridState.updParty, Function.update_of_ne hju, mkRealParty, hj]
  · by_cases hju : j = u
    · subst hju
      simp only [MultiHComHybridState.updParty, Function.update_self]
      exact mkRealParty_notMem_ext κ c C s s' sF sF' ω hj hpub hdc hmc (hopen j hj) (hbits j hj)
        hab hosSelf hcdSelf hopSelf hlb hor hdc' hmc' hmb' hab'
    · simp only [MultiHComHybridState.updParty, Function.update_of_ne hju]
      exact mkRealParty_notMem_ext κ c C s s' sF sF' ω hj hpub hdc hmc (hopen j hj) (hbits j hj)
        hab (fun ids' => by simp only [mkRealParty, hj, ↓reduceIte, hos j hj hju ids'])
        (fun j' id' => by simp only [mkRealParty, hj, ↓reduceIte, hcd j hj hju j' id'])
        (fun j' ids' => by simp only [mkRealParty, hj, ↓reduceIte, hop j hj hju j' ids'])

private theorem mkRealMultiHCom_updReceiver_bank {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    {s s' : MultiHComSimState n} {sF sF' : MultiHComState n} (ω : MaskCoins n κ c)
    {r sender : Fin n} (hr : r ∉ C) (p' : MultiHComPartyState n) {b : MultiHComBank n}
    (hpub : s'.pub = s.pub) (hdc : s'.dataCommitted = s.dataCommitted)
    (hmc : s'.maskCommitted = s.maskCommitted) (hos : s'.openSent = s.openSent)
    (hhm : s'.hm = s.hm)
    (hbank : ∀ j, sF'.bank j = if j = sender then b else sF.bank j)
    (hbits : b.bits = (sF.bank sender).bits) (hopen : b.opened = (sF.bank sender).opened)
    (hab : b.aborted = (sF.bank sender).aborted)
    (hcdSelf : ∀ j' id', p'.comDelivered (j', id') = (sF'.bank j').comDelivered (id', r))
    (hopSelf : ∀ j' ids', p'.opened (j', ids') =
      if (sF'.bank j').openDelivered (ids', r) then (sF'.bank j').opened ids' else none)
    (hcdOther : ∀ j, j ≠ r → ∀ id',
      b.comDelivered (id', j) = (sF.bank sender).comDelivered (id', j))
    (hodOther : ∀ j, j ≠ r → ∀ ids',
      b.openDelivered (ids', j) = (sF.bank sender).openDelivered (ids', j))
    (hlb : p'.localBit = (mkRealParty κ c C s sF ω r).localBit := by rfl)
    (hor : p'.openReq = (mkRealParty κ c C s sF ω r).openReq := by rfl)
    (hdc' : p'.dataCommitted = (mkRealParty κ c C s sF ω r).dataCommitted := by rfl)
    (hmc' : p'.maskCommitted = (mkRealParty κ c C s sF ω r).maskCommitted := by rfl)
    (hmb' : p'.maskBit = (mkRealParty κ c C s sF ω r).maskBit := by rfl)
    (hos' : p'.openSent = (mkRealParty κ c C s sF ω r).openSent := by rfl)
    (hab' : p'.aborted = (mkRealParty κ c C s sF ω r).aborted := by rfl) :
    PMF.pure (MultiHComNetR.ack,
        ({ party := mkRealParty κ c C s sF ω, pub := s.pub } : MultiHComHybridState n).updParty r
          p', mkRealHm κ c C s sF ω) =
      PMF.pure (MultiHComNetR.ack, mkRealMultiHCom κ c C ω (s', sF')) :=
  congrArg PMF.pure (Prod.ext rfl (Prod.ext (mkRealParty_updParty_eq κ c C ω hr p'
    hpub hdc hmc (fun j _ => bank_update_congr_eq hbank MultiHComBank.opened hopen j)
    (fun j _ => bank_update_congr_eq hbank MultiHComBank.bits hbits j)
    (bank_update_congr_eq hbank MultiHComBank.aborted hab)
    (fun ids' => by
      rw [hos']
      simp only [mkRealParty, hr, ↓reduceIte, hos])
    hcdSelf hopSelf (fun _ _ _ _ => by rw [hos])
    (fun j _ hjr j' id' => by
      rw [hbank j']
      split_ifs with hjs
      · subst hjs
        exact (hcdOther j hjr id').symm
      · rfl)
    (fun j _ hjr j' ids' => by
      rw [bank_update_congr_eq hbank MultiHComBank.opened hopen j', hbank j']
      by_cases hjs : j' = sender
      · subst hjs
        simp only [↓reduceIte, hodOther j hjr ids']
      · simp only [hjs, ↓reduceIte])
    hlb hor hdc' hmc' hmb' hab')
    (mkRealHm_congr hhm fun o _ sl =>
      have hbo := bank_update_congr_eq hbank MultiHComBank.bits hbits o
      realBits_congr (fun _ => by rw [hdc]) (fun _ _ _ => by rw [hmc]) hbo
        (fun _ _ _ => realMaskBit_congr (by rw [hmc]) (by rw [hpub]) (by rw [hpub])
          (congrFun hbo _)) sl).symm))

private theorem mkRealMultiHCom_corrupt_bank_eq {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    {s : MultiHComSimState n} {sF sF' : MultiHComState n} {sender : Fin n} (hs : sender ∈ C)
    {b : MultiHComBank n} (hbank : ∀ j, sF'.bank j = if j = sender then b else sF.bank j)
    (hcd : b.comDelivered = (sF.bank sender).comDelivered)
    (hod : b.openDelivered = (sF.bank sender).openDelivered)
    (hab : b.aborted = (sF.bank sender).aborted)
    (hop : ∀ ids j, (sF.bank sender).openDelivered (ids, j) = true →
      b.opened ids = (sF.bank sender).opened ids)
    (ω : MaskCoins n κ c) :
    mkRealMultiHCom κ c C ω (s, sF') = mkRealMultiHCom κ c C ω (s, sF) := by
  have hne : ∀ j, j ≠ sender → sF'.bank j = sF.bank j := fun j hj => by
    rw [hbank j, ite_eq_right hj]
  have hbo : ∀ o ∉ C, (sF'.bank o).bits = (sF.bank o).bits := fun o ho =>
    congrArg MultiHComBank.bits (hne o fun h => ho (h ▸ hs))
  dsimp only [mkRealMultiHCom]
  refine Prod.ext (MultiHComHybridState.ext (funext fun j => ?_) rfl)
    (mkRealHm_congr rfl fun o ho sl =>
      realBits_congr (fun _ => rfl) (fun _ _ _ => rfl) (hbo o ho)
        (fun _ _ _ => realMaskBit_congr rfl rfl rfl (congrFun (hbo o ho) _)) sl)
  by_cases hj : j ∈ C
  · dsimp only [mkRealParty]
    rw [ite_eq_left hj, ite_eq_left hj]
  · have hjs : j ≠ sender := fun h => hj (h ▸ hs)
    refine (mkRealParty_notMem_ext κ c C s s sF sF' ω hj rfl rfl rfl
      (congrArg MultiHComBank.opened (hne j hjs)) (hbo j hj)
      (bank_update_congr_eq hbank MultiHComBank.aborted hab)
      (p := mkRealParty κ c C s sF ω j)
      (fun _ => by simp only [mkRealParty, hj, ↓reduceIte])
      (fun j' id' => by
        simp only [mkRealParty, hj, ↓reduceIte,
          bank_update_congr_eq hbank MultiHComBank.comDelivered hcd j'])
      (fun j' ids' => by
        simp only [mkRealParty, hj, ↓reduceIte,
          bank_update_congr_eq hbank MultiHComBank.openDelivered hod j']
        by_cases h : j' = sender
        · subst h
          rw [hbank j', ite_eq_left rfl]
          split_ifs with ho
          · exact (hop ids' j ho).symm
          · rfl
        · rw [hne j' h])).symm

private theorem inv_of_corrupt_bank_update {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF sF' : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    {sender : Fin n} (hs : sender ∈ C) {b : MultiHComBank n}
    (hbank : ∀ j, sF'.bank j = if j = sender then b else sF.bank j)
    (hcap : b.cap = (sF.bank sender).cap) (hab : b.aborted = (sF.bank sender).aborted)
    (hcd : b.comDelivered = (sF.bank sender).comDelivered)
    (hod : b.openDelivered = (sF.bank sender).openDelivered)
    (hidealOpen : ∀ ids v, b.opened ids = some v →
      b.allCommitted ids = true ∧ v = xorBits b.bits ids)
    (hidealComDel : ∀ r' id', (sF.bank sender).comDelivered (id', r') = true →
      (b.bits id').isSome = true)
    (hidealOpenDel : ∀ r' ids, (sF.bank sender).openDelivered (ids, r') = true →
      (b.opened ids).isSome = true)
    (hcbw : ∀ id' b', b.bits id' = some b' →
      ∃ r₀ ∉ C, ∃ hne₀ : sender ≠ r₀,
        pairSubBit s.hm sender r₀ hne₀ (multiHComDataSlot n κ id') = some b')
    (hccm : ∀ id' r', r' ∉ C → (sF.bank sender).comDelivered (id', r') = true →
      id' < c ∧ ∃ hne' : sender ≠ r',
        b.bits id' = pairSubBit s.hm sender r' hne' (multiHComDataSlot n κ id')) :
    MultiHComInv κ c C s sF' :=
  have hne : ∀ o ∉ C, sF'.bank o = sF.bank o := fun o ho =>
    (hbank o).trans (ite_eq_right fun (h : o = sender) => ho (h ▸ hs))
  { hInv with
    capF := fun j => (bank_update_congr_eq hbank MultiHComBank.cap hcap j).trans (hInv.capF j)
    idealOpen := fun j ids v hv => by
      rw [hbank j] at hv ⊢
      split_ifs at hv ⊢ with hjs
      · exact hidealOpen ids v hv
      · exact hInv.idealOpen j ids v hv
    idealComDel := fun j r' id' hc => by
      rw [bank_update_congr_eq hbank MultiHComBank.comDelivered hcd j] at hc
      rw [hbank j]
      split_ifs with hjs
      · subst hjs
        exact hidealComDel r' id' hc
      · exact hInv.idealComDel j r' id' hc
    idealOpenDel := fun j r' ids ho => by
      rw [bank_update_congr_eq hbank MultiHComBank.openDelivered hod j] at ho
      rw [hbank j]
      split_ifs with hjs
      · subst hjs
        exact hidealOpenDel r' ids ho
      · exact hInv.idealOpenDel j r' ids ho
    abortedSync := fun j => by
      rw [bank_update_congr_eq hbank MultiHComBank.aborted hab j]
      exact hInv.abortedSync j
    comDelSync := fun r' j id' hr' => by
      rw [bank_update_congr_eq hbank MultiHComBank.comDelivered hcd j]
      exact hInv.comDelSync r' j id' hr'
    openDelSync := fun r' j ids hr' => by
      rw [bank_update_congr_eq hbank MultiHComBank.openDelivered hod j]
      exact hInv.openDelSync r' j ids hr'
    dataCom := fun j id' hj hdc => by
      rw [hne j hj]
      exact hInv.dataCom j id' hj hdc
    openSent := fun j ids hj hos => by
      rw [hne j hj]
      exact hInv.openSent j ids hj hos
    honBits := fun e role hrole slot => by
      have hbo := congrArg MultiHComBank.bits (hne _ hrole)
      rw [realBits_congr (fun _ => rfl) (fun _ _ _ => rfl) hbo
        (fun _ _ _ => realMaskBit_congr rfl rfl rfl (congrFun hbo _)) slot]
      exact hInv.honBits e role hrole slot
    honOpened := fun e role hrole slots v hw => by
      rw [hne _ hrole]
      exact hInv.honOpened e role hrole slots v hw
    corruptBitWitness := fun j hj id' b' hb' => by
      rw [hbank j] at hb'
      split_ifs at hb' with hjs
      · subst hjs
        exact hcbw id' b' hb'
      · exact hInv.corruptBitWitness j hj id' b' hb'
    corruptComMatch := fun j hj id' r' hr' hc => by
      rw [bank_update_congr_eq hbank MultiHComBank.comDelivered hcd j] at hc
      rw [hbank j]
      split_ifs with hjs
      · subst hjs
        exact hccm id' r' hr' hc
      · exact hInv.corruptComMatch j hj id' r' hr' hc }

private theorem inv_of_backdoor_del_update {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s s' : MultiHComSimState n} {sF sF' : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    {sender : Fin n} {b : MultiHComBank n}
    (hpub : s'.pub = s.pub) (hdc : s'.dataCommitted = s.dataCommitted)
    (hmc : s'.maskCommitted = s.maskCommitted) (hos : s'.openSent = s.openSent)
    (habS : s'.aborted = s.aborted) (hhm : s'.hm = s.hm)
    (hbank : ∀ j, sF'.bank j = if j = sender then b else sF.bank j)
    (hcap : b.cap = (sF.bank sender).cap) (hbits : b.bits = (sF.bank sender).bits)
    (hopen : b.opened = (sF.bank sender).opened) (hab : b.aborted = (sF.bank sender).aborted)
    (hidealComDel : ∀ r' id', b.comDelivered (id', r') = true →
      ((sF.bank sender).bits id').isSome = true)
    (hidealOpenDel : ∀ r' ids, b.openDelivered (ids, r') = true →
      ((sF.bank sender).opened ids).isSome = true)
    (hcomDelSync : ∀ r' j id', r' ∉ C →
      s'.comDelivered (r', j, id') = (sF'.bank j).comDelivered (id', r'))
    (hopenDelSync : ∀ r' j ids, r' ∉ C →
      s'.openDelivered (r', j, ids) = (sF'.bank j).openDelivered (ids, r'))
    (hccm : sender ∈ C → ∀ id' r', r' ∉ C → b.comDelivered (id', r') = true →
      id' < c ∧ ∃ hne' : sender ≠ r',
        (sF.bank sender).bits id' = pairSubBit s.hm sender r' hne' (multiHComDataSlot n κ id')) :
    MultiHComInv κ c C s' sF' :=
  have hbEq := bank_update_congr_eq hbank MultiHComBank.bits hbits
  have hoEq := bank_update_congr_eq hbank MultiHComBank.opened hopen
  { hInv with
    capF := fun j => (bank_update_congr_eq hbank MultiHComBank.cap hcap j).trans (hInv.capF j)
    capHm := hhm ▸ hInv.capHm
    hmCorruptOpen := hhm ▸ hInv.hmCorruptOpen
    hmComDel := hhm ▸ hInv.hmComDel
    hmOpenDel := hhm ▸ hInv.hmOpenDel
    idealOpen := fun j ids v hv => by
      rw [hoEq j] at hv
      have h0 := hInv.idealOpen j ids v hv
      dsimp only [MultiHComBank.allCommitted] at h0 ⊢
      rw [hbEq j]
      exact h0
    idealComDel := fun j r' id' hc => by
      rw [hbEq j]
      rw [hbank j] at hc
      split_ifs at hc with hjs
      · subst hjs
        exact hidealComDel r' id' hc
      · exact hInv.idealComDel j r' id' hc
    idealOpenDel := fun j r' ids ho => by
      rw [hoEq j]
      rw [hbank j] at ho
      split_ifs at ho with hjs
      · subst hjs
        exact hidealOpenDel r' ids ho
      · exact hInv.idealOpenDel j r' ids ho
    abortedSync := fun j => by
      rw [habS, bank_update_congr_eq hbank MultiHComBank.aborted hab j]
      exact hInv.abortedSync j
    comDelSync := hcomDelSync
    openDelSync := hopenDelSync
    dataCom := fun j id' hj hdc' => by
      rw [hbEq j]
      exact hInv.dataCom j id' hj (hdc ▸ hdc')
    maskCom := hdc ▸ hmc ▸ hInv.maskCom
    respHon := hpub ▸ hdc ▸ hmc ▸ hInv.respHon
    openSent := fun j ids hj hos' => by
      rw [hoEq j, hdc]
      exact hInv.openSent j ids hj (hos ▸ hos')
    honBits := fun e role hrole slot => by
      rw [hhm, realBits_congr (s₁ := s') (s₂ := s) (sF₁ := sF') (sF₂ := sF)
        (fun _ => by rw [hdc]) (fun _ _ _ => by rw [hmc]) (hbEq _)
        (fun _ _ _ => realMaskBit_congr (by rw [hmc]) (by rw [hpub]) (by rw [hpub])
          (congrFun (hbEq _) _)) slot]
      exact hInv.honBits e role hrole slot
    honOpened := fun e role hrole slots v hw => by
      rw [hpub, hos, hoEq _]
      exact hInv.honOpened e role hrole slots v (hhm ▸ hw)
    ackMaskInv := hpub ▸ hhm ▸ hInv.ackMaskInv
    verCheckInv := hpub ▸ hhm ▸ hInv.verCheckInv
    chalAck := hpub ▸ hInv.chalAck
    corruptBitWitness := fun j hj id' b' hb' => by
      rw [hbEq j] at hb'
      rw [hhm]
      exact hInv.corruptBitWitness j hj id' b' hb'
    corruptComMatch := fun j hj id' r' hr' hc => by
      rw [hbEq j, hhm]
      rw [hbank j] at hc
      split_ifs at hc with hjs
      · subst hjs
        exact hccm hj id' r' hr' hc
      · exact hInv.corruptComMatch j hj id' r' hr' hc
    noBadEquiv := noBadEquiv_congr_corrupt (s₁ := s) (s₂ := s') (c := c) (by rw [hpub])
      (fun _ _ _ => by rw [hhm]) hInv.noBadEquiv }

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
            have hH : (Finset.univ \ C).Nonempty :=
              ⟨r₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr₀⟩⟩
            have hh0s : firstHonest C hH ≠ sender :=
              fun he => (show firstHonest C hH ∉ C from
                (Finset.mem_sdiff.mp (Finset.min'_mem _ hH)).2) (he ▸ hs)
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
                dsimp only [pairSubBit] at ha hr'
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
            rw [hch] at htmem
            exact Bool.noConfusion htmem.2
          exact ⟨hsF1 ▸ hInv, by simp [hsF1, hcur], fun _ => by simp [hsF1, hcur, hbeq],
            fun _ => hsF1 ▸ rfl⟩
        | none =>
          have hbank : ∀ j, sF1.bank j = if j = sender then
              { sF.bank sender with bits := Function.update (sF.bank sender).bits id (some bw) }
            else sF.bank j := fun j => by
            simp only [sF1, hs, ↓reduceIte, MultiHComState.stepInput, hcap, hcur,
              Option.isNone_none, decide_true, Bool.and_self, Function.update_apply]
          have hnb : ((sF.bank sender).bits id).isNone = true := by simp [hcur]
          refine ⟨inv_of_corrupt_bank_update hInv hs hbank rfl rfl rfl rfl
              (fun ids v hv => by
                have h0 := hInv.idealOpen sender ids v hv
                exact ⟨allCommitted_update_of_allCommitted h0.1,
                  by simpa [xorBits_update_of_allCommitted (v := bw) h0.1 hnb] using h0.2⟩)
              (fun r' id' hc => by
                by_cases hid' : id' = id
                · simp [hid']
                · update_simp
                  exact hInv.idealComDel sender r' id' hc)
              (hInv.idealOpenDel sender)
              (fun id' b' hb' => by
                by_cases hid' : id' = id
                · subst hid'
                  simp only [Function.update_self, Option.some.injEq] at hb'
                  exact ⟨r, hr, hne.symm, hb' ▸ hbw⟩
                · exact hInv.corruptBitWitness sender hs id' b' (by simpa [hid'] using hb'))
              (fun id' r' hr' hc => by
                obtain ⟨hid', hne', hbit'⟩ := hInv.corruptComMatch sender hs id' r' hr' hc
                have hneid : id' ≠ id := fun h => by
                  have hs0 := hInv.idealComDel sender r' id' hc
                  rw [h, hcur] at hs0
                  cases hs0
                exact ⟨hid', hne', by
                  update_simp
                  exact hbit'⟩),
            by simp [hbank sender], fun _ => by simp [hbank sender],
            mkRealMultiHCom_corrupt_bank_eq κ (cap κ) C hs hbank rfl rfl rfl (fun _ _ _ => rfl)⟩
      · have hmem := hInv.honBits (findPair sender r hne.symm) (pairRoleOf sender r)
          (by simpa [pairEmb_findPair_self] using hs) (multiHComDataSlot n κ id)
        dsimp only [pairSubBit] at hsome
        rw [hmem, pairEmb_findPair_self, realBits_dataSlot] at hsome
        have hbit : ((sF.bank sender).bits id).isSome = true := by
          split_ifs at hsome with hdc <;> [exact hsome; simp at hsome]
        exact ⟨by simpa [sF1, hs] using hInv, by simpa [sF1, hs] using hbit,
          fun h => absurd h hs, fun _ => by simp [sF1, hs]⟩
    obtain ⟨hInv1, hbit1, hcor1, hmk1⟩ := hstep1
    let sF2 := (sF1.stepBackdoor (.deliverCommit sender id r)).2
    have hab1 : (sF1.bank sender).aborted = false := (hInv1.abortedSync sender).symm.trans hab
    have hbank2 : ∀ j, sF2.bank j = if j = sender then
        { sF1.bank sender with
          comDelivered := Function.update (sF1.bank sender).comDelivered (id, r) true }
      else sF1.bank j := fun j => by
      dsimp only [sF2, MultiHComState.stepBackdoor]
      rw [ite_eq_left (by simp [hne, hab1, hbit1])]
      exact Function.update_apply _ _ _ _
    have hInv2 : MultiHComInv κ (cap κ) C s' sF2 :=
      inv_of_backdoor_del_update hInv1 rfl rfl rfl rfl rfl rfl hbank2 rfl rfl rfl rfl
        (fun r' id' hc => by
          by_cases hp : (id', r') = (id, r)
          · cases hp
            exact hbit1
          · exact hInv1.idealComDel sender r' id' (by simpa [hp] using hc))
        (hInv1.idealOpenDel sender)
        (fun r' j id' hr' => by
          rw [hbank2 j, apply_ite MultiHComBank.comDelivered]
          exact triple_pair_sync s.comDelivered (fun k => (sF1.bank k).comDelivered)
            (hInv1.comDelSync r' j id' hr'))
        (fun r' j ids hr' => by
          rw [bank_update_congr_eq hbank2 MultiHComBank.openDelivered rfl j]
          exact hInv1.openDelSync r' j ids hr')
        (fun hs id' r' hr' hc => by
          by_cases hp : (id', r') = (id, r)
          · cases hp
            exact ⟨hid, hne.symm, (hcor1 hs).trans hbw.symm⟩
          · exact hInv1.corruptComMatch sender hs id' r' hr' (by simpa [hp] using hc))
    refine closeTo_step_outer_of_det cap κ C (.deliverCommit r sender id)
      (r := .ack) (s' := s') (sF' := sF2) (fun ω => ?_) ?_ hInv2
      (le_of_eq (totalBudget_congr_corrupt rfl fun _ _ _ => rfl)) hk
    · rw [← hmk1 ω]
      dsimp only [multiHComRealNetStep, mkRealMultiHCom]
      rw [hcondEq sF1 hInv1 ω, ite_eq_left (by simp [hne, hcondI])]
      exact mkRealMultiHCom_updReceiver_bank κ (cap κ) C ω hr _ (sF' := sF2) rfl rfl rfl rfl rfl
        hbank2 rfl rfl rfl
        (fun j' id' => by
          simp only [mkRealParty, hr, ↓reduceIte, hbank2 j']
          by_cases hjs : j' = sender <;> simp [hjs, Function.update_apply])
        (fun j' ids' => by
          simp only [mkRealParty, hr, ↓reduceIte,
            bank_update_congr_eq hbank2 MultiHComBank.openDelivered rfl j',
            bank_update_congr_eq hbank2 MultiHComBank.opened rfl j'])
        (fun j hjr id' => Function.update_of_ne (fun h => hjr (Prod.mk.inj h).2) _ _)
        (fun _ _ _ => rfl)
    · dsimp only [multiHComIdealNetStep]
      rw [dite_eq_left hne, ite_eq_left hcondI]
      by_cases hs : sender ∈ C <;> simp [s', sF2, sF1, hs, hbw]
  · refine closeTo_step_outer_of_det cap κ C (.deliverCommit r sender id)
      (r := .ack) (s' := s) (sF' := sF) (fun ω => ?_) ?_ hInv le_rfl hk
    · dsimp only [multiHComRealNetStep, mkRealMultiHCom]
      rw [hcondEq sF hInv ω, ite_eq_right fun h => hact (by simpa using h)]
    · dsimp only [multiHComIdealNetStep]
      by_cases hne : r ≠ sender
      · rw [dite_eq_left hne, ite_eq_right fun h => hact ⟨hne, h⟩]
      · rw [dite_eq_right hne]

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
      refine closeTo_step_outer_of_det cap κ C (.execOpen sender ids)
        (r := .ack) (s' := s) (sF' := sF)
        (fun ω => by
          dsimp only [multiHComRealNetStep, mkRealMultiHCom]
          simp only [mkRealParty, hs, hop, Option.isSome_none, Bool.and_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte])
        (by
          dsimp only [multiHComIdealNetStep, MultiHComState.stepBackdoor]
          simp only [hs, hnos, hall, hop]
          cases (sF.bank sender).aborted <;> rfl) hInv le_rfl hk
    | some v =>
      let mapped := ids.map (multiHComDataSlot n κ)
      let s1 : MultiHComSimState n :=
        { s with openSent := Function.update s.openSent (sender, ids) true }
      let s' : MultiHComSimState n := { s1 with hm := setOpenedAllPeers sender mapped v s.hm }
      have hInv' : MultiHComInv κ (cap κ) C s' sF :=
        inv_setOpenedAllPeers hInv hs s.pub.response
          (Function.update s.openSent (sender, ids) true)
          (fun _ _ h => h)
          (fun j ids' _ hp => by by_cases he : (j, ids') = (sender, ids) <;> simp [he, hp])
          hInv.respHon
          (fun j ids' hj hos => by
            by_cases hp : (j, ids') = (sender, ids)
            · cases hp
              exact ⟨by rw [hop]; rfl, hall⟩
            · exact hInv.openSent j ids' hj (by simpa [hp] using hos))
          (Or.inr ⟨ids, by simp, hop, rfl⟩)
      refine closeTo_step_outer_of_det cap κ C (.execOpen sender ids)
        (r := .ack) (s' := s') (sF' := sF) (fun ω => ?_)
        (by
          dsimp only [multiHComIdealNetStep, MultiHComState.stepBackdoor]
          simp [s', s1, mapped, hs, hnos, hall, hop])
        hInv' (le_of_eq (totalBudget_congr_corrupt rfl fun e role hrole =>
          setOpenedAllPeers_bank_of_ne sender mapped v s.hm e role fun h => hs (h ▸ hrole))) hk
      have hcond : (sender ∉ C && (mkRealParty κ (cap κ) C s sF ω sender).openReq ids &&
          !(mkRealParty κ (cap κ) C s sF ω sender).openSent ids &&
          ids.all (mkRealParty κ (cap κ) C s sF ω sender).dataCommitted) = true := by
        simp [mkRealParty, hs, hop, hnos, hall]
      obtain ⟨hcom, hxor⟩ := hInv.idealOpen sender ids v hop
      have hcongr : ∀ id ∈ ids,
          realBits κ (cap κ) s sF ω sender (multiHComDataSlot n κ id) =
            (sF.bank sender).bits id := fun id hid => by
        rw [realBits_dataSlot, ite_eq_left (List.all_eq_true.mp hall id hid)]
      dsimp only [multiHComRealNetStep, mkRealMultiHCom]
      rw [ite_eq_left hcond]
      exact congrArg PMF.pure (Prod.ext rfl (Prod.ext (mkRealParty_updParty_eq κ (cap κ) C ω hs _
          rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
          (fun ids' => by
            dsimp only [mkRealParty, s', s1]
            rw [ite_eq_right hs]
            by_cases hids : ids' = ids <;> simp [hids])
          (fun _ _ => by simp only [mkRealParty, hs, ↓reduceIte])
          (fun _ _ => by simp only [mkRealParty, hs, ↓reduceIte])
          (fun j _ hjs ids' => by
            dsimp only [s', s1]
            have hp : (j, ids') ≠ (sender, ids) := fun h => hjs (Prod.mk.inj h).1
            update_simp)
          (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl))
        (mkRealHm_applySender_openLin (s1 := s1) hs ω
          (List.all_eq_true.mpr fun sl hsl => by
            rcases List.mem_map.mp hsl with ⟨id, hid, rfl⟩
            rw [hcongr id hid]
            exact List.all_eq_true.mp hcom id hid)
          (by simpa only [mapped, xorBits, List.foldl_map] using
            (xorBits_congr (b₁ := fun id =>
              realBits κ (cap κ) s sF ω sender (multiHComDataSlot n κ id)) hcongr).trans hxor.symm)
          (fun _ _ _ => rfl))))
  · refine closeTo_step_outer_of_det cap κ C (.execOpen sender ids)
      (r := .ack) (s' := s) (sF' := sF) (fun ω => ?_) ?_ hInv le_rfl hk
    · dsimp only [multiHComRealNetStep, mkRealMultiHCom]
      by_cases hs : sender ∈ C
      · simp [hs]
      · rw [ite_eq_right fun h => by
          simp only [mkRealParty, hs, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
            Bool.not_eq_true'] at h
          exact hact ⟨hs, h.1.2, h.2⟩]
    · dsimp only [multiHComIdealNetStep]
      rw [ite_eq_right fun h => by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
        exact hact ⟨h.1.1, h.1.2, h.2⟩]

/-! ### Opening delivery step (`deliverOpen`) -/

private theorem eq_some_openedLin_of_extractPairOpened {ids : List ℕ} {res : Option HComOutput}
    {v : Bool} (h : extractPairOpened ids res = some v) : res = some (.openedLin ids v) := by
  cases res with
  | none => simp [extractPairOpened] at h
  | some out =>
    cases out with
    | openedLin ids' b =>
      simp only [extractPairOpened] at h
      split_ifs at h with hids
      cases h
      rw [hids]
    | committed _ | aborted => simp [extractPairOpened] at h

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
  by_cases hne : r ≠ sender
  · let condI := r ∉ C && !s.aborted sender && !s.openDelivered (r, sender, ids) &&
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
          cases hod0 : s.openDelivered (r, sender, ids) with
          | false => rfl
          | true =>
            obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp
              (hI0.idealOpenDel sender r ids ((hI0.openDelSync r sender ids hr).symm.trans hod0))
            simp [hw]
        rw [hodEq]
        simp only [condI, mkRealParty, hr, ↓reduceIte, ← hI0.abortedSync sender,
          fun id => (hI0.comDelSync r sender id hr).symm]
    by_cases hcondI : condI = true
    · have ⟨⟨⟨hr, hab⟩, _⟩, hcom⟩ :
          ((r ∉ C ∧ s.aborted sender = false) ∧ s.openDelivered (r, sender, ids) = false) ∧
            ids.all (fun id => s.comDelivered (r, sender, id)) = true := by
        simpa only [condI, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] using hcondI
      let mapped := ids.map (multiHComDataSlot n κ)
      cases hex : extractPairOpened mapped
          (pairSubQueryReply s.hm r sender hne (.queryOpen mapped)) with
      | none =>
        refine closeTo_step_outer_of_det cap κ C (.deliverOpen r sender ids)
          (r := .ack) (s' := s) (sF' := sF) (fun ω => by
            dsimp only [multiHComRealNetStep, mkRealMultiHCom]
            rw [dite_eq_left hne, hcondEq sF hInv ω, ite_eq_left hcondI,
              pairSubQueryReply_mkRealHm, hex])
          (by
            dsimp only [multiHComIdealNetStep]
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
                { sF.bank sender with
                  opened := Function.update (sF.bank sender).opened ids (some v) }
              else sF.bank j := fun j => by
              simp only [sF1, hs, ↓reduceIte, MultiHComState.stepInput, hall, hxor,
                Function.update_apply]
            refine ⟨inv_of_corrupt_bank_update hInv hs hbank rfl rfl rfl rfl
                (fun ids' w hw => by
                  by_cases hids : ids' = ids
                  · subst hids
                    exact ⟨hall, Option.some.inj (by simpa using hw) ▸ hxor.symm⟩
                  · exact hInv.idealOpen sender ids' w (by simpa [hids] using hw))
                (hInv.idealComDel sender)
                (fun r' ids' ho => by
                  by_cases hids : ids' = ids
                  · simp [hids]
                  · update_simp
                    exact hInv.idealOpenDel sender r' ids' ho)
                (hInv.corruptBitWitness sender hs) (hInv.corruptComMatch sender hs),
              by simp [hbank sender],
              mkRealMultiHCom_corrupt_bank_eq κ (cap κ) C hs hbank rfl rfl rfl
                (fun ids' j ho => by
                  by_cases hids : ids' = ids
                  · subst hids
                    obtain ⟨w, hw⟩ :=
                      Option.isSome_iff_exists.mp (hInv.idealOpenDel sender j ids' ho)
                    simpa [hw] using hxor.symm.trans (hInv.idealOpen sender ids' w hw).2.symm
                  · update_simp)⟩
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
        have hab1 : (sF1.bank sender).aborted = false := (hInv1.abortedSync sender).symm.trans hab
        have hbank2 : ∀ j, sF2.bank j = if j = sender then
            { sF1.bank sender with
              openDelivered := Function.update (sF1.bank sender).openDelivered (ids, r) true }
          else sF1.bank j := fun j => by
          dsimp only [sF2, MultiHComState.stepBackdoor]
          rw [ite_eq_left (by simp [hne, hab1, hop1])]
          exact Function.update_apply _ _ _ _
        have hInv2 : MultiHComInv κ (cap κ) C s' sF2 :=
          inv_of_backdoor_del_update hInv1 rfl rfl rfl rfl rfl rfl hbank2 rfl rfl rfl rfl
            (hInv1.idealComDel sender)
            (fun r' ids' ho => by
              by_cases hp : (ids', r') = (ids, r)
              · cases hp
                simp [hop1]
              · exact hInv1.idealOpenDel sender r' ids' (by simpa [hp] using ho))
            (fun r' j id' hr' => by
              rw [bank_update_congr_eq hbank2 MultiHComBank.comDelivered rfl j]
              exact hInv1.comDelSync r' j id' hr')
            (fun r' j ids' hr' => by
              rw [hbank2 j, apply_ite MultiHComBank.openDelivered]
              exact triple_pair_sync s.openDelivered (fun k => (sF1.bank k).openDelivered)
                (hInv1.openDelSync r' j ids' hr'))
            (fun hs => hInv1.corruptComMatch sender hs)
        refine closeTo_step_outer_of_det cap κ C (.deliverOpen r sender ids)
          (r := .ack) (s' := s') (sF' := sF2) (fun ω => ?_) ?_ hInv2
          (le_of_eq (totalBudget_congr_corrupt rfl fun _ _ _ => rfl)) hk
        · rw [← hmk1 ω]
          dsimp only [multiHComRealNetStep, mkRealMultiHCom]
          rw [dite_eq_left hne, hcondEq sF1 hInv1 ω, ite_eq_left hcondI,
            pairSubQueryReply_mkRealHm, hex]
          exact mkRealMultiHCom_updReceiver_bank κ (cap κ) C ω hr _ (sF' := sF2) rfl rfl rfl rfl
            rfl hbank2 rfl rfl rfl
            (fun j' id' => by
              simp only [mkRealParty, hr, ↓reduceIte,
                bank_update_congr_eq hbank2 MultiHComBank.comDelivered rfl j'])
            (fun j' ids' => by
              simp only [mkRealParty, hr, ↓reduceIte, hbank2 j']
              by_cases hjs : j' = sender
              · subst hjs
                by_cases hids' : ids' = ids <;> simp [hids', hop1]
              · simp [hjs])
            (fun _ _ _ => rfl)
            (fun j hjr ids' => Function.update_of_ne (fun h => hjr (Prod.mk.inj h).2) _ _)
        · dsimp only [multiHComIdealNetStep]
          rw [dite_eq_left hne, ite_eq_left hcondI]
          dsimp only [mapped] at hex
          rw [hex]
          by_cases hs : sender ∈ C <;> simp [s', sF2, sF1, hs]
    · refine closeTo_step_outer_of_det cap κ C (.deliverOpen r sender ids)
        (r := .ack) (s' := s) (sF' := sF)
        (fun ω => by
          dsimp only [multiHComRealNetStep, mkRealMultiHCom]
          rw [dite_eq_left hne, hcondEq sF hInv ω, ite_eq_right hcondI])
        (by
          dsimp only [multiHComIdealNetStep]
          rw [dite_eq_left hne, ite_eq_right hcondI]) hInv le_rfl hk
  · refine closeTo_step_outer_of_det cap κ C (.deliverOpen r sender ids)
      (r := .ack) (s' := s) (sF' := sF)
      (fun ω => by
        dsimp only [multiHComRealNetStep, mkRealMultiHCom]
        rw [dite_eq_right hne])
      (by
        dsimp only [multiHComIdealNetStep]
        rw [dite_eq_right hne]) hInv le_rfl hk

end Cslib.Crypto.Protocols.UC

end
