/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComKernel
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-!
# Party-Port and Pairwise-Subroutine Step Discharges for `multiHComProtocol`

This module proves the single-step kernel-coupling discharges between `multiHComProtocol n cap`
and `(fMultiHCom n cap, multiHComSim n cap)` under `multiHComKernel` and `MultiHComInv` for
party-port activations (`.inl (i, x)`), adversary-routed party activations (`.inr (.inl (i, x))`),
and direct pairwise `fHCom2` subroutine activations (`.inr (.inr (.sub e subQ))`).

## Main results

* `Cslib.Crypto.Protocols.UC.closeTo_step_of_det`: deterministic single-step kernel coupling
  combinator.
* `Cslib.Crypto.Protocols.UC.realMaskBit_congr_f_meta`,
  `Cslib.Crypto.Protocols.UC.realBits_congr_f_meta`: ideal-bank invariance lemmas for
  `realMaskBit` and `realBits`.
* `Cslib.Crypto.Protocols.UC.closeTo_step_multiHCom_party`: party-port `.inl (i, x)` step
  discharge preserving `MultiHComInv` and `multiHComTotalBudget`.
* `Cslib.Crypto.Protocols.UC.closeTo_step_multiHCom_routedParty`: adversary-routed party
  `.inr (.inl (i, x))` step discharge.
* `Cslib.Crypto.Protocols.UC.stepSender_preserves_bank`: pairwise `HComState.stepSender`
  capacity, bit-monotonicity, and delivery preservation.
* `Cslib.Crypto.Protocols.UC.closeTo_step_multiHCom_subNet`: direct pairwise `fHCom2`
  subroutine `.inr (.inr (.sub e subQ))` step discharge preserving `MultiHComInv` and
  monotonically bounding `multiHComTotalBudget`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

/-! ### Deterministic step combinator and shared bit-table helpers -/

/-- Deterministic single-step kernel coupling combinator for `multiHComKernel`. -/
theorem closeTo_step_of_det {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)} {R β : Type}
    {s : MultiHComSimState n} {sF : MultiHComState n}
    {realStep : MultiHComRealState n → PMF (R × MultiHComRealState n)}
    {idealStep : PMF (R × MultiHComIdealState n)}
    {r : R} {s' : MultiHComSimState n} {sF' : MultiHComState n}
    {k₁ : R × MultiHComRealState n → PMF β} {k₂ : R × MultiHComIdealState n → PMF β}
    (hreal : ∀ ω, realStep (mkRealMultiHCom κ c C ω (s, sF)) =
      PMF.pure (r, mkRealMultiHCom κ c C ω (s', sF')))
    (hideal : idealStep = PMF.pure (r, (s', sF')))
    (hInv' : MultiHComInv κ c C s' sF')
    (hbud : multiHComTotalBudget κ c C (s', sF') ≤ multiHComTotalBudget κ c C (s, sF))
    (hk : ∀ r₀ st'', MultiHComInv κ c C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ c C st'').bind fun t => k₁ (r₀, t)) (k₂ (r₀, st''))
        (multiHComTotalBudget κ c C st'')) :
    CloseTo ((multiHComKernel κ c C (s, sF)).bind fun t => (realStep t).bind k₁)
      (idealStep.bind k₂) (multiHComTotalBudget κ c C (s, sF)) := by
  rw [multiHComKernel, PMF.bind_map, hideal, PMF.pure_bind]
  have heq : ((PMF.uniformOfFintype (MaskCoins n κ c)).bind
      ((fun t => (realStep t).bind k₁) ∘ fun ω => mkRealMultiHCom κ c C ω (s, sF))) =
      (multiHComKernel κ c C (s', sF')).bind fun t => k₁ (r, t) := by
    rw [multiHComKernel, PMF.bind_map]
    congr 1
    funext ω
    dsimp only [Function.comp_apply]
    rw [hreal ω, PMF.pure_bind]
  rw [heq]
  exact (hk r (s', sF') hInv').mono hbud

private theorem honest_dataCommitted_false_of_none {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    {sender : Fin n} (hs : sender ∉ C) {id : ℕ} (hnone : (sF.bank sender).bits id = none) :
    s.dataCommitted (sender, id) = false := by
  by_cases h : s.dataCommitted (sender, id) = true
  · have hsome := (hInv.dataCom sender id hs h).2
    rw [hnone] at hsome
    cases hsome
  · exact Bool.eq_false_iff.mpr h

/-- Ideal-bank invariance of `realMaskBit` under equal `bits` tables. -/
theorem realMaskBit_congr_f_meta {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n)
    {sF₁ sF₂ : MultiHComState n} (hbits : ∀ j, (sF₁.bank j).bits = (sF₂.bank j).bits)
    (ω : MaskCoins n κ c) (ck : CheckKey n) :
    realMaskBit κ c s sF₁ ω ck = realMaskBit κ c s sF₂ ω ck := by
  dsimp only [realMaskBit]
  split_ifs <;> simp [hbits]

/-- Ideal-bank invariance of `realBits` under equal `bits` tables. -/
theorem realBits_congr_f_meta {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n)
    {sF₁ sF₂ : MultiHComState n} (hbits : ∀ j, (sF₁.bank j).bits = (sF₂.bank j).bits)
    (ω : MaskCoins n κ c) (sender : Fin n) (slot : ℕ) :
    realBits κ c s sF₁ ω sender slot = realBits κ c s sF₂ ω sender slot := by
  dsimp only [realBits]
  split_ifs <;> simp [hbits, realMaskBit_congr_f_meta κ c s hbits]

private theorem realMaskBit_update_bits_of_none {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    {i : Fin n} (hi : i ∉ C) {id : ℕ} (hnone : (sF.bank i).bits id = none) (b : Bool)
    (ω : MaskCoins n κ c) (ck : CheckKey n) :
    let bk' := { sF.bank i with bits := Function.update (sF.bank i).bits id (some b) }
    realMaskBit κ c s { bank := Function.update sF.bank i bk' } ω ck =
      realMaskBit κ c s sF ω ck := by
  dsimp only [realMaskBit]
  split_ifs with h
  · cases s.pub.challenge ck <;> cases s.pub.response ck <;> try rfl
    by_cases hsi : ck.sender = i
    · subst hsi
      have hdc := (hInv.maskCom ck hi h.2.2).2
      have hne : ck.id ≠ id := fun heq => by
        rw [heq, honest_dataCommitted_false_of_none hInv hi hnone] at hdc
        cases hdc
      simp [Function.update_self, Function.update_of_ne hne]
    · simp [Function.update_of_ne hsi]
  · rfl

private theorem realBits_update_bits_of_none {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    {i : Fin n} (hi : i ∉ C) {id : ℕ} (hnone : (sF.bank i).bits id = none) (b : Bool)
    (ω : MaskCoins n κ c) (sender : Fin n) (slot : ℕ) :
    let bk' := { sF.bank i with bits := Function.update (sF.bank i).bits id (some b) }
    realBits κ c s { bank := Function.update sF.bank i bk' } ω sender slot =
      realBits κ c s sF ω sender slot := by
  dsimp only [realBits]
  split_ifs with hrem hdc hk hmc
  · by_cases hsi : sender = i
    · subst hsi
      have hne : slot / (n * (κ + 1) + 1) ≠ id := fun heq => by
        rw [heq, honest_dataCommitted_false_of_none hInv hi hnone] at hdc
        cases hdc
      simp [Function.update_self, Function.update_of_ne hne]
    · simp [Function.update_of_ne hsi]
  · rfl
  · exact congrArg some (realMaskBit_update_bits_of_none hInv hi hnone b ω _)
  · rfl
  · rfl

/-! ### Party-port and routed-party steps -/

private theorem inv_party_bank_update {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    {i : Fin n} (hi : i ∉ C) {bk' : MultiHComBank n}
    (hcap : bk'.cap = (sF.bank i).cap)
    (hcomDel : bk'.comDelivered = (sF.bank i).comDelivered)
    (hopDel : bk'.openDelivered = (sF.bank i).openDelivered)
    (hab : bk'.aborted = (sF.bank i).aborted)
    (hidealOpen : ∀ ids v, bk'.opened ids = some v →
      bk'.allCommitted ids = true ∧ v = xorBits bk'.bits ids)
    (hidealComDel : ∀ r id, bk'.comDelivered (id, r) = true → (bk'.bits id).isSome = true)
    (hidealOpenDel : ∀ r ids, bk'.openDelivered (ids, r) = true → (bk'.opened ids).isSome = true)
    (hdataCom : ∀ id, s.dataCommitted (i, id) = true → id < c ∧ (bk'.bits id).isSome = true)
    (hopenSent : ∀ ids, s.openSent (i, ids) = true →
      (bk'.opened ids).isSome = true ∧ ids.all (fun id => s.dataCommitted (i, id)) = true)
    (hhonBits : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∉ C → ∀ slot,
      (((s.hm e).bank role).bits slot).isSome =
        (realBits κ c s { bank := Function.update sF.bank i bk' } (fun _ => false)
          (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role) slot).isSome)
    (hhonOpened : ∀ ids v, s.openSent (i, ids) = true →
      (sF.bank i).opened ids = some v → bk'.opened ids = some v) :
    MultiHComInv κ c C s { bank := Function.update sF.bank i bk' } :=
  { hInv with
    capF := fun j => by by_cases hj : j = i <;> simp [hj, hcap, hInv.capF]
    idealOpen := fun sender ids v hv => by
      by_cases hs : sender = i
      · subst hs
        simpa using hidealOpen ids v (by simpa using hv)
      · simpa [hs] using hInv.idealOpen sender ids v (by simpa [hs] using hv)
    idealComDel := fun sender r id hc => by
      by_cases hs : sender = i
      · subst hs
        simpa using hidealComDel r id (by simpa using hc)
      · simpa [hs] using hInv.idealComDel sender r id (by simpa [hs] using hc)
    idealOpenDel := fun sender r ids ho => by
      by_cases hs : sender = i
      · subst hs
        simpa using hidealOpenDel r ids (by simpa using ho)
      · simpa [hs] using hInv.idealOpenDel sender r ids (by simpa [hs] using ho)
    abortedSync := fun sender => by
      by_cases hs : sender = i
      · subst hs
        simpa [hab] using hInv.abortedSync sender
      · simpa [hs] using hInv.abortedSync sender
    comDelSync := fun r sender id hr => by
      by_cases hs : sender = i
      · subst hs
        simpa [hcomDel] using hInv.comDelSync r sender id hr
      · simpa [hs] using hInv.comDelSync r sender id hr
    openDelSync := fun r sender ids hr => by
      by_cases hs : sender = i
      · subst hs
        simpa [hopDel] using hInv.openDelSync r sender ids hr
      · simpa [hs] using hInv.openDelSync r sender ids hr
    dataCom := fun sender id hs hdc => by
      by_cases hsi : sender = i
      · subst hsi
        simpa using hdataCom id hdc
      · simpa [hsi] using hInv.dataCom sender id hs hdc
    openSent := fun sender ids hs hos => by
      by_cases hsi : sender = i
      · subst hsi
        simpa using hopenSent ids hos
      · simpa [hsi] using hInv.openSent sender ids hs hos
    honBits := hhonBits
    honOpened := fun e role hrole slots v hv => by
      rcases hInv.honOpened e role hrole slots v hv with h1 | ⟨ids, hos, hop, hmap⟩
      · exact Or.inl h1
      · refine Or.inr ⟨ids, hos, ?_, hmap⟩
        by_cases hsi : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = i
        · rw [hsi] at hos hop ⊢
          simpa using hhonOpened ids v hos hop
        · simpa [hsi] using hop
    corruptBitWitness := fun sender hs id b hb =>
      have hne : sender ≠ i := fun h => hi (h ▸ hs)
      hInv.corruptBitWitness sender hs id b (by simpa [hne] using hb)
    corruptComMatch := fun sender hs id r hr hc =>
      have hne : sender ≠ i := fun h => hi (h ▸ hs)
      by simpa [hne] using hInv.corruptComMatch sender hs id r hr (by simpa [hne] using hc) }

private theorem mkRealParty_upd_bank_eq {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF : MultiHComState n} {i : Fin n} (hi : i ∉ C)
    {bk' : MultiHComBank n} (ω : MaskCoins n κ c)
    (hcomDel : bk'.comDelivered = (sF.bank i).comDelivered)
    (hab : bk'.aborted = (sF.bank i).aborted)
    (hmask : ∀ j ∉ C, ∀ id k t,
      realMaskBit κ c s { bank := Function.update sF.bank i bk' } ω ⟨j, id, k, t⟩ =
        realMaskBit κ c s sF ω ⟨j, id, k, t⟩)
    (hop : ∀ (k : Fin n) (x : Fin n × List ℕ),
      (if (({ bank := Function.update sF.bank i bk' } : MultiHComState n).bank x.1).openDelivered
          (x.2, k) then
        (({ bank := Function.update sF.bank i bk' } : MultiHComState n).bank x.1).opened x.2
      else none) =
      (if (sF.bank x.1).openDelivered (x.2, k) then (sF.bank x.1).opened x.2 else none)) :
    mkRealParty κ c C s { bank := Function.update sF.bank i bk' } ω =
      Function.update (mkRealParty κ c C s sF ω) i
        { (mkRealParty κ c C s sF ω i) with
          localBit := bk'.bits
          openReq := fun ids => (bk'.opened ids).isSome } := by
  funext j
  by_cases hj : j = i
  · subst hj
    refine MultiHComPartyState.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · funext x
      simp [mkRealParty, hi]
    · funext x
      simp [mkRealParty, hi]
    · funext x
      simp [mkRealParty, hi]
    · funext x
      simp [mkRealParty, hi]
    · funext x
      simp [mkRealParty, hi, hmask j hi]
    · funext x
      simp [mkRealParty, hi]
    · funext x
      by_cases hx : x.1 = j <;> simp [mkRealParty, hi, hcomDel, hx]
    · funext x
      simpa [mkRealParty, hi] using hop j x
    · funext x
      by_cases hx : x = j <;> simp [mkRealParty, hi, hab, hx]
  · rw [Function.update_of_ne hj]
    by_cases hjC : j ∈ C
    · simp [mkRealParty, hjC]
    · refine MultiHComPartyState.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · funext x
        simp [mkRealParty, hj, hjC]
      · funext x
        simp [mkRealParty, hj, hjC]
      · funext x
        simp [mkRealParty, hj, hjC]
      · funext x
        simp [mkRealParty, hj, hjC]
      · funext x
        simp [mkRealParty, hjC, hmask j hjC]
      · funext x
        simp [mkRealParty, hj, hjC]
      · funext x
        by_cases hx : x.1 = i <;> simp [mkRealParty, hjC, hcomDel, hx]
      · funext x
        simpa [mkRealParty, hjC] using hop j x
      · funext x
        by_cases hx : x = i <;> simp [mkRealParty, hjC, hab, hx]

private theorem mkRealHm_congr_f_bits {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF sF' : MultiHComState n} (ω : MaskCoins n κ c)
    (hbits : ∀ sender slot, realBits κ c s sF' ω sender slot = realBits κ c s sF ω sender slot) :
    mkRealHm κ c C s sF' ω = mkRealHm κ c C s sF ω := by
  funext e
  dsimp only [mkRealHm]
  refine congrArg HCom2State.mk (funext fun role => ?_)
  dsimp only [mkRealBank]
  split_ifs
  · rfl
  · congr 1
    funext slot
    exact hbits _ slot

private theorem closeTo_step_multiHCom_party_commit {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) {i : Fin n} (hi : i ∉ C) (id : ℕ) (b : Bool)
    (s : MultiHComSimState n) (sF : MultiHComState n) (hInv : MultiHComInv κ (cap κ) C s sF)
    (k₁ : Option (MultiHComOutput n) × MultiHComRealState n → PMF β)
    (k₂ : Option (MultiHComOutput n) × MultiHComIdealState n → PMF β)
    (hk : ∀ r st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r, t)) (k₂ (r, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inl (i, .commit id b))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle (.inl (i, .commit id b))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) := by
  by_cases hcond : (id < cap κ && ((sF.bank i).bits id).isNone) = true
  · have hnone : (sF.bank i).bits id = none :=
      Option.isNone_iff_eq_none.mp (Bool.and_eq_true _ _ |>.mp hcond).2
    have hnb : ((sF.bank i).bits id).isNone = true := by simp [hnone]
    let bk' := { sF.bank i with bits := Function.update (sF.bank i).bits id (some b) }
    let sF' : MultiHComState n := { bank := Function.update sF.bank i bk' }
    have hInv' : MultiHComInv κ (cap κ) C s sF' :=
      inv_party_bank_update hInv hi rfl rfl rfl rfl
        (fun ids v hv =>
          have h0 := hInv.idealOpen i ids v hv
          ⟨by simpa [bk', MultiHComBank.allCommitted] using
              allCommitted_update_of_allCommitted h0.1,
           by simpa [bk', xorBits_update_of_allCommitted h0.1 hnb] using h0.2⟩)
        (fun r id' hc => by
          have hsome := hInv.idealComDel i r id' hc
          by_cases hid : id' = id
          · subst hid
            simp [bk']
          · simpa [bk', hid] using hsome)
        (fun r ids ho => hInv.idealOpenDel i r ids ho)
        (fun id' hdc =>
          have h0 := hInv.dataCom i id' hi hdc
          ⟨h0.1, by by_cases hid : id' = id <;> simp [bk', hid, h0.2]⟩)
        (fun ids hos => hInv.openSent i ids hi hos)
        (fun e role hrole slot => by
          rw [hInv.honBits e role hrole slot, realBits_update_bits_of_none hInv hi hnone b])
        (fun _ _ _ hop => hop)
    refine closeTo_step_of_det (r := none) (s' := s) (sF' := sF') (fun ω => ?_) ?_ hInv' le_rfl hk
    · dsimp only [mkRealMultiHCom]
      refine (closeEval_multiHComReal_party cap κ C i (.commit id b) _ _).trans ?_
      rw [ite_eq_right hi]
      dsimp only [MultiHComPartyState.onInput, MultiHComHybridState.updParty]
      have hcondR : (id < cap κ && ((mkRealParty κ (cap κ) C s sF ω i).localBit id).isNone) =
          true := by simpa [mkRealParty, hi] using hcond
      simp only [hcondR, ↓reduceIte]
      have hp := mkRealParty_upd_bank_eq (s := s) (sF := sF) (bk' := bk') hi ω rfl rfl
        (fun j _ id' k t => realMaskBit_update_bits_of_none hInv hi hnone b ω ⟨j, id', k, t⟩)
        (fun _ x => by by_cases hx : x.1 = i <;> simp [bk', hx])
      have hhm := mkRealHm_congr_f_bits (C := C) ω (realBits_update_bits_of_none hInv hi hnone b ω)
      refine congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ hhm.symm))
      refine MultiHComHybridState.ext ?_ rfl
      rw [hp]
      refine congrArg (Function.update (mkRealParty κ (cap κ) C s sF ω) i) ?_
      refine MultiHComPartyState.ext (funext fun x => ?_) (by simp [mkRealParty, hi, bk'])
        rfl rfl rfl rfl rfl rfl rfl
      by_cases hx : x = id <;> simp [mkRealParty, hi, bk', hx]
    · rw [closeEval_multiHComIdeal_party, ite_eq_right hi]
      dsimp only [MultiHComState.stepInput]
      rw [hInv.capF i, ite_eq_left hcond]
      simp [sF', bk', hInv.capF i]
  · refine closeTo_step_of_det (r := none) (s' := s) (sF' := sF) (fun ω => ?_) ?_ hInv le_rfl hk
    · dsimp only [mkRealMultiHCom]
      refine (closeEval_multiHComReal_party cap κ C i (.commit id b) _ _).trans ?_
      rw [ite_eq_right hi]
      dsimp only [MultiHComPartyState.onInput, MultiHComHybridState.updParty]
      have hcondR : (id < cap κ && ((mkRealParty κ (cap κ) C s sF ω i).localBit id).isNone) ≠
          true := by simpa [mkRealParty, hi] using hcond
      rw [ite_eq_right hcondR]
      simp only [Function.update_eq_self]
      rfl
    · rw [closeEval_multiHComIdeal_party, ite_eq_right hi]
      dsimp only [MultiHComState.stepInput]
      rw [hInv.capF i, ite_eq_right hcond]

private theorem closeTo_step_multiHCom_party_openLin {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) {i : Fin n} (hi : i ∉ C) (ids : List ℕ)
    (s : MultiHComSimState n) (sF : MultiHComState n) (hInv : MultiHComInv κ (cap κ) C s sF)
    (k₁ : Option (MultiHComOutput n) × MultiHComRealState n → PMF β)
    (k₂ : Option (MultiHComOutput n) × MultiHComIdealState n → PMF β)
    (hk : ∀ r st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r, t)) (k₂ (r, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inl (i, .openLin ids))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle (.inl (i, .openLin ids))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) := by
  by_cases hcond : (sF.bank i).allCommitted ids = true
  · let v := xorBits (sF.bank i).bits ids
    let bk' := { sF.bank i with opened := Function.update (sF.bank i).opened ids (some v) }
    let sF' : MultiHComState n := { bank := Function.update sF.bank i bk' }
    have hbits : ∀ j, (sF'.bank j).bits = (sF.bank j).bits := fun j => by
      by_cases hj : j = i <;> simp [sF', bk', hj]
    have hInv' : MultiHComInv κ (cap κ) C s sF' :=
      inv_party_bank_update hInv hi rfl rfl rfl rfl
        (fun ids' v' hv' => by
          by_cases hids : ids' = ids
          · subst hids
            simp only [bk', Function.update_self, Option.some.injEq] at hv'
            subst hv'
            exact ⟨by simpa [bk', MultiHComBank.allCommitted] using hcond, by simp [bk', v]⟩
          · have h0 := hInv.idealOpen i ids' v' (by simpa [bk', hids] using hv')
            exact ⟨by simpa [bk', MultiHComBank.allCommitted] using h0.1,
              by simpa [bk'] using h0.2⟩)
        (fun r id' hc => hInv.idealComDel i r id' hc)
        (fun r ids' ho => by
          by_cases hids : ids' = ids
          · subst hids
            simp [bk']
          · simpa [bk', hids] using hInv.idealOpenDel i r ids' ho)
        (fun id' hdc => hInv.dataCom i id' hi hdc)
        (fun ids' hos => by
          have h0 := hInv.openSent i ids' hi hos
          by_cases hids : ids' = ids
          · subst hids
            exact ⟨by simp [bk'], h0.2⟩
          · simpa [bk', hids] using h0)
        (fun e role hrole slot => by
          rw [hInv.honBits e role hrole slot, realBits_congr_f_meta κ (cap κ) s hbits])
        (fun ids' v' _ hop => by
          by_cases hids : ids' = ids
          · subst hids
            have hveq := (hInv.idealOpen i ids' v' hop).2
            simp [bk', v, hveq]
          · simpa [bk', hids] using hop)
    refine closeTo_step_of_det (r := none) (s' := s) (sF' := sF') (fun ω => ?_) ?_ hInv' le_rfl hk
    · dsimp only [mkRealMultiHCom]
      refine (closeEval_multiHComReal_party cap κ C i (.openLin ids) _ _).trans ?_
      rw [ite_eq_right hi]
      dsimp only [MultiHComPartyState.onInput, MultiHComHybridState.updParty]
      have hcondR : ids.all (fun id => ((mkRealParty κ (cap κ) C s sF ω i).localBit id).isSome) =
          true := by simpa [mkRealParty, hi, MultiHComBank.allCommitted] using hcond
      simp only [hcondR, ↓reduceIte]
      have hopEq : ∀ (k : Fin n) (x : Fin n × List ℕ),
          (if (sF'.bank x.1).openDelivered (x.2, k) then (sF'.bank x.1).opened x.2 else none) =
          (if (sF.bank x.1).openDelivered (x.2, k) then (sF.bank x.1).opened x.2 else none) :=
        fun k x => by
        by_cases hxs : x.1 = i
        · by_cases hxi : x.2 = ids
          · by_cases hod : (sF.bank i).openDelivered (ids, k) = true
            · obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp (hInv.idealOpenDel i k ids hod)
              have hv0eq := (hInv.idealOpen i ids v0 hv0).2
              simp [sF', bk', hxs, hxi, hod, hv0, hv0eq, v]
            · simp [sF', bk', hxs, hxi, hod]
          · simp [sF', bk', hxs, hxi]
        · simp [sF', bk', hxs]
      have hp := mkRealParty_upd_bank_eq (s := s) (sF := sF) (bk' := bk') hi ω rfl rfl
        (fun j _ id' k t => realMaskBit_congr_f_meta κ (cap κ) s hbits ω ⟨j, id', k, t⟩) hopEq
      have hhm := mkRealHm_congr_f_bits (C := C) ω (realBits_congr_f_meta κ (cap κ) s hbits ω)
      refine congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ hhm.symm))
      refine MultiHComHybridState.ext ?_ rfl
      rw [hp]
      refine congrArg (Function.update (mkRealParty κ (cap κ) C s sF ω) i) ?_
      refine MultiHComPartyState.ext (by simp [mkRealParty, hi, bk']) (funext fun x => ?_)
        rfl rfl rfl rfl rfl rfl rfl
      by_cases hx : x = ids <;> simp [mkRealParty, hi, bk', hx]
    · rw [closeEval_multiHComIdeal_party, ite_eq_right hi]
      dsimp only [MultiHComState.stepInput]
      rw [ite_eq_left hcond]
  · refine closeTo_step_of_det (r := none) (s' := s) (sF' := sF) (fun ω => ?_) ?_ hInv le_rfl hk
    · dsimp only [mkRealMultiHCom]
      refine (closeEval_multiHComReal_party cap κ C i (.openLin ids) _ _).trans ?_
      rw [ite_eq_right hi]
      dsimp only [MultiHComPartyState.onInput, MultiHComHybridState.updParty]
      have hcondR : ids.all (fun id => ((mkRealParty κ (cap κ) C s sF ω i).localBit id).isSome) ≠
          true := by simpa [mkRealParty, hi, MultiHComBank.allCommitted] using hcond
      rw [ite_eq_right hcondR]
      simp only [Function.update_eq_self]
      rfl
    · rw [closeEval_multiHComIdeal_party, ite_eq_right hi]
      dsimp only [MultiHComState.stepInput]
      rw [ite_eq_right hcond]

/-- Step discharge for a party-port input `.inl (i, x)` under `multiHComKernel`. -/
theorem closeTo_step_multiHCom_party {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (i : Fin n) (x : MultiHComInput n)
    (s : MultiHComSimState n) (sF : MultiHComState n) (hInv : MultiHComInv κ (cap κ) C s sF)
    (k₁ : Option (MultiHComOutput n) × MultiHComRealState n → PMF β)
    (k₂ : Option (MultiHComOutput n) × MultiHComIdealState n → PMF β)
    (hk : ∀ r st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r, t)) (k₂ (r, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inl (i, x))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle (.inl (i, x))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) := by
  by_cases hi : i ∈ C
  · refine closeTo_step_of_det (r := none) (s' := s) (sF' := sF) (fun ω => ?_) ?_ hInv le_rfl hk
    · dsimp only [mkRealMultiHCom]
      refine (closeEval_multiHComReal_party cap κ C i x _ _).trans ?_
      rw [ite_eq_left hi]
    · rw [closeEval_multiHComIdeal_party, ite_eq_left hi]
  · cases x with
    | commit id b => exact closeTo_step_multiHCom_party_commit cap κ C hi id b s sF hInv k₁ k₂ hk
    | openLin ids => exact closeTo_step_multiHCom_party_openLin cap κ C hi ids s sF hInv k₁ k₂ hk
    | queryCommit sender id =>
      refine closeTo_step_of_det (r := (sF.stepInput i (.queryCommit sender id)).1)
        (s' := s) (sF' := sF) (fun ω => ?_) ?_ hInv le_rfl hk
      · dsimp only [mkRealMultiHCom]
        refine (closeEval_multiHComReal_party cap κ C i (.queryCommit sender id) _ _).trans ?_
        rw [ite_eq_right hi]
        dsimp only [MultiHComPartyState.onInput, MultiHComHybridState.updParty]
        refine congrArg PMF.pure (Prod.ext ?_ (Prod.ext ?_ rfl))
        · dsimp only [mkRealParty, MultiHComState.stepInput]
          simp only [hi, ↓reduceIte]
          by_cases hne : i ≠ sender <;> simp [hne]
        · refine MultiHComHybridState.ext ?_ rfl
          by_cases hne : i ≠ sender <;> simp [hne]
      · rw [closeEval_multiHComIdeal_party, ite_eq_right hi]
        have hs2 : (sF.stepInput i (.queryCommit sender id)).2 = sF := by
          dsimp only [MultiHComState.stepInput]
          split_ifs <;> rfl
        dsimp only
        rw [hs2]
    | queryOpen sender ids =>
      refine closeTo_step_of_det (r := (sF.stepInput i (.queryOpen sender ids)).1)
        (s' := s) (sF' := sF) (fun ω => ?_) ?_ hInv le_rfl hk
      · dsimp only [mkRealMultiHCom]
        refine (closeEval_multiHComReal_party cap κ C i (.queryOpen sender ids) _ _).trans ?_
        rw [ite_eq_right hi]
        dsimp only [MultiHComPartyState.onInput, MultiHComHybridState.updParty]
        refine congrArg PMF.pure (Prod.ext ?_ (Prod.ext ?_ rfl))
        · dsimp only [mkRealParty, MultiHComState.stepInput]
          simp only [hi, ↓reduceIte]
          by_cases hne : i ≠ sender
          · by_cases hod : (sF.bank sender).openDelivered (ids, i) = true
            · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hInv.idealOpenDel sender i ids hod)
              simp [hne, hod, hv]
            · simp [hne, hod]
          · simp [hne]
        · refine MultiHComHybridState.ext ?_ rfl
          by_cases hne : i ≠ sender <;> simp [hne]
      · rw [closeEval_multiHComIdeal_party, ite_eq_right hi]
        have hs2 : (sF.stepInput i (.queryOpen sender ids)).2 = sF := by
          dsimp only [MultiHComState.stepInput]
          split_ifs <;> rfl
        dsimp only
        rw [hs2]

/-- Step discharge for an adversary-routed party input `.inr (.inl (i, x))`. -/
theorem closeTo_step_multiHCom_routedParty {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (i : Fin n) (x : MultiHComInput n)
    (s : MultiHComSimState n) (sF : MultiHComState n) (hInv : MultiHComInv κ (cap κ) C s sF)
    (k₁ : MultiHComRealR n × MultiHComRealState n → PMF β)
    (k₂ : MultiHComRealR n × MultiHComIdealState n → PMF β)
    (hk : ∀ r st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r, t)) (k₂ (r, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inr (.inl (i, x)))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle (.inr (.inl (i, x)))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) :=
  closeTo_step_of_det (r := .inl none) (s' := s) (sF' := sF)
    (fun ω => by
      dsimp only [mkRealMultiHCom]
      exact closeEval_multiHComReal_routedParty cap κ C i x _ _)
    (closeEval_multiHComIdeal_routedParty cap κ C i x s sF) hInv le_rfl hk

/-! ### Direct pairwise `fHCom2` subroutine step -/

/-- Committer-side `HComState.stepSender` preserves capacity, bit monotonicity, opening
invariants, and delivery flags. -/
theorem stepSender_preserves_bank (bk : HComState) (x : HComInput) :
    let bk' := (bk.stepSender x).2
    bk'.cap = bk.cap ∧
    (∀ sl b, bk.bits sl = some b → bk'.bits sl = some b) ∧
    ((∀ slots v, bk.opened slots = some v →
        bk.allCommitted slots = true ∧ v = xorBits bk.bits slots) →
      ∀ slots v, bk'.opened slots = some v →
        bk'.allCommitted slots = true ∧ v = xorBits bk'.bits slots) ∧
    ((∀ sl, bk.comDelivered sl = true → (bk.bits sl).isSome = true) →
      ∀ sl, bk'.comDelivered sl = true → (bk'.bits sl).isSome = true) ∧
    ((∀ ids, bk.openDelivered ids = true → (bk.opened ids).isSome = true) →
      ∀ ids, bk'.openDelivered ids = true → (bk'.opened ids).isSome = true) := by
  cases x with
  | queryCommit _ | queryOpen _ => exact ⟨rfl, fun _ _ h => h, id, id, id⟩
  | commit sl b =>
    dsimp only [HComState.stepSender]
    split_ifs with hc
    · have hnb : (bk.bits sl).isNone = true := (Bool.and_eq_true _ _ |>.mp hc).2
      have hmono : ∀ sl' b', bk.bits sl' = some b' →
          Function.update bk.bits sl (some b) sl' = some b' := fun sl' b' hb => by
        have hne : sl' ≠ sl := fun h => by
          subst h
          rw [hb] at hnb
          cases hnb
        rwa [Function.update_of_ne hne]
      refine ⟨rfl, hmono, fun hop slots v hv => ?_, fun hcd sl' hc' => ?_, id⟩
      · have h0 := hop slots v hv
        exact ⟨allCommitted_update_of_allCommitted h0.1,
          by simpa [xorBits_update_of_allCommitted h0.1 hnb] using h0.2⟩
      · obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp (hcd sl' hc')
        dsimp only
        rw [hmono sl' b' hb']
        rfl
    · exact ⟨rfl, fun _ _ h => h, id, id, id⟩
  | openLin ids0 =>
    dsimp only [HComState.stepSender]
    split_ifs with hc
    · refine ⟨rfl, fun _ _ h => h, fun hop slots v hv => ?_, id, fun hod ids' ho' => ?_⟩
      · by_cases hs0 : slots = ids0
        · subst hs0
          simp only [Function.update_self, Option.some.injEq] at hv
          subst hv
          exact ⟨hc, rfl⟩
        · simp only [Function.update_of_ne hs0] at hv
          exact hop slots v hv
      · by_cases hids' : ids' = ids0
        · subst hids'
          simp
        · simpa [hids'] using hod ids' ho'
    · exact ⟨rfl, fun _ _ h => h, id, id, id⟩

private theorem stepBackdoor_preserves_del (bk : HComState) (cmd : HComBackdoor) :
    let bk' := (bk.stepBackdoor cmd).2
    ((∀ sl, bk.comDelivered sl = true → (bk.bits sl).isSome = true) →
      ∀ sl, bk'.comDelivered sl = true → (bk'.bits sl).isSome = true) ∧
    ((∀ ids, bk.openDelivered ids = true → (bk.opened ids).isSome = true) →
      ∀ ids, bk'.openDelivered ids = true → (bk'.opened ids).isSome = true) := by
  cases cmd with
  | queryCommit _ | queryOpen _ | abort => exact ⟨id, id⟩
  | deliverCommit sl =>
    dsimp only [HComState.stepBackdoor]
    split_ifs with hc
    · refine ⟨fun hcd sl' hc' => ?_, id⟩
      by_cases hsl : sl' = sl
      · subst hsl
        exact (Bool.and_eq_true _ _ |>.mp hc).2
      · simp only [Function.update_of_ne hsl] at hc'
        exact hcd sl' hc'
    · exact ⟨id, id⟩
  | deliverOpen ids0 =>
    dsimp only [HComState.stepBackdoor]
    split_ifs with hc
    · refine ⟨id, fun hod ids' ho' => ?_⟩
      by_cases hids : ids' = ids0
      · subst hids
        exact (Bool.and_eq_true _ _ |>.mp hc).2
      · simp only [Function.update_of_ne hids] at ho'
        exact hod ids' ho'
    · exact ⟨id, id⟩

private theorem mkRealHm_update_self {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF : MultiHComState n} (ω : MaskCoins n κ c)
    (e : Fin (pairCount n)) :
    mkRealHm κ c C { s with hm := Function.update s.hm e (s.hm e) } sF ω e =
      mkRealHm κ c C s sF ω e := by
  simp only [Function.update_eq_self]

private theorem mkRealHm_update_role_bank {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF : MultiHComState n} (ω : MaskCoins n κ c)
    (e : Fin (pairCount n)) (role : Fin 2) (bk' : HComState) :
    mkRealHm κ c C
        { s with hm := Function.update s.hm e { bank := Function.update (s.hm e).bank role bk' } }
        sF ω e =
      { bank := Function.update (mkRealHm κ c C s sF ω e).bank role
          (if pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∈ C then bk'
            else { bk' with bits := realBits κ c s sF ω (pairEmb (pair0 e) (pair1 e)
              (pair0_ne_pair1 e) role) }) } := by
  refine congrArg HCom2State.mk (funext fun r' => ?_)
  dsimp only [mkRealHm, mkRealBank]
  by_cases hr' : r' = role
  · subst hr'
    simp only [Function.update_self]
    split_ifs <;> rfl
  · simp only [Function.update_self, Function.update_of_ne hr']
    split_ifs <;> rfl

private theorem stepPairSubRouted_comm_mkReal {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    (e : Fin (pairCount n)) (subQ : RoutedNetQ n HComInput HCom2Backdoor)
    (ω : MaskCoins n κ c) :
    let res := stepPairSubRouted C e subQ (s.hm e)
    stepPairSubRouted C e subQ (mkRealHm κ c C s sF ω e) =
      (res.1, mkRealHm κ c C { s with hm := Function.update s.hm e res.2 } sF ω e) := by
  rcases subQ with ⟨i, x⟩ | ⟨role, cmd⟩
  · by_cases hi : i ∈ C
    · dsimp only [stepPairSubRouted]
      rw [routedPure_inl, routedPure_inl, ite_eq_left hi, ite_eq_left hi]
      cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
      | none => exact Prod.ext rfl (mkRealHm_update_self ω e).symm
      | some role =>
        have hself : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role = i :=
          pairEmb_of_pairIndex_eq_some hpi
        have hC : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∈ C := hself ▸ hi
        cases x with
        | commit _ _ | openLin _ =>
          refine Prod.ext ?_ ?_
          · dsimp only [HCom2State.stepInput, mkRealHm, mkRealBank]
            simp [hself, hi]
          · dsimp only [HCom2State.stepInput]
            rw [mkRealHm_update_role_bank ω e role, ite_eq_left hC]
            simp [mkRealHm, mkRealBank, hself, hi]
        | queryCommit _ | queryOpen _ =>
          refine Prod.ext ?_ (mkRealHm_update_self ω e).symm
          dsimp only [HCom2State.stepInput, HComState.stepReceiver, mkRealHm, mkRealBank]
          split_ifs <;> rfl
    · dsimp only [stepPairSubRouted]
      rw [routedPure_inl, routedPure_inl, ite_eq_right hi, ite_eq_right hi]
      exact Prod.ext rfl (mkRealHm_update_self ω e).symm
  · dsimp only [stepPairSubRouted]
    rw [routedPure_inr, routedPure_inr]
    dsimp only [HCom2State.stepBackdoor]
    rw [mkRealHm_update_role_bank ω e role]
    by_cases ho : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∈ C
    · refine Prod.ext (by simp [mkRealHm, mkRealBank, ho]) ?_
      rw [ite_eq_left ho]
      simp [mkRealHm, mkRealBank, ho]
    · let b₁ := mkRealBank κ c C s sF ω e role
      have hb₁ : b₁ = { (s.hm e).bank role with
          bits := realBits κ c s sF ω (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role) } := by
        dsimp only [b₁, mkRealBank]
        exact ite_eq_right ho
      have hpub : b₁.PubEq ((s.hm e).bank role) :=
        ⟨by rw [hb₁], fun slot => by
          rw [hb₁]
          dsimp only
          rw [realBits_isSome_congr_coins κ c s sF ω (fun _ => false),
            hInv.honBits e role ho slot],
         by rw [hb₁], by rw [hb₁], by rw [hb₁], by rw [hb₁]⟩
      have hst := HComState.PubEq.stepBackdoor hpub cmd
      dsimp only [mkRealHm]
      refine Prod.ext (congrArg Sum.inr hst.1) ?_
      rw [ite_eq_right ho]
      refine congrArg HCom2State.mk (funext fun r' => ?_)
      by_cases hr' : r' = role
      · subst hr'
        simp only [Function.update_self]
        exact HComState.ext hst.2.cap_eq
          (by rw [HComState.stepBackdoor_bits, mkRealBank, ite_eq_right ho])
          hst.2.comDeliv_eq hst.2.opened_eq hst.2.openDeliv_eq hst.2.aborted_eq
      · rw [Function.update_of_ne hr', Function.update_of_ne hr']

private theorem subNet_slotBudget_le {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    {hm' : MultiHComSubState n}
    (hbitsMono : ∀ e' role slot b,
      ((s.hm e').bank role).bits slot = some b → ((hm' e').bank role).bits slot = some b)
    {sender : Fin n} (hs : sender ∈ C) {id : ℕ} (hid : id < c) :
    let s' := { s with hm := hm' }
    (equivocating κ C hm' sender id → alive κ C s' sender id → 0 < kRem κ C s' sender id) ∧
      slotBudget κ C s' sender id ≤ slotBudget κ C s sender id := by
  intro s'
  have haliveAnti : alive κ C s' sender id → alive κ C s sender id := fun ha hH t ht hkill => by
    apply ha hH t ht
    rcases hkill with ⟨ch, hch, j₁, j₂, hj₁, hj₂, h₁, h₂, b₁, b₂, r₁, r₂, hb₁, hb₂, hr₁, hr₂, hd⟩
    exact ⟨ch, hch, j₁, j₂, hj₁, hj₂, h₁, h₂, b₁, b₂, r₁, r₂,
      hbitsMono _ _ _ _ hb₁, hbitsMono _ _ _ _ hb₂,
      hbitsMono _ _ _ _ hr₁, hbitsMono _ _ _ _ hr₂, hd⟩
  have heqMono : equivocating κ C s.hm sender id → equivocating κ C hm' sender id := by
    rintro ⟨j₁, j₂, hj₁, hj₂, h₁, h₂, b₁, b₂, hb₁, hb₂, hd⟩
    exact ⟨j₁, j₂, hj₁, hj₂, h₁, h₂, b₁, b₂, hbitsMono _ _ _ _ hb₁, hbitsMono _ _ _ _ hb₂, hd⟩
  have hkEq : kRem κ C s' sender id = kRem κ C s sender id := rfl
  by_cases heqOld : equivocating κ C s.hm sender id
  · refine ⟨fun _ ha' => hkEq ▸ hInv.noBadEquiv sender hs id hid heqOld (haliveAnti ha'), ?_⟩
    dsimp only [slotBudget]
    by_cases ha' : alive κ C s' sender id
    · rw [ite_eq_right (not_not.mpr ha'), ite_eq_right (not_not.mpr (haliveAnti ha')),
        ite_eq_left (heqMono heqOld), ite_eq_left heqOld, hkEq]
    · rw [ite_eq_left ha']
      exact zero_le
  · by_cases heqNew : equivocating κ C hm' sender id
    · have hkFull : kRem κ C s sender id = κ + 1 := by
        dsimp only [kRem]
        split_ifs with hH
        · have hallNone : ∀ t ∈ Finset.range (κ + 1),
              (s.pub.challenge ⟨sender, id, firstHonest C hH, t⟩).isNone = true := fun t _ => by
            by_contra hnot
            have hsome : (s.pub.challenge ⟨sender, id, firstHonest C hH, t⟩).isSome = true := by
              cases hch : s.pub.challenge ⟨sender, id, firstHonest C hH, t⟩ <;> simp [hch] at hnot ⊢
            have hallAck := (allAckMask_eq_true_iff s.pub _).mp (hInv.chalAck _ hsome).2
            rcases heqNew with ⟨j₁, j₂, hj₁, hj₂, h₁, h₂, b₁, b₂, hb₁', hb₂', hd⟩
            obtain ⟨a₁, ha₁⟩ := Option.isSome_iff_exists.mp
              (hInv.ackMaskInv ⟨j₁, ⟨sender, id, firstHonest C hH, t⟩⟩ hj₁ h₁.symm
                (hallAck j₁ h₁.symm)).2.choose_spec.1
            obtain ⟨a₂, ha₂⟩ := Option.isSome_iff_exists.mp
              (hInv.ackMaskInv ⟨j₂, ⟨sender, id, firstHonest C hH, t⟩⟩ hj₂ h₂.symm
                (hallAck j₂ h₂.symm)).2.choose_spec.1
            have h1eq : a₁ = b₁ := Option.some.inj ((hbitsMono _ _ _ _ ha₁).symm.trans hb₁')
            have h2eq : a₂ = b₂ := Option.some.inj ((hbitsMono _ _ _ _ ha₂).symm.trans hb₂')
            exact heqOld ⟨j₁, j₂, hj₁, hj₂, h₁, h₂, b₁, b₂, h1eq ▸ ha₁, h2eq ▸ ha₂, hd⟩
          rw [Finset.filter_true_of_mem hallNone, Finset.card_range]
        · rfl
      refine ⟨fun _ _ => by omega, ?_⟩
      dsimp only [slotBudget]
      by_cases ha' : alive κ C s' sender id
      · rw [ite_eq_right (not_not.mpr ha'), ite_eq_right (not_not.mpr (haliveAnti ha')),
          ite_eq_left heqNew, ite_eq_right heqOld, hkEq, hkFull]
      · rw [ite_eq_left ha']
        exact zero_le
    · refine ⟨fun h => (heqNew h).elim, ?_⟩
      dsimp only [slotBudget]
      by_cases ha' : alive κ C s' sender id
      · rw [ite_eq_right (not_not.mpr ha'), ite_eq_right (not_not.mpr (haliveAnti ha')),
          ite_eq_right heqNew, ite_eq_right heqOld]
      · rw [ite_eq_left ha']
        exact zero_le

private theorem hcomBank_stepSender_ne (h : HCom2State) {r0 role : Fin 2} (hr : role ≠ r0)
    (x : HComInput) :
    let h' : HCom2State := { bank := Function.update h.bank r0 ((h.bank r0).stepSender x).2 }
    h'.bank role = h.bank role := by
  simp [hr]

private theorem stepPairSubRouted_bank_props {n : ℕ} (C : Finset (Fin n)) (e : Fin (pairCount n))
    (subQ : RoutedNetQ n HComInput HCom2Backdoor) (h : HCom2State) (role : Fin 2) :
    let h' := (stepPairSubRouted C e subQ h).2
    (h'.bank role).cap = (h.bank role).cap ∧
    (∀ sl b, (h.bank role).bits sl = some b → (h'.bank role).bits sl = some b) ∧
    ((∀ slots v, (h.bank role).opened slots = some v →
        (h.bank role).allCommitted slots = true ∧ v = xorBits (h.bank role).bits slots) →
      ∀ slots v, (h'.bank role).opened slots = some v →
        (h'.bank role).allCommitted slots = true ∧ v = xorBits (h'.bank role).bits slots) ∧
    ((∀ sl, (h.bank role).comDelivered sl = true → ((h.bank role).bits sl).isSome = true) →
      ∀ sl, (h'.bank role).comDelivered sl = true → ((h'.bank role).bits sl).isSome = true) ∧
    ((∀ ids, (h.bank role).openDelivered ids = true →
        ((h.bank role).opened ids).isSome = true) →
      ∀ ids, (h'.bank role).openDelivered ids = true →
        ((h'.bank role).opened ids).isSome = true) := by
  rcases subQ with ⟨i, x⟩ | ⟨r0, cmd⟩
  · dsimp only [stepPairSubRouted]
    rw [routedPure_inl]
    split_ifs
    · cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
      | none => exact ⟨rfl, fun _ _ hb => hb, id, id, id⟩
      | some r0 =>
        cases x with
        | queryCommit _ | queryOpen _ => exact ⟨rfl, fun _ _ hb => hb, id, id, id⟩
        | commit sl b =>
          by_cases hr : role = r0
          · subst hr
            simpa [HCom2State.stepInput] using
              stepSender_preserves_bank (h.bank role) (.commit sl b)
          · have heq := hcomBank_stepSender_ne h hr (.commit sl b)
            dsimp only at heq
            dsimp only [HCom2State.stepInput]
            rw [heq]
            exact ⟨rfl, fun _ _ hb => hb, id, id, id⟩
        | openLin ids =>
          by_cases hr : role = r0
          · subst hr
            simpa [HCom2State.stepInput] using
              stepSender_preserves_bank (h.bank role) (.openLin ids)
          · have heq := hcomBank_stepSender_ne h hr (.openLin ids)
            dsimp only at heq
            dsimp only [HCom2State.stepInput]
            rw [heq]
            exact ⟨rfl, fun _ _ hb => hb, id, id, id⟩
    · exact ⟨rfl, fun _ _ hb => hb, id, id, id⟩
  · dsimp only [stepPairSubRouted]
    rw [routedPure_inr]
    dsimp only
    have hcap := HCom2State.stepBackdoor_cap h ⟨r0, cmd⟩ role
    have hbits := HCom2State.stepBackdoor_bits h ⟨r0, cmd⟩ role
    have hop := HCom2State.stepBackdoor_opened h ⟨r0, cmd⟩ role
    refine ⟨hcap, fun sl b hb => by rwa [hbits], fun h0 slots v hv => ?_, ?_, ?_⟩
    · rw [hop] at hv
      simpa [HComState.allCommitted, hbits] using h0 slots v hv
    · by_cases hr : role = r0
      · subst hr
        simpa [HCom2State.stepBackdoor] using (stepBackdoor_preserves_del (h.bank role) cmd).1
      · intro h0 sl hc
        simpa [HCom2State.stepBackdoor, hr] using
          h0 sl (by simpa [HCom2State.stepBackdoor, hr] using hc)
    · by_cases hr : role = r0
      · subst hr
        simpa [HCom2State.stepBackdoor] using (stepBackdoor_preserves_del (h.bank role) cmd).2
      · intro h0 ids ho
        simpa [HCom2State.stepBackdoor, hr] using
          h0 ids (by simpa [HCom2State.stepBackdoor, hr] using ho)

private theorem subNet_preserves_inv_and_budget {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    (e : Fin (pairCount n)) (subQ : RoutedNetQ n HComInput HCom2Backdoor) :
    let res := stepPairSubRouted C e subQ (s.hm e)
    let s' := { s with hm := Function.update s.hm e res.2 }
    MultiHComInv κ c C s' sF ∧
      multiHComTotalBudget κ c C (s', sF) ≤ multiHComTotalBudget κ c C (s, sF) := by
  intro res s'
  have hbitsMono : ∀ e' role sl b,
      ((s.hm e').bank role).bits sl = some b → ((s'.hm e').bank role).bits sl = some b := by
    intro e' role sl b hb
    by_cases he : e' = e
    · subst he
      simpa [s', res] using (stepPairSubRouted_bank_props C e' subQ (s.hm e') role).2.1 sl b hb
    · simpa [s', he] using hb
  have hhonBank : ∀ e' role, pairEmb (pair0 e') (pair1 e') (pair0_ne_pair1 e') role ∉ C →
      ((s'.hm e').bank role).bits = ((s.hm e').bank role).bits ∧
        ((s'.hm e').bank role).opened = ((s.hm e').bank role).opened := fun e' role hrole => by
    by_cases he : e' = e
    · subst he
      simp only [s', Function.update_self]
      rcases subQ with ⟨i, x⟩ | bq
      · dsimp only [res, stepPairSubRouted]
        rw [routedPure_inl]
        split_ifs with hi
        · cases hpi : pairIndex (pair0 e') (pair1 e') (pair0_ne_pair1 e') i with
          | none => exact ⟨rfl, rfl⟩
          | some r0 =>
            have hne : role ≠ r0 := fun h =>
              hrole (h ▸ (pairEmb_of_pairIndex_eq_some hpi).symm ▸ hi)
            cases x <;> simp [HCom2State.stepInput, hne]
        · exact ⟨rfl, rfl⟩
      · dsimp only [res, stepPairSubRouted]
        rw [routedPure_inr]
        exact ⟨HCom2State.stepBackdoor_bits _ _ _, HCom2State.stepBackdoor_opened _ _ _⟩
    · simp [s', he]
  have hInv' : MultiHComInv κ c C s' sF :=
    { hInv with
      capHm := fun e' role => by
        by_cases he : e' = e
        · subst he
          simpa [s', res, hInv.capHm e' role] using
            (stepPairSubRouted_bank_props C e' subQ (s.hm e') role).1
        · simpa [s', he] using hInv.capHm e' role
      hmCorruptOpen := fun e' role hrole slots v hv => by
        by_cases he : e' = e
        · subst he
          simpa [s', res] using (stepPairSubRouted_bank_props C e' subQ (s.hm e') role).2.2.1
            (hInv.hmCorruptOpen e' role hrole) slots v (by simpa [s', res] using hv)
        · simpa [s', he] using hInv.hmCorruptOpen e' role hrole slots v (by simpa [s', he] using hv)
      hmComDel := fun e' role sl hc => by
        by_cases he : e' = e
        · subst he
          simpa [s', res] using (stepPairSubRouted_bank_props C e' subQ (s.hm e') role).2.2.2.1
            (hInv.hmComDel e' role) sl (by simpa [s', res] using hc)
        · simpa [s', he] using hInv.hmComDel e' role sl (by simpa [s', he] using hc)
      hmOpenDel := fun e' role ids ho => by
        by_cases he : e' = e
        · subst he
          simpa [s', res] using (stepPairSubRouted_bank_props C e' subQ (s.hm e') role).2.2.2.2
            (hInv.hmOpenDel e' role) ids (by simpa [s', res] using ho)
        · simpa [s', he] using hInv.hmOpenDel e' role ids (by simpa [s', he] using ho)
      honBits := fun e' role hrole slot => by
        rw [(hhonBank e' role hrole).1]
        exact hInv.honBits e' role hrole slot
      honOpened := fun e' role hrole slots v hv => by
        rw [(hhonBank e' role hrole).2] at hv
        exact hInv.honOpened e' role hrole slots v hv
      ackMaskInv := fun vk hv hne ha => by
        obtain ⟨hval, hne', h1, h2⟩ := hInv.ackMaskInv vk hv hne ha
        obtain ⟨b1, hb1⟩ := Option.isSome_iff_exists.mp h1
        obtain ⟨b2, hb2⟩ := Option.isSome_iff_exists.mp h2
        refine ⟨hval, hne', ?_, ?_⟩
        · dsimp only [pairSubBit] at hb1 ⊢
          rw [hbitsMono _ _ _ _ hb1]
          rfl
        · dsimp only [pairSubBit] at hb2 ⊢
          rw [hbitsMono _ _ _ _ hb2]
          rfl
      verCheckInv := fun vk hv hne hve => by
        obtain ⟨hval, ch, z, hch, hz, hne', hop⟩ := hInv.verCheckInv vk hv hne hve
        refine ⟨hval, ch, z, hch, hz, hne', ?_⟩
        by_cases he : findPair vk.check.sender vk.verifier hne' = e
        · rw [he] at hop ⊢
          simp only [s', Function.update_self]
          rcases subQ with ⟨i, x⟩ | bq
          · dsimp only [res, stepPairSubRouted]
            rw [routedPure_inl]
            split_ifs with hi
            · cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
              | none => exact hop
              | some r0 =>
                by_cases hr : pairRoleOf vk.check.sender vk.verifier = r0
                · rw [hr] at hop ⊢
                  cases x with
                  | openLin ids0 =>
                    simp only [HCom2State.stepInput, HComState.stepSender, Function.update_self]
                    split_ifs with hc
                    · by_cases hids : multiHComCheckIds κ vk.check.id vk.check.challenger
                          vk.check.round ch = ids0
                      · rw [hids] at hop ⊢
                        have hself : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) r0 ∈ C := by
                          rw [pairEmb_of_pairIndex_eq_some hpi]
                          exact hi
                        simp [(hInv.hmCorruptOpen e r0 hself _ _ hop).2]
                      · simpa [hids] using hop
                    · exact hop
                  | commit _ _ =>
                    simp only [HCom2State.stepInput, HComState.stepSender, Function.update_self]
                    split_ifs <;> exact hop
                  | queryCommit _ | queryOpen _ => exact hop
                · cases x <;> simpa [HCom2State.stepInput, hr] using hop
            · exact hop
          · dsimp only [res, stepPairSubRouted]
            rw [routedPure_inr]
            dsimp only
            rwa [HCom2State.stepBackdoor_opened]
        · simpa [s', he] using hop
      corruptBitWitness := fun sender hs id' b' hb =>
        let ⟨r0, hr0, hne, hbit⟩ := hInv.corruptBitWitness sender hs id' b' hb
        ⟨r0, hr0, hne, hbitsMono _ _ _ _ hbit⟩
      corruptComMatch := fun sender hs id' r hr hc => by
        obtain ⟨hid', hne, hbit⟩ := hInv.corruptComMatch sender hs id' r hr hc
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hInv.idealComDel sender r id' hc)
        refine ⟨hid', hne, ?_⟩
        rw [hb] at hbit ⊢
        exact (hbitsMono _ _ _ _ hbit.symm).symm
      noBadEquiv := fun sender hs id' hid' heq ha =>
        (subNet_slotBudget_le hInv hbitsMono hs hid').1 heq ha }
  refine ⟨hInv', ?_⟩
  dsimp only [multiHComTotalBudget]
  split_ifs
  · exact le_rfl
  · exact Finset.sum_le_sum fun sender hs => Finset.sum_le_sum fun id hid =>
      (subNet_slotBudget_le hInv hbitsMono hs (Finset.mem_range.mp hid)).2

/-- Step discharge for a direct pairwise `fHCom2` subroutine query `.inr (.inr (.sub e subQ))`. -/
theorem closeTo_step_multiHCom_subNet {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (e : Fin (pairCount n)) (subQ : RoutedNetQ n HComInput HCom2Backdoor)
    (s : MultiHComSimState n) (sF : MultiHComState n) (hInv : MultiHComInv κ (cap κ) C s sF)
    (k₁ : MultiHComRealR n × MultiHComRealState n → PMF β)
    (k₂ : MultiHComRealR n × MultiHComIdealState n → PMF β)
    (hk : ∀ r st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r, t)) (k₂ (r, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inr (.inr (.sub e subQ)))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle (.inr (.inr (.sub e subQ)))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) := by
  let res := stepPairSubRouted C e subQ (s.hm e)
  let s' := { s with hm := Function.update s.hm e res.2 }
  obtain ⟨hInv', hbud⟩ := subNet_preserves_inv_and_budget hInv e subQ
  refine closeTo_step_of_det (r := .inr (.inr res.1)) (s' := s') (sF' := sF) (fun ω => ?_) ?_
    hInv' hbud hk
  · dsimp only [mkRealMultiHCom]
    refine (closeEval_multiHComReal_subNet cap κ C e subQ _ _).trans ?_
    have hcomm := stepPairSubRouted_comm_mkReal hInv e subQ ω
    dsimp only at hcomm
    rw [hcomm]
    dsimp only
    refine congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl (funext fun e' => ?_)))
    by_cases he : e' = e
    · subst he
      simp [s', res]
    · simp only [Function.update_of_ne he]
      dsimp only [mkRealHm]
      refine congrArg HCom2State.mk (funext fun role => ?_)
      dsimp only [mkRealBank, s']
      simp only [Function.update_of_ne he]
      split_ifs <;> rfl
  · exact closeEval_multiHComIdeal_subNet cap κ C e subQ s sF

end Cslib.Crypto.Protocols.UC

end
