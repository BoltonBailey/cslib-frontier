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
    exact congrArg _ (funext fun ω => by simp only [Function.comp_apply, hreal ω, PMF.pure_bind])
  rw [heq]
  exact (hk r (s', sF') hInv').mono hbud

private theorem honest_dataCommitted_false_of_none {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF : MultiHComState n} (hInv : MultiHComInv κ c C s sF)
    {sender : Fin n} (hs : sender ∉ C) {id : ℕ} (hnone : (sF.bank sender).bits id = none) :
    s.dataCommitted (sender, id) = false := by
  by_contra h
  exact absurd (hInv.dataCom sender id hs (Bool.eq_true_of_not_eq_false h)).2 (by simp [hnone])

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
      have hne : ck.id ≠ id := fun heq => by
        have hdc := (hInv.maskCom ck hi h.2.2).2
        simp [heq, honest_dataCommitted_false_of_none hInv hi hnone] at hdc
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
        simp [heq, honest_dataCommitted_false_of_none hInv hi hnone] at hdc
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
    (hcap : bk'.cap = (sF.bank i).cap) (hcomDel : bk'.comDelivered = (sF.bank i).comDelivered)
    (hopDel : bk'.openDelivered = (sF.bank i).openDelivered)
    (hab : bk'.aborted = (sF.bank i).aborted)
    (hidealOpen : ∀ ids v, bk'.opened ids = some v →
      bk'.allCommitted ids = true ∧ v = xorBits bk'.bits ids)
    (hidealComDel : ∀ r id, bk'.comDelivered (id, r) = true → (bk'.bits id).isSome = true)
    (hidealOpenDel : ∀ r ids, bk'.openDelivered (ids, r) = true → (bk'.opened ids).isSome = true)
    (hdataCom : ∀ id, s.dataCommitted (i, id) = true → id < c ∧ (bk'.bits id).isSome = true)
    (hopenSent : ∀ ids, s.openSent (i, ids) = true →
      (bk'.opened ids).isSome = true ∧ ids.all (fun id => s.dataCommitted (i, id)) = true)
    (hrealBits : ∀ sender slot,
      realBits κ c s { bank := Function.update sF.bank i bk' } (fun _ => false) sender slot =
        realBits κ c s sF (fun _ => false) sender slot)
    (hhonOpened : ∀ ids v, s.openSent (i, ids) = true →
      (sF.bank i).opened ids = some v → bk'.opened ids = some v) :
    MultiHComInv κ c C s { bank := Function.update sF.bank i bk' } :=
  { hInv with
    capF := fun j => by grind [Function.update_apply, hInv.capF]
    idealOpen := fun j ids v hv => by grind [Function.update_apply, hInv.idealOpen]
    idealComDel := fun j r id hc => by grind [Function.update_apply, hInv.idealComDel]
    idealOpenDel := fun j r ids ho => by grind [Function.update_apply, hInv.idealOpenDel]
    abortedSync := fun j => by grind [Function.update_apply, hInv.abortedSync]
    comDelSync := fun r j id hr => by grind [Function.update_apply, hInv.comDelSync]
    openDelSync := fun r j ids hr => by grind [Function.update_apply, hInv.openDelSync]
    dataCom := fun j id hj hdc =>
      if hji : j = i then by simpa [hji] using hdataCom id (hji ▸ hdc)
      else by simpa [hji] using hInv.dataCom j id hj hdc
    openSent := fun j ids hj hos => by grind [Function.update_apply, hInv.openSent]
    honBits := fun e role hrole slot => by rw [hInv.honBits e role hrole slot, hrealBits]
    honOpened := fun e role hrole slots v hv =>
      (hInv.honOpened e role hrole slots v hv).imp_right fun ⟨ids, hos, hop, hmap⟩ =>
        ⟨ids, hos, by grind [Function.update_apply], hmap⟩
    corruptBitWitness := fun j hj id b hb => by
      grind [Function.update_apply, hInv.corruptBitWitness]
    corruptComMatch := fun j hj id r hr hc => by
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simpa [hne] using hInv.corruptComMatch j hj id r hr (by simpa [hne] using hc) }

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
  by_cases hjC : j ∈ C
  · simp [mkRealParty, hjC, show j ≠ i from fun h => hi (h ▸ hjC)]
  · rcases eq_or_ne j i with rfl | hj
    · simp only [mkRealParty, hjC, ↓reduceIte, Function.update_self]
      exact MultiHComPartyState.ext (by simp) (by simp) rfl rfl (funext fun _ => hmask j hjC _ _ _)
        rfl (funext fun x => by grind [Function.update_apply]) (funext (hop j))
        (funext fun x => by grind [Function.update_apply])
    · simp only [mkRealParty, hjC, ↓reduceIte, Function.update_of_ne hj]
      exact MultiHComPartyState.ext rfl rfl rfl rfl (funext fun _ => hmask j hjC _ _ _)
        rfl (funext fun x => by grind [Function.update_apply]) (funext (hop j))
        (funext fun x => by grind [Function.update_apply])

private theorem mkRealHm_congr_f_bits {n : ℕ} {κ c : ℕ} {C : Finset (Fin n)}
    {s : MultiHComSimState n} {sF sF' : MultiHComState n} (ω : MaskCoins n κ c)
    (hbits : ∀ sender slot, realBits κ c s sF' ω sender slot = realBits κ c s sF ω sender slot) :
    mkRealHm κ c C s sF' ω = mkRealHm κ c C s sF ω := by
  funext e
  refine congrArg HCom2State.mk (funext fun role => ?_)
  dsimp only [mkRealHm, mkRealBank]
  split_ifs
  · rfl
  · exact congrArg (fun b => { (s.hm e).bank role with bits := b }) (funext (hbits _))

private theorem closeTo_step_party_honest {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) {i : Fin n} (hi : i ∉ C) (x : MultiHComInput n)
    {s : MultiHComSimState n} {sF sF' : MultiHComState n} {r : Option (MultiHComOutput n)}
    {k₁ : Option (MultiHComOutput n) × MultiHComRealState n → PMF β}
    {k₂ : Option (MultiHComOutput n) × MultiHComIdealState n → PMF β}
    (hInv' : MultiHComInv κ (cap κ) C s sF')
    (hreal : ∀ ω,
      let res := (mkRealParty κ (cap κ) C s sF ω i).onInput (cap κ) i x
      res.1 = r ∧
        Function.update (mkRealParty κ (cap κ) C s sF ω) i res.2 =
          mkRealParty κ (cap κ) C s sF' ω ∧
        mkRealHm κ (cap κ) C s sF ω = mkRealHm κ (cap κ) C s sF' ω)
    (hideal : sF.stepInput i x = (r, sF'))
    (hk : ∀ r₀ st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r₀, t)) (k₂ (r₀, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inl (i, x))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle (.inl (i, x))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) :=
  closeTo_step_of_det (r := r) (s' := s) (sF' := sF')
    (fun ω => by
      obtain ⟨hr, hp, hhm⟩ := hreal ω
      dsimp only [mkRealMultiHCom]
      refine (closeEval_multiHComReal_party cap κ C i x _ _).trans ?_
      rw [ite_eq_right hi]
      dsimp only [MultiHComHybridState.updParty]
      exact congrArg PMF.pure (Prod.ext hr (Prod.ext (MultiHComHybridState.ext hp rfl) hhm)))
    (by rw [closeEval_multiHComIdeal_party, ite_eq_right hi, hideal]) hInv' le_rfl hk

private theorem closeTo_step_party_honest_bank_upd {n : ℕ} {β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) {i : Fin n} (hi : i ∉ C) (x : MultiHComInput n)
    {s : MultiHComSimState n} {sF : MultiHComState n} (hInv : MultiHComInv κ (cap κ) C s sF)
    {bits' : ℕ → Option Bool} {opened' : List ℕ → Option Bool}
    {k₁ : Option (MultiHComOutput n) × MultiHComRealState n → PMF β}
    {k₂ : Option (MultiHComOutput n) × MultiHComIdealState n → PMF β}
    (hidealOpen : ∀ ids v, opened' ids = some v →
      ({ sF.bank i with bits := bits', opened := opened' }).allCommitted ids = true ∧
        v = xorBits bits' ids)
    (hbitsMono : ∀ id b0, (sF.bank i).bits id = some b0 → bits' id = some b0)
    (hopMono : ∀ ids v0, (sF.bank i).opened ids = some v0 → opened' ids = some v0)
    (hmask : ∀ ω, ∀ j ∉ C, ∀ id k t,
      realMaskBit κ (cap κ) s
          (MultiHComState.mk (Function.update sF.bank i
            { sF.bank i with bits := bits', opened := opened' })) ω ⟨j, id, k, t⟩ =
        realMaskBit κ (cap κ) s sF ω ⟨j, id, k, t⟩)
    (hbits : ∀ ω sender slot,
      realBits κ (cap κ) s
          (MultiHComState.mk (Function.update sF.bank i
            { sF.bank i with bits := bits', opened := opened' })) ω sender slot =
        realBits κ (cap κ) s sF ω sender slot)
    (hon : ∀ ω, (mkRealParty κ (cap κ) C s sF ω i).onInput (cap κ) i x =
      (none, { mkRealParty κ (cap κ) C s sF ω i with
        localBit := bits', openReq := fun ids => (opened' ids).isSome }))
    (hideal : sF.stepInput i x =
      (none, MultiHComState.mk (Function.update sF.bank i
        { sF.bank i with bits := bits', opened := opened' })))
    (hk : ∀ r₀ st'', MultiHComInv κ (cap κ) C st''.1 st''.2 →
      CloseTo ((multiHComKernel κ (cap κ) C st'').bind fun t => k₁ (r₀, t)) (k₂ (r₀, st''))
        (multiHComTotalBudget κ (cap κ) C st'')) :
    CloseTo ((multiHComKernel κ (cap κ) C (s, sF)).bind fun t =>
        (Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
          (.inl (i, x))).run t)).bind k₁)
      ((Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol
          (multiHComSim n cap) κ C).handle (.inl (i, x))).run (s, sF))).bind k₂)
      (multiHComTotalBudget κ (cap κ) C (s, sF)) :=
  let bk' := { sF.bank i with bits := bits', opened := opened' }
  let isSomeMono {α : Type} {f g : α → Option Bool} (h : ∀ a b, f a = some b → g a = some b)
      {a : α} (hs : (f a).isSome = true) : (g a).isSome = true :=
    let ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
    Option.isSome_iff_exists.mpr ⟨b, h a b hb⟩
  closeTo_step_party_honest cap κ C hi x (sF' := ⟨Function.update sF.bank i bk'⟩) (r := none)
    (inv_party_bank_update hInv hi rfl rfl rfl rfl hidealOpen
      (fun r id hc => isSomeMono hbitsMono (hInv.idealComDel i r id hc))
      (fun r ids ho => isSomeMono hopMono (hInv.idealOpenDel i r ids ho))
      (fun id hdc =>
        ⟨(hInv.dataCom i id hi hdc).1, isSomeMono hbitsMono (hInv.dataCom i id hi hdc).2⟩)
      (fun ids hos => ⟨isSomeMono hopMono (hInv.openSent i ids hi hos).1,
        (hInv.openSent i ids hi hos).2⟩)
      (hbits _) fun ids v _ => hopMono ids v)
    (fun ω => ⟨by simp [hon ω],
      by
        rw [hon ω]
        exact (mkRealParty_upd_bank_eq (s := s) (sF := sF) (bk' := bk') hi ω rfl rfl (hmask ω)
          fun k ⟨j, ids'⟩ => by
            by_cases hj : j = i
            · subst hj
              by_cases hod : (sF.bank j).openDelivered (ids', k) = true
              · obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp (hInv.idealOpenDel j k ids' hod)
                simp [bk', hod, hv0, hopMono ids' v0 hv0]
              · simp [bk', hod]
            · simp [hj]).symm,
      (mkRealHm_congr_f_bits (C := C) ω (hbits ω)).symm⟩) hideal hk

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
  · exact closeTo_step_of_det (r := none) (s' := s) (sF' := sF)
      (fun ω => (closeEval_multiHComReal_party cap κ C i x _ _).trans (ite_eq_left hi))
      ((closeEval_multiHComIdeal_party cap κ C i x s sF).trans (ite_eq_left hi)) hInv le_rfl hk
  · cases x with
    | commit id b =>
      by_cases hcond : (id < cap κ && ((sF.bank i).bits id).isNone) = true
      · have hnone := Option.isNone_iff_eq_none.mp ((Bool.and_eq_true _ _).mp hcond).2
        exact closeTo_step_party_honest_bank_upd cap κ C hi (.commit id b) hInv
          (bits' := Function.update (sF.bank i).bits id (some b)) (opened' := (sF.bank i).opened)
          (fun ids v hv => ⟨allCommitted_update_of_allCommitted (hInv.idealOpen i ids v hv).1, by
            simpa [xorBits_update_of_allCommitted (hInv.idealOpen i ids v hv).1
              ((Bool.and_eq_true _ _).mp hcond).2] using (hInv.idealOpen i ids v hv).2⟩)
          (fun id' b0 h => by grind [Function.update_apply]) (fun _ _ h => h)
          (fun ω _ _ _ _ _ => realMaskBit_update_bits_of_none hInv hi hnone b ω _)
          (realBits_update_bits_of_none hInv hi hnone b)
          (fun ω => by simp [MultiHComPartyState.onInput, mkRealParty, hi, hcond])
          (by simp [MultiHComState.stepInput, hInv.capF i, hcond]) hk
      · exact closeTo_step_party_honest cap κ C hi (.commit id b) (sF' := sF) (r := none) hInv
          (fun ω => by simp [MultiHComPartyState.onInput, mkRealParty, hi, hcond])
          (by simp [MultiHComState.stepInput, hInv.capF i, hcond]) hk
    | openLin ids =>
      by_cases hcond : (sF.bank i).allCommitted ids = true
      · let v := xorBits (sF.bank i).bits ids
        have hbits : ∀ j, (MultiHComState.mk (Function.update sF.bank i { sF.bank i with
            opened := Function.update (sF.bank i).opened ids (some v) }) |>.bank j).bits =
            (sF.bank j).bits := fun j => by grind [Function.update_apply]
        exact closeTo_step_party_honest_bank_upd cap κ C hi (.openLin ids) hInv
          (bits' := (sF.bank i).bits) (opened' := Function.update (sF.bank i).opened ids (some v))
          (fun ids' v' hv' => match eq_or_ne ids' ids with
            | .inl h => h.symm ▸ ⟨hcond, (Option.some.inj (by simpa [h, v] using hv')).symm⟩
            | .inr h => hInv.idealOpen i ids' v' (by simpa [h] using hv'))
          (fun _ _ h => h) (fun ids' v0 hop => by grind [Function.update_apply, hInv.idealOpen])
          (fun ω _ _ _ _ _ => realMaskBit_congr_f_meta κ (cap κ) s hbits ω _)
          (realBits_congr_f_meta κ (cap κ) s hbits)
          (fun ω => by
            simp only [MultiHComPartyState.onInput, mkRealParty, hi, ↓reduceIte,
              show ids.all _ = true from hcond]
            exact Prod.ext rfl (MultiHComPartyState.ext rfl
              (funext fun x => by grind [Function.update_apply]) rfl rfl rfl rfl rfl rfl rfl))
          (by simp [MultiHComState.stepInput, hcond, v]) hk
      · exact closeTo_step_party_honest cap κ C hi (.openLin ids) (sF' := sF) (r := none) hInv
          (fun ω => by simp [MultiHComPartyState.onInput, mkRealParty, hi,
            show ids.all _ = false from Bool.eq_false_iff.mpr hcond])
          (by simp [MultiHComState.stepInput, hcond]) hk
    | queryCommit sender id =>
      exact closeTo_step_party_honest cap κ C hi (.queryCommit sender id) (sF' := sF)
        (r := (sF.stepInput i (.queryCommit sender id)).1) hInv
        (fun ω => by by_cases hne : i ≠ sender <;>
          simp [MultiHComPartyState.onInput, MultiHComState.stepInput, mkRealParty, hi, hne])
        (by grind [MultiHComState.stepInput]) hk
    | queryOpen sender ids =>
      refine closeTo_step_party_honest cap κ C hi (.queryOpen sender ids) (sF' := sF)
        (r := (sF.stepInput i (.queryOpen sender ids)).1) hInv (fun ω => ?_)
        (by grind [MultiHComState.stepInput]) hk
      by_cases hne : i ≠ sender <;> by_cases hod : (sF.bank sender).openDelivered (ids, i) = true
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hInv.idealOpenDel sender i ids hod)
        simp [MultiHComPartyState.onInput, MultiHComState.stepInput, mkRealParty, hi, hne, hod, hv]
      all_goals simp [MultiHComPartyState.onInput, MultiHComState.stepInput, mkRealParty, hi,
        hne, hod]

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
  refine ⟨HComState.stepSender_cap bk x, ?_⟩
  cases x with
  | queryCommit _ | queryOpen _ => exact ⟨fun _ _ h => h, id, id, id⟩
  | commit sl b =>
    dsimp only [HComState.stepSender]
    split_ifs with hc
    · have hnb : (bk.bits sl).isNone = true := (Bool.and_eq_true _ _ |>.mp hc).2
      have hmono : ∀ sl' b', bk.bits sl' = some b' →
          Function.update bk.bits sl (some b) sl' = some b' := fun sl' b' hb => by
        by_cases he : sl' = sl
        · subst he
          simp [hb] at hnb
        · simp [he, hb]
      exact ⟨hmono, fun hop slots v hv =>
          have h0 := hop slots v hv
          ⟨allCommitted_update_of_allCommitted h0.1,
            by simpa [xorBits_update_of_allCommitted h0.1 hnb] using h0.2⟩,
        fun hcd sl' hc' => by
          rcases Option.isSome_iff_exists.mp (hcd sl' hc') with ⟨b', hb'⟩
          simp [hmono sl' b' hb'], id⟩
    · exact ⟨fun _ _ h => h, id, id, id⟩
  | openLin ids0 =>
    dsimp only [HComState.stepSender]
    split_ifs with hc
    · exact ⟨fun _ _ h => h,
        fun hop slots v hv => by
          by_cases h : slots = ids0
          · subst h
            exact ⟨hc, Option.some.inj (by simpa using hv) ▸ rfl⟩
          · exact hop slots v (by simpa [h] using hv),
        id, fun hod ids' ho' => by
          by_cases h : ids' = ids0
          · simp [h]
          · simp [h, hod ids' ho']⟩
    · exact ⟨fun _ _ h => h, id, id, id⟩

private theorem stepBackdoor_preserves_del (bk : HComState) (cmd : HComBackdoor) :
    let bk' := (bk.stepBackdoor cmd).2
    ((∀ sl, bk.comDelivered sl = true → (bk.bits sl).isSome = true) →
      ∀ sl, bk'.comDelivered sl = true → (bk'.bits sl).isSome = true) ∧
    ((∀ ids, bk.openDelivered ids = true → (bk.opened ids).isSome = true) →
      ∀ ids, bk'.openDelivered ids = true → (bk'.opened ids).isSome = true) := by
  cases cmd with
  | queryCommit _ | queryOpen _ | abort => exact ⟨id, id⟩
  | deliverCommit _ | deliverOpen _ =>
    dsimp only [HComState.stepBackdoor]
    split_ifs <;> simp_all [Function.update_apply]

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
  by_cases hr' : r' = role <;> simp [hr'] <;> split_ifs <;> rfl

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
  have hbud : (equivocating κ C hm' sender id → ¬ equivocating κ C s.hm sender id →
        kRem κ C s sender id = κ + 1) →
      slotBudget κ C s' sender id ≤ slotBudget κ C s sender id := fun hfull => by
    dsimp only [slotBudget]
    grind [zero_le]
  have hkFull : equivocating κ C hm' sender id → ¬ equivocating κ C s.hm sender id →
      kRem κ C s sender id = κ + 1 := fun heqNew heqOld => by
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
  refine ⟨fun heqNew ha' => ?_, hbud hkFull⟩
  by_cases heqOld : equivocating κ C s.hm sender id
  · exact hkEq ▸ hInv.noBadEquiv sender hs id hid heqOld (haliveAnti ha')
  · rw [hkEq, hkFull heqNew heqOld]
    exact Nat.succ_pos κ

private theorem stepSender_opened_mono (bk : HComState) (x : HComInput)
    (hop : ∀ slots v, bk.opened slots = some v →
      bk.allCommitted slots = true ∧ v = xorBits bk.bits slots)
    (slots : List ℕ) (v : Bool) (hv : bk.opened slots = some v) :
    ((bk.stepSender x).2).opened slots = some v := by
  cases x with
  | queryCommit _ | queryOpen _ => exact hv
  | commit _ _ =>
    dsimp only [HComState.stepSender]
    split_ifs <;> exact hv
  | openLin ids0 =>
    dsimp only [HComState.stepSender]
    split_ifs
    · by_cases h : slots = ids0 <;> simp [h, (hop slots v hv).2, hv]
    · exact hv

private theorem stepPairSubRouted_bank_props {n : ℕ} (C : Finset (Fin n)) (e : Fin (pairCount n))
    (subQ : RoutedNetQ n HComInput HCom2Backdoor) (h : HCom2State) (role : Fin 2) :
    let h' := (stepPairSubRouted C e subQ h).2
    (h'.bank role).cap = (h.bank role).cap ∧
    (∀ sl b, (h.bank role).bits sl = some b → (h'.bank role).bits sl = some b) ∧
    ((∀ slots v, (h.bank role).opened slots = some v →
        (h.bank role).allCommitted slots = true ∧ v = xorBits (h.bank role).bits slots) →
      (∀ slots v, (h'.bank role).opened slots = some v →
        (h'.bank role).allCommitted slots = true ∧ v = xorBits (h'.bank role).bits slots) ∧
      (∀ slots v, (h.bank role).opened slots = some v → (h'.bank role).opened slots = some v)) ∧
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
      | none => exact ⟨rfl, fun _ _ hb => hb, fun h0 => ⟨h0, fun _ _ hv => hv⟩, id, id⟩
      | some r0 =>
        have hbank : ((h.stepInput r0 x).2).bank role =
            if role = r0 then ((h.bank role).stepSender x).2 else h.bank role := by
          by_cases hr : role = r0
          · subst hr
            cases x <;> simp [HCom2State.stepInput, HComState.stepSender]
          · cases x <;> simp [HCom2State.stepInput, hr]
        by_cases hr : role = r0
        · rw [hbank, ite_eq_left hr]
          have hp := stepSender_preserves_bank (h.bank role) x
          exact ⟨hp.1, hp.2.1, fun h0 => ⟨hp.2.2.1 h0, stepSender_opened_mono _ _ h0⟩,
            hp.2.2.2.1, hp.2.2.2.2⟩
        · rw [hbank, ite_eq_right hr]
          exact ⟨rfl, fun _ _ hb => hb, fun h0 => ⟨h0, fun _ _ hv => hv⟩, id, id⟩
    · exact ⟨rfl, fun _ _ hb => hb, fun h0 => ⟨h0, fun _ _ hv => hv⟩, id, id⟩
  · dsimp only [stepPairSubRouted]
    rw [routedPure_inr]
    have hbits := HCom2State.stepBackdoor_bits h ⟨r0, cmd⟩ role
    have hop := HCom2State.stepBackdoor_opened h ⟨r0, cmd⟩ role
    refine ⟨HCom2State.stepBackdoor_cap h ⟨r0, cmd⟩ role, fun sl b hb => by rwa [hbits],
      fun h0 => ⟨fun slots v hv => by
        simpa [HComState.allCommitted, hbits] using h0 slots v (hop ▸ hv),
        fun slots v hv => by rwa [hop]⟩, ?_⟩
    by_cases hr : role = r0
    · subst hr
      simpa [HCom2State.stepBackdoor] using stepBackdoor_preserves_del (h.bank role) cmd
    · simp [HCom2State.stepBackdoor, hr]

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
  have hbp := stepPairSubRouted_bank_props C e subQ (s.hm e)
  have hInv' : MultiHComInv κ c C s' sF :=
    { hInv with
      capHm := fun e' role => by
        by_cases he : e' = e <;> simp [s', res, he, (hbp role).1, hInv.capHm]
      hmCorruptOpen := fun e' role hrole =>
        if he : e' = e then
          he ▸ by
            simpa [s', res] using ((hbp role).2.2.1 (hInv.hmCorruptOpen e role (he ▸ hrole))).1
        else by simpa [s', he] using hInv.hmCorruptOpen e' role hrole
      hmComDel := fun e' role =>
        if he : e' = e then
          he ▸ by simpa [s', res] using (hbp role).2.2.2.1 (hInv.hmComDel e role)
        else by simpa [s', he] using hInv.hmComDel e' role
      hmOpenDel := fun e' role =>
        if he : e' = e then
          he ▸ by simpa [s', res] using (hbp role).2.2.2.2 (hInv.hmOpenDel e role)
        else by simpa [s', he] using hInv.hmOpenDel e' role
      honBits := fun e' role hrole slot => (hhonBank e' role hrole).1.symm ▸
        hInv.honBits e' role hrole slot
      honOpened := fun e' role hrole slots v hv =>
        hInv.honOpened e' role hrole slots v ((hhonBank e' role hrole).2 ▸ hv)
      ackMaskInv := fun vk hv hne ha =>
        let ⟨hval, hne', h1, h2⟩ := hInv.ackMaskInv vk hv hne ha
        let ⟨b1, hb1⟩ := Option.isSome_iff_exists.mp h1
        let ⟨b2, hb2⟩ := Option.isSome_iff_exists.mp h2
        ⟨hval, hne', Option.isSome_iff_exists.mpr ⟨b1, hbitsMono _ _ _ _ hb1⟩,
          Option.isSome_iff_exists.mpr ⟨b2, hbitsMono _ _ _ _ hb2⟩⟩
      verCheckInv := fun vk hv hne hve => by
        obtain ⟨hval, ch, z, hch, hz, hne', hop⟩ := hInv.verCheckInv vk hv hne hve
        refine ⟨hval, ch, z, hch, hz, hne', ?_⟩
        by_cases hs : vk.check.sender ∈ C
        · by_cases he : findPair vk.check.sender vk.verifier hne' = e
          · rw [he] at hop ⊢
            have hop' := hInv.hmCorruptOpen e (pairRoleOf vk.check.sender vk.verifier)
              (by simpa [← he, pairEmb_findPair_self] using hs)
            simpa [s', res] using ((hbp _).2.2.1 hop').2 _ _ hop
          · simpa [s', he] using hop
        · rw [(hhonBank _ _ (by simpa [pairEmb_findPair_self] using hs)).2]
          exact hop
      corruptBitWitness := fun sender hs id' b' hb =>
        let ⟨r0, hr0, hne, hbit⟩ := hInv.corruptBitWitness sender hs id' b' hb
        ⟨r0, hr0, hne, hbitsMono _ _ _ _ hbit⟩
      corruptComMatch := fun sender hs id' r hr hc => by
        obtain ⟨hid', hne, hbit⟩ := hInv.corruptComMatch sender hs id' r hr hc
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hInv.idealComDel sender r id' hc)
        exact ⟨hid', hne, hb.trans (hbitsMono _ _ _ _ (hb ▸ hbit).symm).symm⟩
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
  refine closeTo_step_of_det (r := .inr (.inr res.1)) (s' := s') (sF' := sF) (fun ω => ?_)
    (closeEval_multiHComIdeal_subNet cap κ C e subQ s sF) hInv' hbud hk
  dsimp only [mkRealMultiHCom]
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
    refine congrArg HCom2State.mk (funext fun role => ?_)
    dsimp only [mkRealHm, mkRealBank, s']
    simp only [Function.update_of_ne he]
    split_ifs <;> rfl

end Cslib.Crypto.Protocols.UC

end
