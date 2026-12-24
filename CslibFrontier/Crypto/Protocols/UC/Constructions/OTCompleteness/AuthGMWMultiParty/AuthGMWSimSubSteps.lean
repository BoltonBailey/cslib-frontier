/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimStable
import CslibFrontier.Tactic.UpdateSimp

/-!
# Party-Port and Subroutine Step Discharges for `authGMWProtocol`

Discharges `StepOK` for party-port inputs (`.inl (i, x)`), adversary-routed party inputs
(`.inr (.inl (i, x))`), direct `fMultiHCom n` subroutine queries (`.inr (.inr (.sub 0 subQ))`), and
the corrupt-input and `hcomAnd`-backdoor branches of pairwise `fHComMul` subroutine queries
(`.inr (.inr (.sub e.succ subQ))`), together with shared pairwise-edge update helpers consumed by
`AuthGMWSimMulSteps` (which handles the multiplication backdoor queries and `step_sub_pair`).

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_party`: party-port step discharge.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_routedParty`: routed party-port step discharge.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_sub_mh`: `fMultiHCom n` subroutine step discharge.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_sub_pair_corrupt`, `step_sub_pair_hcomAnd`:
  corrupt-input and `hcomAnd`-backdoor pairwise `fHComMul` step discharges.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWSim

/-! ### Party-port and routed-party steps -/

section Party

variable {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
  {hH : (Finset.univ \ C).Nonempty} {s : AuthGMWSimState n} {sF : AuthGMWState n}

private theorem idealWF_onInput {c : ℕ} (h : IdealWF c C s sF) {i : Fin n} (hi : i ∉ C)
    (x : AuthGMWInput n) : IdealWF c C s (sF.onInput i x).2 := by
  have hf := AuthGMWState.onInput_frame i x sF
  obtain ⟨hcap, hw, hop, hab, hwcO, _, hovO, hnn, hwcM⟩ := hf
  have hnn' := (hnn h.cmdNoneInputNone).2
  have hivM := (hnn h.cmdNoneInputNone).1
  have hfrom : ∀ {w j}, sF.wireCmd w j = some (.input j) →
      ((sF.onInput i x).2.inputVal w j).isSome = true := fun hwf =>
    let ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h.cmdInputVal _ _ hwf)
    Option.isSome_iff_exists.mpr ⟨b, hivM _ _ b hb⟩
  refine ⟨hcap.trans h.capF, ?_, ?_, hnn',
    fun w j hj => hw.symm ▸ h.openedWire w j (hop ▸ hj),
    fun w j hj hwn =>
      (hwcO w j fun e => hi (e ▸ hj)).trans (h.corruptCmdNone w j hj (hw ▸ hwn)),
    fun j hj w => hw.symm ▸ h.readyEq j hj w,
    fun j hj => hab.symm ▸ h.abortedEq j hj,
    fun j hj w => hop.symm ▸ h.openedEq j hj w,
    fun j hj w hst => by
      obtain ⟨heq, hs⟩ := h.wireCmdStarted j hj w hst
      obtain ⟨op, hop'⟩ := Option.isSome_iff_exists.mp hs
      exact ⟨hop'.trans (hwcM w j op (heq.symm.trans hop')).symm, hs⟩,
    h.wireCmdNotStarted,
    fun j hj w r hos => by
      have hv0 := h.openStartedVote j hj w r hos
      cases x <;> dsimp only [AuthGMWState.onInput] <;> split_ifs <;> simp [hv0],
    h.openReadyStarted⟩
  · intro w j op hwo
    cases x with
    | gate w₀ g =>
      dsimp only [AuthGMWState.onInput] at hwo
      split at hwo
      · rename_i hg
        dsimp only at hwo
        split at hwo
        · cases hwo
          simpa [AuthGMWWireOp.inBounds, h.capF] using hg.2.1
        · exact h.cmdInBounds w j op hwo
      · exact h.cmdInBounds w j op hwo
    | _ =>
      dsimp only [AuthGMWState.onInput] at hwo
      repeat' (first
        | exact h.cmdInBounds w j op hwo | split at hwo | dsimp only at hwo | rfl | cases hwo)
  · intro w j hwo
    cases x with
    | commitInput w₀ owner b =>
      dsimp only [AuthGMWState.onInput] at hwo
      split at hwo
      · rename_i hg
        dsimp only at hwo
        by_cases hwi : w = w₀ ∧ j = i
        · obtain ⟨rfl, rfl⟩ := hwi
          simp only [and_self, ↓reduceIte, Option.some.injEq, AuthGMWWireOp.input.injEq] at hwo
          subst hwo
          simp [AuthGMWState.onInput, hg]
        · simp only [hwi, ↓reduceIte] at hwo
          exact hfrom hwo
      · exact hfrom hwo
    | _ =>
      dsimp only [AuthGMWState.onInput] at hwo
      repeat' (first | exact hfrom hwo | split at hwo | dsimp only at hwo | cases hwo)

private theorem party_onInput_match {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    (x : AuthGMWInput n) (ω : Coins n κ c)
    (hS : PivotStable κ c C (pivot C hH) s s sF (sF.onInput i x).2 ω ω) :
    let p := mkRealParty κ c C (pivot C hH) s sF ω i
    let res := p.onInput c i x
    res.1 = (sF.onInput i x).1 ∧
      res.2 = mkRealParty κ c C (pivot C hH) s (sF.onInput i x).2 ω i := by
  have hbase : mkRealParty κ c C (pivot C hH) s (sF.onInput i x).2 ω i =
      { mkRealParty κ c C (pivot C hH) s sF ω i with
        wireCmd := fun w => (sF.onInput i x).2.wireCmd w i
        inputVal := fun w => (sF.onInput i x).2.inputVal w i
        openVote := fun wr => (sF.onInput i x).2.openVote wr.1 wr.2 i
        opened := fun w =>
          if (sF.onInput i x).2.opened w i then (sF.onInput i x).2.wires w else none } := by
    by_cases h0 : i = pivot C hH
    · subst h0
      obtain ⟨v1, v2, v3, v4, v5, v6, _⟩ := hS.pivot_vals_eq hI rfl rfl
        (fun w h => Bool.eq_false_iff.mpr fun hr => by simp [hI.pwf0.readyShareCom w hr] at h)
        rfl (fun w t h => Bool.eq_false_iff.mpr fun hd => by
          have hc := hI.pwf0.sacCoinComWF w t
            (hI.pwf0.sacCoinOpenWF w t (hI.pwf0.sacDOpenWF w t hd))
          simp [hI.pwf0.sacProdWF w t hc.2] at h)
        rfl rfl (fun w t h => Bool.eq_false_iff.mpr fun ho => by
          simp [hI.pwf0.sacCoinOpenWF w t ho] at h) rfl
      simp only [mkRealParty, hi, ↓reduceIte, v1, v2, v3, v4, v5, v6]
    · simp only [mkRealParty, hi, h0, ↓reduceIte]
  have hfl : let p := mkRealParty κ c C (pivot C hH) s sF ω i
      p.wireCmd = (fun w => sF.wireCmd w i) ∧ p.inputVal = (fun w => sF.inputVal w i) ∧
      p.openVote = (fun wr => sF.openVote wr.1 wr.2 i) ∧
      p.opened = (fun w => if sF.opened w i then sF.wires w else none) ∧
      p.ready = (fun w => (sF.wires w).isSome) ∧ p.aborted = sF.aborted := by
    by_cases h0 : i = pivot C hH
    · subst h0
      simp [mkRealParty, hi, funext (hI.ideal.readyEq _ hi), hI.ideal.abortedEq _ hi]
    · simp [mkRealParty, hi, h0, funext (hI.ideal.readyEq i hi), hI.ideal.abortedEq i hi]
  obtain ⟨hwc, hiv, hov, hop, hrd, hab⟩ := hfl
  dsimp only
  rw [hbase]
  cases x with
  | commitInput w owner b =>
    simp only [AuthGMWPartyState.onInput, AuthGMWState.onInput, hwc, hiv, hov, hop, hI.ideal.capF]
    split_ifs with hg hio
    · subst hio
      exact ⟨rfl, by apply AuthGMWPartyState.ext <;> simp [funext_iff, Function.update_apply]⟩
    · exact ⟨rfl, by apply AuthGMWPartyState.ext <;> simp [funext_iff, Function.update_apply]⟩
    · exact ⟨rfl, by apply AuthGMWPartyState.ext <;> simp [hwc, hiv, hov, hop]⟩
  | gate w _ | openTo w _ =>
    simp only [AuthGMWPartyState.onInput, AuthGMWState.onInput, hwc, hiv, hov, hop, hI.ideal.capF]
    split_ifs <;> exact ⟨rfl, by apply AuthGMWPartyState.ext <;>
      simp [hwc, hiv, hov, hop, funext_iff, Prod.forall, Function.update_apply]⟩
  | queryWire w =>
    simp only [AuthGMWPartyState.onInput, AuthGMWState.onInput, hrd, hab, hI.ideal.capF]
    split_ifs <;> exact ⟨rfl, by
      apply AuthGMWPartyState.ext <;> simp [hwc, hiv, hov, hop, hrd, hab]⟩
  | queryOpen w =>
    simp only [AuthGMWPartyState.onInput, AuthGMWState.onInput, hop, hab, hI.ideal.capF]
    by_cases ho : sF.opened w i = true
    · simp only [ho, ↓reduceIte, hI.ideal.openedWire w i ho, and_true]
      split_ifs <;> exact ⟨rfl, by
        apply AuthGMWPartyState.ext <;> simp [hwc, hiv, hov, hop, hrd, hab]⟩
    · simp only [Bool.eq_false_iff.mpr ho, Bool.false_eq_true, ↓reduceIte,
        Option.isSome_none, and_false]
      split_ifs <;> exact ⟨rfl, by
        apply AuthGMWPartyState.ext <;> simp [hwc, hiv, hov, hop, hrd, hab]⟩

/-- Discharge `StepOK` for a party-port input `.inl (i, x)`. -/
theorem step_party (hI : Inv κ (cap κ) C hH s sF) (i : Fin n) (x : AuthGMWInput n) :
    StepOK cap κ C hH (.inl (i, x)) s sF := by
  by_cases hi : i ∈ C
  · exact step_det (rep := none)
      (fun ω => (closeEval_authGMWReal_party n cap κ C i x _ _).trans (ite_eq_left hi))
      ((closeEval_ideal_party cap κ C i x s sF).trans (ite_eq_left hi))
      hI le_rfl
  · obtain ⟨_, hw, hop, _, hwcO, hivO, hovO, hnn, _⟩ := AuthGMWState.onInput_frame i x sF
    have hivM := (hnn hI.ideal.cmdNoneInputNone).1
    refine step_det (rep := (sF.onInput i x).1) (s' := s) (sF' := (sF.onInput i x).2)
      (fun ω => ?_) ((closeEval_ideal_party cap κ C i x s sF).trans (ite_eq_right hi))
      { hI with
        ideal := idealWF_onInput hI.ideal hi x } le_rfl
    refine (closeEval_authGMWReal_party n cap κ C i x _ _).trans ?_
    rw [ite_eq_right hi]
    have hS : PivotStable κ (cap κ) C (pivot C hH) s s sF (sF.onInput i x).2 ω ω :=
      PivotStable.of_same_pivot hI (.refl s) rfl rfl rfl rfl
        (fun w v hv => hw ▸ hv)
        (fun w hst hwc => by
          have hfw := (hI.ideal.wireCmdStarted (pivot C hH) (pivot_notMem hH) w hst).1.symm.trans
            hwc
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hI.ideal.cmdInputVal w (pivot C hH) hfw)
          exact (hivM w (pivot C hH) b hb).trans hb.symm)
        (fun w h hh _ _ => by
          dsimp only [inShift]
          split_ifs with hwc
          · have hst : (s.st.party h).started w = true := by
              cases hs : (s.st.party h).started w
              · simp [hI.ideal.wireCmdNotStarted h hh w hs] at hwc
              · rfl
            have hfw := (hI.ideal.wireCmdStarted h hh w hst).1.symm.trans hwc
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hI.ideal.cmdInputVal w h hfw)
            rw [hb, hivM w h b hb]
          · rfl) ω
    obtain ⟨hr1, hr2⟩ := party_onInput_match hI hi x ω hS
    have hsnap : RealSnap.mk
        ((mkRealSnap κ (cap κ) C (pivot C hH) s sF ω).st.updParty i
          ((mkRealParty κ (cap κ) C (pivot C hH) s sF ω i).onInput (cap κ) i x).2)
        (mkRealMH κ (cap κ) C (pivot C hH) s sF ω)
        (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω) =
        mkRealSnap κ (cap κ) C (pivot C hH) s (sF.onInput i x).2 ω := by
      refine RealSnap.ext (AuthGMWHybridState.ext (funext fun k => ?_) rfl)
        (hS.mkRealMH_eq_of_eq hI rfl).symm (hS.mkRealHM_eq_of_eq hI rfl).symm
      dsimp only [AuthGMWHybridState.updParty, mkRealSnap]
      by_cases hki : k = i
      · subst hki
        exact (Function.update_self _ _ _).trans hr2
      · rw [Function.update_of_ne hki]
        by_cases hkC : k ∈ C
        · simp [mkRealParty, hkC]
        · by_cases hk0 : k = pivot C hH
          · subst hk0
            exact (hS.mkRealParty_pivot_eq hI rfl (fun w => hwcO w _ hki)
              (fun w => hivO w _ hki) (fun w r => hovO w r _ hki)
              (fun w => by rw [hop, hw])).symm
          · simp only [mkRealParty, hkC, hk0, ↓reduceIte,
              funext fun w => hwcO w k hki, funext fun w => hivO w k hki,
              show (fun wr : ℕ × Fin n => (sF.onInput i x).2.openVote wr.1 wr.2 k) =
                (fun wr => sF.openVote wr.1 wr.2 k) from funext fun ⟨w, r⟩ => hovO w r k hki,
              hop, hw]
    exact congrArg PMF.pure (Prod.ext hr1 (congrArg (packReal cap κ C) hsnap))

/-- Discharge `StepOK` for an adversary-routed party input `.inr (.inl (i, x))`. -/
theorem step_routedParty (hI : Inv κ (cap κ) C hH s sF) (i : Fin n) (x : AuthGMWInput n) :
    StepOK cap κ C hH (.inr (.inl (i, x))) s sF :=
  step_det (rep := (Sum.inl none : AuthGMWRealR n))
    (fun _ => closeEval_authGMWReal_routedParty n cap κ C i x _ _)
    (closeEval_ideal_routedParty cap κ C i x s sF) hI le_rfl

end Party

/-! ### Session `0` (`fMultiHCom n`) subroutine step -/

section SubMH

variable {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
  {hH : (Finset.univ \ C).Nonempty} {s : AuthGMWSimState n} {sF : AuthGMWState n}

private theorem subMono_mh {mh' : MultiHComState n}
    (hbm : ∀ k id b, (s.mh.bank k).bits id = some b → (mh'.bank k).bits id = some b) :
    SubMono s { s with mh := mh' } :=
  ⟨hbm, fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩

private theorem pivotStable_mh {c : ℕ} (hI : Inv κ c C hH s sF) {mh' : MultiHComState n}
    (hbm : ∀ k id b, (s.mh.bank k).bits id = some b → (mh'.bank k).bits id = some b)
    (ω : Coins n κ c) : PivotStable κ c C (pivot C hH) s { s with mh := mh' } sF sF ω ω :=
  PivotStable.of_same_pivot hI (subMono_mh hbm) rfl rfl rfl rfl (fun _ _ h => h)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) ω

private theorem inv_of_upd_mh {c : ℕ} (hI : Inv κ c C hH s sF) {mh' : MultiHComState n}
    (hM : MHSound κ c (pivot C hH) mh')
    (hbitsM : ∀ k id b, (s.mh.bank k).bits id = some b → (mh'.bank k).bits id = some b)
    (hHonBits : ∀ i ∉ C, (mh'.bank i).bits = (s.mh.bank i).bits)
    (hOpC : ∀ k ∈ C, ∀ ids v, (s.mh.bank k).opened ids = some v →
      (mh'.bank k).opened ids = some v) :
    Inv κ c C hH { s with mh := mh' } sF ∧
      totalBudget κ c C (pivot C hH) ({ s with mh := mh' }, sF) ≤
        totalBudget κ c C (pivot C hH) (s, sF) := by
  obtain ⟨hss, hbud⟩ := syncSac_and_budget_of_same_st (sF' := sF) hI (subMono_mh hbitsM) rfl rfl
    rfl hOpC (fun _ _ _ _ _ h => h)
  refine ⟨⟨{ hI.ideal with }, hM, hI.hm, hI.pwf,
    { hI.occ with
      mhOcc := fun i hi w sl hsl => by
        rw [hHonBits i hi]
        exact hI.occ.mhOcc i hi w sl hsl },
    { hI.np with
      mhVal := fun i hi hi0 w sl hsl hs => by
        rw [hHonBits i hi] at hs ⊢
        exact hI.np.mhVal i hi hi0 w sl hsl hs },
    hss⟩, hbud⟩

private theorem mh_upd_meta_prop {c : ℕ} {h₀ : Fin n} {mh : MultiHComState n}
    (hM : MHSound κ c h₀ mh) (sd : Fin n) (f : MultiHComBank n → MultiHComBank n)
    (hcap : (f (mh.bank sd)).cap = (mh.bank sd).cap)
    (hbits : (f (mh.bank sd)).bits = (mh.bank sd).bits)
    (hopen : (f (mh.bank sd)).opened = (mh.bank sd).opened)
    (hcd : ∀ r id, (f (mh.bank sd)).comDelivered (id, r) = true →
      (mh.bank sd).comDelivered (id, r) = true ∨ ((mh.bank sd).bits id).isSome = true) :
    let mh' : MultiHComState n := { bank := Function.update mh.bank sd (f (mh.bank sd)) }
    MHSound κ c h₀ mh' ∧
      (∀ k id b, (mh.bank k).bits id = some b → (mh'.bank k).bits id = some b) ∧
      (∀ k, (mh'.bank k).bits = (mh.bank k).bits) ∧
      (∀ k ids v, (mh.bank k).opened ids = some v → (mh'.bank k).opened ids = some v) := by
  have hbk : ∀ k, (({ bank := Function.update mh.bank sd (f (mh.bank sd)) } :
      MultiHComState n).bank k).bits = (mh.bank k).bits := fun k => by
    by_cases hk : k = sd
    · subst hk
      simpa using hbits
    · simp [hk]
  refine ⟨⟨fun k => by by_cases hk : k = sd <;> simp [hk, hcap, hM.cap],
    fun k r id hd => by
      rw [hbk k]
      by_cases hk : k = sd
      · subst hk
        simp only [Function.update_self] at hd
        exact (hcd r id hd).elim (hM.comDel k r id) _root_.id
      · exact hM.comDel k r id (by simpa [hk] using hd),
    fun k hk0 ids v ho => by
      have ho0 : (mh.bank k).opened ids = some v := by
        by_cases hk : k = sd
        · subst hk
          simpa [hopen] using ho
        · simpa [hk] using ho
      have h0 := hM.openSound k hk0 ids v ho0
      dsimp only [MultiHComBank.allCommitted] at h0 ⊢
      rw [hbk k]
      exact h0⟩,
    fun k id b h => by
      rw [hbk k]
      exact h,
    hbk,
    fun k ids v ho => by by_cases hk : k = sd <;> simpa [hk, hopen] using ho⟩

private theorem mkRealMH_upd_meta {c : ℕ} (hI : Inv κ c C hH s sF)
    {mh' : MultiHComState n} (hHonBits : ∀ i ∉ C, (mh'.bank i).bits = (s.mh.bank i).bits)
    (hbm : ∀ k id b, (s.mh.bank k).bits id = some b → (mh'.bank k).bits id = some b)
    (sd : Fin n) (f : MultiHComBank n → MultiHComBank n)
    (hfb : ∀ bk, (f bk).bits = bk.bits)
    (hfm : ∀ bk₁ bk₂, bk₁.cap = bk₂.cap → bk₁.comDelivered = bk₂.comDelivered →
      bk₁.opened = bk₂.opened → bk₁.openDelivered = bk₂.openDelivered →
      bk₁.aborted = bk₂.aborted →
      (f bk₁).cap = (f bk₂).cap ∧ (f bk₁).comDelivered = (f bk₂).comDelivered ∧
      (f bk₁).opened = (f bk₂).opened ∧ (f bk₁).openDelivered = (f bk₂).openDelivered ∧
      (f bk₁).aborted = (f bk₂).aborted)
    (hmh : mh' = { bank := Function.update s.mh.bank sd (f (s.mh.bank sd)) }) (ω : Coins n κ c) :
    let rmh := mkRealMH κ c C (pivot C hH) s sF ω
    ({ bank := Function.update rmh.bank sd (f (rmh.bank sd)) } : MultiHComState n) =
      mkRealMH κ c C (pivot C hH) { s with mh := mh' } sF ω := by
  have hS := pivotStable_mh hI hbm ω
  have hb0 := hS.mkRealMH_bank0_bits_eq hI (hHonBits (pivot C hH) (pivot_notMem hH))
  refine MultiHComState.ext (funext fun k => ?_)
  by_cases hk0 : k = pivot C hH
  · subst hk0
    obtain ⟨hc, hcd, hop, hod, hab⟩ := mkRealMH_meta κ c C (pivot C hH) s sF ω (pivot C hH)
    by_cases hks : pivot C hH = sd
    · subst hks
      obtain ⟨c1, c2, c3, c4, c5⟩ := hfm _ _ hc hcd hop hod hab
      refine MultiHComBank.ext ?_ ?_ ?_ ?_ ?_ ?_
      · simpa [mkRealMH, liftMH, hmh] using c1
      · simp only [Function.update_self, hfb, ← hb0]
      · simpa [mkRealMH, liftMH, hmh] using c2
      · simpa [mkRealMH, liftMH, hmh] using c3
      · simpa [mkRealMH, liftMH, hmh] using c4
      · simpa [mkRealMH, liftMH, hmh] using c5
    · obtain ⟨hc', hcd', hop', hod', hab'⟩ :=
        mkRealMH_meta κ c C (pivot C hH) { s with mh := mh' } sF ω (pivot C hH)
      have hbk0 : s.mh.bank (pivot C hH) = ({ s with mh := mh' }.mh.bank (pivot C hH)) := by
        rw [hmh]
        dsimp only
        rw [Function.update_of_ne hks]
      dsimp only
      rw [Function.update_of_ne hks]
      exact MultiHComBank.ext
        ((hc.trans (congrArg MultiHComBank.cap hbk0)).trans hc'.symm)
        hb0.symm
        ((hcd.trans (congrArg MultiHComBank.comDelivered hbk0)).trans hcd'.symm)
        ((hop.trans (congrArg MultiHComBank.opened hbk0)).trans hop'.symm)
        ((hod.trans (congrArg MultiHComBank.openDelivered hbk0)).trans hod'.symm)
        ((hab.trans (congrArg MultiHComBank.aborted hbk0)).trans hab'.symm)
  · by_cases hks : k = sd
    · subst hks
      dsimp only [mkRealMH, liftMH]
      update_simp [hmh, hk0]
    · dsimp only [mkRealMH, liftMH]
      simp only [hmh, Function.update_of_ne hk0, Function.update_of_ne hks]

private theorem step_sub_mh_finish (hI : Inv κ (cap κ) C hH s sF)
    (subQ : RoutedNetQ n (MultiHComInput n) (MultiHComBackdoor n))
    {mh' : MultiHComState n}
    (hstate : (routedPure C MultiHComState.stepInput MultiHComState.stepBackdoor subQ s.mh).2 =
      mh')
    (hM : MHSound κ (cap κ) (pivot C hH) mh')
    (hbitsM : ∀ k id b, (s.mh.bank k).bits id = some b → (mh'.bank k).bits id = some b)
    (hHonBits : ∀ i ∉ C, (mh'.bank i).bits = (s.mh.bank i).bits)
    (hOpC : ∀ k ∈ C, ∀ ids v, (s.mh.bank k).opened ids = some v →
      (mh'.bank k).opened ids = some v)
    (hmatch : ∀ ω, routedPure C MultiHComState.stepInput MultiHComState.stepBackdoor subQ
        (mkRealMH κ (cap κ) C (pivot C hH) s sF ω) =
      ((routedPure C MultiHComState.stepInput MultiHComState.stepBackdoor subQ s.mh).1,
        mkRealMH κ (cap κ) C (pivot C hH) { s with mh := mh' } sF ω)) :
    StepOK cap κ C hH (.inr (.inr (.sub 0 subQ))) s sF := by
  obtain ⟨hInv', hbud⟩ := inv_of_upd_mh hI hM hbitsM hHonBits hOpC
  refine step_det (rep := (Sum.inr (Sum.inr ⟨0, (routedPure C MultiHComState.stepInput
      MultiHComState.stepBackdoor subQ s.mh).1⟩) : AuthGMWRealR n))
    (s' := { s with mh := mh' }) (sF' := sF) (fun ω => ?_)
    ((closeEval_ideal_subNet_mh cap κ C subQ s sF).trans <| by
      dsimp only
      have hp : routedPure C MultiHComState.stepInput MultiHComState.stepBackdoor subQ s.mh =
          ((routedPure C MultiHComState.stepInput MultiHComState.stepBackdoor subQ s.mh).1,
            mh') :=
        Prod.ext rfl hstate
      rw [hp]
      rfl)
    hInv' hbud
  refine (closeEval_authGMWReal_subNet_multiHCom n cap κ C subQ _ _).trans ?_
  have hS := pivotStable_mh hI hbitsM ω
  change PMF.pure ((Sum.inr (Sum.inr ⟨0, (routedPure C MultiHComState.stepInput
      MultiHComState.stepBackdoor subQ (mkRealMH κ (cap κ) C (pivot C hH) s sF ω)).1⟩) :
      AuthGMWRealR n),
    ((mkRealSnap κ (cap κ) C (pivot C hH) s sF ω).st,
      Function.update (packSub cap κ C (mkRealMH κ (cap κ) C (pivot C hH) s sF ω)
          (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω)) 0
        (routedPure C MultiHComState.stepInput MultiHComState.stepBackdoor subQ
          (mkRealMH κ (cap κ) C (pivot C hH) s sF ω)).2)) = _
  rw [hmatch ω, update_packSub_zero]
  have hp := hS.mkRealParty_eq_of_eq hI rfl
  have hhm := hS.mkRealHM_eq_of_eq hI rfl
  refine congrArg PMF.pure (Prod.ext rfl ?_)
  change packReal cap κ C ⟨⟨mkRealParty κ (cap κ) C (pivot C hH) s sF ω, s.st.pub⟩,
      mkRealMH κ (cap κ) C (pivot C hH) { s with mh := mh' } sF ω,
      mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω⟩ =
    packReal cap κ C ⟨⟨mkRealParty κ (cap κ) C (pivot C hH) { s with mh := mh' } sF ω, s.st.pub⟩,
      mkRealMH κ (cap κ) C (pivot C hH) { s with mh := mh' } sF ω,
      mkRealHMEdge κ (cap κ) C (pivot C hH) { s with mh := mh' } sF ω⟩
  rw [hp, hhm]

private theorem step_sub_mh_noop (hI : Inv κ (cap κ) C hH s sF)
    (subQ : RoutedNetQ n (MultiHComInput n) (MultiHComBackdoor n))
    (hsim : (routedPure C MultiHComState.stepInput MultiHComState.stepBackdoor subQ s.mh).2 =
      s.mh)
    (hreal : ∀ ω, routedPure C MultiHComState.stepInput MultiHComState.stepBackdoor subQ
        (mkRealMH κ (cap κ) C (pivot C hH) s sF ω) =
      ((routedPure C MultiHComState.stepInput MultiHComState.stepBackdoor subQ s.mh).1,
        mkRealMH κ (cap κ) C (pivot C hH) s sF ω)) :
    StepOK cap κ C hH (.inr (.inr (.sub 0 subQ))) s sF := by
  refine step_sub_mh_finish hI subQ hsim hI.mh (fun _ _ _ h => h) (fun _ _ => rfl)
    (fun _ _ _ _ h => h) fun ω => ?_
  rw [hreal ω, ((pivotStable_mh hI (fun _ _ _ h => h) ω).mkRealMH_eq_of_eq hI rfl).symm]

private theorem step_sub_mh_backdoor_upd (hI : Inv κ (cap κ) C hH s sF)
    (bq : MultiHComBackdoor n) (sd : Fin n) (f : MultiHComBank n → MultiHComBank n)
    (g : MultiHComBank n → Bool)
    (hg : ∀ ω, g ((mkRealMH κ (cap κ) C (pivot C hH) s sF ω).bank sd) = g (s.mh.bank sd))
    (hstep : ∀ mh : MultiHComState n, mh.stepBackdoor bq = if g (mh.bank sd) then
      (none, { bank := Function.update mh.bank sd (f (mh.bank sd)) }) else (none, mh))
    (hcap : (f (s.mh.bank sd)).cap = (s.mh.bank sd).cap)
    (hfb : ∀ bk, (f bk).bits = bk.bits)
    (hopen : (f (s.mh.bank sd)).opened = (s.mh.bank sd).opened)
    (hcd : g (s.mh.bank sd) = true → ∀ r id, (f (s.mh.bank sd)).comDelivered (id, r) = true →
      (s.mh.bank sd).comDelivered (id, r) = true ∨ ((s.mh.bank sd).bits id).isSome = true)
    (hfm : ∀ bk₁ bk₂, bk₁.cap = bk₂.cap → bk₁.comDelivered = bk₂.comDelivered →
      bk₁.opened = bk₂.opened → bk₁.openDelivered = bk₂.openDelivered →
      bk₁.aborted = bk₂.aborted →
      (f bk₁).cap = (f bk₂).cap ∧ (f bk₁).comDelivered = (f bk₂).comDelivered ∧
      (f bk₁).opened = (f bk₂).opened ∧ (f bk₁).openDelivered = (f bk₂).openDelivered ∧
      (f bk₁).aborted = (f bk₂).aborted) :
    StepOK cap κ C hH (.inr (.inr (.sub 0 (.inr bq)))) s sF := by
  by_cases hgs : g (s.mh.bank sd) = true
  · obtain ⟨hM, hbm, hbk, hbo⟩ := mh_upd_meta_prop hI.mh sd f hcap (hfb _) hopen (hcd hgs)
    refine step_sub_mh_finish hI (.inr bq) (by simp [routedPure_inr, hstep, hgs]) hM hbm
      (fun i _ => hbk i) (fun k _ => hbo k) fun ω => ?_
    simp only [routedPure_inr, hstep, hg ω, ite_eq_left hgs]
    exact Prod.ext rfl (mkRealMH_upd_meta hI (fun i _ => hbk i) hbm sd f hfb hfm rfl ω)
  · exact step_sub_mh_noop hI (.inr bq) (by simp [routedPure_inr, hstep, hgs])
      fun ω => by simp [routedPure_inr, hstep, hg ω, hgs]

private theorem step_sub_mh_backdoor (hI : Inv κ (cap κ) C hH s sF)
    (bq : MultiHComBackdoor n) :
    StepOK cap κ C hH (.inr (.inr (.sub 0 (.inr bq)))) s sF := by
  cases bq with
  | queryCommit sd id =>
    refine step_sub_mh_noop hI (.inr (.queryCommit sd id))
      (by simp [routedPure_inr, MultiHComState.stepBackdoor]) fun ω => by
      simp [routedPure_inr, MultiHComState.stepBackdoor, mkRealMH_bits_isSome,
        (mkRealMH_meta κ (cap κ) C (pivot C hH) s sF ω sd).2.2.2.2]
  | queryOpen sd ids =>
    refine step_sub_mh_noop hI (.inr (.queryOpen sd ids))
      (by simp [routedPure_inr, MultiHComState.stepBackdoor]) fun ω => by
      simp [routedPure_inr, MultiHComState.stepBackdoor,
        (mkRealMH_meta κ (cap κ) C (pivot C hH) s sF ω sd).2.2.1,
        (mkRealMH_meta κ (cap κ) C (pivot C hH) s sF ω sd).2.2.2.2]
  | deliverCommit sd id r =>
    refine step_sub_mh_backdoor_upd hI (.deliverCommit sd id r) sd
      (fun bk => { bk with comDelivered := Function.update bk.comDelivered (id, r) true })
      (fun bk => decide (r ≠ sd) && !bk.aborted && (bk.bits id).isSome)
      (fun ω => by simp [(mkRealMH_meta κ (cap κ) C (pivot C hH) s sF ω sd).2.2.2.2,
        mkRealMH_bits_isSome]) (fun _ => rfl) rfl (fun _ => rfl) rfl (fun hg r' id' hd => ?_)
      fun _ _ a b c d e => by simp [a, b, c, d, e]
    by_cases hp : (id', r') = (id, r)
    · cases hp
      exact .inr (Bool.and_eq_true_iff.mp hg).2
    · exact .inl (by simpa [Function.update_of_ne hp] using hd)
  | deliverOpen sd ids r =>
    exact step_sub_mh_backdoor_upd hI (.deliverOpen sd ids r) sd
      (fun bk => { bk with openDelivered := Function.update bk.openDelivered (ids, r) true })
      (fun bk => decide (r ≠ sd) && !bk.aborted && (bk.opened ids).isSome)
      (fun ω => by
        obtain ⟨_, _, hop, _, hab⟩ := mkRealMH_meta κ (cap κ) C (pivot C hH) s sF ω sd
        simp [hop, hab]) (fun _ => rfl) rfl (fun _ => rfl) rfl (fun _ _ _ hd => .inl hd)
      fun _ _ a b c d e => by simp [a, b, c, d, e]
  | abort sd =>
    exact step_sub_mh_backdoor_upd hI (.abort sd) sd (fun bk => { bk with aborted := true })
      (fun _ => true) (fun _ => rfl) (fun _ => rfl) rfl (fun _ => rfl) rfl (fun _ _ _ hd => .inl hd)
      (fun _ _ a b c d _ => by simp [a, b, c, d])

/-- Discharge `StepOK` for a direct `fMultiHCom n` subroutine query. -/
theorem step_sub_mh (hI : Inv κ (cap κ) C hH s sF)
    (subQ : RoutedNetQ n (MultiHComInput n) (MultiHComBackdoor n)) :
    StepOK cap κ C hH (.inr (.inr (.sub 0 subQ))) s sF := by
  rcases subQ with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · have hi0 : i ≠ pivot C hH := fun h => pivot_notMem hH (h ▸ hi)
      have hmk : ∀ (y : MultiHComInput n) (mh' : MultiHComState n) ω,
          ((mkRealMH κ (cap κ) C (pivot C hH) s sF ω).stepInput i y).2 = mh' →
          routedPure C MultiHComState.stepInput MultiHComState.stepBackdoor (.inl (i, y))
            (mkRealMH κ (cap κ) C (pivot C hH) s sF ω) =
            ((routedPure C MultiHComState.stepInput MultiHComState.stepBackdoor (.inl (i, y))
              s.mh).1, mh') := fun y mh' ω heq => by
        simp only [routedPure_inl, hi, ↓reduceIte]
        exact Prod.ext (congrArg Sum.inl (mhReply_mkRealMH _ _ _ _ s sF ω i y)) heq
      have hnoop y (hs : ∀ mh : MultiHComState n, (mh.stepInput i y).2 = mh) :=
        step_sub_mh_noop hI (.inl (i, y)) (by simp [routedPure_inl, hi, hs])
          fun ω => hmk y _ ω (hs _)
      cases x with
      | commit id b =>
        have hbm := fun (k : Fin n) id' b' (h : (s.mh.bank k).bits id' = some b') =>
          mhCommit_bits_mono s.mh i id b h
        refine step_sub_mh_finish hI (.inl (i, .commit id b))
          (by simp [routedPure_inl, hi, MultiHComState.stepInput, mhCommit])
          (hI.mh.commit i id b) hbm (fun k _ => by
            dsimp only [mhCommit, MultiHComState.stepInput]
            split_ifs <;> update_simp [show k ≠ i from fun h => ‹k ∉ C› (h ▸ hi)])
          (fun k _ _ _ ho => by
            dsimp only [mhCommit, MultiHComState.stepInput] at ho ⊢
            split_ifs at * <;> by_cases hki : k = i <;> simp_all)
          fun ω => hmk _ _ ω <| by
            dsimp only [MultiHComState.stepInput]
            rw [mkRealMH_bank_of_ne _ _ _ hi0 s sF ω]
            split_ifs with hg
            · exact ((pivotStable_mh hI hbm ω).mkRealMH_upd_other hI hi0 _
                (by simp [mhCommit, MultiHComState.stepInput, hg])).symm
            · exact ((pivotStable_mh hI hbm ω).mkRealMH_eq_of_eq hI
                (by simp [mhCommit, MultiHComState.stepInput, hg])).symm
      | openLin ids =>
        by_cases hall : (s.mh.bank i).allCommitted ids = true
        · let v := xorBits (s.mh.bank i).bits ids
          have hbm : ∀ k id b, (s.mh.bank k).bits id = some b →
              ((mhSetOpened s.mh i ids v).bank k).bits id = some b := fun k id b h => by
            rwa [mhSetOpened_bits]
          refine step_sub_mh_finish hI (.inl (i, .openLin ids))
            (by simpa [routedPure_inl, hi, mhSetOpened] using
              congrArg Prod.snd (MultiHComState.stepInput_openLin_eq hall))
            (hI.mh.setOpened i ids v fun _ => ⟨hall, rfl⟩) hbm
            (fun k _ => mhSetOpened_bits s.mh i ids v k)
            (fun k hk ids' v' ho => by
              by_cases hki : k = i <;> by_cases hid : ids' = ids <;> simp_all [mhSetOpened, v,
                (hI.mh.openSound k (fun h => pivot_notMem hH (h ▸ hk)) ids' v' ho).2])
            fun ω => hmk _ _ ω <| by
              have hbank := mkRealMH_bank_of_ne κ (cap κ) C hi0 s sF ω
              rw [MultiHComState.stepInput_openLin_eq (hbank ▸ hall), hbank]
              exact ((pivotStable_mh hI hbm ω).mkRealMH_upd_other hI hi0 _ rfl).symm
        · exact step_sub_mh_noop hI (.inl (i, .openLin ids))
            (by simp [routedPure_inl, hi, MultiHComState.stepInput, hall]) fun ω => hmk _ _ ω <| by
              simp [MultiHComState.stepInput, mkRealMH_bank_of_ne _ _ _ hi0 s sF ω, hall]
      | queryCommit sender id => exact hnoop _ (fun mh => mh.stepInput_queryCommit_snd i sender id)
      | queryOpen sender ids => exact hnoop _ (fun mh => mh.stepInput_queryOpen_snd i sender ids)
    · exact step_sub_mh_noop hI (.inl (i, x)) (by simp [routedPure_inl, hi])
        fun ω => by simp [routedPure_inl, hi]
  · exact step_sub_mh_backdoor hI bq

end SubMH

/-! ### Pairwise `fHComMul` subroutine step (`e.succ`) -/

section SubPair

variable {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
  {hH : (Finset.univ \ C).Nonempty} {s : AuthGMWSimState n} {sF : AuthGMWState n}

theorem subMono_upd_hm (e : Fin (pairCount n)) {hs' : HComMulState}
    (hb : ∀ r id b, ((s.hm e).hcomAnd.hcom.bank r).bits id = some b →
      (hs'.hcomAnd.hcom.bank r).bits id = some b)
    (hq : ∀ mId r sp, ((s.hm e).mulSlots mId).req r = some sp →
      (hs'.mulSlots mId).req r = some sp)
    (hsh : ∀ mId uv, ((s.hm e).mulSlots mId).shares = some uv →
      (hs'.mulSlots mId).shares = some uv)
    (hd : ∀ mId r, ((s.hm e).mulSlots mId).delivered r = true →
      (hs'.mulSlots mId).delivered r = true) :
    SubMono s { s with hm := Function.update s.hm e hs' } :=
  ⟨fun _ _ _ h => h,
   fun e' r id b h => by
     by_cases he : e' = e
     · subst he
       simpa using hb r id b h
     · simpa [Function.update_of_ne he] using h,
   fun e' m r sp h => by
     by_cases he : e' = e
     · subst he
       simpa using hq m r sp h
     · simpa [Function.update_of_ne he] using h,
   fun e' m uv h => by
     by_cases he : e' = e
     · subst he
       simpa using hsh m uv h
     · simpa [Function.update_of_ne he] using h,
   fun e' m r h => by
     by_cases he : e' = e
     · subst he
       simpa using hd m r h
     · simpa [Function.update_of_ne he] using h⟩

theorem inv_of_upd_hm {c : ℕ} (hI : Inv κ c C hH s sF)
    (e : Fin (pairCount n)) {hs' : HComMulState}
    (hE : HMEdgeSound κ c C (pivot C hH) e hs')
    (hsub : SubMono s { s with hm := Function.update s.hm e hs' })
    (hOpC : ∀ r, edgeParty e r ∈ C → ∀ ids v,
      ((s.hm e).hcomAnd.hcom.bank r).opened ids = some v →
      (hs'.hcomAnd.hcom.bank r).opened ids = some v)
    (hHonZero : ∀ r, edgeParty e r ∉ C →
      (hs'.hcomAnd.hcom.bank r).bits mpGMWPairZero =
        ((s.hm e).hcomAnd.hcom.bank r).bits mpGMWPairZero)
    (hHonOcc : ∀ r, edgeParty e r ∉ C → ∀ w sl, sl.inBounds κ →
      ((hs'.hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl)).isSome =
        honPairOcc κ (edgeParty e r) (edgeParty e (1 - r))
          (s.st.party (edgeParty e r)) hs' r w sl)
    (hHonDir : ∀ r, edgeParty e r ∉ C → edgeParty e r ≠ pivot C hH → ∀ w sl, sl.inBounds κ → ∀ b,
      honPairDirectVal (edgeParty e r) (edgeParty e (1 - r))
        (s.st.party (edgeParty e r)) w sl = some b →
      (hs'.hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl) =
        ((s.hm e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl))
    (hHonReq : ∀ r, edgeParty e r ∉ C → ∀ mId,
      (hs'.mulSlots mId).req r = ((s.hm e).mulSlots mId).req r)
    (hHonOpen : ∀ r, edgeParty e r ∉ C →
      (hs'.hcomAnd.hcom.bank r).opened = ((s.hm e).hcomAnd.hcom.bank r).opened) :
    let s' := { s with hm := Function.update s.hm e hs' }
    Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  obtain ⟨hss, hbud⟩ := syncSac_and_budget_of_same_st (sF' := sF) hI hsub rfl rfl rfl
    (fun _ _ _ _ h => h) fun e' r hr ids v ho => match eq_or_ne e' e with
    | .inl rfl => by simpa using hOpC r hr ids v (by simpa using ho)
    | .inr he => by simpa [he] using ho
  have hms : ∀ {i j : Fin n} (hne : i ≠ j) {mId : ℕ},
      ((s.hm (findPair i j hne)).mulSlots mId).delivered (pairRoleOf i j) = true →
      pairMulShare s.hm i j hne mId = pairMulShare (Function.update s.hm e hs') i j hne mId :=
    fun {i j} hne {mId} hd => let ⟨_, _, _, huv, _⟩ := hI.hm.delivSound _ _ _ hd
      (hsub.pairMulShare_eq hne (by simp [huv])).symm
  refine ⟨⟨{ hI.ideal with }, hI.mh, hI.hm.update e hE, hI.pwf,
    { hI.occ with
      pairZeroOcc := fun e' r hr => match eq_or_ne e' e with
        | .inl rfl => by simpa [hHonZero r hr] using hI.occ.pairZeroOcc e' r hr
        | .inr he => by simpa [he] using hI.occ.pairZeroOcc e' r hr
      pairOcc := fun e' r hr w sl hsl => match eq_or_ne e' e with
        | .inl rfl => by simp [hHonOcc r hr w sl hsl]
        | .inr he => by simp [he, hI.occ.pairOcc e' r hr w sl hsl]
      mulReq := fun e' r hr w mid hm => match eq_or_ne e' e with
        | .inl rfl => by simpa [hHonReq r hr] using hI.occ.mulReq e' r hr w mid hm
        | .inr he => by simpa [he] using hI.occ.mulReq e' r hr w mid hm
      inOwnerDeliv := fun i hi w hsc hwc j hne =>
        hsub.hmDeliv _ _ _ (hI.occ.inOwnerDeliv i hi w hsc hwc j hne)
      inOtherDeliv := fun i hi w o hsc hwc hne =>
        hsub.hmDeliv _ _ _ (hI.occ.inOtherDeliv i hi w o hsc hwc hne)
      andDeliv := fun i hi w w₁ w₂ hsc hwc j hne =>
        ⟨hsub.hmDeliv _ _ _ (hI.occ.andDeliv i hi w w₁ w₂ hsc hwc j hne).1,
         hsub.hmDeliv _ _ _ (hI.occ.andDeliv i hi w w₁ w₂ hsc hwc j hne).2⟩
      sacProdDeliv := fun i hi w t hsp j hne =>
        ⟨hsub.hmDeliv _ _ _ (hI.occ.sacProdDeliv i hi w t hsp j hne).1,
         hsub.hmDeliv _ _ _ (hI.occ.sacProdDeliv i hi w t hsp j hne).2⟩
      openSentDeliv := fun i hi w r hne hos =>
        hsub.hmDeliv _ _ _ (hI.occ.openSentDeliv i hi w r hne hos)
      linOpenInv := fun e' r hr w rRole d ho => match eq_or_ne e' e with
        | .inl rfl => hI.occ.linOpenInv e' r hr w rRole d (by simpa [hHonOpen r hr] using ho)
        | .inr he => hI.occ.linOpenInv e' r hr w rRole d (by simpa [he] using ho) },
    { hI.np with
      pairZeroVal := fun e' r hr hz => match eq_or_ne e' e with
        | .inl rfl => by simpa [hHonZero r hr] using hI.np.pairZeroVal e' r hr hz
        | .inr he => by simpa [he] using hI.np.pairZeroVal e' r hr hz
      pairVal := fun e' r hr hr0 w sl hsl b hb hs => match eq_or_ne e' e with
        | .inl rfl => by
          simpa [hHonDir r hr hr0 w sl hsl b hb] using hI.np.pairVal e' r hr hr0 w sl hsl b hb
            (by simpa [hHonDir r hr hr0 w sl hsl b hb] using hs)
        | .inr he =>
          by simpa [he] using hI.np.pairVal e' r hr hr0 w sl hsl b hb (by simpa [he] using hs)
      inOwnerShare := fun i hi hi0 w hsc hwc =>
        (hI.np.inOwnerShare i hi hi0 w hsc hwc).trans <| xorPeers_congr fun j hj => by
          simp [hj.symm, hms hj.symm (hI.occ.inOwnerDeliv i hi w hsc hwc j hj.symm)]
      andShare := fun i hi hi0 w w₁ w₂ hsc hwc => (hI.np.andShare i hi hi0 w w₁ w₂ hsc hwc).trans <|
        congrArg _ <| xorPeers_congr fun j hj =>
          let ⟨d1, d2⟩ := hI.occ.andDeliv i hi w w₁ w₂ hsc hwc j hj.symm
          by simp [hj.symm, hms hj.symm d1, hms hj.symm d2]
      sacProdEq := fun i hi hi0 w w₁ w₂ t hsp hwc =>
        (hI.np.sacProdEq i hi hi0 w w₁ w₂ t hsp hwc).trans <| congrArg _ <|
          xorPeers_congr fun j hj =>
            let ⟨d1, d2⟩ := hI.occ.sacProdDeliv i hi w t hsp j hj.symm
            by simp [hj.symm, hms hj.symm d1, hms hj.symm d2] },
    hss⟩, hbud⟩

theorem mkRealSnap_upd_hm {c : ℕ} (hI : Inv κ c C hH s sF)
    (e : Fin (pairCount n)) {hs' target : HComMulState} {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s { s with hm := Function.update s.hm e hs' } sF sF ω ω')
    (hedge : mkRealHMEdge κ c C (pivot C hH) { s with hm := Function.update s.hm e hs' } sF ω' e =
      target) :
    { mkRealSnap κ c C (pivot C hH) s sF ω with
      hm := Function.update (mkRealHMEdge κ c C (pivot C hH) s sF ω) e target } =
      mkRealSnap κ c C (pivot C hH) { s with hm := Function.update s.hm e hs' } sF ω' := by
  refine RealSnap.ext
    (AuthGMWHybridState.ext (hS.mkRealParty_eq_of_eq hI rfl).symm rfl)
    (hS.mkRealMH_eq_of_eq hI rfl).symm (funext fun e' => ?_)
  dsimp only [mkRealSnap]
  by_cases he : e' = e
  · subst he
    simpa using hedge.symm
  · rw [Function.update_of_ne he]
    exact (hS.mkRealHMEdge_eq_of_eq hI (Function.update_of_ne he _ _)).symm

private theorem pivotStable_hm {c : ℕ} (hI : Inv κ c C hH s sF) {e : Fin (pairCount n)}
    {hs' : HComMulState} (hsub : SubMono s { s with hm := Function.update s.hm e hs' })
    (ω : Coins n κ c) :
    PivotStable κ c C (pivot C hH) s { s with hm := Function.update s.hm e hs' } sF sF ω ω :=
  PivotStable.of_same_pivot hI hsub rfl rfl rfl rfl (fun _ _ h => h) (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) ω

private theorem one_sub_eq_of_ne {role r0 : Fin 2} (hne : role ≠ r0) : 1 - r0 = role := by
  fin_cases role <;> fin_cases r0 <;> simp at hne ⊢

theorem step_pair_det (hI : Inv κ (cap κ) C hH s sF) (e : Fin (pairCount n))
    (subQ : RoutedNetQ n HComMulInput HComMulBackdoor)
    (out : RoutedNetR HComMulOutput HComMulBackR) (hs' : HComMulState)
    (hsim : simPairRouted κ C e subQ (s.hm e) = pure (out, hs'))
    (hreal : ∀ ω, (realPairRouted C e subQ
        (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e)).eval =
      PMF.pure (out, mkRealHMEdge κ (cap κ) C (pivot C hH)
        { s with hm := Function.update s.hm e hs' } sF ω e))
    (hsub : SubMono s { s with hm := Function.update s.hm e hs' })
    (hInv' : Inv κ (cap κ) C hH { s with hm := Function.update s.hm e hs' } sF)
    (hbud : totalBudget κ (cap κ) C (pivot C hH)
        ({ s with hm := Function.update s.hm e hs' }, sF) ≤
      totalBudget κ (cap κ) C (pivot C hH) (s, sF)) :
    StepOK cap κ C hH (.inr (.inr (.sub e.succ subQ))) s sF :=
  step_det (rep := (Sum.inr (Sum.inr ⟨e.succ, out⟩) : AuthGMWRealR n))
    (fun ω => (closeEval_real_subNet_pair cap κ C e subQ _).trans <| by
      change (realPairRouted C e subQ (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e)).eval.map
          _ = _
      rw [hreal ω, PMF.pure_map]
      exact congrArg
        (fun r => PMF.pure ((.inr (.inr ⟨e.succ, out⟩) : AuthGMWRealR n), packReal cap κ C r))
        (mkRealSnap_upd_hm hI e (pivotStable_hm hI hsub ω) rfl))
    ((closeEval_ideal_subNet_pair cap κ C e subQ s sF).trans <| by
      rw [hsim, ProbComp.eval_pure, PMF.pure_map]
      rfl)
    hInv' hbud

theorem step_pair_noop (hI : Inv κ (cap κ) C hH s sF) (e : Fin (pairCount n))
    (subQ : RoutedNetQ n HComMulInput HComMulBackdoor)
    (out : RoutedNetR HComMulOutput HComMulBackR)
    (hsim : (simPairRouted κ C e subQ (s.hm e)).eval = PMF.pure (out, s.hm e))
    (hreal : ∀ ω, (realPairRouted C e subQ
        (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e)).eval =
      PMF.pure (out, mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e)) :
    StepOK cap κ C hH (.inr (.inr (.sub e.succ subQ))) s sF :=
  step_det (rep := (Sum.inr (Sum.inr ⟨e.succ, out⟩) : AuthGMWRealR n))
    (fun ω => (closeEval_real_subNet_pair cap κ C e subQ _).trans <| by
      change (realPairRouted C e subQ (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e)).eval.map
          _ = _
      rw [hreal ω, PMF.pure_map]
      simp [mkReal, mkRealSnap, Function.update_eq_self])
    ((closeEval_ideal_subNet_pair cap κ C e subQ s sF).trans <| by
      rw [hsim, PMF.pure_map, Function.update_eq_self]
      rfl)
    hI le_rfl

private theorem mkRealHMEdge_eq_of_hcom_meta {c : ℕ} (hI : Inv κ c C hH s sF)
    (e : Fin (pairCount n)) {hs' : HComMulState} {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s
      { s with hm := Function.update s.hm e hs' } sF sF ω ω')
    (rhsAnd : HComAndState) (hcor : hs'.corrupt = (s.hm e).corrupt)
    (hand : rhsAnd.andSlots = hs'.hcomAnd.andSlots)
    (hbm : ∀ r, (rhsAnd.hcom.bank r).cap = (hs'.hcomAnd.hcom.bank r).cap ∧
      (rhsAnd.hcom.bank r).comDelivered = (hs'.hcomAnd.hcom.bank r).comDelivered ∧
      (rhsAnd.hcom.bank r).opened = (hs'.hcomAnd.hcom.bank r).opened ∧
      (rhsAnd.hcom.bank r).openDelivered = (hs'.hcomAnd.hcom.bank r).openDelivered ∧
      (rhsAnd.hcom.bank r).aborted = (hs'.hcomAnd.hcom.bank r).aborted)
    (hbitsR : ∀ r, (rhsAnd.hcom.bank r).bits =
      ((mkRealHMEdge κ c C (pivot C hH) s sF ω e).hcomAnd.hcom.bank r).bits)
    (hbitsS : ∀ r, (hs'.hcomAnd.hcom.bank r).bits = ((s.hm e).hcomAnd.hcom.bank r).bits)
    (hmulS : hs'.mulSlots = (s.hm e).mulSlots) :
    { mkRealHMEdge κ c C (pivot C hH) s sF ω e with hcomAnd := rhsAnd } =
      mkRealHMEdge κ c C (pivot C hH)
        { s with hm := Function.update s.hm e hs' } sF ω' e := by
  dsimp only
  cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) with
  | none =>
    refine HComMulState.ext (by simp [mkRealHMEdge, liftEdge, hpi, hcor])
      (congrArg₂ HComAndState.mk (congrArg HCom2State.mk (funext fun r => ?_))
        (by simp [mkRealHMEdge, liftEdge, hpi, hand]))
      (by simp [mkRealHMEdge, liftEdge, hpi, hmulS])
    obtain ⟨c1, c2, c3, c4, c5⟩ := hbm r
    simp only [mkRealHMEdge, liftEdge, hpi, Function.update_self]
    exact HComState.ext c1
      (by simpa [mkRealHMEdge, liftEdge, hpi, hbitsS r] using hbitsR r) c2 c3 c4 c5
  | some r0 =>
    refine (hS.mkRealHMEdge_of_bank_mul hI hpi
      (target := { mkRealHMEdge κ c C (pivot C hH) s sF ω e with hcomAnd := rhsAnd })
      (by simp [mkRealHMEdge, liftEdge, hpi, hcor]) (by simp [hand])
      (fun r => by
        simpa only [Function.update_self] using
          ⟨(hbm r).1.symm, (hbm r).2.1.symm, (hbm r).2.2.1.symm,
            (hbm r).2.2.2.1.symm, (hbm r).2.2.2.2.symm⟩)
      (fun id => by
        simpa only [Function.update_self, hbitsS r0, hbitsR r0] using
          hS.map_pairBit0_eq hI hpi id)
      (fun id => by
        simpa only [Function.update_self, hbitsS (1 - r0), hbitsR (1 - r0)] using
          hS.map_peerPairBit_eq hI hpi id)
      (fun m => by simp [hmulS, mkRealHMEdge, liftEdge, hpi]) (fun _ _ => rfl)
      fun m hne => absurd (by simp [hmulS]) hne).symm

private theorem step_pair_corrupt_det (hI : Inv κ (cap κ) C hH s sF) (e : Fin (pairCount n))
    {i : Fin n} (hi : i ∈ C) {role : Fin 2}
    (hpiI : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i = some role)
    {x : HComMulInput} {hs' : HComMulState}
    (hE : HMEdgeSound κ (cap κ) C (pivot C hH) e hs')
    (hsub : SubMono s { s with hm := Function.update s.hm e hs' })
    (hbk : ∀ r, r ≠ role → hs'.hcomAnd.hcom.bank r = (s.hm e).hcomAnd.hcom.bank r)
    (hq : ∀ r, r ≠ role → ∀ m, (hs'.mulSlots m).req r = ((s.hm e).mulSlots m).req r)
    (hoc : ∀ m, (hs'.mulSlots m).outCommitted = ((s.hm e).mulSlots m).outCommitted)
    (hop : ∀ ids v, ((s.hm e).hcomAnd.hcom.bank role).opened ids = some v →
      (hs'.hcomAnd.hcom.bank role).opened ids = some v)
    (hsim : (s.hm e).stepInput role x = (none, hs'))
    (hreal : ∀ ω, PivotStable κ (cap κ) C (pivot C hH) s
        { s with hm := Function.update s.hm e hs' } sF sF ω ω →
      (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e).stepInput role x =
        (none, mkRealHMEdge κ (cap κ) C (pivot C hH)
          { s with hm := Function.update s.hm e hs' } sF ω e)) :
    StepOK cap κ C hH (.inr (.inr (.sub e.succ (.inl (i, x))))) s sF := by
  have hrole : edgeParty e role = i := pairEmb_of_pairIndex_eq_some hpiI
  have hroleC : edgeParty e role ∈ C := hrole.symm ▸ hi
  have hneHon : ∀ r, edgeParty e r ∉ C → r ≠ role := fun r hr h => hr (h ▸ hroleC)
  obtain ⟨hInv', hbud⟩ := inv_of_upd_hm hI e hE hsub
    (fun r _ ids v ho => by
      by_cases hr : r = role
      · subst hr
        exact hop ids v ho
      · rwa [hbk r hr])
    (fun r hr => by rw [hbk r (hneHon r hr)])
    (fun r hr w sl hsl => by
      rw [hbk r (hneHon r hr), hI.occ.pairOcc e r hr w sl hsl]
      cases sl <;> simp [honPairOcc, hoc])
    (fun r hr _ _ _ _ _ _ => by rw [hbk r (hneHon r hr)])
    (fun r hr m => hq r (hneHon r hr) m)
    (fun r hr => by rw [hbk r (hneHon r hr)])
  refine step_pair_det hI e _ (.inl none) hs'
    (by simp [simPairRouted, hi, hpiI, hsim]) (fun ω => ?_) hsub hInv' hbud
  simp [realPairRouted, hi, hpiI, hreal ω (pivotStable_hm hI hsub ω), ProbComp.eval_pure]

private theorem step_pair_corrupt_noop (hI : Inv κ (cap κ) C hH s sF) (e : Fin (pairCount n))
    {i : Fin n} (hi : i ∈ C) {role : Fin 2}
    (hpiI : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i = some role)
    (x : HComMulInput) (out : Option HComMulOutput)
    (hsim : (s.hm e).stepInput role x = (out, s.hm e))
    (hreal : ∀ ω, (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e).stepInput role x =
      (out, mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e)) :
    StepOK cap κ C hH (.inr (.inr (.sub e.succ (.inl (i, x))))) s sF :=
  step_pair_noop hI e _ (.inl out)
    (by simp [simPairRouted, hi, hpiI, hsim, ProbComp.eval_pure])
    (fun ω => by simp [realPairRouted, hi, hpiI, hreal ω, ProbComp.eval_pure])

private theorem mkRealHMEdge_bank_of_corrupt {c : ℕ} (s : AuthGMWSimState n) (sF : AuthGMWState n)
    (ω : Coins n κ c) (e : Fin (pairCount n)) {role : Fin 2}
    (hC : edgeParty e role ∈ C) (h0 : edgeParty e role ≠ pivot C hH) :
    (mkRealHMEdge κ c C (pivot C hH) s sF ω e).hcomAnd.hcom.bank role =
      (s.hm e).hcomAnd.hcom.bank role := by
  dsimp only [mkRealHMEdge, liftEdge]
  cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) with
  | none => rfl
  | some r0 =>
    have hne : role ≠ r0 := fun h => h0 (h ▸ pairEmb_of_pairIndex_eq_some hpi)
    simp [hne, one_sub_eq_of_ne hne, hC]

private theorem step_sub_pair_corrupt_bank_noop (hI : Inv κ (cap κ) C hH s sF)
    (e : Fin (pairCount n)) {i : Fin n} (hi : i ∈ C) {role : Fin 2}
    (hpiI : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i = some role)
    (hroleC : edgeParty e role ∈ C) (hrole0 : edgeParty e role ≠ pivot C hH)
    (x : HComMulInput)
    (hf : ∀ hs : HComMulState,
      hs.hcomAnd.hcom.bank role = (s.hm e).hcomAnd.hcom.bank role →
      hs.stepInput role x = (none, hs)) :
    StepOK cap κ C hH (.inr (.inr (.sub e.succ (.inl (i, x))))) s sF :=
  step_pair_corrupt_noop hI e hi hpiI x none (hf _ rfl) fun ω =>
    hf _ (mkRealHMEdge_bank_of_corrupt (κ := κ) (c := cap κ) s sF ω e hroleC hrole0)

private theorem step_sub_pair_corrupt_commit (hI : Inv κ (cap κ) C hH s sF)
    (e : Fin (pairCount n)) {i : Fin n} (hi : i ∈ C) {role : Fin 2}
    (hpiI : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i = some role)
    (hroleC : edgeParty e role ∈ C) (hrole0 : edgeParty e role ≠ pivot C hH)
    (hE0 : HMEdgeSound κ (cap κ) C (pivot C hH) e (s.hm e)) (id : ℕ) (b : Bool) :
    StepOK cap κ C hH (.inr (.inr (.sub e.succ (.inl (i, .commit id b))))) s sF := by
  by_cases hg : id < ((s.hm e).hcomAnd.hcom.bank role).cap ∧
      ((s.hm e).hcomAnd.hcom.bank role).bits id = none
  · have hbkEq := fun ω =>
      mkRealHMEdge_bank_of_corrupt (κ := κ) (c := cap κ) s sF ω e hroleC hrole0
    refine step_pair_corrupt_det hI e hi hpiI (hE0.setBankBit b hg.2)
      (subMono_upd_hm (s := s) e (hs' := (s.hm e).setBankBit role id b)
        (fun _ _ _ hv => HComMulState.setBankBit_bits_mono (b := b) hg.2 hv)
        (fun _ _ _ h => h) (fun _ _ h => h) (fun _ _ h => h))
      (fun r hr => by simp [HComMulState.setBankBit, Function.update_of_ne hr])
      (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ h => by simpa [HComMulState.setBankBit] using h)
      (HComMulState.stepInput_commit_eq hg.1 hg.2) fun ω hS => by
        rw [HComMulState.stepInput_commit_eq (hbkEq ω ▸ hg.1) (hbkEq ω ▸ hg.2)]
        exact congrArg (none, ·) (hS.mkRealHMEdge_setBankBit hI (Function.update_self e _ s.hm)
          (fun r0 hpi => ⟨fun h => absurd (h ▸ pairEmb_of_pairIndex_eq_some hpi) hrole0,
            fun hne => by simp [one_sub_eq_of_ne hne, hroleC]⟩) (fun _ => rfl)).symm
  · refine step_sub_pair_corrupt_bank_noop hI e hi hpiI hroleC hrole0 (.commit id b)
        fun hs hbe => by
      dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
        HCom2State.stepInput, HComState.stepSender]
      split_ifs with hc
      · exact False.elim (hg (by simp_all [Bool.and_eq_true, Option.isNone_iff_eq_none]))
      · rcases hs with ⟨_, ⟨⟨_⟩, _⟩, _⟩
        simp

private theorem step_sub_pair_corrupt_openLin (hI : Inv κ (cap κ) C hH s sF)
    (e : Fin (pairCount n)) {i : Fin n} (hi : i ∈ C) {role : Fin 2}
    (hpiI : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i = some role)
    (hroleC : edgeParty e role ∈ C) (hrole0 : edgeParty e role ≠ pivot C hH)
    (hE0 : HMEdgeSound κ (cap κ) C (pivot C hH) e (s.hm e)) (ids : List ℕ) :
    StepOK cap κ C hH (.inr (.inr (.sub e.succ (.inl (i, .openLin ids))))) s sF := by
  by_cases hall : ((s.hm e).hcomAnd.hcom.bank role).allCommitted ids = true
  · have hbkEq := fun ω =>
      mkRealHMEdge_bank_of_corrupt (κ := κ) (c := cap κ) s sF ω e hroleC hrole0
    let v := xorBits ((s.hm e).hcomAnd.hcom.bank role).bits ids
    refine step_pair_corrupt_det hI e hi hpiI (hE0.setOpened role ids v fun _ => ⟨hall, rfl⟩)
      (subMono_upd_hm (s := s) e (hs' := hmSetOpened (s.hm e) role ids v)
        (fun r id b h => by by_cases hr : r = role <;> simpa [hmSetOpened, hr] using h)
        (fun _ _ _ h => h) (fun _ _ h => h) (fun _ _ h => h))
      (fun r hr => by simp [hmSetOpened, Function.update_of_ne hr]) (fun _ _ _ => rfl)
      (fun _ => rfl) (fun ids' v' ho => by
        by_cases hid : ids' = ids <;>
          simp_all [hmSetOpened, v, (hI.hm.openSound e role hrole0 ids' v' _).2])
      (HComMulState.stepInput_openLin_eq hall) fun ω hS =>
        have hv : xorBits ((mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e
            ).hcomAnd.hcom.bank role).bits ids = v := by rw [hbkEq ω]
        have hstep : (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e).stepInput role
            (.openLin ids) = (none, hmSetOpened
              (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e) role ids v) := by
          rw [← hv]
          exact HComMulState.stepInput_openLin_eq (hbkEq ω ▸ hall)
        hstep.trans (congrArg (none, ·)
          (hS.mkRealHMEdge_setOpened hI role ids v (Function.update_self e _ s.hm)).symm)
  · refine step_sub_pair_corrupt_bank_noop hI e hi hpiI hroleC hrole0 (.openLin ids)
        fun hs hbe => by
      dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
        HCom2State.stepInput, HComState.stepSender]
      split_ifs with hc
      · exact False.elim (hall (hbe ▸ hc))
      · rcases hs with ⟨_, ⟨⟨_⟩, _⟩, _⟩
        simp

private theorem step_sub_pair_corrupt_proveAnd (hI : Inv κ (cap κ) C hH s sF)
    (e : Fin (pairCount n)) {i : Fin n} (hi : i ∈ C) {role : Fin 2}
    (hpiI : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i = some role)
    (hroleC : edgeParty e role ∈ C) (hrole0 : edgeParty e role ≠ pivot C hH)
    (hE0 : HMEdgeSound κ (cap κ) C (pivot C hH) e (s.hm e))
    (idA idB idD : ℕ) :
    StepOK cap κ C hH (.inr (.inr (.sub e.succ (.inl (i, .proveAnd idA idB idD))))) s sF := by
  have hbkEq := fun ω => mkRealHMEdge_bank_of_corrupt (κ := κ) (c := cap κ) s sF ω e hroleC hrole0
  have hhR : ∀ ω, (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e).hcomAnd.andHolds
      role idA idB idD = (s.hm e).hcomAnd.andHolds role idA idB idD := fun ω => by
    dsimp only [HComAndState.andHolds]
    rw [hbkEq ω]
  by_cases hg : ((s.hm e).hcomAnd.andSlots role idD = .idle ∧
      (s.hm e).hcomAnd.andHolds role idA idB idD = true)
  · have hsub := subMono_upd_hm (s := s) e (hs' := hmSimProveAnd role idA idB idD (s.hm e))
      (fun _ _ _ h => by simp [hmSimProveAnd, hg.1, HComAndState.setAnd, h])
      (fun _ _ _ h => by simp [hmSimProveAnd, hg.1, HComAndState.setAnd, h])
      (fun _ _ h => by simp [hmSimProveAnd, hg.1, HComAndState.setAnd, h])
      (fun _ _ h => by simp [hmSimProveAnd, hg.1, HComAndState.setAnd, h])
    refine step_pair_corrupt_det hI e hi hpiI (hE0.simProveAnd role idA idB idD) hsub
      (fun _ _ => by simp [hmSimProveAnd, hg.1, HComAndState.setAnd])
      (fun _ _ _ => by simp [hmSimProveAnd, hg.1])
      (fun _ => by simp [hmSimProveAnd, hg.1])
      (fun _ _ h => by simpa [hmSimProveAnd, hg.1, HComAndState.setAnd] using h)
      (by simp [HComMulState.stepInput_proveAnd_eq hg.2, hmSimProveAnd, hg.1])
      fun ω hS => by
        obtain ⟨_, _, hand, hbm, _⟩ := mkRealHMEdge_meta κ (cap κ) C (pivot C hH) s sF ω e
        rw [HComMulState.stepInput_proveAnd_eq ((hhR ω).trans hg.2)]
        simp only [hand, hg.1, ↓reduceIte]
        exact congrArg (none, ·) (mkRealHMEdge_eq_of_hcom_meta hI e hS
          ((mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e).hcomAnd.setAnd role idD
            (.pending idA idB))
          (by simp [hmSimProveAnd, hg.1])
          (by simp [hmSimProveAnd, hg.1, HComAndState.setAnd, hand])
          (fun r => by
            obtain ⟨a, b, c, d, f, _⟩ := hbm r
            simp [hmSimProveAnd, HComAndState.setAnd, hg.1, a, b, c, d, f])
          (fun _ => rfl) (fun _ => by simp [hmSimProveAnd, hg.1, HComAndState.setAnd])
          (by simp [hmSimProveAnd, hg.1]))
  · have hpa : ∀ hs : HComMulState,
        hs.hcomAnd.andSlots role idD = (s.hm e).hcomAnd.andSlots role idD →
        hs.hcomAnd.andHolds role idA idB idD = (s.hm e).hcomAnd.andHolds role idA idB idD →
        hs.stepInput role (.proveAnd idA idB idD) = (none, hs) := by
      intro hs has hah
      by_cases hh : hs.hcomAnd.andHolds role idA idB idD = true
      · have hne : hs.hcomAnd.andSlots role idD ≠ .idle :=
          fun h => hg ⟨has.symm.trans h, hah.symm.trans hh⟩
        exact by simp [HComMulState.stepInput_proveAnd_eq hh, hne]
      · simp [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput, hh]
    refine step_pair_corrupt_noop hI e hi hpiI _ none (hpa _ rfl rfl) fun ω =>
      hpa _ (congrFun (congrFun (mkRealHMEdge_meta κ (cap κ) C (pivot C hH) s sF ω e).2.2.1
        role) idD) (hhR ω)

private theorem step_sub_pair_corrupt_queryMul (hI : Inv κ (cap κ) C hH s sF)
    (e : Fin (pairCount n)) {i : Fin n} (hi : i ∈ C) {role : Fin 2}
    (hpiI : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i = some role)
    (hroleC : edgeParty e role ∈ C) (hrole0 : edgeParty e role ≠ pivot C hH) (mId : ℕ) :
    StepOK cap κ C hH (.inr (.inr (.sub e.succ (.inl (i, .queryMul mId))))) s sF := by
  refine step_pair_corrupt_noop hI e hi hpiI _ ((s.hm e).stepInput role (.queryMul mId)).1
    (Prod.ext rfl ((s.hm e).stepInput_queryMul_snd role mId))
    fun ω => Prod.ext ?_
      ((mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e).stepInput_queryMul_snd role mId)
  obtain ⟨_, hcap, _, _, hmul⟩ := mkRealHMEdge_meta κ (cap κ) C (pivot C hH) s sF ω e
  obtain ⟨_, _, _, hdel, hab⟩ := hmul mId
  dsimp only [HComMulState.stepInput]
  rw [hcap, hdel, hab]
  cases huv : ((s.hm e).mulSlots mId).shares with
  | none =>
    dsimp only [mkRealHMEdge, liftEdge]
    cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) with
    | none => simp [huv]
    | some _ =>
      simp only [huv, Option.map_none]
      split_ifs <;> rfl
  | some uv =>
    rcases uv with ⟨u, v⟩
    dsimp only [mkRealHMEdge, liftEdge]
    cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) with
    | none => simp [huv]
    | some r0 =>
      have hr0 : edgeParty e r0 = pivot C hH := pairEmb_of_pairIndex_eq_some hpi
      have hne : role ≠ r0 := fun h => hrole0 (h ▸ hr0)
      simp only [huv, Option.map_some, realMulShares, one_sub_eq_of_ne hne, hroleC,
        not_true_eq_false, ↓reduceIte]
      fin_cases r0 <;> fin_cases role <;> first
      | exact False.elim (hne rfl)
      | (simp
         split_ifs <;> rfl)

/-- Corrupt-party `stepInput` on pairwise session `e`. -/
theorem step_sub_pair_corrupt (hI : Inv κ (cap κ) C hH s sF) (e : Fin (pairCount n))
    (i : Fin n) (x : HComMulInput) :
    StepOK cap κ C hH (.inr (.inr (.sub e.succ (.inl (i, x))))) s sF := by
  by_cases hi : i ∈ C
  · cases hpiI : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
    | none =>
      exact step_pair_noop hI e _ (.inl none) (by simp [simPairRouted, hi, hpiI])
        (fun _ => by simp [realPairRouted, hi, hpiI])
    | some role =>
      have hrole : edgeParty e role = i := pairEmb_of_pairIndex_eq_some hpiI
      have hC : edgeParty e role ∈ C := hrole.symm ▸ hi
      have h0 : edgeParty e role ≠ pivot C hH := fun h => pivot_notMem hH (h ▸ hC)
      have hE := (hmSound_iff_edge.mp hI.hm) e
      obtain ⟨hne, hfp, hrp⟩ := findPair_edgeParty hrole
      have hq : ∀ y, (∀ m, y ≠ .queryMul m) → (∀ h : HComMulState, (h.stepInput role y).2 = h) →
          StepOK cap κ C hH (.inr (.inr (.sub e.succ (.inl (i, y))))) s sF := fun y hy hd =>
        step_pair_corrupt_noop hI e hi hpiI y ((s.hm e).stepInput role y).1 (Prod.ext rfl (hd _))
          fun ω => Prod.ext (by simpa [pairReply, hfp, hrp] using
            pairReply_mkRealHM_ne_mul κ (cap κ) C (pivot C hH) s sF ω hne y hy) (hd _)
      cases x with
      | commit id b => exact step_sub_pair_corrupt_commit hI e hi hpiI hC h0 hE id b
      | openLin ids => exact step_sub_pair_corrupt_openLin hI e hi hpiI hC h0 hE ids
      | proveAnd a b d => exact step_sub_pair_corrupt_proveAnd hI e hi hpiI hC h0 hE a b d
      | reqMul mId sp =>
        let f : MulSlot → MulSlot :=
          fun sl => { sl with req := Function.update sl.req role (some sp) }
        by_cases hg : mId < (s.hm e).cap ∧ sp.inBounds (s.hm e).cap = true ∧
            ((s.hm e).mulSlots mId).req role = none
        · refine step_pair_corrupt_det hI e hi hpiI
            (by simpa [hmStep, HComMulState.stepInput_reqMul_eq hg.1 hg.2.1 hg.2.2, f] using
              hE.reqMul role mId sp)
            (subMono_upd_hm (s := s) e (hs' := (s.hm e).setMul mId (f ((s.hm e).mulSlots mId)))
              (fun _ _ _ h => h)
              (fun m r sp' h => by
                by_cases hm : m = mId
                · subst hm
                  simpa [HComMulState.setMul, f] using update_option_mono hg.2.2 h
                · simpa [HComMulState.setMul, f, hm] using h)
              (fun m uv h => by by_cases hm : m = mId <;> simp_all [HComMulState.setMul, f])
              (fun m r h => by by_cases hm : m = mId <;> simp_all [HComMulState.setMul, f]))
            (fun _ _ => rfl)
            (fun r hr m => by by_cases hm : m = mId <;> simp [HComMulState.setMul, f, hm, hr])
            (fun m => by by_cases hm : m = mId <;> simp [HComMulState.setMul, f, hm])
            (fun _ _ h => h) (HComMulState.stepInput_reqMul_eq hg.1 hg.2.1 hg.2.2) fun ω hS => by
              obtain ⟨_, hcap, _, _, hmul⟩ := mkRealHMEdge_meta κ (cap κ) C (pivot C hH) s sF ω e
              rw [HComMulState.stepInput_reqMul_eq
                (hcap ▸ hg.1) (hcap ▸ hg.2.1) ((hmul mId).1 ▸ hg.2.2)]
              exact congrArg (none, ·) (hS.mkRealHMEdge_setMul_meta hI (f := f) (fun _ => rfl)
                (fun _ _ a b c d => by simp [f, a, b, c, d]) (Function.update_self e _ s.hm)).symm
        · have hreq : ∀ hs : HComMulState, hs.cap = (s.hm e).cap →
              (hs.mulSlots mId).req role = ((s.hm e).mulSlots mId).req role →
              hs.stepInput role (.reqMul mId sp) = (none, hs) := fun hs hc hr =>
            ite_eq_right fun hb => False.elim <| hg <| by simp_all [Option.isNone_iff_eq_none]
          exact step_pair_corrupt_noop hI e hi hpiI _ none (hreq _ rfl rfl) fun ω =>
            hreq _ (mkRealHMEdge_meta κ (cap κ) C (pivot C hH) s sF ω e).2.1
              (congrFun ((mkRealHMEdge_meta κ (cap κ) C (pivot C hH) s sF ω e).2.2.2.2 mId).1 role)
      | queryCommit _ => exact hq _ (fun _ h => by cases h) fun h => h.stepInput_queryCommit_snd _ _
      | queryOpen _ => exact hq _ (fun _ h => by cases h) fun h => h.stepInput_queryOpen_snd _ _
      | queryAnd _ _ _ =>
        exact hq _ (fun _ h => by cases h) fun h => h.stepInput_queryAnd_snd _ _ _ _
      | queryMul mId => exact step_sub_pair_corrupt_queryMul hI e hi hpiI hC h0 mId
  · exact step_pair_noop hI e _ (.inl none) (by simp [simPairRouted, hi])
      (fun _ => by simp [realPairRouted, hi])

private theorem hcomAnd_stepBackdoor_eq (a b : HComAndState) (bq : HComAndBackdoor)
    (hand : a.andSlots = b.andSlots)
    (hbank : ∀ r, (a.hcom.bank r).PubEq (b.hcom.bank r)) :
    (a.stepBackdoor bq).1 = (b.stepBackdoor bq).1 ∧
      (a.stepBackdoor bq).2.andSlots = (b.stepBackdoor bq).2.andSlots ∧
      ∀ r, ((a.stepBackdoor bq).2.hcom.bank r).PubEq
        ((b.stepBackdoor bq).2.hcom.bank r) := by
  cases bq with
  | hcom q =>
    obtain ⟨hr, hbk⟩ := (hbank q.sender).stepBackdoor q.cmd
    refine ⟨congrArg (Option.map HComOutput.toAnd) hr, hand, fun r => ?_⟩
    by_cases hrq : r = q.sender
    · subst hrq
      simpa [HComAndState.stepBackdoor, HCom2State.stepBackdoor] using hbk
    · simpa [HComAndState.stepBackdoor, HCom2State.stepBackdoor, hrq] using hbank r
  | queryAnd sd idD | deliverAnd sd idD | abortAnd sd idD =>
    dsimp only [HComAndState.stepBackdoor]
    rw [hand]
    try rw [(hbank sd).aborted_eq]
    repeat' (first
      | exact ⟨rfl, by first | exact hand | simp [HComAndState.setAnd, hand], hbank⟩
      | split)

/-- `HComAndBackdoor` step on pairwise session `e`. -/
theorem step_sub_pair_hcomAnd (hI : Inv κ (cap κ) C hH s sF) (e : Fin (pairCount n))
    (bq : HComAndBackdoor) :
    StepOK cap κ C hH (.inr (.inr (.sub e.succ (.inr (.hcomAnd bq))))) s sF := by
  let res := (s.hm e).hcomAnd.stepBackdoor bq
  let hs' : HComMulState := { s.hm e with hcomAnd := res.2 }
  have hbits : ∀ r, (hs'.hcomAnd.hcom.bank r).bits = ((s.hm e).hcomAnd.hcom.bank r).bits :=
    HComAndState.stepBackdoor_bits (s.hm e).hcomAnd bq
  have hopen : ∀ r, (hs'.hcomAnd.hcom.bank r).opened = ((s.hm e).hcomAnd.hcom.bank r).opened :=
    HComAndState.stepBackdoor_opened (s.hm e).hcomAnd bq
  have hcdM : ∀ r id, (hs'.hcomAnd.hcom.bank r).comDelivered id = true →
      ((s.hm e).hcomAnd.hcom.bank r).comDelivered id = true ∨
        (((s.hm e).hcomAnd.hcom.bank r).bits id).isSome = true := fun r id hd => by
    cases bq with
    | hcom q =>
      rcases q with ⟨sd, cmd⟩
      dsimp only [hs', res, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
        HComState.stepBackdoor] at hd
      cases cmd with
      | deliverCommit id₀ =>
        dsimp only at hd
        split_ifs at hd with hg
        · by_cases hhit : r = sd ∧ id = id₀
          · exact .inr (hhit.1 ▸ hhit.2 ▸ (Bool.and_eq_true_iff.mp hg).2)
          · exact .inl (by by_cases hr : r = sd <;> simp_all [Function.update_of_ne])
        · exact .inl (by by_cases hr : r = sd <;> simpa [hr] using hd)
      | queryCommit _ | queryOpen _ | deliverOpen _ | abort =>
        by_cases hr : r = sd
        · subst hr
          dsimp only at hd
          try split_ifs at hd
          all_goals exact .inl (by simpa using hd)
        · exact .inl (by simpa [hr] using hd)
    | queryAnd _ _ | deliverAnd _ _ | abortAnd _ _ =>
      dsimp only [hs', res, HComAndState.stepBackdoor] at hd
      repeat' (first | exact .inl hd | split at hd)
  obtain ⟨hcor, hcap, hcd, hop, hsh, hocs, hoc, hdel⟩ := (hmSound_iff_edge.mp hI.hm) e
  have hsub := subMono_upd_hm (s := s) e (hs' := hs') (fun r id b h => by rwa [hbits r])
    (fun _ _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
  obtain ⟨hInv', hbud⟩ := inv_of_upd_hm hI e (hs' := hs')
    ⟨hcor, fun r => (HComAndState.stepBackdoor_cap _ bq r).trans (hcap r),
     fun r id hd => (hbits r) ▸ (hcdM r id hd).elim (hcd r id) _root_.id,
     fun r hr ids v ho => by
       simpa [HComState.allCommitted, hbits r] using hop r hr ids v ((hopen r) ▸ ho),
     fun m uv huv => by simpa only [hbits 0, hbits 1] using hsh m uv huv, hocs,
     fun m r h1 sp uv h2 h3 => (hbits r) ▸ hoc m r h1 sp uv h2 h3,
     fun m r hd => by simpa only [hbits 0, hbits 1] using hdel m r hd⟩
    hsub (fun r _ _ _ h => by rwa [hopen r]) (fun r _ => congrFun (hbits r) _)
    (fun r hr w sl hsl => (hbits r) ▸ hI.occ.pairOcc e r hr w sl hsl)
    (fun r _ _ _ _ _ _ _ => congrFun (hbits r) _) (fun _ _ _ => rfl) (fun r _ => hopen r)
  refine step_pair_det hI e _ (.inr (.hcomAnd res.1)) hs'
    (by simp [simPairRouted, simPairBackdoor, HComMulState.stepBackdoor, res, hs'])
    (fun ω => ?_) hsub hInv' hbud
  have hmeta := mkRealHMEdge_meta κ (cap κ) C (pivot C hH) s sF ω e
  obtain ⟨hr1, hrand, hrbk⟩ := hcomAnd_stepBackdoor_eq _ _ bq hmeta.2.2.1 fun r =>
    ⟨(hmeta.2.2.2.1 r).1, (hmeta.2.2.2.1 r).2.2.2.2.2, (hmeta.2.2.2.1 r).2.1,
      (hmeta.2.2.2.1 r).2.2.1, (hmeta.2.2.2.1 r).2.2.2.1, (hmeta.2.2.2.1 r).2.2.2.2.1⟩
  simp only [realPairRouted, HComMulState.stepBackdoor, pure_bind, ProbComp.eval_pure]
  exact congrArg PMF.pure (Prod.ext (congrArg (Sum.inr ∘ HComMulBackR.hcomAnd) hr1)
    (mkRealHMEdge_eq_of_hcom_meta hI e (pivotStable_hm hI hsub ω) _ rfl (by simpa [hs'] using hrand)
      (fun r => ⟨(hrbk r).cap_eq, (hrbk r).comDeliv_eq, (hrbk r).opened_eq,
        (hrbk r).openDeliv_eq, (hrbk r).aborted_eq⟩)
      (fun r => HComAndState.stepBackdoor_bits _ bq r) hbits rfl))

end SubPair

private example (cap : ℕ → ℕ) (κ w : ℕ) :
    let C : Finset (Fin 2) := {1}
    let hH : (Finset.univ \ C).Nonempty := ⟨0, by decide⟩
    StepOK cap κ C hH (.inl (0, .queryWire w)) (initState 2 κ (cap κ) C) { cap := cap κ } :=
  step_party (Inv.init κ (cap κ) {1} ⟨0, by decide⟩) 0 (.queryWire w)

end Cslib.Crypto.Protocols.UC.AuthGMWSim

end
