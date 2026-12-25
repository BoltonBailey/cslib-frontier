/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimStable
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimFrame

/-!
# Compositional Lifting Lemmas for `liftMH` and `liftEdge` in `authGMWProtocol`

Proves step-commutation, base-anchoring, and `PivotStable` pairwise-map update theorems for the
fixed-state reconstruction lifters `liftMH` and `liftEdge` (defined in `AuthGMWSimKernel`) over
arbitrary intermediate `fMultiHCom` and pairwise `fHComMul` states so that multi-step simulator
transitions commute step-by-step before anchoring at `s.mh` and `s.hm` via `PivotStable.liftMH_base`
and `PivotStable.liftEdge_base`.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.liftMH_commit`, `liftMH_setOpened`,
  `liftMH_commitCrossAll`, `PivotStable.liftMH_base`, `PivotStable.mkRealMH_commit`: commutation
  and base-anchoring laws for `liftMH`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.liftEdge_commit`, `liftEdge_commit_slot`,
  `liftEdge_setOpened`, `liftEdge_simProveAnd`, `liftEdge_reqMul`, `PivotStable.liftEdge_base`,
  `PivotStable.mkRealHM_applyPairPeers`, `PivotStable.mkRealHM_updPair`: commutation and
  pairwise-map lifting laws for `liftEdge`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWSim

/-! ### Compositional reconstruction lifters `liftMH` and `liftEdge` -/

section Lift

variable {n : ℕ}

/-- `liftMH` commutes with `mhCommit`. -/
theorem liftMH_commit (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s' : AuthGMWSimState n) (sF' : AuthGMWState n) (ω' : Coins n κ c)
    (mh : MultiHComState n) (i : Fin n) (id : ℕ) (bSim bReal : Bool)
    (h0 : i = h₀ → id < (mh.bank i).cap → (mh.bank i).bits id = none →
      realMHBit0 κ c C h₀ s' sF' ω' id = bReal)
    (hne : i ≠ h₀ → id < (mh.bank i).cap → (mh.bank i).bits id = none → bSim = bReal) :
    liftMH κ c C h₀ s' sF' ω' (mhCommit mh i id bSim) =
      mhCommit (liftMH κ c C h₀ s' sF' ω' mh) i id bReal := by
  have hcap : ((liftMH κ c C h₀ s' sF' ω' mh).bank i).cap = (mh.bank i).cap :=
    (liftMH_meta κ c C h₀ s' sF' ω' mh i).1
  have hnone : (((liftMH κ c C h₀ s' sF' ω' mh).bank i).bits id).isNone =
      ((mh.bank i).bits id).isNone := by
    simp only [← Option.not_isSome, liftMH_bits_isSome]
  dsimp only [mhCommit, MultiHComState.stepInput]
  rw [hcap, hnone]
  by_cases hg : (decide (id < (mh.bank i).cap) && ((mh.bank i).bits id).isNone) = true
  · obtain ⟨hc, hb⟩ := Bool.and_eq_true_iff.mp hg
    have hlt : id < (mh.bank i).cap := decide_eq_true_eq.mp hc
    have hbn : (mh.bank i).bits id = none := Option.isNone_iff_eq_none.mp hb
    rw [ite_eq_left hg, ite_eq_left hg]
    refine MultiHComState.ext (funext fun k => ?_)
    by_cases hi0 : i = h₀
    · subst hi0
      by_cases hk : k = i
      · subst hk
        simp only [liftMH, Function.update_self]
        refine MultiHComBank.ext rfl (funext fun id' => ?_) rfl rfl rfl rfl
        by_cases hid : id' = id
        · subst hid
          simp [h0 rfl hlt hbn]
        · simp [Function.update_of_ne hid]
      · simp [liftMH, Function.update_of_ne hk]
    · rw [hne hi0 hlt hbn]
      by_cases hk0 : k = h₀ <;> by_cases hki : k = i <;> simp_all [liftMH]
  · rw [ite_eq_right hg, ite_eq_right hg]

/-- `liftMH` commutes with `mhSetOpened`. -/
theorem liftMH_setOpened (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s' : AuthGMWSimState n) (sF' : AuthGMWState n) (ω' : Coins n κ c)
    (mh : MultiHComState n) (i : Fin n) (ids : List ℕ) (v : Bool) :
    liftMH κ c C h₀ s' sF' ω' (mhSetOpened mh i ids v) =
      mhSetOpened (liftMH κ c C h₀ s' sF' ω' mh) i ids v := by
  refine MultiHComState.ext (funext fun k => ?_)
  by_cases hi0 : i = h₀
  · subst hi0
    by_cases hk : k = i <;> simp [liftMH, mhSetOpened, hk]
  · by_cases hk0 : k = h₀ <;> by_cases hki : k = i <;> simp_all [liftMH, mhSetOpened]

/-- `liftMH` commutes with `mhCommitCrossAll`. -/
theorem liftMH_commitCrossAll (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s' : AuthGMWSimState n) (sF' : AuthGMWState n) (ω' : Coins n κ c)
    (w : ℕ) (i : Fin n) (crS crR : Fin n → Bool) (mh : MultiHComState n)
    (h0 : i = h₀ → ∀ j, i ≠ j →
      mpGMWMultiSlot n κ w (.cross j) < (mh.bank i).cap →
      (mh.bank i).bits (mpGMWMultiSlot n κ w (.cross j)) = none →
      realMHBit0 κ c C h₀ s' sF' ω' (mpGMWMultiSlot n κ w (.cross j)) = crR j)
    (hne : i ≠ h₀ → ∀ j, i ≠ j →
      mpGMWMultiSlot n κ w (.cross j) < (mh.bank i).cap →
      (mh.bank i).bits (mpGMWMultiSlot n κ w (.cross j)) = none →
      crS j = crR j) :
    liftMH κ c C h₀ s' sF' ω' (mhCommitCrossAll κ w i crS mh) =
      mhCommitCrossAll κ w i crR (liftMH κ c C h₀ s' sF' ω' mh) := by
  have haux : ∀ (l : List (Fin n)) (m : MultiHComState n),
      (∀ j ∈ l, i ≠ j →
        mpGMWMultiSlot n κ w (.cross j) < (m.bank i).cap →
        (m.bank i).bits (mpGMWMultiSlot n κ w (.cross j)) = none →
        (i = h₀ →
          realMHBit0 κ c C h₀ s' sF' ω' (mpGMWMultiSlot n κ w (.cross j)) = crR j) ∧
        (i ≠ h₀ → crS j = crR j)) →
      liftMH κ c C h₀ s' sF' ω' (l.foldl (fun acc j =>
        if i ≠ j then mhCommit acc i (mpGMWMultiSlot n κ w (.cross j)) (crS j) else acc) m) =
      l.foldl (fun acc j =>
        if i ≠ j then mhCommit acc i (mpGMWMultiSlot n κ w (.cross j)) (crR j) else acc)
        (liftMH κ c C h₀ s' sF' ω' m) := by
    intro l
    induction l with
    | nil =>
      intro _ _
      rfl
    | cons j rest ih =>
      intro m hm
      simp only [List.foldl_cons]
      by_cases hij : i ≠ j
      · have hnext : ∀ j' ∈ rest, i ≠ j' →
            mpGMWMultiSlot n κ w (.cross j') <
              ((mhCommit m i (mpGMWMultiSlot n κ w (.cross j)) (crS j)).bank i).cap →
            ((mhCommit m i (mpGMWMultiSlot n κ w (.cross j)) (crS j)).bank i).bits
                (mpGMWMultiSlot n κ w (.cross j')) = none →
            (i = h₀ →
              realMHBit0 κ c C h₀ s' sF' ω' (mpGMWMultiSlot n κ w (.cross j')) = crR j') ∧
            (i ≠ h₀ → crS j' = crR j') := by
          intro j' hj' hij' hcap hnone
          refine hm j' (List.mem_cons_of_mem j hj') hij' ?_ ?_
          · dsimp only [mhCommit, MultiHComState.stepInput] at hcap
            split_ifs at hcap <;> simpa using hcap
          · dsimp only [mhCommit, MultiHComState.stepInput] at hnone
            split_ifs at hnone
            · by_cases heq : mpGMWMultiSlot n κ w (.cross j') = mpGMWMultiSlot n κ w (.cross j)
              · simp [heq] at hnone
              · simpa [Function.update_of_ne heq] using hnone
            · exact hnone
        have hcur := hm j List.mem_cons_self hij
        rw [ite_eq_left hij, ite_eq_left hij, ih _ hnext,
          liftMH_commit κ c C h₀ s' sF' ω' m i _ (crS j) (crR j)
            (fun hi hc hb => (hcur hc hb).1 hi) (fun hi hc hb => (hcur hc hb).2 hi)]
      · rw [ite_eq_right hij, ite_eq_right hij,
          ih _ fun j' hj' => hm j' (List.mem_cons_of_mem j hj')]
  exact haux (List.finRange n) mh fun j _ hij hc hb => ⟨fun hi => h0 hi j hij hc hb,
    fun hi => hne hi j hij hc hb⟩

/-- Under `PivotStable`, `liftMH` at `(s', sF', ω')` applied to `s.mh` equals `mkRealMH` at `s`. -/
theorem PivotStable.liftMH_base {κ c : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {s s' : AuthGMWSimState n} {sF sF' : AuthGMWState n}
    {ω ω' : Coins n κ c} (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) :
    liftMH κ c C (pivot C hH) s' sF' ω' s.mh = mkRealMH κ c C (pivot C hH) s sF ω := by
  refine MultiHComState.ext (funext fun k => ?_)
  by_cases hk : k = pivot C hH
  · subst hk
    simp only [liftMH, mkRealMH, Function.update_self]
    refine MultiHComBank.ext rfl (funext fun id => ?_) rfl rfl rfl rfl
    dsimp only
    cases hb : (s.mh.bank (pivot C hH)).bits id with
    | none => rfl
    | some _ => simp [hS.mhBit0_eq hI (Option.isSome_iff_exists.mpr ⟨_, hb⟩)]
  · simp [liftMH, mkRealMH, Function.update_of_ne hk]

/-- `mkRealMH` after `mhCommit` on any party `i`. -/
theorem PivotStable.mkRealMH_commit {κ c : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {s s' : AuthGMWSimState n} {sF sF' : AuthGMWState n}
    {ω ω' : Coins n κ c} (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {i : Fin n} {id : ℕ} {bSim bReal : Bool}
    (hmh : s'.mh = mhCommit s.mh i id bSim)
    (h0 : i = pivot C hH → realMHBit0 κ c C (pivot C hH) s' sF' ω' id = bReal)
    (hne : i ≠ pivot C hH → bSim = bReal) :
    mkRealMH κ c C (pivot C hH) s' sF' ω' =
      mhCommit (mkRealMH κ c C (pivot C hH) s sF ω) i id bReal := by
  dsimp only [mkRealMH]
  rw [hmh, liftMH_commit _ _ _ _ _ _ _ s.mh i id bSim bReal (fun hi0 _ _ => h0 hi0)
    (fun hi0 _ _ => hne hi0), hS.liftMH_base hI]
  rfl

/-- `liftEdge` commutes with `hmStep role (.commit id _)`. -/
theorem liftEdge_commit (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s' : AuthGMWSimState n) (sF' : AuthGMWState n) (ω' : Coins n κ c)
    (e : Fin (pairCount n)) (hs : HComMulState) (role : Fin 2) (id : ℕ) (bSim bReal : Bool)
    (h0 : edgeParty e role = h₀ →
      id < (hs.hcomAnd.hcom.bank role).cap → (hs.hcomAnd.hcom.bank role).bits id = none →
      realPairBit0 κ c C h₀ s' sF' ω' e role id = bReal)
    (hne : edgeParty e role ≠ h₀ →
      id < (hs.hcomAnd.hcom.bank role).cap → (hs.hcomAnd.hcom.bank role).bits id = none →
      (if edgeParty e (1 - role) = h₀ ∧ edgeParty e role ∉ C then
        realPeerPairBit κ c h₀ s' sF' ω' (edgeParty e role) id bSim
      else bSim) = bReal) :
    liftEdge κ c C h₀ s' sF' ω' e (hmStep role (.commit id bSim) hs) =
      hmStep role (.commit id bReal) (liftEdge κ c C h₀ s' sF' ω' e hs) := by
  obtain ⟨hcap, _, _, _, _, hsome⟩ := (liftEdge_meta κ c C h₀ s' sF' ω' e hs).2.2.2.1 role
  have hnoneIff : ((liftEdge κ c C h₀ s' sF' ω' e hs).hcomAnd.hcom.bank role).bits id = none ↔
      (hs.hcomAnd.hcom.bank role).bits id = none := by
    simp only [← Option.not_isSome_iff_eq_none, hsome id]
  by_cases hg : id < (hs.hcomAnd.hcom.bank role).cap ∧ (hs.hcomAnd.hcom.bank role).bits id = none
  · rw [hmStep, HComMulState.stepInput_commit_eq hg.1 hg.2,
      hmStep, HComMulState.stepInput_commit_eq (hcap ▸ hg.1) (hnoneIff.mpr hg.2)]
    dsimp only [liftEdge]
    cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) h₀ with
    | none =>
      have hne' : edgeParty e role ≠ h₀ := fun h => by
        rw [← h, pairIndex_edgeParty] at hpi
        cases hpi
      have hno : edgeParty e (1 - role) ≠ h₀ := fun h => by
        rw [← h, pairIndex_edgeParty] at hpi
        cases hpi
      have hbeq : bSim = bReal := by simpa [hno] using hne hne' hg.1 hg.2
      rw [hbeq]
    | some r0 =>
      have hr0 : edgeParty e r0 = h₀ := pairEmb_of_pairIndex_eq_some hpi
      refine HComMulState.ext rfl
        (congrArg₂ HComAndState.mk (congrArg HCom2State.mk (funext fun r => ?_)) rfl) rfl
      dsimp only [HComMulState.setBankBit]
      by_cases hrr : r = role
      · subst hrr
        simp only [Function.update_self]
        by_cases h0r : r = r0
        · subst h0r
          simp only [↓reduceIte]
          refine HComState.ext rfl (funext fun id' => ?_) rfl rfl rfl rfl
          by_cases hid : id' = id
          · subst hid
            simp [h0 hr0 hg.1 hg.2]
          · simp [Function.update_of_ne hid]
        · have hro : 1 - r0 = r := by fin_cases r <;> fin_cases r0 <;> simp_all
          have hne' : edgeParty e r ≠ h₀ := fun h => h0r (edgeParty_inj e (h.trans hr0.symm))
          have hoth : edgeParty e (1 - r) = h₀ := by
            simpa [show 1 - r = r0 by fin_cases r <;> fin_cases r0 <;> simp_all] using hr0
          have hval := hne hne' hg.1 hg.2
          by_cases hkC : edgeParty e (1 - r0) ∈ C
          · have hrC : edgeParty e r ∈ C := hro ▸ hkC
            simp [h0r, hkC, by simpa [hoth, hrC] using hval]
          · simp only [h0r, hkC, ↓reduceIte]
            refine HComState.ext rfl (funext fun id' => ?_) rfl rfl rfl rfl
            by_cases hid : id' = id
            · subst hid
              have hrC : edgeParty e r ∉ C := hro ▸ hkC
              simpa [hro, hoth, hrC] using hval
            · simp [Function.update_of_ne hid]
      · simp only [Function.update_of_ne hrr]
  · rw [hmCommit_eq_self bSim hg, hmCommit_eq_self bReal (by rwa [hcap, hnoneIff])]

/-- `liftEdge` commutes with `hmStep role (.commit (mpGMWPairSlot κ w sl) _)` for any in-bounds
slot `sl` other than `.inShare` and `.pad 1`. -/
theorem liftEdge_commit_slot (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s' : AuthGMWSimState n) (sF' : AuthGMWState n) (ω' : Coins n κ c)
    (e : Fin (pairCount n)) (hs : HComMulState) (role : Fin 2)
    (w : ℕ) (sl : AuthGMWPairSlot) (hsl : sl.inBounds κ) (hni : sl ≠ .inShare)
    (hnp : sl ≠ .pad 1) (bSim bReal : Bool)
    (h0 : edgeParty e role = h₀ →
      realPairBit0 κ c C h₀ s' sF' ω' e role (mpGMWPairSlot κ w sl) = bReal)
    (hne : edgeParty e role ≠ h₀ → bSim = bReal) :
    liftEdge κ c C h₀ s' sF' ω' e (hmStep role (.commit (mpGMWPairSlot κ w sl) bSim) hs) =
      hmStep role (.commit (mpGMWPairSlot κ w sl) bReal)
        (liftEdge κ c C h₀ s' sF' ω' e hs) :=
  liftEdge_commit κ c C h₀ s' sF' ω' e hs role (mpGMWPairSlot κ w sl) bSim bReal
    (fun h _ _ => h0 h)
    (fun h _ _ => by
      rw [hne h]
      split_ifs
      · exact realPeerPairBit_of_ne κ c h₀ s' sF' ω' (edgeParty e role) w hsl hni hnp bReal
      · rfl)

/-- `liftEdge` commutes with `hmSetOpened`. -/
theorem liftEdge_setOpened (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s' : AuthGMWSimState n) (sF' : AuthGMWState n) (ω' : Coins n κ c)
    (e : Fin (pairCount n)) (hs : HComMulState) (role : Fin 2) (ids : List ℕ) (v : Bool) :
    liftEdge κ c C h₀ s' sF' ω' e (hmSetOpened hs role ids v) =
      hmSetOpened (liftEdge κ c C h₀ s' sF' ω' e hs) role ids v := by
  dsimp only [liftEdge]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) h₀ with
  | none => rfl
  | some r0 =>
    refine HComMulState.ext rfl
      (congrArg₂ HComAndState.mk (congrArg HCom2State.mk (funext fun r => ?_)) rfl) rfl
    dsimp only [hmSetOpened]
    by_cases hrr : r = role
    · subst hrr
      simp only [Function.update_self]
      split_ifs <;> rfl
    · simp only [Function.update_of_ne hrr]

/-- `liftEdge` commutes with `hmSimProveAnd`. -/
theorem liftEdge_simProveAnd (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s' : AuthGMWSimState n) (sF' : AuthGMWState n) (ω' : Coins n κ c)
    (e : Fin (pairCount n)) (hs : HComMulState) (role : Fin 2) (a b d : ℕ) :
    liftEdge κ c C h₀ s' sF' ω' e (hmSimProveAnd role a b d hs) =
      hmSimProveAnd role a b d (liftEdge κ c C h₀ s' sF' ω' e hs) := by
  dsimp only [liftEdge]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) h₀ with
  | none => rfl
  | some r0 =>
    dsimp only [hmSimProveAnd]
    by_cases hid : hs.hcomAnd.andSlots role d = .idle
    · rw [ite_eq_left hid, ite_eq_left hid]
      rfl
    · rw [ite_eq_right hid, ite_eq_right hid]

/-- `liftEdge` commutes with `hmStep role (.reqMul mId sp)` whenever an unrequested pivot slot
is uncomputed. -/
theorem liftEdge_reqMul (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s' : AuthGMWSimState n) (sF' : AuthGMWState n) (ω' : Coins n κ c)
    (e : Fin (pairCount n)) (hs : HComMulState) (role : Fin 2) (mId : ℕ) (sp : MulSpec)
    (hsh : edgeParty e role = h₀ → mId < hs.cap → sp.inBounds hs.cap →
      (hs.mulSlots mId).req role = none → (hs.mulSlots mId).shares = none) :
    liftEdge κ c C h₀ s' sF' ω' e (hmStep role (.reqMul mId sp) hs) =
      hmStep role (.reqMul mId sp) (liftEdge κ c C h₀ s' sF' ω' e hs) := by
  have hmeta := liftEdge_meta κ c C h₀ s' sF' ω' e hs
  have hcap := hmeta.2.1
  have hreq := (hmeta.2.2.2.2 mId).1
  dsimp only [hmStep, HComMulState.stepInput]
  rw [hcap, hreq]
  by_cases hg : (decide (mId < hs.cap) && sp.inBounds hs.cap &&
      ((hs.mulSlots mId).req role).isNone) = true
  · obtain ⟨hcb, hrb⟩ := Bool.and_eq_true_iff.mp hg
    obtain ⟨hmc, hspb⟩ := Bool.and_eq_true_iff.mp hcb
    have hlt : mId < hs.cap := decide_eq_true_eq.mp hmc
    have hsp : sp.inBounds hs.cap := decide_eq_true_eq.mp hspb
    have hrn : (hs.mulSlots mId).req role = none := Option.isNone_iff_eq_none.mp hrb
    rw [ite_eq_left hg, ite_eq_left hg]
    dsimp only [liftEdge]
    cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) h₀ with
    | none => rfl
    | some r0 =>
      have hr0 : edgeParty e r0 = h₀ := pairEmb_of_pairIndex_eq_some hpi
      refine HComMulState.ext rfl rfl (funext fun m => ?_)
      dsimp only [HComMulState.setMul]
      by_cases hm : m = mId
      · subst hm
        by_cases hrr : r0 = role
        · subst hrr
          have hsn := hsh hr0 hlt hsp hrn
          simp [Function.update_self, hsn]
        · simp only [Function.update_self]
          refine MulSlot.ext rfl ?_ rfl rfl rfl
          refine congrArg (fun f => Option.map f _) (funext fun uv => ?_)
          dsimp only [realMulShares]
          rw [Function.update_of_ne hrr]
      · simp [Function.update_of_ne hm]
  · rw [ite_eq_right hg, ite_eq_right hg]

/-- Under `PivotStable`, `liftEdge` at `(s', sF', ω')` applied to `s.hm e` equals `mkRealHMEdge`
at `s`. -/
theorem PivotStable.liftEdge_base {κ c : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {s s' : AuthGMWSimState n} {sF sF' : AuthGMWState n}
    {ω ω' : Coins n κ c} (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) (e : Fin (pairCount n)) :
    liftEdge κ c C (pivot C hH) s' sF' ω' e (s.hm e) =
      mkRealHMEdge κ c C (pivot C hH) s sF ω e := by
  dsimp only [mkRealHMEdge, liftEdge]
  cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) with
  | none => rfl
  | some r0 =>
    have hr0 : edgeParty e r0 = pivot C hH := pairEmb_of_pairIndex_eq_some hpi
    refine HComMulState.ext rfl
      (congrArg₂ HComAndState.mk (congrArg HCom2State.mk (funext fun r => ?_)) rfl)
      (funext fun mId => ?_)
    · by_cases hrr : r = r0
      · subst hrr
        simp only [↓reduceIte]
        refine HComState.ext rfl (funext fun id => ?_) rfl rfl rfl rfl
        dsimp only
        cases hb : ((s.hm e).hcomAnd.hcom.bank r).bits id with
        | none => rfl
        | some _ => simp [hS.pairBit0_eq hI hr0 (Option.isSome_iff_exists.mpr ⟨_, hb⟩)]
      · have hro : r = 1 - r0 := by fin_cases r <;> fin_cases r0 <;> simp_all
        subst hro
        by_cases hkC : edgeParty e (1 - r0) ∈ C
        · simp [hrr, hkC]
        · simp only [hrr, hkC, ↓reduceIte]
          refine HComState.ext rfl (funext fun id => ?_) rfl rfl rfl rfl
          dsimp only
          cases hb : ((s.hm e).hcomAnd.hcom.bank (1 - r0)).bits id with
          | none => rfl
          | some b => simp [hS.peerPairBit_eq hI hr0 hkC b (Option.isSome_iff_exists.mpr ⟨_, hb⟩)]
    · dsimp only
      refine MulSlot.ext rfl ?_ rfl rfl rfl
      cases huv : ((s.hm e).mulSlots mId).shares with
      | none => rfl
      | some uv =>
        obtain ⟨sp, _, _, hq0, hq1, _⟩ := hI.hm.sharesSound e mId uv huv
        have hreq : ((s.hm e).mulSlots mId).req r0 = some sp := by fin_cases r0 <;> assumption
        have hreq' := hS.sub.hmReq e mId r0 sp hreq
        have hms : realMulShares κ c C (pivot C hH) s' sF' ω' e r0 mId ((s.hm e).mulSlots mId) uv =
            realMulShares κ c C (pivot C hH) s' sF' ω' e r0 mId ((s'.hm e).mulSlots mId) uv := by
          dsimp only [realMulShares]
          rw [hreq, hreq']
        simp only [Option.map_some, hms, hS.mulShares_eq hI hr0 huv]

/-- `mkRealHMEdge` after `applyPairPeers` via `liftEdge`. -/
theorem PivotStable.mkRealHM_applyPairPeers {κ c : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {s s' : AuthGMWSimState n} {sF sF' : AuthGMWState n}
    {ω ω' : Coins n κ c} (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {i : Fin n}
    {gS gR : Fin 2 → Fin n → HComMulState → HComMulState}
    (hhm : s'.hm = applyPairPeers i gS s.hm)
    (hg : ∀ e role, edgeParty e role = i →
      liftEdge κ c C (pivot C hH) s' sF' ω' e (gS role (edgeParty e (1 - role)) (s.hm e)) =
        gR role (edgeParty e (1 - role)) (mkRealHMEdge κ c C (pivot C hH) s sF ω e)) :
    mkRealHMEdge κ c C (pivot C hH) s' sF' ω' =
      applyPairPeers i gR (mkRealHMEdge κ c C (pivot C hH) s sF ω) := by
  funext e
  conv_lhs => dsimp only [mkRealHMEdge]
  rw [hhm]
  dsimp only [applyPairPeers]
  cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
  | none => exact hS.liftEdge_base hI e
  | some role => exact hg e role (pairEmb_of_pairIndex_eq_some hpi)

/-- `mkRealHMEdge` after `updPair` via `liftEdge`. -/
theorem PivotStable.mkRealHM_updPair {κ c : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {s s' : AuthGMWSimState n} {sF sF' : AuthGMWState n}
    {ω ω' : Coins n κ c} (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω ω')
    (hI : Inv κ c C hH s sF) {i j : Fin n} (hne : i ≠ j)
    {gS gR : Fin 2 → HComMulState → HComMulState}
    (hhm : s'.hm = updPair i j hne gS s.hm)
    (hg : liftEdge κ c C (pivot C hH) s' sF' ω' (findPair i j hne)
        (gS (pairRoleOf i j) (s.hm (findPair i j hne))) =
      gR (pairRoleOf i j) (mkRealHMEdge κ c C (pivot C hH) s sF ω (findPair i j hne))) :
    mkRealHMEdge κ c C (pivot C hH) s' sF' ω' =
      updPair i j hne gR (mkRealHMEdge κ c C (pivot C hH) s sF ω) := by
  funext e
  conv_lhs => dsimp only [mkRealHMEdge]
  rw [hhm]
  dsimp only [updPair]
  by_cases he : e = findPair i j hne
  · subst he
    rw [Function.update_self, Function.update_self]
    exact hg
  · rw [Function.update_of_ne he, Function.update_of_ne he]
    exact hS.liftEdge_base hI e

end Lift

section Witnesses

/-- Concrete `n = 2`, `C = {1}` witness instantiating `liftMH_*`, `liftEdge_*`,
`PivotStable.liftMH_base`, `PivotStable.mkRealMH_commit`, `PivotStable.liftEdge_base`,
`PivotStable.mkRealHM_applyPairPeers`, and `PivotStable.mkRealHM_updPair`. -/
private example :
    let C : Finset (Fin 2) := {1}
    let hH : (Finset.univ \ C).Nonempty := ⟨0, by decide⟩
    let s := initState 2 0 1 C
    let sF : AuthGMWState 2 := { cap := 1 }
    let ω : Coins 2 0 1 := fun _ => false
    let e : Fin (pairCount 2) := ⟨0, by decide⟩
    let hs := s.hm e
    let sMh : AuthGMWSimState 2 := { s with mh := mhCommit s.mh 0 0 true }
    let sReq : AuthGMWSimState 2 :=
      { s with
        hm := updPair 0 1 (by decide)
          (fun rl h => hmStep rl (.reqMul (mpGMWMulId 0 0 .input) (mpGMWSpecIn 0 0)) h) s.hm }
    liftMH 0 1 C 0 s sF ω (mhCommit s.mh 0 0 true) =
      mhCommit (liftMH 0 1 C 0 s sF ω s.mh) 0 0 (realMHBit0 0 1 C 0 s sF ω 0) ∧
    liftMH 0 1 C 0 s sF ω (mhSetOpened s.mh 0 [0] false) =
      mhSetOpened (liftMH 0 1 C 0 s sF ω s.mh) 0 [0] false ∧
    liftMH 0 1 C 0 s sF ω (mhCommitCrossAll 0 0 0 (fun _ => true) s.mh) =
      mhCommitCrossAll 0 0 0 (fun j =>
        realMHBit0 0 1 C 0 s sF ω (mpGMWMultiSlot 2 0 0 (.cross j)))
        (liftMH 0 1 C 0 s sF ω s.mh) ∧
    liftMH 0 1 C (pivot C hH) s sF ω s.mh = mkRealMH 0 1 C (pivot C hH) s sF ω ∧
    mkRealMH 0 1 C (pivot C hH) sMh sF ω =
      mhCommit (mkRealMH 0 1 C (pivot C hH) s sF ω) 0 0 (realMHBit0 0 1 C (pivot C hH) sMh sF ω 0) ∧
    liftEdge 0 1 C 0 s sF ω e (hmStep 0 (.commit 0 true) hs) =
      hmStep 0 (.commit 0 (realPairBit0 0 1 C 0 s sF ω e 0 0)) (liftEdge 0 1 C 0 s sF ω e hs) ∧
    liftEdge 0 1 C 0 s sF ω e (hmStep 0 (.commit (mpGMWPairSlot 0 0 .share) true) hs) =
      hmStep 0 (.commit (mpGMWPairSlot 0 0 .share) (realShare0 0 1 C 0 s sF ω 0))
        (liftEdge 0 1 C 0 s sF ω e hs) ∧
    liftEdge 0 1 C 0 s sF ω e (hmSetOpened hs 0 [0] false) =
      hmSetOpened (liftEdge 0 1 C 0 s sF ω e hs) 0 [0] false ∧
    liftEdge 0 1 C 0 s sF ω e (hmSimProveAnd 0 1 2 3 hs) =
      hmSimProveAnd 0 1 2 3 (liftEdge 0 1 C 0 s sF ω e hs) ∧
    liftEdge 0 1 C 0 s sF ω e (hmStep 0 (.reqMul 0 (mpGMWSpecIn 0 0)) hs) =
      hmStep 0 (.reqMul 0 (mpGMWSpecIn 0 0)) (liftEdge 0 1 C 0 s sF ω e hs) ∧
    liftEdge 0 1 C (pivot C hH) s sF ω e (s.hm e) =
      mkRealHMEdge 0 1 C (pivot C hH) s sF ω e ∧
    mkRealHMEdge 0 1 C (pivot C hH) sReq sF ω =
      updPair 0 1 (by decide)
        (fun rl h => hmStep rl (.reqMul (mpGMWMulId 0 0 .input) (mpGMWSpecIn 0 0)) h)
        (mkRealHMEdge 0 1 C (pivot C hH) s sF ω) ∧
    mkRealHMEdge 0 1 C (pivot C hH) s sF ω =
      applyPairPeers (0 : Fin 2) (fun _ _ h => h) (mkRealHMEdge 0 1 C (pivot C hH) s sF ω) := by
  intro C hH s sF ω e hs sMh sReq
  have hI := Inv.init (n := 2) 0 1 C hH
  have hS := PivotStable.of_same_pivot hI (.of_eq rfl rfl) rfl rfl rfl rfl
    (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) ω
  have hMhS : PivotStable 0 1 C (pivot C hH) s sMh sF sF ω ω :=
    PivotStable.of_same_pivot (s' := sMh) hI
      ⟨fun _ _ _ h => mhCommit_bits_mono s.mh 0 0 true h, fun _ _ _ _ h => h,
        fun _ _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩
      rfl rfl rfl rfl (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) ω
  have hsubReq : SubMono s sReq := SubMono.of_edge (fun _ _ _ h => h)
    (hmEdgeMono_updPair (i := (0 : Fin 2)) (j := 1) (by decide)
      (fun rl h => hmStep rl (.reqMul (mpGMWMulId 0 0 .input) (mpGMWSpecIn 0 0)) h)
      s.hm fun rl h => HMEdgeMono.reqMul h rl _ _)
  have hReqS : PivotStable 0 1 C (pivot C hH) s sReq sF sF ω ω :=
    PivotStable.of_same_pivot hI hsubReq rfl rfl rfl rfl
      (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) ω
  refine ⟨liftMH_commit 0 1 C 0 s sF ω s.mh 0 0 true _ (fun _ _ _ => rfl) fun h => absurd rfl h,
    liftMH_setOpened 0 1 C 0 s sF ω s.mh 0 [0] false,
    liftMH_commitCrossAll 0 1 C 0 s sF ω 0 0 (fun _ => true) _ s.mh
      (fun _ _ _ _ _ => rfl) fun h => absurd rfl h,
    hS.liftMH_base hI,
    hMhS.mkRealMH_commit hI rfl (fun _ => rfl) fun h => absurd rfl h,
    liftEdge_commit 0 1 C 0 s sF ω e hs 0 0 true _ (fun _ _ _ => rfl) fun h => absurd (by decide) h,
    liftEdge_commit_slot 0 1 C 0 s sF ω e hs 0 0 .share trivial (by simp) (by simp) true _
      (fun _ => by simp [realPairBit0, decodePairSlot_encode (sl := .share) trivial])
      (fun h => absurd (by decide) h),
    liftEdge_setOpened 0 1 C 0 s sF ω e hs 0 [0] false,
    liftEdge_simProveAnd 0 1 C 0 s sF ω e hs 0 1 2 3,
    liftEdge_reqMul 0 1 C 0 s sF ω e hs 0 0 (mpGMWSpecIn 0 0) fun _ _ _ _ => rfl,
    hS.liftEdge_base hI e,
    hReqS.mkRealHM_updPair hI (by decide)
      (gS := fun rl h => hmStep rl (.reqMul (mpGMWMulId 0 0 .input) (mpGMWSpecIn 0 0)) h)
      rfl ?_,
    hS.mkRealHM_applyPairPeers (gS := fun _ _ h => h) hI
      (funext fun x => by
        dsimp only [applyPairPeers]
        cases pairIndex (pair0 x) (pair1 x) (pair0_ne_pair1 x) 0 <;> rfl)
      fun e' _ _ => hS.liftEdge_base hI e'⟩
  refine (liftEdge_reqMul 0 1 C (pivot C hH) sReq sF ω (findPair 0 1 (by decide))
    (s.hm (findPair 0 1 (by decide))) (pairRoleOf 0 1) _ (mpGMWSpecIn 0 0)
    fun _ _ _ _ => rfl).trans ?_
  rw [hReqS.liftEdge_base hI]

/-- Boundary witness for `n = 3, C = ∅` non-pivot edge and active `inShift` on `.inShare`, plus
degenerate `C = ∅`, `n = 1` (`pairCount 1 = 0`), and `n = 0` cases for `liftMH` and `liftEdge`. -/
private example :
    let s3 := initState 3 0 1 ∅
    let p1 : AuthGMWPartyState 3 :=
      { s3.st.party 1 with wireCmd := Function.update (s3.st.party 1).wireCmd 0 (some (.input 1)) }
    let s3' : AuthGMWSimState 3 := { s3 with st := s3.st.updParty 1 p1 }
    let sF3 : AuthGMWState 3 :=
      { cap := 1
        inputVal := Function.update (AuthGMWState.inputVal { cap := 1 }) 0 (fun _ => true) }
    let ω3 : Coins 3 0 1 := fun _ => false
    let e01 := findPair (0 : Fin 3) 1 (by decide)
    let e12 := findPair (1 : Fin 3) 2 (by decide)
    let idIn := mpGMWPairSlot 0 0 .inShare
    let s1 := initState 1 0 1 ∅
    let sF1 : AuthGMWState 1 := { cap := 1 }
    let ω1 : Coins 1 0 1 := fun _ => false
    liftEdge 0 1 ∅ 0 s3' sF3 ω3 e01 (hmStep 1 (.commit idIn false) (s3'.hm e01)) =
      hmStep 1 (.commit idIn true) (liftEdge 0 1 ∅ 0 s3' sF3 ω3 e01 (s3'.hm e01)) ∧
    liftEdge 0 1 ∅ 0 s3' sF3 ω3 e01 (hmStep 1 (.commit (mpGMWPairSlot 0 0 .share) true)
        (s3'.hm e01)) =
      hmStep 1 (.commit (mpGMWPairSlot 0 0 .share) true)
        (liftEdge 0 1 ∅ 0 s3' sF3 ω3 e01 (s3'.hm e01)) ∧
    liftEdge 0 1 ∅ 0 s3' sF3 ω3 e12 (hmStep 0 (.commit idIn false) (s3'.hm e12)) =
      hmStep 0 (.commit idIn false) (liftEdge 0 1 ∅ 0 s3' sF3 ω3 e12 (s3'.hm e12)) ∧
    liftMH 0 1 ∅ 0 s1 sF1 ω1 (mhCommitCrossAll 0 0 0 (fun _ => true) s1.mh) =
      mhCommitCrossAll 0 0 0 (fun _ => true) (liftMH 0 1 ∅ 0 s1 sF1 ω1 s1.mh) ∧
    (∀ e : Fin (pairCount 1), ∀ hs,
      liftEdge 0 1 ∅ 0 s1 sF1 ω1 e (hmStep 0 (.commit 0 true) hs) =
        hmStep 0 (.commit 0 true) (liftEdge 0 1 ∅ 0 s1 sF1 ω1 e hs)) ∧
    (∀ i : Fin 0, ∀ (s0 : AuthGMWSimState 0) (sF0 : AuthGMWState 0) (ω0 : Coins 0 0 1),
      liftMH 0 1 ∅ i s0 sF0 ω0 (mhCommitCrossAll 0 0 i (fun _ => true) s0.mh) =
        mhCommitCrossAll 0 0 i (fun _ => true) (liftMH 0 1 ∅ i s0 sF0 ω0 s0.mh)) := by
  intro s3 p1 s3' sF3 ω3 e01 e12 idIn s1 sF1 ω1
  refine ⟨liftEdge_commit 0 1 ∅ 0 s3' sF3 ω3 e01 (s3'.hm e01) 1 idIn false true
      (fun h => absurd h (by decide)) fun _ _ _ => ?_,
    liftEdge_commit_slot 0 1 ∅ 0 s3' sF3 ω3 e01 (s3'.hm e01) 1 0 .share trivial (by simp)
      (by simp) true true (fun h => absurd h (by decide)) (fun _ => rfl),
    liftEdge_commit 0 1 ∅ 0 s3' sF3 ω3 e12 (s3'.hm e12) 0 idIn false false
      (fun h => absurd h (by decide)) fun _ _ _ => ?_,
    liftMH_commitCrossAll 0 1 ∅ 0 s1 sF1 ω1 0 0 (fun _ => true) (fun _ => true) s1.mh
      (fun _ j hij _ _ => absurd (Subsingleton.elim 0 j) hij)
      fun h => absurd rfl h,
    fun e => Fin.elim0 e,
    fun i => Fin.elim0 i⟩
  · have hpair0 : edgeParty e01 0 = (0 : Fin 3) := by decide
    have hpair1 : edgeParty e01 1 = (1 : Fin 3) := by decide
    have hin : inShift s3' sF3 0 1 = true := by
      simp [inShift, s3', updParty_self, p1, sF3]
    have hib : AuthGMWPairSlot.inShare.inBounds 0 := trivial
    simp [hpair0, hpair1, realPeerPairBit, idIn, decodePairSlot_encode hib, hin]
  · have hno : pair1 e12 ≠ (0 : Fin 3) := by decide
    simp [hno]

end Witnesses

end Cslib.Crypto.Protocols.UC.AuthGMWSim

end
