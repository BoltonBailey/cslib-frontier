/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimInv
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimFrame
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimLift

/-!
# Sacrificing-Preparation Step Discharges for `authGMWProtocol`

Discharges `StepOK` for the three preparation-phase sacrificing-check outer-network queries:
`sacStart` (absorbing the pivot's `CoinKey.sacMask` coin), `sacFinishProd`, and `sacCommitCoin`
(absorbing the pivot's `CoinKey.sacCoin` coin and establishing `SyncSacWF.sacCoinComInv` via
`Inv.sync_sound`).

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_sacStart`: `sacStart` step discharge.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_sacFinishProd`: `sacFinishProd` step discharge.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_sacCommitCoin`: `sacCommitCoin` step discharge.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWSim

section SacPrep

variable {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
  {hH : (Finset.univ \ C).Nonempty} {s : AuthGMWSimState n} {sF : AuthGMWState n}

/-! ### Shared `mhCommit`, invariant-frame, and snapshot helpers -/

/-- Occupancy and value tables of honest `i`'s `fMultiHCom` bank after committing `a` to its
fresh slot `sl` at wire `w`, when `p'` agrees with `i`'s old state on every other slot. -/
private theorem mhCommit_self {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {p' : AuthGMWPartyState n} {w : ℕ} {sl : AuthGMWMultiSlot n} {a : Bool} (hw : w < c)
    (hsl : sl.inBounds κ) (hfresh : honMHOcc i (s.st.party i) w sl = false)
    (hocc : honMHOcc i p' w sl = true) (hval : honMHVal i p' w sl = a)
    (hother : ∀ u sl', ¬ (u = w ∧ sl' = sl) →
      honMHOcc i p' u sl' = honMHOcc i (s.st.party i) u sl' ∧
        honMHVal i p' u sl' = honMHVal i (s.st.party i) u sl') :
    (∀ u sl', sl'.inBounds κ → (((mhCommit s.mh i (mpGMWMultiSlot n κ w sl) a).bank i).bits
      (mpGMWMultiSlot n κ u sl')).isSome = honMHOcc i p' u sl') ∧
    (i ≠ pivot C hH → ∀ u sl', sl'.inBounds κ →
      (((mhCommit s.mh i (mpGMWMultiSlot n κ w sl) a).bank i).bits
        (mpGMWMultiSlot n κ u sl')).isSome = true →
      ((mhCommit s.mh i (mpGMWMultiSlot n κ w sl) a).bank i).bits
        (mpGMWMultiSlot n κ u sl') = some (honMHVal i p' u sl')) := by
  have hn : (s.mh.bank i).bits (mpGMWMultiSlot n κ w sl) = none :=
    Option.not_isSome_iff_eq_none.mp (by simp [hI.occ.mhOcc i hi w sl hsl, hfresh])
  rw [mhCommit, congrArg Prod.snd (MultiHComState.stepInput_commit_eq
    ((hI.mh.cap i).symm ▸ mpGMWMultiSlot_lt hw hsl) hn)]
  simp only [Function.update_self]
  refine ⟨fun u sl' hib => ?_, fun hi0 u sl' hib hso => ?_⟩
  · by_cases he : u = w ∧ sl' = sl
    · simp [he.1, he.2, hocc]
    · rw [Function.update_of_ne (fun h => he (mpGMWMultiSlot_inj hib hsl h)),
        hI.occ.mhOcc i hi u sl' hib, (hother u sl' he).1]
  · by_cases he : u = w ∧ sl' = sl
    · simp [he.1, he.2, hval]
    · rw [Function.update_of_ne (fun h => he (mpGMWMultiSlot_inj hib hsl h))] at hso ⊢
      rw [hI.np.mhVal i hi hi0 u sl' hib hso, (hother u sl' he).2]

/-- `Inv` and budget preservation for honest `i` committing `a` to its fresh `fMultiHCom` slot `sl`
at wire `w`, changing only its sacrificing fields on `i`. -/
private theorem sacPrep_inv {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {s' : AuthGMWSimState n} {p' : AuthGMWPartyState n} {w : ℕ} {sl : AuthGMWMultiSlot n}
    {a : Bool} (hp' : p' = { s.st.party i with
      sacStarted := p'.sacStarted, sacMask := p'.sacMask,
      sacProdCommitted := p'.sacProdCommitted, sacProd := p'.sacProd,
      sacCoinCommitted := p'.sacCoinCommitted, sacCoinBit := p'.sacCoinBit })
    (hst : s'.st = s.st.updParty i p')
    (hmh : s'.mh = mhCommit s.mh i (mpGMWMultiSlot n κ w sl) a)
    (hpO : s'.pivotOpenD = s.pivotOpenD) (hpD : s'.pivotSacD = s.pivotSacD)
    (hpV : s'.pivotSacV = s.pivotSacV) (hw : w < c) (hsl : sl.inBounds κ)
    (hsub : SubMono s s') (hhmS : HMSound κ c C (pivot C hH) s'.hm)
    (hfresh : honMHOcc i (s.st.party i) w sl = false) (hocc : honMHOcc i p' w sl = true)
    (hval : honMHVal i p' w sl = a)
    (hother : ∀ u sl', ¬ (u = w ∧ sl' = sl) →
      honMHOcc i p' u sl' = honMHOcc i (s.st.party i) u sl' ∧
        honMHVal i p' u sl' = honMHVal i (s.st.party i) u sl')
    (hssM : ∀ u t, (s.st.party i).sacStarted (u, t) = true → p'.sacStarted (u, t) = true)
    (hssWF : ∀ u t, p'.sacStarted (u, t) = true →
      p'.started u = true ∧ t < κ + 1 ∧ ∃ w₁ w₂, p'.wireCmd u = some (.gate (.and w₁ w₂)))
    (hspWF : ∀ u t, p'.sacProdCommitted (u, t) = true → p'.sacStarted (u, t) = true)
    (hccWF : ∀ u t, p'.sacCoinCommitted (u, t) = true →
      p'.shareCommitted u = true ∧ p'.sacProdCommitted (u, t) = true)
    (hcoWF : ∀ u t, p'.sacCoinOpened (u, t) = true → p'.sacCoinCommitted (u, t) = true)
    (hpzOther : ∀ e r, edgeParty e r ≠ i →
      ((s'.hm e).hcomAnd.hcom.bank r).bits = ((s.hm e).hcomAnd.hcom.bank r).bits)
    (hpzSelf : ∀ e r, edgeParty e r = i →
      (((s'.hm e).hcomAnd.hcom.bank r).bits mpGMWPairZero).isSome = p'.zeroCommitted)
    (hocOther : ∀ e r, edgeParty e r ≠ i → ∀ mId,
      ((s'.hm e).mulSlots mId).outCommitted r = ((s.hm e).mulSlots mId).outCommitted r)
    (hpSelf : ∀ e r, edgeParty e r = i → ∀ u sl', sl'.inBounds κ →
      (((s'.hm e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ u sl')).isSome =
        honPairOcc κ i (edgeParty e (1 - r)) p' (s'.hm e) r u sl')
    (hmrOther : ∀ e r, edgeParty e r ≠ i → ∀ mId,
      ((s'.hm e).mulSlots mId).req r = ((s.hm e).mulSlots mId).req r)
    (hmrSelf : ∀ e r, edgeParty e r = i → ∀ u mid, mid.inBounds κ →
      ((s'.hm e).mulSlots (mpGMWMulId κ u mid)).req r =
        honMulReq κ i (edgeParty e (1 - r)) r p' u mid)
    (hhmOp : ∀ e r, ((s'.hm e).hcomAnd.hcom.bank r).opened =
      ((s.hm e).hcomAnd.hcom.bank r).opened)
    (hpvSelf : i ≠ pivot C hH → ∀ e r, edgeParty e r = i → ∀ u sl', sl'.inBounds κ → ∀ b,
      honPairDirectVal i (edgeParty e (1 - r)) p' u sl' = some b →
      (((s'.hm e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ u sl')).isSome = true →
        ((s'.hm e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ u sl') = some b)
    (hsacD : ∀ u t, p'.sacProdCommitted (u, t) = true → ∀ j (hne : i ≠ j),
      ((s'.hm (findPair i j hne)).mulSlots (mpGMWMulId κ u (.sacAY t))).delivered
          (pairRoleOf i j) = true ∧
        ((s'.hm (findPair i j hne)).mulSlots (mpGMWMulId κ u (.sacYA t))).delivered
          (pairRoleOf i j) = true)
    (hsac : i ≠ pivot C hH → ∀ u u₁ u₂ t, p'.sacProdCommitted (u, t) = true →
      p'.wireCmd u = some (.gate (.and u₁ u₂)) →
      p'.sacProd (u, t) = ((p'.sacMask (u, t) && p'.share u₂) ^^ xorPeers i fun j =>
        if h : i ≠ j then
          pairMulShare s'.hm i j h (mpGMWMulId κ u (.sacAY t)) ^^
            pairMulShare s'.hm i j h (mpGMWMulId κ u (.sacYA t))
        else false))
    (hcb : i = pivot C hH → ∀ u t, (s.st.party i).sacCoinOpened (u, t) = true →
      p'.sacCoinBit (u, t) = (s.st.party i).sacCoinBit (u, t))
    (hscc : ∀ j ∉ C, ∀ u t, (s'.st.party j).sacCoinCommitted (u, t) = true →
      ∀ k ∈ C, ((s'.mh.bank k).bits (mpGMWMultiSlot n κ u .share)).isSome = true ∧
        ((s'.mh.bank k).bits (mpGMWMultiSlot n κ u (.sacMask t))).isSome = true ∧
        ((s'.mh.bank k).bits (mpGMWMultiSlot n κ u (.sacProd t))).isSome = true ∧
        ∀ hne : k ≠ j, ∃ b, (s'.mh.bank k).bits (mpGMWMultiSlot n κ u (.sacMask t)) = some b ∧
          pairBit s'.hm k j hne (mpGMWPairSlot κ u (.sacMask t)) = some b) :
    SubMono s s' ∧ Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  obtain ⟨ss, sm, spc, sp, scc, scb, rfl⟩ : ∃ ss sm spc sp scc scb, p' = { s.st.party i with
      sacStarted := ss, sacMask := sm, sacProdCommitted := spc, sacProd := sp,
      sacCoinCommitted := scc, sacCoinBit := scb } := ⟨_, _, _, _, _, _, hp'⟩
  have hmhO : ∀ j, j ≠ i → (s'.mh.bank j).bits = (s.mh.bank j).bits := fun j hj => by
    rw [hmh, mhCommit_bank_of_ne _ hj]
  obtain ⟨hmS, hmV⟩ := mhCommit_self (a := a) hI hi hw hsl hfresh hocc hval hother
  obtain ⟨hss, hbud⟩ := syncSac_and_budget_of_updParty (sF' := sF) hI hsub hst
    (fun k _ _ _ h => hmh ▸ mhCommit_opened s.mh i (mpGMWMultiSlot n κ w sl) a k ▸ h)
    (fun e r _ _ _ h => by rwa [hhmOp e r]) (fun _ => rfl) (fun _ => rfl) hscc
    (fun _ _ _ h => h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hcb
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hpD hpV
  let pNew : AuthGMWPartyState n := { s.st.party i with
    sacStarted := ss, sacMask := sm, sacProdCommitted := spc, sacProd := sp,
    sacCoinCommitted := scc, sacCoinBit := scb }
  have hpwf : PartyWF κ c i pNew := { hI.pwf i hi with
    sacStartedWF := hssWF, sacProdWF := hspWF, sacCoinComWF := hccWF, sacCoinOpenWF := hcoWF
    syncMaskWF := fun sk h => ⟨((hI.pwf i hi).syncMaskWF sk h).1,
      ((hI.pwf i hi).syncMaskWF sk h).2.1,
      syncSlotReady_mono (p := s.st.party i) (p' := pNew) (fun _ q => q) (fun _ q => q) hssM
        (fun _ _ q => q) ((hI.pwf i hi).syncMaskWF sk h).2.2⟩ }
  have hocc' : HonestOcc κ C (pivot C hH) s' :=
    hI.occ.of_updParty hsub hst (fun j _ => hmhO j) (fun _ => hmh ▸ hmS)
      (fun e r _ => hpzOther e r) (fun _ => hpzSelf) (fun e r _ => hocOther e r) (fun _ => hpSelf)
      (fun e r _ => hmrOther e r) (fun _ => hmrSelf)
      (fun _ u h1 h2 j hne => hsub.hmDeliv _ _ _ (hI.occ.inOwnerDeliv i hi u h1 h2 j hne))
      (fun _ u ow h1 h2 hne => hsub.hmDeliv _ _ _ (hI.occ.inOtherDeliv i hi u ow h1 h2 hne))
      (fun _ u u₁ u₂ h1 h2 j hne =>
        (hI.occ.andDeliv i hi u u₁ u₂ h1 h2 j hne).imp (hsub.hmDeliv _ _ _) (hsub.hmDeliv _ _ _))
      (fun _ => hsacD)
      (fun _ u r hne h1 => hsub.hmDeliv _ _ _ (hI.occ.openSentDeliv i hi u r hne h1))
      (hI.occ.linOpenInv_of_same hst (fun _ => rfl) hpO fun e r _ w rRole =>
        congrFun (hhmOp e r) (mpGMWPairLinOpen κ w rRole))
      (fun _ _ h => h)
  have hnp' : NonPivotBits κ C (pivot C hH) s' :=
    NonPivotBits.of_updParty hI hsub hst (fun j _ _ => hmhO j) (fun e r _ _ => hpzOther e r)
      (fun _ e r hr hz => hsub.hmBits e r mpGMWPairZero false
        (hI.np.pairZeroVal e r (hr.symm ▸ hi) (hr ▸ hz)))
      (fun _ => hmh ▸ hmV) (fun _ => hpvSelf)
      (fun _ hi0 u h1 h2 => (hI.np.inOwnerShare i hi hi0 u h1 h2).trans
        (xorPeers_congr fun k hk => by
          simp only [dite_eq_left hk.symm]
          exact (hsub.pairMulShare_eq_of_deliv hI.hm hk.symm
            (hI.occ.inOwnerDeliv i hi u h1 h2 k hk.symm)).symm))
      (fun _ => hI.np.locAndEq i hi)
      (fun _ hi0 u u₁ u₂ h1 h2 => (hI.np.andShare i hi hi0 u u₁ u₂ h1 h2).trans
        (congrArg _ (xorPeers_congr fun k hk => by
          obtain ⟨d1, d2⟩ := hI.occ.andDeliv i hi u u₁ u₂ h1 h2 k hk.symm
          simp only [dite_eq_left hk.symm, hsub.pairMulShare_eq_of_deliv hI.hm hk.symm d1,
            hsub.pairMulShare_eq_of_deliv hI.hm hk.symm d2])))
      (fun _ => hsac)
  exact ⟨hsub, ⟨hI.ideal.of_updParty_same hst rfl rfl rfl rfl rfl rfl, hmh ▸ hI.mh.commit i _ a,
    hhmS, hst ▸ pwf_updParty hI.pwf (fun _ => hpwf), hocc', hnp', hss⟩, hbud⟩

private theorem mkReal_sacMask_eq {c : ℕ} (hI : Inv κ c C hH s sF)
    {s' : AuthGMWSimState n} {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω')
    (hss : (s'.st.party (pivot C hH)).sacStarted = (s.st.party (pivot C hH)).sacStarted)
    (hsdo : ∀ u t, (s'.st.party (pivot C hH)).sacStarted (u, t) = false →
      (s'.st.party (pivot C hH)).sacDOpened (u, t) = false) :
    (fun wt : ℕ × ℕ => realSacMask0 κ c (pivot C hH) s' sF ω' wt.1 wt.2) =
      ((mkRealSnap κ c C (pivot C hH) s sF ω).st.party (pivot C hH)).sacMask := by
  simpa [mkRealSnap, mkRealParty, pivot_notMem hH] using hS.sacMask0_fun_eq hI hss (hss ▸ hsdo)

private theorem mkReal_sacProd_eq {c : ℕ} (hI : Inv κ c C hH s sF)
    {s' : AuthGMWSimState n} {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω')
    (hsp : (s'.st.party (pivot C hH)).sacProdCommitted =
      (s.st.party (pivot C hH)).sacProdCommitted) :
    (fun wt : ℕ × ℕ => realSacProd0 κ c C (pivot C hH) s' sF ω' wt.1 wt.2) =
      ((mkRealSnap κ c C (pivot C hH) s sF ω).st.party (pivot C hH)).sacProd := by
  simpa [mkRealSnap, mkRealParty, pivot_notMem hH] using hS.sacProd0_fun_eq hI hsp

private theorem mkReal_sacCoin_eq {c : ℕ} (hI : Inv κ c C hH s sF)
    {s' : AuthGMWSimState n} {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω')
    (hcc : (s'.st.party (pivot C hH)).sacCoinCommitted =
      (s.st.party (pivot C hH)).sacCoinCommitted)
    (hsco : ∀ u t, (s'.st.party (pivot C hH)).sacCoinCommitted (u, t) = false →
      (s'.st.party (pivot C hH)).sacCoinOpened (u, t) = false) :
    (fun wt : ℕ × ℕ => realSacCoin0 κ c (pivot C hH) s' ω' wt.1 wt.2) =
      ((mkRealSnap κ c C (pivot C hH) s sF ω).st.party (pivot C hH)).sacCoinBit := by
  simpa [mkRealSnap, mkRealParty, pivot_notMem hH] using hS.sacCoin0_fun_eq hI hcc (hcc ▸ hsco)

/-- Pivot real-snapshot assembly shared across `sacStart`, `sacFinishProd`, and `sacCommitCoin`. -/
private theorem sacPrep_pivot_snap {c : ℕ} (hI : Inv κ c C hH s sF)
    {s' : AuthGMWSimState n} {p' pR : AuthGMWPartyState n} {w : ℕ} {sl : AuthGMWMultiSlot n}
    {aSim aReal : Bool} {ω ω' : Coins n κ c} {hmR : PairMap n}
    (hp' : p' = { s.st.party (pivot C hH) with
      sacStarted := p'.sacStarted, sacMask := p'.sacMask,
      sacProdCommitted := p'.sacProdCommitted, sacProd := p'.sacProd,
      sacCoinCommitted := p'.sacCoinCommitted, sacCoinBit := p'.sacCoinBit })
    (hst : s'.st = s.st.updParty (pivot C hH) p')
    (hmh : s'.mh = mhCommit s.mh (pivot C hH) (mpGMWMultiSlot n κ w sl) aSim)
    (hm : SubMono s s') (hpD : s'.pivotSacD = s.pivotSacD) (hpO : s'.pivotOpenD = s.pivotOpenD)
    (hss : ∀ u t, (s.st.party (pivot C hH)).sacStarted (u, t) = true →
      p'.sacStarted (u, t) = true)
    (hsp : ∀ u t, (s.st.party (pivot C hH)).sacProdCommitted (u, t) = true →
      p'.sacProdCommitted (u, t) = true)
    (hcc : ∀ u t, (s.st.party (pivot C hH)).sacCoinCommitted (u, t) = true →
      p'.sacCoinCommitted (u, t) = true)
    (hcb : ∀ u t, (s.st.party (pivot C hH)).sacCoinOpened (u, t) = true →
      p'.sacCoinBit (u, t) = (s.st.party (pivot C hH)).sacCoinBit (u, t))
    (hωM : ∀ u t, (s.st.party (pivot C hH)).sacStarted (u, t) = true → ∀ hu ht,
      ω' (.sacMask ⟨u, hu⟩ ⟨t, ht⟩) = ω (.sacMask ⟨u, hu⟩ ⟨t, ht⟩))
    (hωC : ∀ u t, (s.st.party (pivot C hH)).sacCoinCommitted (u, t) = true → ∀ hu ht,
      ω' (.sacCoin ⟨u, hu⟩ ⟨t, ht⟩) = ω (.sacCoin ⟨u, hu⟩ ⟨t, ht⟩))
    (hωP : ∀ w r, ω' (.openPad w r) = ω (.openPad w r))
    (hωS : ∀ v k w r, ω' (.syncMask v k w r) = ω (.syncMask v k w r))
    (hM : PivotStable κ c C (pivot C hH) s s' sF sF ω ω' → s'.st.party (pivot C hH) = p' →
      (∀ u t, (s'.st.party (pivot C hH)).sacStarted (u, t) = false →
        (s'.st.party (pivot C hH)).sacDOpened (u, t) = false) →
      (fun wt : ℕ × ℕ => realSacMask0 κ c (pivot C hH) s' sF ω' wt.1 wt.2) = pR.sacMask)
    (hP : PivotStable κ c C (pivot C hH) s s' sF sF ω ω' → s'.st.party (pivot C hH) = p' →
      (fun wt : ℕ × ℕ => realSacProd0 κ c C (pivot C hH) s' sF ω' wt.1 wt.2) = pR.sacProd)
    (hC : PivotStable κ c C (pivot C hH) s s' sF sF ω ω' → s'.st.party (pivot C hH) = p' →
      (∀ u t, (s'.st.party (pivot C hH)).sacCoinCommitted (u, t) = false →
        (s'.st.party (pivot C hH)).sacCoinOpened (u, t) = false) →
      (fun wt : ℕ × ℕ => realSacCoin0 κ c (pivot C hH) s' ω' wt.1 wt.2) = pR.sacCoinBit)
    (hpR : { p' with
        wireCmd := fun w => sF.wireCmd w (pivot C hH)
        inputVal := fun w => sF.inputVal w (pivot C hH)
        openVote := fun wr => sF.openVote wr.1 wr.2 (pivot C hH)
        opened := fun w => if sF.opened w (pivot C hH) then sF.wires w else none
        share := realShare0 κ c C (pivot C hH) s sF ω
        locAnd := realLocAnd0 κ (pivot C hH) s sF
        crossShare := fun wk => realCross0 κ c C (pivot C hH) s sF ω wk.1 wk.2
        syncMaskBit := realSyncMask0 κ c C (pivot C hH) s sF ω
        sacMask := pR.sacMask, sacProd := pR.sacProd, sacCoinBit := pR.sacCoinBit } = pR)
    (hbit : PivotStable κ c C (pivot C hH) s s' sF sF ω ω' →
      realMHBit0 κ c C (pivot C hH) s' sF ω' (mpGMWMultiSlot n κ w sl) = aReal)
    (hhm : PivotStable κ c C (pivot C hH) s s' sF sF ω ω' →
      mkRealHMEdge κ c C (pivot C hH) s' sF ω' = hmR) :
    let r := mkRealSnap κ c C (pivot C hH) s sF ω
    (⟨r.st.updParty (pivot C hH) pR,
      mhCommit r.mh (pivot C hH) (mpGMWMultiSlot n κ w sl) aReal, hmR⟩ : RealSnap n) =
      mkRealSnap κ c C (pivot C hH) s' sF ω' := by
  obtain ⟨ss, sm, spc, sp, scc, scb, rfl⟩ : ∃ ss sm spc sp scc scb, p' =
      { s.st.party (pivot C hH) with
        sacStarted := ss, sacMask := sm, sacProdCommitted := spc, sacProd := sp,
        sacCoinCommitted := scc, sacCoinBit := scb } := ⟨_, _, _, _, _, _, hp'⟩
  have hS := PivotStable.of_updParty_no_reveal (ω := ω) (ω' := ω') hI hm hst hpD hpO
    (fun _ _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ => rfl) (fun _ => hss)
    (fun _ => hsp) (fun _ => hcc) (fun _ => rfl) (fun _ => hcb) (fun _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ h => h) hωP hωS hωM hωC
  have hp0 : s'.st.party (pivot C hH) =
      { s.st.party (pivot C hH) with
        sacStarted := ss, sacMask := sm, sacProdCommitted := spc, sacProd := sp,
        sacCoinCommitted := scc, sacCoinBit := scb } := by rw [hst, updParty_self]
  have hback : ∀ {f0 f' g : ℕ × ℕ → Bool},
      (∀ u t, f0 (u, t) = true → f' (u, t) = true) →
      (∀ u t, f0 (u, t) = false → g (u, t) = false) →
      ∀ u t, f' (u, t) = false → g (u, t) = false := fun {f0 _ _} hf hwf u t h => by
    cases h0 : f0 (u, t)
    · exact hwf u t h0
    · exact absurd (hf u t h0) (Bool.eq_false_iff.mp h)
  refine RealSnap.ext (mkRealSt_updParty_pivot hst ?_).symm
    (hS.mkRealMH_commit hI hmh (fun _ => hbit hS) (fun h => absurd rfl h)).symm (hhm hS).symm
  dsimp only [mkRealParty]
  simp only [pivot_notMem hH, ↓reduceIte, hp0,
    hS.share0_fun_eq hI (by rw [hp0]) (fun _ h => hp0 ▸ hI.pwf0.not_ready_of_not_sc h),
    hS.locAnd0_fun_eq hI (by rw [hp0]), hS.cross0_fun_eq hI (by rw [hp0]),
    hS.syncMask0_fun_eq hI (by rw [hp0]),
    hM hS hp0 fun u t h => (congrArg (·.sacDOpened (u, t)) hp0).trans
      (hback hss (fun _ _ => hI.pwf0.not_sacDOpen_of_not_ss) u t (hp0 ▸ h)),
    hP hS hp0,
    hC hS hp0 fun u t h => (congrArg (·.sacCoinOpened (u, t)) hp0).trans
      (hback hcc (fun _ _ => hI.pwf0.not_sacCoinOpen_of_not_cc) u t (hp0 ▸ h))]
  exact hpR

/-- Non-pivot real-snapshot assembly shared across `sacStart`, `sacFinishProd`, and
`sacCommitCoin`. -/
private theorem sacPrep_nonPivot_snap {c : ℕ} (hI : Inv κ c C hH s sF)
    {i : Fin n} (hi : i ∉ C) (hi0 : i ≠ pivot C hH)
    {s' : AuthGMWSimState n} {p' pR : AuthGMWPartyState n} {w : ℕ} {sl : AuthGMWMultiSlot n}
    {aSim aReal : Bool} {ω : Coins n κ c} {hmR : PairMap n}
    (hst : s'.st = s.st.updParty i p')
    (hmh : s'.mh = mhCommit s.mh i (mpGMWMultiSlot n κ w sl) aSim)
    (hm : SubMono s s') (hpD : s'.pivotSacD = s.pivotSacD) (hpO : s'.pivotOpenD = s.pivotOpenD)
    (hwc : ∀ u op, (s.st.party i).wireCmd u = some op → p'.wireCmd u = some op)
    (ha : aSim = aReal) (hprEq : mkRealParty κ c C (pivot C hH) s' sF ω i = pR)
    (hhm : PivotStable κ c C (pivot C hH) s s' sF sF ω ω →
      mkRealHMEdge κ c C (pivot C hH) s' sF ω = hmR) :
    let r := mkRealSnap κ c C (pivot C hH) s sF ω
    (⟨r.st.updParty i pR, mhCommit r.mh i (mpGMWMultiSlot n κ w sl) aReal, hmR⟩ : RealSnap n) =
      mkRealSnap κ c C (pivot C hH) s' sF ω := by
  have hS := PivotStable.of_same_pivot hI hm (by rw [hst, updParty_of_ne _ (Ne.symm hi0)])
    (show s'.st.pub = s.st.pub from hst ▸ rfl) hpD hpO (fun _ _ h => h) (fun _ _ _ => rfl)
    (inShift_eq_of_updParty_wcMono hI hst (fun _ _ => hwc)) ω
  exact RealSnap.ext (hS.mkRealSt_updParty_other hI hi hi0 hst
    (by simpa [mkRealParty, hi, hi0, hst, updParty_self] using hprEq)).symm
    (hS.mkRealMH_commit hI hmh (fun h => absurd h hi0) (fun _ => ha)).symm (hhm hS).symm

private theorem step_sac_absorb {i : Fin n} (hi0 : i = pivot C hH) {q : AuthGMWNetQ n}
    {s' : AuthGMWSimState n} (key : CoinKey n κ (cap κ))
    (hqR : ∀ r, realNetStep κ (cap κ) C q r =
      if i ∈ C then PMF.pure (.ack, r) else (realSacStep κ (cap κ) q r).map (.ack, ·))
    (hqS : simNet κ (cap κ) C q s =
      if i ∈ C then pure (.ack, s) else (.ack, ·) <$> simSac κ (cap κ) C q s)
    (hreal : ∀ ω, realSacStep κ (cap κ) q (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) =
      unifBool.eval.map fun a =>
        mkRealSnap κ (cap κ) C (pivot C hH) s' sF (Function.update ω key a))
    (hideal : simSac κ (cap κ) C q s = pure s')
    (hInv' : Inv κ (cap κ) C hH s' sF)
    (hbud : totalBudget κ (cap κ) C (pivot C hH) (s', sF) ≤
      totalBudget κ (cap κ) C (pivot C hH) (s, sF)) :
    StepOK cap κ C hH (.inr (.inr (.outer q))) s sF :=
  step_net_absorb (rep := .ack) key
    (fun ω => by
      rw [hqR, ite_eq_right (hi0 ▸ pivot_notMem hH), hreal ω, PMF.map_comp]
      rfl)
    (by rw [hqS, ite_eq_right (hi0 ▸ pivot_notMem hH), hideal, simRun_map_pure])
    hInv' hbud

private theorem step_sac_unif {i : Fin n} (hi : i ∉ C) {q : AuthGMWNetQ n}
    {s' : Bool → AuthGMWSimState n}
    (hqR : ∀ r, realNetStep κ (cap κ) C q r =
      if i ∈ C then PMF.pure (.ack, r) else (realSacStep κ (cap κ) q r).map (.ack, ·))
    (hqS : simNet κ (cap κ) C q s =
      if i ∈ C then pure (.ack, s) else (.ack, ·) <$> simSac κ (cap κ) C q s)
    (hreal : ∀ ω, realSacStep κ (cap κ) q (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) =
      unifBool.eval.map fun b => mkRealSnap κ (cap κ) C (pivot C hH) (s' b) sF ω)
    (hideal : simSac κ (cap κ) C q s = (ProbOracleComp.sample unifBool >>= fun b => pure (s' b)))
    (hInv' : ∀ b, Inv κ (cap κ) C hH (s' b) sF)
    (hbud : ∀ b, totalBudget κ (cap κ) C (pivot C hH) (s' b, sF) ≤
      totalBudget κ (cap κ) C (pivot C hH) (s, sF)) :
    StepOK cap κ C hH (.inr (.inr (.outer q))) s sF :=
  step_net_unif (rep := fun _ => .ack)
    (fun ω => by
      rw [hqR, ite_eq_right hi, hreal ω, PMF.map_comp]
      rfl)
    (by rw [hqS, ite_eq_right hi, hideal, simRun_map_sample_pure])
    hInv' hbud

private theorem step_sac_and_guard (hI : Inv κ (cap κ) C hH s sF) {i : Fin n} (w : ℕ)
    {q : AuthGMWNetQ n} (cond : AuthGMWPartyState n → Bool)
    (bodyR : RealSnap n → ℕ → ℕ → PMF (RealSnap n))
    (bodyS : ℕ → ℕ → ProbOracleComp (IdealNetSpec n) (AuthGMWSimState n))
    (hcondF : ∀ {ω}, RealPartyFlags κ (cap κ) C (pivot C hH) s sF ω i →
      cond (mkRealParty κ (cap κ) C (pivot C hH) s sF ω i) = cond (s.st.party i))
    (hst : i ∉ C → cond (s.st.party i) = true → (s.st.party i).started w = true)
    (hqR : ∀ r, realNetStep κ (cap κ) C q r =
      if i ∈ C then PMF.pure (.ack, r) else (realSacStep κ (cap κ) q r).map (.ack, ·))
    (hqS : simNet κ (cap κ) C q s =
      if i ∈ C then pure (.ack, s) else (.ack, ·) <$> simSac κ (cap κ) C q s)
    (hbodyR : ∀ r, realSacStep κ (cap κ) q r =
      if cond (r.st.party i) then match (r.st.party i).wireCmd w with
        | some (.gate (.and w₁ w₂)) => bodyR r w₁ w₂ | _ => PMF.pure r else PMF.pure r)
    (hbodyS : simSac κ (cap κ) C q s =
      if cond (s.st.party i) then match (s.st.party i).wireCmd w with
        | some (.gate (.and w₁ w₂)) => bodyS w₁ w₂ | _ => pure s else pure s)
    (hpass : i ∉ C → cond (s.st.party i) = true → (s.st.party i).started w = true →
      ∀ w₁ w₂, (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂)) →
      (∀ ω, realSacStep κ (cap κ) q (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) =
        bodyR (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) w₁ w₂) →
      simSac κ (cap κ) C q s = bodyS w₁ w₂ →
      StepOK cap κ C hH (.inr (.inr (.outer q))) s sF) :
    StepOK cap κ C hH (.inr (.inr (.outer q))) s sF := by
  by_cases hi : i ∈ C
  · exact step_net_noop hI (rep := .ack) (fun _ => by rw [hqR, ite_eq_left hi])
      (by rw [hqS, ite_eq_left hi, simRun_pure])
  · have hce : ∀ ω, cond (mkRealParty κ (cap κ) C (pivot C hH) s sF ω i) = cond (s.st.party i) :=
      fun ω => hcondF (mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hi)
    by_cases hg : cond (s.st.party i) = true
    · have hst' := hst hi hg
      by_cases hand : ∃ w₁ w₂, (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂))
      · obtain ⟨w₁, w₂, hwc⟩ := hand
        exact hpass hi hg hst' w₁ w₂ hwc
          (fun ω => by
            dsimp only [mkRealSnap]
            rw [hbodyR, ite_eq_left ((hce ω).trans hg),
              hI.ideal.mkRealParty_wireCmd_of_started hi ω hst', hwc])
          (by rw [hbodyS, ite_eq_left hg, hwc])
      · refine step_sac_noop hI hi hqR hqS (fun ω => by
            dsimp only [mkRealSnap]
            rw [hbodyR, ite_eq_left ((hce ω).trans hg),
              hI.ideal.mkRealParty_wireCmd_of_started hi ω hst']
            split
            · exact absurd ⟨_, _, ‹_›⟩ hand
            · rfl)
          (by
            rw [hbodyS, ite_eq_left hg]
            split
            · exact absurd ⟨_, _, ‹_›⟩ hand
            · rfl)
    · exact step_sac_noop hI hi hqR hqS
        (fun ω => (hbodyR _).trans
          (ite_eq_right (fun h => hg (by simpa [mkRealSnap, hce ω] using h))))
        (by rw [hbodyS, ite_eq_right hg])

/-! ### `sacStart` -/

private def sacStartEdge (κ w w₂ t : ℕ) (a : Bool) (role : Fin 2) (_ : Fin n)
    (h : HComMulState) : HComMulState :=
  let h1 := hmStep role (.commit (mpGMWPairSlot κ w (.sacMask t)) a) h
  let h2 := hmStep role (.reqMul (mpGMWMulId κ w (.sacAY t)) (mpGMWSpecSacAY κ w w₂ t)) h1
  hmStep role (.reqMul (mpGMWMulId κ w (.sacYA t)) (mpGMWSpecSacYA κ w w₂ t)) h2

private theorem sacStartEdge_unfold {c : ℕ} (hI : Inv κ c C hH s sF)
    {i : Fin n} (hi : i ∉ C) {e : Fin (pairCount n)} {role : Fin 2}
    (hri : edgeParty e role = i) {w w₂ t : ℕ}
    (hw : w < c) (hw2 : w₂ < c) (ht : t < κ + 1)
    (hnss : (s.st.party i).sacStarted (w, t) = false) (a : Bool) :
    let hs := s.hm e
    let h1 := hs.setBankBit role (mpGMWPairSlot κ w (.sacMask t)) a
    let m1 := mpGMWMulId κ w (.sacAY t)
    let m2 := mpGMWMulId κ w (.sacYA t)
    let h2 := h1.setMul m1 { h1.mulSlots m1 with
      req := Function.update (h1.mulSlots m1).req role (some (mpGMWSpecSacAY κ w w₂ t)) }
    sacStartEdge κ w w₂ t a role (edgeParty e (1 - role)) hs =
      h2.setMul m2 { h2.mulSlots m2 with
        req := Function.update (h2.mulSlots m2).req role (some (mpGMWSpecSacYA κ w w₂ t)) } := by
  have hltP : mpGMWPairSlot κ w (.sacMask t) < ((s.hm e).hcomAnd.hcom.bank role).cap := by
    rw [hI.hm.cap e role]
    exact mpGMWPairSlot_lt hw ht
  have hnP : ((s.hm e).hcomAnd.hcom.bank role).bits (mpGMWPairSlot κ w (.sacMask t)) = none := by
    apply Option.not_isSome_iff_eq_none.mp
    rw [hI.occ.pairOcc e role (hri.symm ▸ hi) w (.sacMask t) ht, hri]
    simp [honPairOcc, hnss]
  have hcap1 : ((s.hm e).setBankBit role (mpGMWPairSlot κ w (.sacMask t)) a).cap =
      1 + mpGMWPairStride κ * c := by
    rw [HComMulState.cap, HComMulState.setBankBit_bank_cap, ← HComMulState.cap, hI.hm.edgeCap e]
  have hn1 : ((s.hm e).mulSlots (mpGMWMulId κ w (.sacAY t))).req role = none := by
    rw [hI.occ.mulReq e role (hri.symm ▸ hi) w (.sacAY t) ht, hri]
    simp [honMulReq, hnss]
  have hn2 : ((s.hm e).mulSlots (mpGMWMulId κ w (.sacYA t))).req role = none := by
    rw [hI.occ.mulReq e role (hri.symm ▸ hi) w (.sacYA t) ht, hri]
    simp [honMulReq, hnss]
  have hne12 : mpGMWMulId κ w (.sacYA t) ≠ mpGMWMulId κ w (.sacAY t) :=
    mpGMWMulId_ne_of ht ht (.inr (by simp))
  have hlt1 : mpGMWMulId κ w (.sacAY t) <
      ((s.hm e).setBankBit role (mpGMWPairSlot κ w (.sacMask t)) a).cap := by
    rw [hcap1]
    exact mpGMWMulId_lt hw ht
  have hib1 : (mpGMWSpecSacAY κ w w₂ t).inBounds
      ((s.hm e).setBankBit role (mpGMWPairSlot κ w (.sacMask t)) a).cap = true := by
    rw [hcap1]
    exact mpGMWSpecSacAY_inBounds hw hw2 ht
  dsimp only [sacStartEdge]
  rw [hmCommit_step_eq a hltP hnP, hmReqMul_step_eq hlt1 hib1 hn1,
    hmReqMul_step_eq
      (by
        change _ < ((s.hm e).setBankBit _ _ _).cap
        rw [hcap1]
        exact mpGMWMulId_lt hw ht)
      (by
        change (mpGMWSpecSacYA κ w w₂ t).inBounds
          ((s.hm e).setBankBit role (mpGMWPairSlot κ w (.sacMask t)) a).cap = true
        rw [hcap1]
        exact mpGMWSpecSacYA_inBounds hw hw2 ht)
      (by simp [HComMulState.setMul, Function.update_of_ne hne12, HComMulState.setBankBit, hn2])]

/-- `applyPairPeers i (sacStartEdge ...)` preserves `outCommitted`, `opened`, and non-`i`
`req` entries. -/
private theorem sacStartEdge_mul {i : Fin n} (κ w w₂ t : ℕ) (a : Bool) (hm : PairMap n)
    (e : Fin (pairCount n)) (m : ℕ) :
    ((applyPairPeers i (sacStartEdge κ w w₂ t a) hm e).mulSlots m).outCommitted =
        ((hm e).mulSlots m).outCommitted ∧
      (∀ r, edgeParty e r ≠ i →
        ((applyPairPeers i (sacStartEdge κ w w₂ t a) hm e).mulSlots m).req r =
          ((hm e).mulSlots m).req r) ∧
      (∀ r, ((applyPairPeers i (sacStartEdge κ w w₂ t a) hm e).hcomAnd.hcom.bank r).opened =
        ((hm e).hcomAnd.hcom.bank r).opened) := by
  rcases applyPairPeers_cases i (sacStartEdge κ w w₂ t a) hm e with
    ⟨role, hri, heq⟩ | ⟨_, heq⟩ <;> rw [heq]
  · refine ⟨?_, fun r hr => ?_, fun r => ?_⟩
    · dsimp only [sacStartEdge]
      rw [(hmReqMul_mulMeta _ _ _ _ m).2.1, (hmReqMul_mulMeta _ _ _ _ m).2.1, hmCommit_mulSlots]
    · dsimp only [sacStartEdge]
      rw [hmReqMul_req_of_ne _ (fun h => hr (by rw [h, hri])),
        hmReqMul_req_of_ne _ (fun h => hr (by rw [h, hri])), hmCommit_mulSlots]
    · simp [sacStartEdge, hmReqMul_hcomAnd, hmCommit_opened]
  · exact ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩

private theorem sacStart_bank_of_ne {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w w₂ t : ℕ} (hw : w < c) (hw2 : w₂ < c) (ht : t < κ + 1)
    (hnss : (s.st.party i).sacStarted (w, t) = false) (a : Bool)
    {e : Fin (pairCount n)} {r : Fin 2} (hr : edgeParty e r ≠ i) :
    ((simSacStartBody κ i w w₂ t a s).hm e).hcomAnd.hcom.bank r =
      (s.hm e).hcomAnd.hcom.bank r := by
  change (applyPairPeers i (sacStartEdge κ w w₂ t a) s.hm e).hcomAnd.hcom.bank r = _
  rcases applyPairPeers_cases i (sacStartEdge κ w w₂ t a) s.hm e with
    ⟨role, hri, heq⟩ | ⟨_, heq⟩
  · rw [heq, sacStartEdge_unfold hI hi hri hw hw2 ht hnss a]
    refine HComMulState.setBankBit_bank_of_ne _ (fun h => hr ?_) _ _
    subst h
    exact hri
  · rw [heq]

private theorem sacStart_self_bits {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w w₂ t : ℕ} (hw : w < c) (hw2 : w₂ < c) (ht : t < κ + 1)
    (hnss : (s.st.party i).sacStarted (w, t) = false) (a : Bool)
    {e : Fin (pairCount n)} {r : Fin 2} (hr : edgeParty e r = i) :
    (((simSacStartBody κ i w w₂ t a s).hm e).hcomAnd.hcom.bank r).bits =
      Function.update ((s.hm e).hcomAnd.hcom.bank r).bits
        (mpGMWPairSlot κ w (.sacMask t)) (some a) := by
  change ((applyPairPeers i (sacStartEdge κ w w₂ t a) s.hm e).hcomAnd.hcom.bank r).bits = _
  rw [applyPairPeers_of_edgeParty hr, sacStartEdge_unfold hI hi hr hw hw2 ht hnss a]
  simp [HComMulState.setMul, HComMulState.setBankBit]

private theorem sacStart_pairOther {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w w₂ t : ℕ} (hw : w < c) (hw2 : w₂ < c) (ht : t < κ + 1)
    (hnss : (s.st.party i).sacStarted (w, t) = false) (a : Bool)
    {e : Fin (pairCount n)} {r : Fin 2} (hr : edgeParty e r = i) {u : ℕ}
    {sl : AuthGMWPairSlot} (hib : sl.inBounds κ) (hne : ¬ (u = w ∧ sl = .sacMask t)) :
    let s' := simSacStartBody κ i w w₂ t a s
    let p' : AuthGMWPartyState n := { s.st.party i with
      sacStarted := Function.update (s.st.party i).sacStarted (w, t) true
      sacMask := Function.update (s.st.party i).sacMask (w, t) a }
    ((s'.hm e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ u sl) =
        ((s.hm e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ u sl) ∧
      honPairOcc κ i (edgeParty e (1 - r)) p' (s'.hm e) r u sl =
        honPairOcc κ i (edgeParty e (1 - r)) (s.st.party i) (s.hm e) r u sl ∧
      honPairDirectVal i (edgeParty e (1 - r)) p' u sl =
        honPairDirectVal i (edgeParty e (1 - r)) (s.st.party i) u sl := by
  intro s' p'
  rw [sacStart_self_bits hI hi hw hw2 ht hnss a hr,
    Function.update_of_ne (fun h => hne (mpGMWPairSlot_inj hib ht h))]
  refine ⟨rfl, ?_⟩
  cases sl with
  | sacMask t' =>
    simp [p', honPairOcc, honPairDirectVal, Function.update_of_ne fun h =>
      hne ⟨(Prod.mk.inj h).1, congrArg AuthGMWPairSlot.sacMask (Prod.mk.inj h).2⟩]
  | inShare | mulAB | mulBA | pad _ | sacMulAY _ | sacMulYA _ =>
    exact ⟨congrFun (sacStartEdge_mul κ w w₂ t a s.hm e _).1 r, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

private theorem sacStart_mulReq {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w w₁ w₂ t : ℕ} (hw : w < c) (hw2 : w₂ < c) (ht : t < κ + 1)
    (hnss : (s.st.party i).sacStarted (w, t) = false)
    (hwc : (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂))) (a : Bool)
    {e : Fin (pairCount n)} {r : Fin 2} (hr : edgeParty e r = i)
    {u : ℕ} {mid : AuthGMWMulId} (hib : mid.inBounds κ) :
    (((simSacStartBody κ i w w₂ t a s).hm e).mulSlots (mpGMWMulId κ u mid)).req r =
      honMulReq κ i (edgeParty e (1 - r)) r { s.st.party i with
        sacStarted := Function.update (s.st.party i).sacStarted (w, t) true
        sacMask := Function.update (s.st.party i).sacMask (w, t) a } u mid := by
  rw [show (simSacStartBody κ i w w₂ t a s).hm = applyPairPeers i (sacStartEdge κ w w₂ t a) s.hm
      from rfl, applyPairPeers_of_edgeParty hr, sacStartEdge_unfold hI hi hr hw hw2 ht hnss a]
  dsimp only [HComMulState.setMul, HComMulState.setBankBit]
  by_cases h1 : u = w ∧ mid = .sacYA t
  · simp [h1.1, h1.2, honMulReq, hwc]
  · rw [Function.update_of_ne (mpGMWMulId_ne_of (m₂ := .sacYA t) hib ht (not_and_or.mp h1))]
    by_cases h2 : u = w ∧ mid = .sacAY t
    · simp [h2.1, h2.2, honMulReq, hwc]
    · rw [Function.update_of_ne (mpGMWMulId_ne_of (m₂ := .sacAY t) hib ht (not_and_or.mp h2)),
        hI.occ.mulReq e r (hr.symm ▸ hi) u mid hib, hr]
      cases mid with
      | sacAY t' | sacYA t' =>
        simp [honMulReq, Function.update_of_ne (by simp_all [Prod.ext_iff] : (u, t') ≠ (w, t))]
      | _ => rfl

private theorem sacStart_inv {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w w₁ w₂ t : ℕ} (hw : w < c) (ht : t < κ + 1)
    (hst : (s.st.party i).started w = true) (hnss : (s.st.party i).sacStarted (w, t) = false)
    (hwc : (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂))) (a : Bool) :
    let s' := simSacStartBody κ i w w₂ t a s
    SubMono s s' ∧ Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  intro s'
  let p' := { s.st.party i with
    sacStarted := Function.update (s.st.party i).sacStarted (w, t) true
    sacMask := Function.update (s.st.party i).sacMask (w, t) a }
  have hp := hI.pwf i hi
  have hw2 := hp.startedLt w₂ (hp.shareComStarted w₂ (hp.readyShareCom w₂
    (hp.startedDeps w _ hst hwc w₂ (by simp [AuthGMWWireOp.deps]))))
  have hsub : SubMono s s' := SubMono.of_edge (fun _ _ _ h => mhCommit_bits_mono _ _ _ _ h)
    (hmEdgeMono_applyPairPeers i (sacStartEdge κ w w₂ t a) s.hm fun role _ hs =>
      ((HMEdgeMono.commit hs role _ a).trans (.reqMul _ role _ _)).trans (.reqMul _ role _ _))
  have hssM : ∀ u t', (s.st.party i).sacStarted (u, t') = true → p'.sacStarted (u, t') = true :=
    fun u t' h => by by_cases he : (u, t') = (w, t) <;> simp [p', he, h]
  refine sacPrep_inv hI hi (s' := s') (p' := p') (w := w) (sl := .sacMask t) (a := a) rfl rfl
    rfl rfl rfl rfl hw ht hsub (hI.hm.applyPairPeers i (sacStartEdge κ w w₂ t a) fun _ role _ he =>
      ((he.commit role _ a).reqMul role _ _).reqMul role _ _)
    (by simp [honMHOcc, hnss]) (by simp [p', honMHOcc]) (by simp [p', honMHVal])
    (fun u sl' he => by cases sl' with
      | sacMask t' => simp [p', honMHOcc, honMHVal, Function.update_of_ne fun h =>
          he ⟨(Prod.mk.inj h).1, congrArg _ (Prod.mk.inj h).2⟩]
      | _ => exact ⟨rfl, rfl⟩)
    hssM (fun u t' h => if he : (u, t') = (w, t) then
        ⟨(Prod.mk.inj he).1 ▸ hst, (Prod.mk.inj he).2 ▸ ht, w₁, w₂, (Prod.mk.inj he).1 ▸ hwc⟩
      else hp.sacStartedWF u t' (by simpa [p', Function.update_of_ne he] using h))
    (fun u t' h => hssM u t' (hp.sacProdWF u t' h)) hp.sacCoinComWF hp.sacCoinOpenWF
    (fun _ _ hr => congrArg HComState.bits (sacStart_bank_of_ne hI hi hw hw2 ht hnss a hr))
    (fun e r hr => by rw [sacStart_self_bits hI hi hw hw2 ht hnss a hr]
                      simp [p', hI.occ.pairZeroOcc e r (hr.symm ▸ hi), hr])
    (fun e r _ m => congrFun (sacStartEdge_mul κ w w₂ t a s.hm e m).1 r)
    (fun e r hr u sl hib => if he : u = w ∧ sl = .sacMask t then by
        rw [he.1, he.2, sacStart_self_bits hI hi hw hw2 ht hnss a hr]
        simp [p', honPairOcc]
      else let q := sacStart_pairOther hI hi hw hw2 ht hnss a hr hib he
        by rw [q.1, hI.occ.pairOcc e r (hr.symm ▸ hi) u sl hib, hr, q.2.1])
    (fun e r hr m => (sacStartEdge_mul κ w w₂ t a s.hm e m).2.1 r hr)
    (fun e r hr u mid hib => sacStart_mulReq hI hi hw hw2 ht hnss hwc a hr hib)
    (fun e r => (sacStartEdge_mul κ w w₂ t a s.hm e 0).2.2 r)
    (fun hi0 e r hr u sl hib b hdv hso => if he : u = w ∧ sl = .sacMask t then by
        rw [he.1, he.2, sacStart_self_bits hI hi hw hw2 ht hnss a hr] at hso ⊢
        simpa [p', honPairDirectVal, he.1, he.2] using hdv
      else let q := sacStart_pairOther hI hi hw hw2 ht hnss a hr hib he
        q.1.symm ▸ hI.np.pairVal e r (hr.symm ▸ hi) (hr.symm ▸ hi0) u sl hib b
          (hr ▸ q.2.2 ▸ hdv) (q.1 ▸ hso))
    (fun u t' h j hne => (hI.occ.sacProdDeliv i hi u t' h j hne).imp
      (hsub.hmDeliv _ _ _) (hsub.hmDeliv _ _ _))
    (fun hi0 u u₁ u₂ t' hsp hw' => by
      simp only [p', Function.update_of_ne (fun (h : (u, t') = (w, t)) =>
        Bool.noConfusion (hnss.symm.trans (h ▸ hp.sacProdWF u t' hsp)))]
      exact (hI.np.sacProdEq i hi hi0 u u₁ u₂ t' hsp hw').trans (congrArg _ <|
        xorPeers_congr fun k hk => let d := hI.occ.sacProdDeliv i hi u t' hsp k hk.symm
        by simp only [dite_eq_left hk.symm, hsub.pairMulShare_eq_of_deliv hI.hm hk.symm d.1,
             hsub.pairMulShare_eq_of_deliv hI.hm hk.symm d.2]))
    (fun _ _ _ _ => rfl) (hI.ss.sacCoinComInv_of_updParty hsub rfl fun _ => rfl)

private theorem sacStart_hm_eq {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n}
    {w w₂ t : ℕ} (ht : t < κ + 1) {aSim aReal : Bool} {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s (simSacStartBody κ i w w₂ t aSim s) sF sF ω ω')
    (h0 : i = pivot C hH →
      realSacMask0 κ c (pivot C hH) (simSacStartBody κ i w w₂ t aSim s) sF ω' w t = aReal)
    (hne : i ≠ pivot C hH → aSim = aReal) :
    mkRealHMEdge κ c C (pivot C hH) (simSacStartBody κ i w w₂ t aSim s) sF ω' =
      applyPairPeers i (sacStartEdge κ w w₂ t aReal)
        (mkRealHMEdge κ c C (pivot C hH) s sF ω) := by
  refine hS.mkRealHM_applyPairPeers hI (gS := sacStartEdge κ w w₂ t aSim) rfl fun e role hri => ?_
  have he1 := ((hmSound_iff_edge.mp hI.hm) e).commit role (mpGMWPairSlot κ w (.sacMask t)) aSim
  have he2 := he1.reqMul role (mpGMWMulId κ w (.sacAY t)) (mpGMWSpecSacAY κ w w₂ t)
  dsimp only [sacStartEdge]
  rw [liftEdge_reqMul _ _ _ _ _ _ _ e _ role _ _ (fun _ _ _ => he2.shares_none_of_req_none),
    liftEdge_reqMul _ _ _ _ _ _ _ e _ role _ _ (fun _ _ _ => he1.shares_none_of_req_none),
    liftEdge_commit _ _ _ _ _ _ _ e _ role (mpGMWPairSlot κ w (.sacMask t)) aSim aReal
      (fun h _ _ => by
        rw [realPairBit0, decodePairSlot_encode (sl := .sacMask t) ht]
        exact h0 (hri.symm.trans h))
      (fun h _ _ => by
        split_ifs
        · simpa [realPeerPairBit_of_ne _ _ _ _ _ _ _ w (sl := .sacMask t) ht (by simp) (by simp)
            aSim] using hne (hri ▸ h)
        · exact hne (hri ▸ h)),
    hS.liftEdge_base hI e]

/-- Discharge `StepOK` for `.outer (.sacStart i w t)`. -/
theorem step_sacStart (hI : Inv κ (cap κ) C hH s sF) (i : Fin n) (w t : ℕ) :
    StepOK cap κ C hH (.inr (.inr (.outer (.sacStart i w t)))) s sF := by
  refine step_sac_and_guard hI w (fun p => decide (w < cap κ) && decide (t < κ + 1) &&
      !p.aborted && p.started w && !p.sacStarted (w, t))
    (fun r _ w₂ => unifBool.eval.map fun a => realSacStartBody κ i w w₂ t a r)
    (fun _ w₂ => if isPivot C i then pure (simSacStartBody κ i w w₂ t false s)
      else ProbOracleComp.sample unifBool >>= fun a => pure (simSacStartBody κ i w w₂ t a s))
    (fun hf => by rw [hf.aborted, hf.started, hf.sacStarted]) (fun _ h =>
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2) (fun _ => rfl) rfl
    (fun _ => rfl) rfl fun hi hg hst w₁ w₂ hwc hrealEq hidealEq => ?_
  rcases by simpa [Bool.and_eq_true, Bool.not_eq_true'] using hg with ⟨⟨⟨⟨hw, ht⟩, _⟩, _⟩, hnss⟩
  have ht : t < κ + 1 := Nat.lt_succ_of_le ht
  have hinv := fun a => sacStart_inv hI hi hw ht hst hnss hwc a
  by_cases hi0 : i = pivot C hH
  · subst hi0
    obtain ⟨hsub, hInv', hbud⟩ := hinv false
    refine step_sac_absorb rfl (.sacMask ⟨w, hw⟩ ⟨t, ht⟩) (fun _ => rfl) rfl (fun ω => ?_)
      (by simp only [hidealEq, isPivot_pivot hH, ite_true]) hInv' hbud
    rw [hrealEq ω]
    refine congrArg (PMF.map · unifBool.eval) (funext fun a => ?_)
    let ω' := Function.update ω (.sacMask ⟨w, hw⟩ ⟨t, ht⟩) a
    let s' := simSacStartBody κ (pivot C hH) w w₂ t false s
    have hval : realSacMask0 κ (cap κ) (pivot C hH) s' sF ω' w t = a := by simp [realSacMask0, s',
      simSacStartBody, updParty_self, hI.pwf0.not_sacDOpen_of_not_ss hnss, hw, ht, ω']
    exact sacPrep_pivot_snap hI (s' := s') (w := w) (sl := .sacMask t) (aSim := false)
      (aReal := a) (ω := ω) (ω' := ω') rfl rfl rfl hsub rfl rfl
      (fun u t' h => by by_cases he : (u, t') = (w, t) <;> simp [he, h]) (fun _ _ h => h)
      (fun _ _ h => h) (fun _ _ _ => rfl) (fun u t' h _ _ => Function.update_of_ne
        (fun | rfl => Bool.noConfusion (hnss.symm.trans h)) _ _)
      (fun _ _ _ _ _ => by simp [ω']) (fun _ _ => by simp [ω']) (fun _ _ _ _ => by simp [ω'])
      (fun hS hp0 _ => Function.eq_update_iff.mpr ⟨hval, fun ⟨u, t'⟩ he => by
        simp only [mkRealSnap, mkRealParty, pivot_notMem hH, ↓reduceIte]
        cases h : (s.st.party (pivot C hH)).sacStarted (u, t')
        · simp [realSacMask0, hp0, Function.update_of_ne he, h, hI.pwf0.not_sacDOpen_of_not_ss h]
        · exact hS.sacMaskEq u t' h⟩)
      (fun hS hp0 => mkReal_sacProd_eq hI hS (by simp [hp0]))
      (fun hS hp0 hsco => mkReal_sacCoin_eq hI hS (by simp [hp0]) hsco)
      (by simp [mkRealSnap, mkRealParty, pivot_notMem hH])
      (fun _ => by simpa [realMHBit0, decodeMultiSlot_encode (sl := .sacMask t) ht] using hval)
      (fun hS => sacStart_hm_eq hI ht hS (fun _ => hval) (fun h => absurd rfl h))
  · refine step_sac_unif hi (fun _ => rfl) rfl (fun ω => by
        rw [hrealEq ω]
        exact congrArg (PMF.map · unifBool.eval) (funext fun a => sacPrep_nonPivot_snap
          hI hi hi0 rfl rfl (hinv a).1 rfl rfl (fun _ _ h => h) rfl
          (by simp [mkRealSnap, mkRealParty, hi, hi0, simSacStartBody, updParty_self])
          (fun hS => sacStart_hm_eq hI ht hS (fun h => absurd h hi0) (fun _ => rfl))))
      (by simp only [hidealEq, ite_eq_right (mt (isPivot_eq_true_iff hH i).mp hi0)])
      (fun a => (hinv a).2.1) (fun a => (hinv a).2.2)

/-! ### `sacFinishProd` -/

private def sacFinishBody (κ : ℕ) (i : Fin n) (w t : ℕ) (cProd : Bool)
    (s : AuthGMWSimState n) : AuthGMWSimState n :=
  let p := s.st.party i
  { s with
    st := s.st.updParty i { p with
      sacProdCommitted := Function.update p.sacProdCommitted (w, t) true
      sacProd := Function.update p.sacProd (w, t) cProd }
    mh := mhCommit s.mh i (mpGMWMultiSlot n κ w (.sacProd t)) cProd }

private theorem collectPeerMulPairXor_peer {hm : PairMap n} {i : Fin n} {m1 m2 : ℕ} {cx : Bool}
    (hcx : collectPeerMulPairXor hm i m1 m2 = some cx) (j : Fin n) (hne : i ≠ j) :
    ((hm (findPair i j hne)).mulSlots m1).delivered (pairRoleOf i j) = true ∧
    ((hm (findPair i j hne)).mulSlots m2).delivered (pairRoleOf i j) = true ∧
    authGMWExtractMulShare (pairReply hm i j hne (.queryMul m1)) =
      some (pairMulShare hm i j hne m1) ∧
    authGMWExtractMulShare (pairReply hm i j hne (.queryMul m2)) =
      some (pairMulShare hm i j hne m2) := by
  have hj := ((foldOptXorPeers_eq_some_iff i _ cx).mp hcx).1 j hne
  cases h1 : authGMWExtractMulShare (pairReply hm i j hne (.queryMul m1)) <;>
    cases h2 : authGMWExtractMulShare (pairReply hm i j hne (.queryMul m2)) <;>
    simp [h1, h2] at hj
  obtain ⟨_, d1, uv1, huv1, r1⟩ := (extractMulShare_eq_some_iff hne).mp h1
  obtain ⟨_, d2, uv2, huv2, r2⟩ := (extractMulShare_eq_some_iff hne).mp h2
  exact ⟨d1, d2, by rw [pairMulShare_eq_of_shares hne huv1, r1],
    by rw [pairMulShare_eq_of_shares hne huv2, r2]⟩

private def realSacFinishBody (κ : ℕ) (i : Fin n) (w t w₂ : ℕ) (cx : Bool)
    (r : RealSnap n) : RealSnap n :=
  let cProd := ((r.st.party i).sacMask (w, t) && (r.st.party i).share w₂) ^^ cx
  ⟨r.st.updParty i { r.st.party i with
      sacProdCommitted := Function.update (r.st.party i).sacProdCommitted (w, t) true
      sacProd := Function.update (r.st.party i).sacProd (w, t) cProd },
    mhCommit r.mh i (mpGMWMultiSlot n κ w (.sacProd t)) cProd, r.hm⟩

/-- Specialization of `sacPrep_inv` when pairwise state `s'.hm = s.hm` is untouched. -/
private theorem sacCom_inv {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {s' : AuthGMWSimState n} {p' : AuthGMWPartyState n} {w : ℕ} {sl : AuthGMWMultiSlot n}
    {a : Bool} (hp' : p' = { s.st.party i with
      sacProdCommitted := p'.sacProdCommitted, sacProd := p'.sacProd,
      sacCoinCommitted := p'.sacCoinCommitted, sacCoinBit := p'.sacCoinBit })
    (hst : s'.st = s.st.updParty i p') (hmh : s'.mh = mhCommit s.mh i (mpGMWMultiSlot n κ w sl) a)
    (hhm : s'.hm = s.hm) (hpO : s'.pivotOpenD = s.pivotOpenD)
    (hpD : s'.pivotSacD = s.pivotSacD) (hpV : s'.pivotSacV = s.pivotSacV)
    (hw : w < c) (hsl : sl.inBounds κ)
    (hfresh : honMHOcc i (s.st.party i) w sl = false) (hocc : honMHOcc i p' w sl = true)
    (hval : honMHVal i p' w sl = a)
    (hother : ∀ u sl', ¬ (u = w ∧ sl' = sl) →
      honMHOcc i p' u sl' = honMHOcc i (s.st.party i) u sl' ∧
        honMHVal i p' u sl' = honMHVal i (s.st.party i) u sl')
    (hspWF : ∀ u t, p'.sacProdCommitted (u, t) = true → p'.sacStarted (u, t) = true)
    (hccWF : ∀ u t, p'.sacCoinCommitted (u, t) = true →
      p'.shareCommitted u = true ∧ p'.sacProdCommitted (u, t) = true)
    (hcoWF : ∀ u t, p'.sacCoinOpened (u, t) = true → p'.sacCoinCommitted (u, t) = true)
    (hsacD : ∀ u t, p'.sacProdCommitted (u, t) = true → ∀ j (hne : i ≠ j),
      ((s'.hm (findPair i j hne)).mulSlots (mpGMWMulId κ u (.sacAY t))).delivered
          (pairRoleOf i j) = true ∧
        ((s'.hm (findPair i j hne)).mulSlots (mpGMWMulId κ u (.sacYA t))).delivered
          (pairRoleOf i j) = true)
    (hsac : i ≠ pivot C hH → ∀ u u₁ u₂ t, p'.sacProdCommitted (u, t) = true →
      p'.wireCmd u = some (.gate (.and u₁ u₂)) →
      p'.sacProd (u, t) = ((p'.sacMask (u, t) && p'.share u₂) ^^ xorPeers i fun j =>
        if h : i ≠ j then
          pairMulShare s'.hm i j h (mpGMWMulId κ u (.sacAY t)) ^^
            pairMulShare s'.hm i j h (mpGMWMulId κ u (.sacYA t))
        else false))
    (hcb : i = pivot C hH → ∀ u t, (s.st.party i).sacCoinOpened (u, t) = true →
      p'.sacCoinBit (u, t) = (s.st.party i).sacCoinBit (u, t))
    (hscc : SubMono s s' → ∀ j ∉ C, ∀ u t, (s'.st.party j).sacCoinCommitted (u, t) = true →
      ∀ k ∈ C, ((s'.mh.bank k).bits (mpGMWMultiSlot n κ u .share)).isSome = true ∧
        ((s'.mh.bank k).bits (mpGMWMultiSlot n κ u (.sacMask t))).isSome = true ∧
        ((s'.mh.bank k).bits (mpGMWMultiSlot n κ u (.sacProd t))).isSome = true ∧
        ∀ hne : k ≠ j, ∃ b, (s'.mh.bank k).bits (mpGMWMultiSlot n κ u (.sacMask t)) = some b ∧
          pairBit s'.hm k j hne (mpGMWPairSlot κ u (.sacMask t)) = some b) :
    SubMono s s' ∧ Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  obtain ⟨spc, sp, scc, scb, rfl⟩ : ∃ spc sp scc scb, p' = { s.st.party i with
      sacProdCommitted := spc, sacProd := sp, sacCoinCommitted := scc, sacCoinBit := scb } :=
    ⟨_, _, _, _, hp'⟩
  have hsub : SubMono s s' := ⟨fun _ _ _ h => hmh ▸ mhCommit_bits_mono _ _ _ _ h,
    fun _ _ _ _ h => by rwa [hhm], fun _ _ _ _ h => by rwa [hhm], fun _ _ _ h => by rwa [hhm],
    fun _ _ _ h => by rwa [hhm]⟩
  exact sacPrep_inv hI hi rfl hst hmh hpO hpD hpV hw hsl hsub (hhm ▸ hI.hm) hfresh hocc hval hother
    (fun _ _ h => h) (hI.pwf i hi).sacStartedWF hspWF hccWF hcoWF
    (fun _ _ _ => by rw [hhm])
    (fun e r hr => by rw [hhm, hI.occ.pairZeroOcc e r (hr.symm ▸ hi), hr])
    (fun _ _ _ _ => by rw [hhm]) (fun e r hr u sl' hib => by
      rw [hhm, hI.occ.pairOcc e r (hr.symm ▸ hi) u sl' hib, hr]
      cases sl' <;> rfl)
    (fun _ _ _ _ => by rw [hhm]) (fun e r hr u mid hib => by
      rw [hhm, hI.occ.mulReq e r (hr.symm ▸ hi) u mid hib, hr]
      cases mid <;> rfl)
    (fun _ _ => by rw [hhm]) (fun hi0 e r hr u sl' hib b hdv hso => by
      rw [hhm] at hso ⊢
      refine hI.np.pairVal e r (hr.symm ▸ hi) (hr.symm ▸ hi0) u sl' hib b ?_ hso
      rw [hr]
      cases sl' <;> exact hdv)
    hsacD hsac hcb (hscc hsub)

private theorem sacFinish_inv {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w w₁ w₂ t : ℕ} {cx : Bool} (hw : w < c) (ht : t < κ + 1)
    (hss : (s.st.party i).sacStarted (w, t) = true)
    (hnsp : (s.st.party i).sacProdCommitted (w, t) = false)
    (hwc : (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂)))
    (hcx : collectPeerMulPairXor s.hm i
      (mpGMWMulId κ w (.sacAY t)) (mpGMWMulId κ w (.sacYA t)) = some cx) :
    let cProd := ((s.st.party i).sacMask (w, t) && (s.st.party i).share w₂) ^^ cx
    let s' := sacFinishBody κ i w t cProd s
    SubMono s s' ∧ Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  intro cProd s'
  let p := s.st.party i
  let p' := { p with
    sacProdCommitted := Function.update p.sacProdCommitted (w, t) true
    sacProd := Function.update p.sacProd (w, t) cProd }
  obtain ⟨_, hcxEq⟩ := (foldOptXorPeers_eq_some_iff i _ cx).mp hcx
  have hp := hI.pwf i hi
  refine sacCom_inv hI hi (s' := s') (p' := p') rfl rfl rfl rfl rfl rfl rfl hw ht hnsp
    (by simp [p', honMHOcc]) (by simp [p', honMHVal])
    (fun u sl' he => by cases sl' with
      | sacProd t' => simp [p', p, honMHOcc, honMHVal, Function.update_of_ne fun h =>
          he ⟨(Prod.mk.inj h).1, congrArg _ (Prod.mk.inj h).2⟩]
      | _ => exact ⟨rfl, rfl⟩)
    (fun u t' h => if he : (u, t') = (w, t) then he ▸ hss
      else hp.sacProdWF u t' (by simpa [p', Function.update_of_ne he] using h))
    (fun u t' h => ⟨(hp.sacCoinComWF u t' h).1,
      by by_cases he : (u, t') = (w, t) <;> simp [p', p, he, (hp.sacCoinComWF u t' h).2]⟩)
    hp.sacCoinOpenWF (fun u t' h j hne => if he : (u, t') = (w, t) then
        let q := collectPeerMulPairXor_peer hcx j hne
        (Prod.mk.inj he).1 ▸ (Prod.mk.inj he).2 ▸ ⟨q.1, q.2.1⟩
      else hI.occ.sacProdDeliv i hi u t' (by simpa [p', Function.update_of_ne he] using h) j hne)
    (fun hi0 u u₁ u₂ t' hsp hw' => by
      by_cases he : (u, t') = (w, t)
      · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
        obtain ⟨_, rfl⟩ := by simpa using hw'.symm.trans hwc
        simp only [p', p, Function.update_self, cProd, hcxEq]
        exact congrArg (p.sacMask (u, t') && p.share u₂ ^^ ·) <| xorPeers_congr fun k hk =>
          let q := collectPeerMulPairXor_peer hcx k hk.symm
          by simp only [dite_eq_left hk.symm, q.2.2.1, q.2.2.2, Option.getD_some, s',
               sacFinishBody]
      · simp only [p', Function.update_of_ne he, s', sacFinishBody] at hsp ⊢
        exact hI.np.sacProdEq i hi hi0 u u₁ u₂ t' hsp hw')
    (fun _ _ _ _ => rfl) (fun hsub => hI.ss.sacCoinComInv_of_updParty hsub rfl fun _ => rfl)

/-- The per-peer `collectPeerMulPairXor` summand is defined iff both multiplication shares are. -/
private theorem isSome_xorMatch_congr {a a' b b' : Option Bool} (ha : a.isSome = a'.isSome)
    (hb : b.isSome = b'.isSome) :
    (match a, b with | some u1, some u2 => some (u1 ^^ u2) | _, _ => none).isSome =
      (match a', b' with | some u1, some u2 => some (u1 ^^ u2) | _, _ => none).isSome := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all

private theorem collectPeerMulPairXor_mkReal_of_some {c : ℕ} (h₀ i : Fin n)
    (ω : Coins n κ c) (m1 m2 : ℕ) {cx : Bool}
    (hcx : collectPeerMulPairXor s.hm i m1 m2 = some cx) :
    collectPeerMulPairXor (mkRealHMEdge κ c C h₀ s sF ω) i m1 m2 =
      some (xorPeers i fun j => if h : i ≠ j then
        pairMulShare (mkRealHMEdge κ c C h₀ s sF ω) i j h m1 ^^
          pairMulShare (mkRealHMEdge κ c C h₀ s sF ω) i j h m2 else false) := by
  refine (foldOptXorPeers_eq_some_iff i _ _).mpr ⟨fun j h => ?_, ?_⟩
  · obtain ⟨_, _, h1, h2⟩ := collectPeerMulPairXor_peer hcx j h
    simp [extractMulShare_mkRealHM_of_some κ c C h₀ s sF ω h h1,
      extractMulShare_mkRealHM_of_some κ c C h₀ s sF ω h h2]
  · refine xorPeers_congr fun j hj => ?_
    obtain ⟨_, _, h1, h2⟩ := collectPeerMulPairXor_peer hcx j hj.symm
    simp [dite_eq_left hj.symm, extractMulShare_mkRealHM_of_some κ c C h₀ s sF ω hj.symm h1,
      extractMulShare_mkRealHM_of_some κ c C h₀ s sF ω hj.symm h2]

private theorem collectPeerMulPairXor_mkReal_of_none {c : ℕ} (h₀ i : Fin n)
    (ω : Coins n κ c) (m1 m2 : ℕ)
    (hcx : collectPeerMulPairXor s.hm i m1 m2 = none) :
    collectPeerMulPairXor (mkRealHMEdge κ c C h₀ s sF ω) i m1 m2 = none :=
  Option.not_isSome_iff_eq_none.mp <| Bool.eq_false_iff.mp <|
    (foldOptXorPeers_isSome_congr i fun _ h => isSome_xorMatch_congr
      (extractMulShare_mkRealHM_isSome κ c C h₀ s sF ω h m1)
      (extractMulShare_mkRealHM_isSome κ c C h₀ s sF ω h m2)).trans (congrArg Option.isSome hcx)

private theorem collectPeerMulPairXor_nonPivot_mkReal_eq {c : ℕ} {C : Finset (Fin n)}
    (hH : (Finset.univ \ C).Nonempty) {s : AuthGMWSimState n} {sF : AuthGMWState n}
    {i : Fin n} (hi0 : i ≠ pivot C hH) (ω : Coins n κ c) {w t : ℕ} {cx : Bool}
    (ht : t < κ + 1) (hcx : collectPeerMulPairXor s.hm i
      (mpGMWMulId κ w (.sacAY t)) (mpGMWMulId κ w (.sacYA t)) = some cx) :
    xorPeers i (fun j => if h : i ≠ j then
      pairMulShare (mkRealHMEdge κ c C (pivot C hH) s sF ω) i j h (mpGMWMulId κ w (.sacAY t)) ^^
        pairMulShare (mkRealHMEdge κ c C (pivot C hH) s sF ω) i j h (mpGMWMulId κ w (.sacYA t))
      else false) = cx :=
  ((foldOptXorPeers_eq_some_iff i _ cx).mp hcx).2 ▸ xorPeers_congr fun j hj => by
    have q := collectPeerMulPairXor_peer hcx j hj.symm
    have hnp (m : AuthGMWMulId) (hm : m.inBounds κ) h1' h2' :=
      pairMulShare_mkRealHM_nonPivot_nonIn κ c C (pivot C hH) s sF ω hi0 hj.symm
        (w := w) (mid := m) hm h1' h2'
    simp only [dite_eq_left hj.symm, q.2.2.1, q.2.2.2, Option.getD_some,
      hnp (.sacAY t) ht (by simp) (by simp), hnp (.sacYA t) ht (by simp) (by simp)]

private theorem sacFinish_snap {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w w₁ w₂ t : ℕ} {cx : Bool} (ht : t < κ + 1)
    (hss : (s.st.party i).sacStarted (w, t) = true)
    (hwc : (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂)))
    (hcx : collectPeerMulPairXor s.hm i
      (mpGMWMulId κ w (.sacAY t)) (mpGMWMulId κ w (.sacYA t)) = some cx)
    (hsub : SubMono s (sacFinishBody κ i w t
      (((s.st.party i).sacMask (w, t) && (s.st.party i).share w₂) ^^ cx) s))
    (ω : Coins n κ c) :
    let r := mkRealSnap κ c C (pivot C hH) s sF ω
    let cSim := ((s.st.party i).sacMask (w, t) && (s.st.party i).share w₂) ^^ cx
    let cxR := xorPeers i fun j => if h : i ≠ j then
      pairMulShare r.hm i j h (mpGMWMulId κ w (.sacAY t)) ^^
        pairMulShare r.hm i j h (mpGMWMulId κ w (.sacYA t)) else false
    realSacFinishBody κ i w t w₂ cxR r =
      mkRealSnap κ c C (pivot C hH) (sacFinishBody κ i w t cSim s) sF ω := by
  intro r cSim cxR
  let s' := sacFinishBody κ i w t cSim s
  by_cases hi0 : i = pivot C hH
  · subst hi0
    have hr2 := hI.pwf0.startedDeps w _ (hI.pwf0.sacStartedWF w t hss).1 hwc w₂
      (by simp [AuthGMWWireOp.deps])
    have hp0 : s'.st.party (pivot C hH) = { s.st.party (pivot C hH) with
        sacProdCommitted := Function.update (s.st.party (pivot C hH)).sacProdCommitted
          (w, t) true, sacProd := Function.update (s.st.party (pivot C hH)).sacProd (w, t) cSim }
      := updParty_self _ _ _
    have hcR (hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω) : realSacProd0 κ c C (pivot C hH)
        s' sF ω w t = (((r.st.party (pivot C hH)).sacMask (w, t) &&
          (r.st.party (pivot C hH)).share w₂) ^^ cxR) := by
      simp only [realSacProd0, hp0, Function.update_self, ↓reduceIte, hwc, hS.sacMaskEq w t hss,
        hS.readyShare0_eq hI hr2, r, mkRealSnap, mkRealParty, pivot_notMem hH, realShare0, hr2]
      refine congrArg (_ ^^ ·) (xorPeers_congr fun j hj =>
        let d := collectPeerMulPairXor_peer hcx j hj.symm
        by simp only [r, mkRealSnap, dite_eq_left hj.symm, pairMulShare_mkRealHM_pivot,
             hS.mulShare0_eq_of_deliv hI hj.symm d.1, hS.mulShare0_eq_of_deliv hI hj.symm d.2.1])
    exact sacPrep_pivot_snap hI (s' := s') (w := w) (sl := .sacProd t) (aSim := cSim) (ω := ω)
      (ω' := ω) rfl rfl rfl hsub rfl rfl (fun _ _ h => h) (fun u t' h => by by_cases
        he : (u, t') = (w, t) <;> simp [he, h]) (fun _ _ h => h) (fun _ _ _ => rfl)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun hS hp0 hsdo => mkReal_sacMask_eq hI hS (by simp [hp0]) hsdo)
      (fun hS hp0 => Function.eq_update_iff.mpr ⟨hcR hS, fun ⟨u, t'⟩ he => by
        simp only [r, mkRealSnap, mkRealParty, pivot_notMem hH, ↓reduceIte]
        if h : (s.st.party (pivot C hH)).sacProdCommitted (u, t') = true then
          exact hS.sacProd0_eq hI h
        else simp [realSacProd0, hp0, Function.update_of_ne he, Bool.eq_false_iff.mpr h]⟩)
      (fun hS hp0 hsco => mkReal_sacCoin_eq hI hS (by simp [hp0]) hsco)
      (by simp [r, mkRealSnap, mkRealParty, pivot_notMem hH])
      (fun hS => by simpa [realMHBit0, decodeMultiSlot_encode (sl := .sacProd t) ht] using hcR hS)
      (fun hS => hS.mkRealHM_eq_of_eq hI rfl)
  · have hcxR : cxR = cx := collectPeerMulPairXor_nonPivot_mkReal_eq hH hi0 ω ht hcx
    exact sacPrep_nonPivot_snap hI hi hi0 rfl rfl hsub rfl rfl (fun _ _ h => h)
      (by simp [r, mkRealSnap, hcxR, cSim, mkRealParty, hi, hi0])
      (by simp [r, mkRealSnap, mkRealParty, hi, hi0, hcxR, cSim, sacFinishBody, updParty_self])
      (fun hS => hS.mkRealHM_eq_of_eq hI rfl)

/-- Discharge `StepOK` for `.outer (.sacFinishProd i w t)`. -/
theorem step_sacFinishProd (hI : Inv κ (cap κ) C hH s sF) (i : Fin n) (w t : ℕ) :
    StepOK cap κ C hH (.inr (.inr (.outer (.sacFinishProd i w t)))) s sF := by
  refine step_sac_and_guard hI w (fun p => decide (w < cap κ) && decide (t < κ + 1) &&
      !p.aborted && p.sacStarted (w, t) && !p.sacProdCommitted (w, t))
    (fun r _ w₂ => match collectPeerMulPairXor r.hm i
        (mpGMWMulId κ w (.sacAY t)) (mpGMWMulId κ w (.sacYA t)) with
      | some cx => PMF.pure (realSacFinishBody κ i w t w₂ cx r) | none => PMF.pure r)
    (fun _ w₂ => match collectPeerMulPairXor s.hm i
        (mpGMWMulId κ w (.sacAY t)) (mpGMWMulId κ w (.sacYA t)) with
      | some cx => pure (sacFinishBody κ i w t (((s.st.party i).sacMask (w, t) &&
          (s.st.party i).share w₂) ^^ cx) s) | none => pure s)
    (fun hf => by rw [hf.aborted, hf.sacStarted, hf.sacProdCommitted])
    (fun hi h => ((hI.pwf i hi).sacStartedWF w t (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp h).1).2).1)
    (fun _ => rfl) rfl (fun _ => rfl) rfl fun hi hg _ w₁ w₂ hwc hrealEq hidealEq => ?_
  rcases by simpa [Bool.and_eq_true, Bool.not_eq_true'] using hg with ⟨⟨⟨⟨hw, ht⟩, _⟩, hss⟩, hnsp⟩
  have ht : t < κ + 1 := Nat.lt_succ_of_le ht
  cases hcx : collectPeerMulPairXor s.hm i
      (mpGMWMulId κ w (.sacAY t)) (mpGMWMulId κ w (.sacYA t)) with
  | none =>
    refine step_sac_noop hI hi (fun _ => rfl) rfl (fun ω => ?_) (by simp only [hidealEq, hcx])
    rw [hrealEq ω, mkRealSnap, collectPeerMulPairXor_mkReal_of_none (pivot C hH) i ω _ _ hcx]
  | some cx =>
    obtain ⟨hsub, hInv', hbud⟩ := sacFinish_inv hI hi hw ht hss hnsp hwc hcx
    exact step_sac_det hi (fun _ => rfl) rfl (fun ω => by
      rw [hrealEq ω, mkRealSnap, collectPeerMulPairXor_mkReal_of_some (pivot C hH) i ω _ _ hcx]
      exact congrArg PMF.pure (sacFinish_snap hI hi ht hss hwc hcx hsub ω))
      (by rw [hidealEq, hcx]) hInv' hbud

/-! ### `sacCommitCoin` -/

private def sacCommitCoinBody (κ : ℕ) (i : Fin n) (w t : ℕ) (eBit : Bool)
    (s : AuthGMWSimState n) : AuthGMWSimState n :=
  let p := s.st.party i
  { s with
    st := s.st.updParty i { p with
      sacCoinCommitted := Function.update p.sacCoinCommitted (w, t) true
      sacCoinBit := Function.update p.sacCoinBit (w, t) eBit }
    mh := mhCommit s.mh i (mpGMWMultiSlot n κ w (.sacCoin t)) eBit }

private def realSacCommitCoinBody (κ : ℕ) (i : Fin n) (w t : ℕ) (eBit : Bool)
    (r : RealSnap n) : RealSnap n :=
  ⟨r.st.updParty i { r.st.party i with
      sacCoinCommitted := Function.update (r.st.party i).sacCoinCommitted (w, t) true
      sacCoinBit := Function.update (r.st.party i).sacCoinBit (w, t) eBit },
    mhCommit r.mh i (mpGMWMultiSlot n κ w (.sacCoin t)) eBit, r.hm⟩

private theorem sacCommitCoin_inv {c : ℕ} (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w t : ℕ} (hw : w < c) (ht : t < κ + 1)
    (hsc : (s.st.party i).shareCommitted w = true)
    (hsp : (s.st.party i).sacProdCommitted (w, t) = true)
    (hncc : (s.st.party i).sacCoinCommitted (w, t) = false)
    (hok : sacCommitCoinOk κ w t i (s.st.party i) s.mh = true) (eBit : Bool) :
    let s' := sacCommitCoinBody κ i w t eBit s
    SubMono s s' ∧ Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  intro s'
  let p := s.st.party i
  let p' := { p with
    sacCoinCommitted := Function.update p.sacCoinCommitted (w, t) true
    sacCoinBit := Function.update p.sacCoinBit (w, t) eBit }
  have hp := hI.pwf i hi
  refine sacCom_inv hI hi (s' := s') (p' := p') rfl rfl rfl rfl rfl rfl rfl hw ht hncc
    (by simp [p', honMHOcc]) (by simp [p', honMHVal])
    (fun u sl' he => by cases sl' with
      | sacCoin t' => simp [p', p, honMHOcc, honMHVal, Function.update_of_ne fun h =>
          he ⟨(Prod.mk.inj h).1, congrArg _ (Prod.mk.inj h).2⟩]
      | _ => exact ⟨rfl, rfl⟩)
    hp.sacProdWF (fun u t' h => if he : (u, t') = (w, t) then ⟨(Prod.mk.inj he).1 ▸ hsc, he ▸ hsp⟩
      else hp.sacCoinComWF u t' (by simpa [p', Function.update_of_ne he] using h))
    (fun u t' h => by by_cases he : (u, t') = (w, t) <;> simp [p', p, he, hp.sacCoinOpenWF u t' h])
    (hI.occ.sacProdDeliv i hi) (fun hi0 => hI.np.sacProdEq i hi hi0)
    (fun h0 u t' ho => Function.update_of_ne (fun h => Bool.noConfusion
      (hncc.symm.trans (h ▸ h0.symm ▸ hI.pwf0.sacCoinOpenWF u t' (h0 ▸ ho)))) _ _)
    (fun hsub j hj u t' hc k hk => by
      by_cases hnew : j = i ∧ (u, t') = (w, t)
      · rcases by simpa [Prod.ext_iff] using hnew with ⟨rfl, rfl, rfl⟩
        obtain ⟨⟨⟨hsync, hr1⟩, hr2⟩, hr3⟩ : (((_ ∧ _) ∧ _) ∧ _) := by
          simpa [Bool.and_eq_true, decide_eq_true_eq] using
            (allPeers_eq_true_iff j _).mp hok k (fun h => hi (h ▸ hk))
        obtain ⟨_, b, hb1, hb2⟩ := hI.sync_sound hk hi hw (k := .sacMask t') ht hsync
        exact ⟨hsub.mh_isSome (hI.mh_isSome_of_queryCommit hr1), hsub.mh_isSome
          (hI.mh_isSome_of_queryCommit hr2), hsub.mh_isSome (hI.mh_isSome_of_queryCommit hr3),
          fun _ => ⟨b, hsub.mhBits _ _ _ hb1, hb2⟩⟩
      · have hc0 : (s.st.party j).sacCoinCommitted (u, t') = true := if hji : j = i then by
            simpa [s', sacCommitCoinBody, hji, updParty_self,
              Function.update_of_ne fun he => hnew ⟨hji, he⟩] using hc
          else by simpa [s', sacCommitCoinBody, updParty_of_ne _ hji] using hc
        obtain ⟨h1, h2, h3, h4⟩ := hI.ss.sacCoinComInv j hj u t' hc0 k hk
        exact ⟨hsub.mh_isSome h1, hsub.mh_isSome h2, hsub.mh_isSome h3, fun hne =>
          (h4 hne).imp fun _ ⟨a1, a2⟩ => ⟨hsub.mhBits _ _ _ a1, hsub.hmBits _ _ _ _ a2⟩⟩)

private theorem sacCommitCoin_pivot_snap {c : ℕ} (hI : Inv κ c C hH s sF)
    {w t : ℕ} (hw : w < c) (ht : t < κ + 1)
    (hncc : (s.st.party (pivot C hH)).sacCoinCommitted (w, t) = false)
    (hsub : SubMono s (sacCommitCoinBody κ (pivot C hH) w t false s))
    (ω : Coins n κ c) (eBit : Bool) :
    realSacCommitCoinBody κ (pivot C hH) w t eBit (mkRealSnap κ c C (pivot C hH) s sF ω) =
      mkRealSnap κ c C (pivot C hH) (sacCommitCoinBody κ (pivot C hH) w t false s) sF
        (Function.update ω (.sacCoin ⟨w, hw⟩ ⟨t, ht⟩) eBit) := by
  let key : CoinKey n κ c := .sacCoin ⟨w, hw⟩ ⟨t, ht⟩
  let s' := sacCommitCoinBody κ (pivot C hH) w t false s
  let ω' := Function.update ω key eBit
  have hval : realSacCoin0 κ c (pivot C hH) s' ω' w t = eBit := by simp [realSacCoin0, s',
    sacCommitCoinBody, updParty_self, hI.pwf0.not_sacCoinOpen_of_not_cc hncc, hw, ht, ω', key]
  exact sacPrep_pivot_snap hI (s' := s') (w := w) (sl := .sacCoin t) (aSim := false)
    (aReal := eBit) (ω := ω) (ω' := ω') rfl rfl rfl hsub rfl rfl (fun _ _ h => h) (fun _ _ h => h)
    (fun u t' h => by by_cases he : (u, t') = (w, t) <;> simp [he, h]) (fun u t' ho =>
      Function.update_of_ne (fun h => Bool.noConfusion (hncc.symm.trans
        (h ▸ hI.pwf0.sacCoinOpenWF u t' ho))) _ _) (fun _ _ _ _ _ => by simp [ω', key])
    (fun u t' hc _ _ => Function.update_of_ne (fun hk => Bool.noConfusion (hncc.symm.trans
      (Fin.mk.inj (CoinKey.sacCoin.inj hk).1 ▸
        Fin.mk.inj (CoinKey.sacCoin.inj hk).2 ▸ hc))) _ _)
    (fun _ _ => by simp [ω', key]) (fun _ _ _ _ => by simp [ω', key])
    (fun hS hp0 hsdo => mkReal_sacMask_eq hI hS (by simp [hp0]) hsdo)
    (fun hS hp0 => mkReal_sacProd_eq hI hS (by simp [hp0]))
    (fun hS hp0 _ => Function.eq_update_iff.mpr ⟨hval, fun ⟨u, t'⟩ he => by
      simp only [mkRealSnap, mkRealParty, pivot_notMem hH, ↓reduceIte]
      cases h : (s.st.party (pivot C hH)).sacCoinCommitted (u, t')
      · simp [realSacCoin0, hp0, Function.update_of_ne he, h, hI.pwf0.not_sacCoinOpen_of_not_cc h]
      · exact hS.sacCoinEq u t' h⟩)
    (by simp [mkRealSnap, mkRealParty, pivot_notMem hH])
    (fun _ => by simpa [realMHBit0, decodeMultiSlot_encode (sl := .sacCoin t) ht] using hval)
    (fun hS => hS.mkRealHM_eq_of_eq hI rfl)

/-- Discharge `StepOK` for `.outer (.sacCommitCoin i w t)`. -/
theorem step_sacCommitCoin (hI : Inv κ (cap κ) C hH s sF) (i : Fin n) (w t : ℕ) :
    StepOK cap κ C hH (.inr (.inr (.outer (.sacCommitCoin i w t)))) s sF := by
  refine step_sac_and_guard hI w (fun p => decide (w < cap κ) && decide (t < κ + 1) &&
      !p.aborted && p.shareCommitted w && p.sacProdCommitted (w, t) && !p.sacCoinCommitted (w, t))
    (fun r _ _ => if sacCommitCoinOk κ w t i (r.st.party i) r.mh then
        unifBool.eval.map fun eBit => realSacCommitCoinBody κ i w t eBit r else PMF.pure r)
    (fun _ _ => if sacCommitCoinOk κ w t i (s.st.party i) s.mh then
        if isPivot C i then pure (sacCommitCoinBody κ i w t false s)
        else ProbOracleComp.sample unifBool >>= fun eBit => pure (sacCommitCoinBody κ i w t eBit s)
      else pure s)
    (fun hf => by rw [hf.aborted, hf.shareCommitted, hf.sacProdCommitted, hf.sacCoinCommitted])
    (fun hi h => (hI.pwf i hi).shareComStarted w (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2)
    (fun _ => rfl) rfl (fun _ => rfl) rfl fun hi hg _ _ _ _ hrealEq hidealEq => ?_
  rcases by simpa [Bool.and_eq_true, Bool.not_eq_true'] using hg with
    ⟨⟨⟨⟨⟨hw, ht⟩, _⟩, hsc⟩, hsp⟩, hncc⟩
  have ht : t < κ + 1 := Nat.lt_succ_of_le ht
  have hokEq ω : sacCommitCoinOk κ w t i ((mkRealSnap κ (cap κ) C (pivot C hH) s sF ω).st.party i)
      (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω).mh =
      sacCommitCoinOk κ w t i (s.st.party i) s.mh := sacCommitCoinOk_mkRealMH _ _ _ _ s sF ω w t _
    (mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hi).syncVerified
  by_cases hok : sacCommitCoinOk κ w t i (s.st.party i) s.mh = true
  · have hinv := fun b => sacCommitCoin_inv hI hi hw ht hsc hsp hncc hok b
    by_cases hi0 : i = pivot C hH
    · subst hi0
      obtain ⟨hsub, hInv', hbud⟩ := hinv false
      refine step_sac_absorb rfl (.sacCoin ⟨w, hw⟩ ⟨t, ht⟩) (fun _ => rfl) rfl (fun ω => by
          rw [hrealEq ω, ite_eq_left ((hokEq ω).trans hok)]
          exact congrArg (PMF.map · unifBool.eval) (funext fun eBit =>
            sacCommitCoin_pivot_snap hI hw ht hncc hsub ω eBit))
        (by simp [hidealEq, hok, isPivot_pivot hH]) hInv' hbud
    · refine step_sac_unif hi (fun _ => rfl) rfl (fun ω => by
          rw [hrealEq ω, ite_eq_left ((hokEq ω).trans hok)]
          exact congrArg (PMF.map · unifBool.eval) (funext fun eBit => sacPrep_nonPivot_snap
            hI hi hi0 rfl rfl (hinv eBit).1 rfl rfl (fun _ _ h => h) rfl
            (by simp [mkRealSnap, mkRealParty, hi, hi0, sacCommitCoinBody, updParty_self])
            (fun hS => hS.mkRealHM_eq_of_eq hI rfl)))
        (by simp [hidealEq, hok, ite_eq_right (mt (isPivot_eq_true_iff hH i).mp hi0)])
        (fun b => (hinv b).2.1) (fun b => (hinv b).2.2)
  · exact step_sac_noop hI hi (fun _ => rfl) rfl
      (fun ω => by rw [hrealEq ω, ite_eq_right (fun h => hok ((hokEq ω).symm.trans h))])
      (by simp only [hidealEq, ite_eq_right hok])

end SacPrep

private example (cap : ℕ → ℕ) (κ w t : ℕ) :
    let C : Finset (Fin 2) := {1}
    let hH : (Finset.univ \ C).Nonempty := ⟨0, by decide⟩
    let s := initState 2 κ (cap κ) C
    let sF : AuthGMWState 2 := { cap := cap κ }
    StepOK cap κ C hH (.inr (.inr (.outer (.sacStart 0 w t)))) s sF ∧
    StepOK cap κ C hH (.inr (.inr (.outer (.sacFinishProd 0 w t)))) s sF ∧
    StepOK cap κ C hH (.inr (.inr (.outer (.sacCommitCoin 0 w t)))) s sF ∧
    StepOK cap κ (∅ : Finset (Fin 1)) ⟨0, by decide⟩ (.inr (.inr (.outer (.sacStart 0 w t))))
      (initState 1 κ (cap κ) ∅) { cap := cap κ } := by
  have h2 := Inv.init κ (cap κ) ({1} : Finset (Fin 2)) ⟨0, by decide⟩
  have h1 := Inv.init κ (cap κ) (∅ : Finset (Fin 1)) ⟨0, by decide⟩
  exact ⟨step_sacStart h2 0 w t, step_sacFinishProd h2 0 w t, step_sacCommitCoin h2 0 w t,
    step_sacStart h1 0 w t⟩

end Cslib.Crypto.Protocols.UC.AuthGMWSim

end
