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
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimSound

/-!
# Simulation Steps for `initZero`, `startWire`, and `abort` in `authGMWProtocol`

Discharges `StepOK` for `.initZero`, `.startWire` (`.input`, `.gate (.and _ _)`, and linear gates
`const`, `not`, `xor`), and `.abort`.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_initZero`: single-step simulation for `.initZero`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_startWire`: single-step simulation for `.startWire`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_abort`: single-step simulation for `.abort`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWSim

open scoped ENNReal

section WireStart

variable {n : ℕ} {cap : ℕ → ℕ} {κ c : ℕ} {C : Finset (Fin n)}
  {hH : (Finset.univ \ C).Nonempty} {s : AuthGMWSimState n} {sF : AuthGMWState n}

/-! ### Shared helpers for `initZero` and `startWire` -/

private structure StartWireBaseEq (p p' : AuthGMWPartyState n) : Prop where
  ready : p'.ready = p.ready := by rfl
  aborted : p'.aborted = p.aborted := by rfl
  opened : p'.opened = p.opened := by rfl
  sacStarted : p'.sacStarted = p.sacStarted := by rfl
  sacProdCommitted : p'.sacProdCommitted = p.sacProdCommitted := by rfl
  sacCoinCommitted : p'.sacCoinCommitted = p.sacCoinCommitted := by rfl
  sacCoinOpened : p'.sacCoinOpened = p.sacCoinOpened := by rfl
  sacDOpened : p'.sacDOpened = p.sacDOpened := by rfl
  sacVOpened : p'.sacVOpened = p.sacVOpened := by rfl
  sacVerified : p'.sacVerified = p.sacVerified := by rfl
  syncMaskCommitted : p'.syncMaskCommitted = p.syncMaskCommitted := by rfl
  openStarted : p'.openStarted = p.openStarted := by rfl
  openSent : p'.openSent = p.openSent := by rfl
  syncVerified : p'.syncVerified = p.syncVerified := by rfl
  sacMask : p'.sacMask = p.sacMask := by rfl
  sacProd : p'.sacProd = p.sacProd := by rfl
  sacCoinBit : p'.sacCoinBit = p.sacCoinBit := by rfl
  sacCoinVal : p'.sacCoinVal = p.sacCoinVal := by rfl
  sacDVal : p'.sacDVal = p.sacDVal := by rfl

private theorem mhCommit_step_eq {mh : MultiHComState n} {i : Fin n} {id : ℕ} (b : Bool)
    (hlt : id < (mh.bank i).cap) (hnone : (mh.bank i).bits id = none) :
    mhCommit mh i id b =
      { bank := Function.update mh.bank i
          { mh.bank i with bits := Function.update (mh.bank i).bits id (some b) } } :=
  congrArg Prod.snd (MultiHComState.stepInput_commit_eq hlt hnone)

private theorem hmCommit_step_eq {hs : HComMulState} {role : Fin 2} {id : ℕ} (b : Bool)
    (hlt : id < (hs.hcomAnd.hcom.bank role).cap)
    (hnone : (hs.hcomAnd.hcom.bank role).bits id = none) :
    hmStep role (.commit id b) hs = hs.setBankBit role id b :=
  congrArg Prod.snd (HComMulState.stepInput_commit_eq hlt hnone)

private theorem hmReqMul_step_eq {hs : HComMulState} {role : Fin 2} {mId : ℕ} {sp : MulSpec}
    (hlt : mId < hs.cap) (hib : sp.inBounds hs.cap = true)
    (hnone : (hs.mulSlots mId).req role = none) :
    hmStep role (.reqMul mId sp) hs =
      hs.setMul mId { hs.mulSlots mId with
        req := Function.update (hs.mulSlots mId).req role (some sp) } :=
  congrArg Prod.snd (HComMulState.stepInput_reqMul_eq hlt hib hnone)

private theorem startWire_idealWF (hI : Inv κ c C hH s sF) {s' : AuthGMWSimState n}
    {i : Fin n} (hi : i ∉ C) {p' : AuthGMWPartyState n} {w : ℕ} {op : AuthGMWWireOp n}
    (hst : s'.st = s.st.updParty i p') (hwcF : sF.wireCmd w i = some op)
    (hb : StartWireBaseEq (s.st.party i) p')
    (hsP : p'.started = Function.update (s.st.party i).started w true)
    (hwcP : p'.wireCmd = Function.update (s.st.party i).wireCmd w (some op)) :
    IdealWF c C s' sF :=
  hI.ideal.of_updParty hst (fun _ => hb.ready) (fun _ => hb.aborted) (fun _ => hb.opened)
    (fun _ u hu => by
      rw [hsP] at hu
      rw [hwcP]
      by_cases huw : u = w
      · subst huw
        simp [hwcF]
      · simp only [Function.update_of_ne huw] at hu ⊢
        exact hI.ideal.wireCmdStarted i hi u hu)
    (fun _ u hu => by
      rw [hsP] at hu
      rw [hwcP]
      have huw : u ≠ w := fun h => by simp [h] at hu
      simp only [Function.update_of_ne huw] at hu ⊢
      exact hI.ideal.wireCmdNotStarted i hi u hu)
    (fun _ => hb.openStarted)

private theorem startWire_pwf {i : Fin n} {p p' : AuthGMWPartyState n} (hp : PartyWF κ c i p)
    {w : ℕ} {op : AuthGMWWireOp n} (hw : w < c) (hns : p.started w = false)
    (hwcNone : p.wireCmd w = none) (hdeps : ∀ u ∈ op.deps, p.ready u = true)
    (hb : StartWireBaseEq p p')
    (hsP : p'.started = Function.update p.started w true)
    (hwcP : p'.wireCmd = Function.update p.wireCmd w (some op))
    (hscP : ∀ u, p'.shareCommitted u = true → u = w ∨ p.shareCommitted u = true)
    (hscM : ∀ u, p.shareCommitted u = true → p'.shareCommitted u = true) :
    PartyWF κ c i p' := by
  have hnr : p.ready w = false := hp.not_ready_of_not_sc (hp.not_sc_of_not_started hns)
  have hsM : ∀ u, p.started u = true → p'.started u = true := fun u hu => by
    rw [hsP]
    by_cases huw : u = w <;> simp [huw, hu]
  have hwcM : ∀ u o, p.wireCmd u = some o → p'.wireCmd u = some o := fun u o hu => by
    rw [hwcP]
    exact update_option_mono hwcNone hu
  exact
    { startedLt := fun u hu => by
        rw [hsP] at hu
        by_cases huw : u = w
        · exact huw ▸ hw
        · exact hp.startedLt u (by simpa [huw] using hu)
      startedDeps := fun u o hu hwo d hd => by
        rw [hb.ready]
        rw [hsP] at hu
        rw [hwcP] at hwo
        by_cases huw : u = w
        · subst huw
          simp only [Function.update_self, Option.some.injEq] at hwo
          exact hdeps d (hwo ▸ hd)
        · exact hp.startedDeps u o (by simpa [huw] using hu) (by simpa [huw] using hwo) d hd
      shareComStarted := fun u hu => by
        rcases hscP u hu with rfl | h
        · simp [hsP]
        · exact hsM u (hp.shareComStarted u h)
      readyShareCom := fun u hu => hscM u (hp.readyShareCom u (hb.ready ▸ hu))
      readySacVer := fun u u₁ u₂ hu hwo t ht => by
        rw [hb.ready] at hu
        have huw : u ≠ w := fun h => by simp [h, hnr] at hu
        rw [hwcP, Function.update_of_ne huw] at hwo
        rw [hb.sacVerified]
        exact hp.readySacVer u u₁ u₂ hu hwo t ht
      sacStartedWF := fun u t hu => by
        rw [hb.sacStarted] at hu
        obtain ⟨h1, h2, u₁, u₂, h3⟩ := hp.sacStartedWF u t hu
        exact ⟨hsM u h1, h2, u₁, u₂, hwcM u _ h3⟩
      sacProdWF := fun u t h => hb.sacStarted.symm ▸ hp.sacProdWF u t (hb.sacProdCommitted ▸ h)
      sacCoinComWF := fun u t h =>
        let ⟨a, b⟩ := hp.sacCoinComWF u t (hb.sacCoinCommitted ▸ h)
        ⟨hscM u a, hb.sacProdCommitted.symm ▸ b⟩
      sacCoinOpenWF := fun u t h =>
        hb.sacCoinCommitted.symm ▸ hp.sacCoinOpenWF u t (hb.sacCoinOpened ▸ h)
      sacDOpenWF := fun u t h => hb.sacCoinOpened.symm ▸ hp.sacDOpenWF u t (hb.sacDOpened ▸ h)
      sacVOpenWF := fun u t h => hb.sacDOpened.symm ▸ hp.sacVOpenWF u t (hb.sacVOpened ▸ h)
      sacVerWF := fun u t h => hb.sacVOpened.symm ▸ hp.sacVerWF u t (hb.sacVerified ▸ h)
      syncMaskWF := fun sk h => by
        obtain ⟨h1, h2, h3⟩ := hp.syncMaskWF sk (hb.syncMaskCommitted ▸ h)
        exact ⟨h1, h2, syncSlotReady_mono hsM hscM (fun u t h' => hb.sacStarted.symm ▸ h') hwcM h3⟩
      openStartedWF := fun u r h => hb.ready.symm ▸ hp.openStartedWF u r (hb.openStarted ▸ h)
      openSentWF := fun u r h => hb.openStarted.symm ▸ hp.openSentWF u r (hb.openSent ▸ h) }

private theorem startWire_inv (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w : ℕ} (hw : w < c) (hns : (s.st.party i).started w = false)
    {op : AuthGMWWireOp n} (hwcF : sF.wireCmd w i = some op)
    (hdeps : ∀ u ∈ op.deps, (s.st.party i).ready u = true)
    {p' : AuthGMWPartyState n} {s' : AuthGMWSimState n} (hst : s'.st = s.st.updParty i p')
    (hpSacD : s'.pivotSacD = s.pivotSacD) (hpSacV : s'.pivotSacV = s.pivotSacV)
    (hpOpenD : s'.pivotOpenD = s.pivotOpenD) (hsub : SubMono s s')
    (hmhS : MHSound κ c (pivot C hH) s'.mh) (hhmS : HMSound κ c C (pivot C hH) s'.hm)
    (hb : StartWireBaseEq (s.st.party i) p')
    (hzc : p'.zeroCommitted = (s.st.party i).zeroCommitted)
    (hsP : p'.started = Function.update (s.st.party i).started w true)
    (hwcP : p'.wireCmd = Function.update (s.st.party i).wireCmd w (some op))
    (hscP : ∀ u, p'.shareCommitted u = true → u = w ∨ (s.st.party i).shareCommitted u = true)
    (hscM : ∀ u, (s.st.party i).shareCommitted u = true → p'.shareCommitted u = true)
    (hscW : p'.shareCommitted w = true → ∃ g, op = .gate g ∧ ∀ u₁ u₂, g ≠ .and u₁ u₂)
    (hshW : ∀ u, u ≠ w → p'.share u = (s.st.party i).share u)
    (hmhOther : ∀ j, j ≠ i → (s'.mh.bank j).bits = (s.mh.bank j).bits)
    (hmhSelf : ∀ u sl, sl.inBounds κ →
      ((s'.mh.bank i).bits (mpGMWMultiSlot n κ u sl)).isSome = honMHOcc i p' u sl)
    (hmhOp : ∀ k ∈ C, (s'.mh.bank k).opened = (s.mh.bank k).opened)
    (hotherB : ∀ e rl, edgeParty e rl ≠ i →
      ((s'.hm e).hcomAnd.hcom.bank rl).bits = ((s.hm e).hcomAnd.hcom.bank rl).bits)
    (hpzSelf : ∀ e rl, edgeParty e rl = i →
      (((s'.hm e).hcomAnd.hcom.bank rl).bits mpGMWPairZero).isSome = p'.zeroCommitted)
    (hmulMeta : ∀ e m, ((s'.hm e).mulSlots m).outCommitted = ((s.hm e).mulSlots m).outCommitted ∧
      ((s'.hm e).mulSlots m).shares = ((s.hm e).mulSlots m).shares)
    (hpSelf : ∀ e rl, edgeParty e rl = i → ∀ u sl, sl.inBounds κ →
      (((s'.hm e).hcomAnd.hcom.bank rl).bits (mpGMWPairSlot κ u sl)).isSome =
        honPairOcc κ i (edgeParty e (1 - rl)) p' (s'.hm e) rl u sl)
    (hmrO : ∀ e rl, edgeParty e rl ≠ i → ∀ m,
      ((s'.hm e).mulSlots m).req rl = ((s.hm e).mulSlots m).req rl)
    (hmrS : ∀ e rl, edgeParty e rl = i → ∀ u mid, mid.inBounds κ →
      ((s'.hm e).mulSlots (mpGMWMulId κ u mid)).req rl =
        honMulReq κ i (edgeParty e (1 - rl)) rl p' u mid)
    (hhmOp : ∀ e rl, ((s'.hm e).hcomAnd.hcom.bank rl).opened =
      ((s.hm e).hcomAnd.hcom.bank rl).opened)
    (hmhVal : i ≠ pivot C hH → ∀ u sl, sl.inBounds κ →
      ((s'.mh.bank i).bits (mpGMWMultiSlot n κ u sl)).isSome = true →
        (s'.mh.bank i).bits (mpGMWMultiSlot n κ u sl) = some (honMHVal i p' u sl))
    (hpvVal : i ≠ pivot C hH → ∀ e rl, edgeParty e rl = i → ∀ u sl, sl.inBounds κ → ∀ b,
      honPairDirectVal i (edgeParty e (1 - rl)) p' u sl = some b →
      (((s'.hm e).hcomAnd.hcom.bank rl).bits (mpGMWPairSlot κ u sl)).isSome = true →
        ((s'.hm e).hcomAnd.hcom.bank rl).bits (mpGMWPairSlot κ u sl) = some b)
    (hlocVal : i ≠ pivot C hH → ∀ u u₁ u₂, p'.started u = true →
      p'.wireCmd u = some (.gate (.and u₁ u₂)) → p'.locAnd u = (p'.share u₁ && p'.share u₂)) :
    Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  have hp := hI.pwf i hi
  have hwcNone := hI.ideal.wireCmdNotStarted i hi w hns
  have hnr := hp.not_ready_of_not_sc (hp.not_sc_of_not_started hns)
  have hshR : ∀ u, (s.st.party i).ready u = true → p'.share u = (s.st.party i).share u :=
    fun u hru => hshW u fun h => by simp [h, hnr] at hru
  have hpm : ∀ j (h : i ≠ j) m, pairMulShare s'.hm i j h m = pairMulShare s.hm i j h m :=
    fun j h m => by simp [pairMulShare, (hmulMeta _ _).2]
  have hneIn : ∀ {u o}, p'.shareCommitted u = true → p'.wireCmd u = some (.input o) → u ≠ w :=
    fun h1 h2 hu => by
      obtain ⟨_, rfl, _⟩ := hscW (hu ▸ h1)
      simp [hu, hwcP] at h2
  have hneAnd : ∀ {u u₁ u₂}, p'.shareCommitted u = true →
      p'.wireCmd u = some (.gate (.and u₁ u₂)) → u ≠ w := fun h1 h2 hu => by
    obtain ⟨g, rfl, hg⟩ := hscW (hu ▸ h1)
    simp only [hu, hwcP, Function.update_self, Option.some.injEq, AuthGMWWireOp.gate.injEq] at h2
    exact hg _ _ h2
  have hwcO : ∀ {u o}, u ≠ w → p'.wireCmd u = some o → (s.st.party i).wireCmd u = some o :=
    fun hu h2 => by rwa [hwcP, Function.update_of_ne hu] at h2
  have hocc := hI.occ.of_updParty hsub hst (fun j _ => hmhOther j) (fun _ => hmhSelf)
    (fun e rl _ => hotherB e rl) (fun _ => hpzSelf)
    (fun e rl _ _ m => congrFun (hmulMeta e m).1 rl) (fun _ => hpSelf) (fun e rl _ => hmrO e rl)
    (fun _ => hmrS) (fun _ u h1 h2 j h => hsub.hmDeliv _ _ _ (hI.occ.inOwnerDeliv i hi u
      ((hscP u h1).resolve_left (hneIn h1 h2)) (hwcO (hneIn h1 h2) h2) j h))
    (fun _ u o h1 h2 h => hsub.hmDeliv _ _ _ (hI.occ.inOtherDeliv i hi u o
      ((hscP u h1).resolve_left (hneIn h1 h2)) (hwcO (hneIn h1 h2) h2) h))
    (fun _ u u₁ u₂ h1 h2 j h => (hI.occ.andDeliv i hi u u₁ u₂ ((hscP u h1).resolve_left
      (hneAnd h1 h2)) (hwcO (hneAnd h1 h2) h2) j h).imp (hsub.hmDeliv _ _ _) (hsub.hmDeliv _ _ _))
    (fun _ u t h1 j h => (hI.occ.sacProdDeliv i hi u t (hb.sacProdCommitted ▸ h1) j h).imp
      (hsub.hmDeliv _ _ _) (hsub.hmDeliv _ _ _))
    (fun _ u r h h1 => hsub.hmDeliv _ _ _ (hI.occ.openSentDeliv i hi u r h (hb.openSent ▸ h1)))
    (hI.occ.linOpenInv_of_same hst (fun _ => hb.openSent) hpOpenD
      fun e rl _ _ _ => congrFun (hhmOp e rl) _) (fun _ _ h => hb.syncMaskCommitted ▸ h)
  have hnp := NonPivotBits.of_updParty hI hsub hst (fun j _ _ => hmhOther j)
    (fun e rl _ _ => hotherB e rl) (fun _ e rl hri hz => hsub.hmBits e rl _ _
      (hI.np.pairZeroVal e rl (hri.symm ▸ hi) (hri ▸ hzc ▸ hz)))
    (fun _ => hmhVal) (fun _ => hpvVal) (fun _ hi0 u h1 h2 => by
      simpa only [hshW u (hneIn h1 h2), hpm] using hI.np.inOwnerShare i hi hi0 u
        ((hscP u h1).resolve_left (hneIn h1 h2)) (hwcO (hneIn h1 h2) h2))
    (fun _ => hlocVal) (fun _ hi0 u u₁ u₂ h1 h2 => by
      have hu := hneAnd h1 h2
      have hst' := hp.shareComStarted u ((hscP u h1).resolve_left hu)
      rw [hshR u₁ (hp.startedDeps u _ hst' (hwcO hu h2) u₁ (by simp [AuthGMWWireOp.deps])),
        hshR u₂ (hp.startedDeps u _ hst' (hwcO hu h2) u₂ (by simp [AuthGMWWireOp.deps]))]
      simpa only [hshW u hu, hpm] using
        hI.np.andShare i hi hi0 u u₁ u₂ ((hscP u h1).resolve_left hu) (hwcO hu h2))
    (fun _ hi0 u u₁ u₂ t h1 h2 => by
      have hst' := (hp.sacStartedWF u t (hp.sacProdWF u t (hb.sacProdCommitted ▸ h1))).1
      have hu : u ≠ w := fun he => Bool.false_ne_true (hns.symm.trans (he ▸ hst'))
      rw [hshR u₂ (hp.startedDeps u _ hst' (hwcO hu h2) u₂ (by simp [AuthGMWWireOp.deps]))]
      simpa only [hb.sacProd, hb.sacMask, hpm] using
        hI.np.sacProdEq i hi hi0 u u₁ u₂ t (hb.sacProdCommitted ▸ h1) (hwcO hu h2))
  obtain ⟨hss', hbud⟩ := syncSac_and_budget_of_updParty hI hsub hst
    (fun k hk _ _ h => by rwa [hmhOp k hk]) (fun e rl _ _ _ h => by rwa [hhmOp e rl])
    (fun _ => hb.syncVerified) (fun _ => hb.ready) (fun _ => hb.sacCoinCommitted)
    (fun _ _ _ h => hwcP.symm ▸ update_option_mono hwcNone h) (fun _ => hb.sacCoinOpened)
    (fun _ => hb.sacDOpened) (fun _ => hb.sacVOpened) (fun _ => hb.sacVerified)
    (fun _ _ _ _ => congrFun hb.sacCoinBit _) (fun _ _ _ _ => congrFun hb.sacCoinVal _)
    (fun _ _ _ _ => congrFun hb.sacDVal _) hpSacD hpSacV
  exact ⟨⟨startWire_idealWF hI hi hst hwcF hb hsP hwcP, hmhS, hhmS, hst.symm ▸ pwf_updParty hI.pwf
    (fun _ => startWire_pwf hp hw hns hwcNone hdeps hb hsP hwcP hscP hscM), hocc, hnp, hss'⟩, hbud⟩

private theorem wireStart_pivotStable (hI : Inv κ c C hH s sF) {s' : AuthGMWSimState n}
    {i : Fin n} {p' : AuthGMWPartyState n} (hsub : SubMono s s')
    (hst : s'.st = s.st.updParty i p') (hpSacD : s'.pivotSacD = s.pivotSacD)
    (hpOpenD : s'.pivotOpenD = s.pivotOpenD) (hb : StartWireBaseEq (s.st.party i) p')
    (hwc : i ∉ C → ∀ u op, (s.st.party i).wireCmd u = some op → p'.wireCmd u = some op)
    (hs : i = pivot C hH → ∀ u, (s.st.party i).started u = true → p'.started u = true)
    (hsc : i = pivot C hH → ∀ u,
      (s.st.party i).shareCommitted u = true → p'.shareCommitted u = true)
    (ω : Coins n κ c) :
    PivotStable κ c C (pivot C hH) s s' sF sF ω ω :=
  PivotStable.of_updParty_no_reveal hI hsub hst hpSacD hpOpenD hwc hs hsc (fun _ => hb.ready)
    (fun _ _ _ h => by rwa [hb.sacStarted]) (fun _ _ _ h => by rwa [hb.sacProdCommitted])
    (fun _ _ _ h => by rwa [hb.sacCoinCommitted]) (fun _ => hb.sacCoinOpened)
    (fun _ _ _ _ => congrFun hb.sacCoinBit _) (fun _ => hb.sacDOpened)
    (fun _ _ _ _ => congrFun hb.sacCoinVal _) (fun _ => hb.openSent)
    (fun _ _ h => by rwa [hb.syncMaskCommitted]) ω

private theorem startWire_snap_st {s' : AuthGMWSimState n} {ω : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω) (hI : Inv κ c C hH s sF)
    {i : Fin n} (hi : i ∉ C) {p' pR : AuthGMWPartyState n}
    (hst : s'.st = s.st.updParty i p') (hb : StartWireBaseEq (s.st.party i) p')
    (hpR : i = pivot C hH →
      { p' with
        wireCmd := fun w => sF.wireCmd w i, inputVal := fun w => sF.inputVal w i
        openVote := fun wr => sF.openVote wr.1 wr.2 i
        opened := fun w => if sF.opened w i then sF.wires w else none
        share := realShare0 κ c C (pivot C hH) s' sF ω, locAnd := realLocAnd0 κ (pivot C hH) s' sF
        crossShare := fun wk : ℕ × Fin n => realCross0 κ c C (pivot C hH) s' sF ω wk.1 wk.2
        syncMaskBit := realSyncMask0 κ c C (pivot C hH) s sF ω
        sacMask := fun wt => realSacMask0 κ c (pivot C hH) s sF ω wt.1 wt.2
        sacProd := fun wt => realSacProd0 κ c C (pivot C hH) s sF ω wt.1 wt.2
        sacCoinBit := fun wt => realSacCoin0 κ c (pivot C hH) s ω wt.1 wt.2 } = pR)
    (hother : i ≠ pivot C hH →
      { p' with
        wireCmd := fun w => sF.wireCmd w i, inputVal := fun w => sF.inputVal w i
        openVote := fun wr => sF.openVote wr.1 wr.2 i
        opened := fun w => if sF.opened w i then sF.wires w else none } = pR) :
    (mkRealSnap κ c C (pivot C hH) s sF ω).st.updParty i pR =
      (mkRealSnap κ c C (pivot C hH) s' sF ω).st := by
  by_cases hi0 : i = pivot C hH
  · have hrest := hpR hi0
    subst hi0
    have hp0 : s'.st.party (pivot C hH) = p' := by rw [hst, updParty_self]
    have h4 := hS.syncMask0_fun_eq hI ((congrArg AuthGMWPartyState.syncMaskCommitted hp0).trans
      hb.syncMaskCommitted)
    have h5 := hS.sacMask0_fun_eq hI
      ((congrArg AuthGMWPartyState.sacStarted hp0).trans hb.sacStarted) fun w t h => by
        rw [hp0, hb.sacDOpened]
        exact hI.pwf0.not_sacDOpen_of_not_ss h
    have h6 := hS.sacProd0_fun_eq hI ((congrArg AuthGMWPartyState.sacProdCommitted hp0).trans
      hb.sacProdCommitted)
    have h7 := hS.sacCoin0_fun_eq hI ((congrArg AuthGMWPartyState.sacCoinCommitted hp0).trans
      hb.sacCoinCommitted) fun w t h => by
        rw [hp0, hb.sacCoinOpened]
        exact hI.pwf0.not_sacCoinOpen_of_not_cc h
    refine (mkRealSt_updParty_pivot (p' := p') hst ?_).symm
    simpa only [mkRealParty, pivot_notMem hH, ↓reduceIte, hp0, h4, h5, h6, h7] using hrest
  · exact (hS.mkRealSt_updParty_other hI hi hi0 hst (hother hi0)).symm

private theorem startWire_snap_st_same {s' : AuthGMWSimState n} {ω : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω) (hI : Inv κ c C hH s sF)
    {i : Fin n} (hi : i ∉ C) {p' pR : AuthGMWPartyState n}
    (hst : s'.st = s.st.updParty i p') (hb : StartWireBaseEq (s.st.party i) p')
    (hsc0 : i = pivot C hH → p'.shareCommitted = (s.st.party i).shareCommitted)
    (hloc0 : i = pivot C hH →
      realLocAnd0 κ (pivot C hH) s' sF = realLocAnd0 κ (pivot C hH) s sF)
    (hpR : i = pivot C hH →
      { p' with
        wireCmd := fun w => sF.wireCmd w i, inputVal := fun w => sF.inputVal w i
        openVote := fun wr => sF.openVote wr.1 wr.2 i
        opened := fun w => if sF.opened w i then sF.wires w else none
        share := realShare0 κ c C (pivot C hH) s sF ω, locAnd := realLocAnd0 κ (pivot C hH) s sF
        crossShare := fun wk : ℕ × Fin n => realCross0 κ c C (pivot C hH) s sF ω wk.1 wk.2
        syncMaskBit := realSyncMask0 κ c C (pivot C hH) s sF ω
        sacMask := fun wt => realSacMask0 κ c (pivot C hH) s sF ω wt.1 wt.2
        sacProd := fun wt => realSacProd0 κ c C (pivot C hH) s sF ω wt.1 wt.2
        sacCoinBit := fun wt => realSacCoin0 κ c (pivot C hH) s ω wt.1 wt.2 } = pR)
    (hother : i ≠ pivot C hH →
      { p' with
        wireCmd := fun w => sF.wireCmd w i, inputVal := fun w => sF.inputVal w i
        openVote := fun wr => sF.openVote wr.1 wr.2 i
        opened := fun w => if sF.opened w i then sF.wires w else none } = pR) :
    (mkRealSnap κ c C (pivot C hH) s sF ω).st.updParty i pR =
      (mkRealSnap κ c C (pivot C hH) s' sF ω).st :=
  startWire_snap_st hS hI hi hst hb (fun hi0 => by
    subst hi0
    have hsc' : (s'.st.party (pivot C hH)).shareCommitted =
        (s.st.party (pivot C hH)).shareCommitted := by
      rw [hst, updParty_self, hsc0 rfl]
    have hrd' : ∀ w, (s.st.party (pivot C hH)).shareCommitted w = false →
        (s'.st.party (pivot C hH)).ready w = false := fun w hw => by
      rw [hst, updParty_self, hb.ready]
      exact hI.pwf0.not_ready_of_not_sc hw
    rw [hS.share0_fun_eq hI hsc' hrd', hloc0 rfl, hS.cross0_fun_eq hI hsc']
    exact hpR rfl) hother

private theorem hmReqMul_req_of_ne (hs : HComMulState) {role r : Fin 2} (hr : r ≠ role)
    (mId : ℕ) (sp : MulSpec) (m : ℕ) :
    ((hmStep role (.reqMul mId sp) hs).mulSlots m).req r = (hs.mulSlots m).req r := by
  dsimp only [hmStep, HComMulState.stepInput]
  split_ifs
  · by_cases hm : m = mId <;> simp [HComMulState.setMul, hm, hr]
  · rfl

private theorem applyPairPeers_proj {α : Type*} {i : Fin n}
    {g : Fin 2 → Fin n → HComMulState → HComMulState} {hm : PairMap n} (P : HComMulState → α)
    (e : Fin (pairCount n)) (hg : ∀ role, edgeParty e role = i →
      P (g role (edgeParty e (1 - role)) (hm e)) = P (hm e)) :
    P (applyPairPeers i g hm e) = P (hm e) := by
  rcases applyPairPeers_cases i g hm e with ⟨role, hrole, he⟩ | ⟨_, he⟩
  · exact (congrArg P he).trans (hg role hrole)
  · exact congrArg P he

private theorem applyPairPeers_commit_sound (hI : Inv κ c C hH s sF) {i : Fin n} (slot : ℕ)
    (val : Bool) (hlt : ∀ e rl, edgeParty e rl = i → slot < ((s.hm e).hcomAnd.hcom.bank rl).cap)
    (hnone : ∀ e rl, edgeParty e rl = i → ((s.hm e).hcomAnd.hcom.bank rl).bits slot = none) :
    let g : Fin 2 → Fin n → HComMulState → HComMulState :=
      fun role _ => hmStep role (.commit slot val)
    let hm' := applyPairPeers i g s.hm
    HMSound κ c C (pivot C hH) hm' ∧ (∀ e, HMEdgeMono (s.hm e) (hm' e)) ∧
    (∀ e rl, edgeParty e rl = i → hm' e = (s.hm e).setBankBit rl slot val) ∧
    (∀ e rl, edgeParty e rl ≠ i →
      ((hm' e).hcomAnd.hcom.bank rl).bits = ((s.hm e).hcomAnd.hcom.bank rl).bits) ∧
    (∀ e, (hm' e).mulSlots = (s.hm e).mulSlots) ∧ (∀ e rl, ((hm' e).hcomAnd.hcom.bank rl).opened =
      ((s.hm e).hcomAnd.hcom.bank rl).opened) := by
  obtain ⟨hmono, hmul, hop, hother⟩ := applyPairPeers_commit_props i s.hm slot (fun _ => val)
  exact ⟨hI.hm.applyPairPeers i _ fun _ rl _ hE => hE.commit rl _ _, hmono,
    fun e rl hri => by
      rw [applyPairPeers_of_edgeParty hri]
      exact hmCommit_step_eq val (hlt e rl hri) (hnone e rl hri),
    hother, hmul, hop⟩

private theorem startWire_gate_slots (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {p' : AuthGMWPartyState n} {mh' : MultiHComState n} {hm' : PairMap n} {w : ℕ} (hw : w < c)
    {slM : AuthGMWMultiSlot n} (hslM : slM.inBounds κ)
    {slP : AuthGMWPairSlot} (hslP : slP.inBounds κ) {v : Bool}
    (hnoneM : (s.mh.bank i).bits (mpGMWMultiSlot n κ w slM) = none)
    (hbitsM : ∀ k, (mh'.bank k).bits =
      ((mhCommit s.mh i (mpGMWMultiSlot n κ w slM) v).bank k).bits)
    (hbitsP : ∀ e rl, edgeParty e rl = i → ((hm' e).hcomAnd.hcom.bank rl).bits =
        Function.update ((s.hm e).hcomAnd.hcom.bank rl).bits (mpGMWPairSlot κ w slP) (some v))
    (hoc : ∀ e m, ((hm' e).mulSlots m).outCommitted = ((s.hm e).mulSlots m).outCommitted)
    (hO : ∀ u, u ≠ w → p'.started u = (s.st.party i).started u ∧
      p'.wireCmd u = (s.st.party i).wireCmd u ∧
      p'.shareCommitted u = (s.st.party i).shareCommitted u ∧
      p'.share u = (s.st.party i).share u ∧ p'.locAnd u = (s.st.party i).locAnd u)
    (hb : StartWireBaseEq (s.st.party i) p')
    (hzc : p'.zeroCommitted = (s.st.party i).zeroCommitted)
    (hcs : p'.crossShare = (s.st.party i).crossShare)
    (hsmb : p'.syncMaskBit = (s.st.party i).syncMaskBit) (hMNew : honMHOcc i p' w slM = true)
    (hMW : ∀ sl, sl.inBounds κ → sl ≠ slM → honMHOcc i p' w sl = honMHOcc i (s.st.party i) w sl)
    (hPNew : ∀ e rl, edgeParty e rl = i →
      honPairOcc κ i (edgeParty e (1 - rl)) p' (hm' e) rl w slP = true)
    (hPW : ∀ e rl, edgeParty e rl = i → ∀ sl, sl.inBounds κ → sl ≠ slP →
      honPairOcc κ i (edgeParty e (1 - rl)) p' (hm' e) rl w sl =
        honPairOcc κ i (edgeParty e (1 - rl)) (s.st.party i) (s.hm e) rl w sl)
    (hMVNew : honMHVal i p' w slM = v)
    (hMVW : ∀ sl, sl.inBounds κ → sl ≠ slM → honMHVal i p' w sl = honMHVal i (s.st.party i) w sl)
    (hPVNew : ∀ e rl, edgeParty e rl = i → ∀ b,
      honPairDirectVal i (edgeParty e (1 - rl)) p' w slP = some b → b = v)
    (hPVW : ∀ e rl, edgeParty e rl = i → ∀ sl, sl.inBounds κ → sl ≠ slP →
      honPairDirectVal i (edgeParty e (1 - rl)) p' w sl =
        honPairDirectVal i (edgeParty e (1 - rl)) (s.st.party i) w sl) :
    (∀ j, j ≠ i → (mh'.bank j).bits = (s.mh.bank j).bits) ∧
    (∀ u sl, sl.inBounds κ →
      ((mh'.bank i).bits (mpGMWMultiSlot n κ u sl)).isSome = honMHOcc i p' u sl) ∧
    (i ≠ pivot C hH → ∀ u sl, sl.inBounds κ →
      ((mh'.bank i).bits (mpGMWMultiSlot n κ u sl)).isSome = true →
      (mh'.bank i).bits (mpGMWMultiSlot n κ u sl) = some (honMHVal i p' u sl)) ∧
    (∀ e rl, edgeParty e rl = i →
      (((hm' e).hcomAnd.hcom.bank rl).bits mpGMWPairZero).isSome = p'.zeroCommitted) ∧
    (∀ e rl, edgeParty e rl = i → ∀ u sl, sl.inBounds κ →
      (((hm' e).hcomAnd.hcom.bank rl).bits (mpGMWPairSlot κ u sl)).isSome =
        honPairOcc κ i (edgeParty e (1 - rl)) p' (hm' e) rl u sl) ∧
    (i ≠ pivot C hH → ∀ e rl, edgeParty e rl = i → ∀ u sl, sl.inBounds κ → ∀ b,
      honPairDirectVal i (edgeParty e (1 - rl)) p' u sl = some b →
      (((hm' e).hcomAnd.hcom.bank rl).bits (mpGMWPairSlot κ u sl)).isSome = true →
      ((hm' e).hcomAnd.hcom.bank rl).bits (mpGMWPairSlot κ u sl) = some b) := by
  have hmh1 := mhCommit_step_eq (mh := s.mh) (i := i) (id := mpGMWMultiSlot n κ w slM) v
    ((hI.mh.cap i).symm ▸ mpGMWMultiSlot_lt hw hslM) hnoneM
  have hbI : (mh'.bank i).bits =
      Function.update (s.mh.bank i).bits (mpGMWMultiSlot n κ w slM) (some v) := by
    rw [hbitsM i, hmh1]
    simp only [Function.update_self]
  refine ⟨fun j hj => by
    rw [hbitsM j, hmh1]
    exact congrArg MultiHComBank.bits (Function.update_of_ne hj _ _), ?_, ?_, ?_, ?_, ?_⟩
  · intro u sl hib
    rw [hbI]
    by_cases he : u = w ∧ sl = slM
    · rcases he with ⟨rfl, rfl⟩
      simp [hMNew]
    · rw [Function.update_of_ne (mpGMWMultiSlot_ne_of hib hslM (not_and_or.mp he)),
        hI.occ.mhOcc i hi u sl hib]
      by_cases hu : u = w
      · subst hu
        exact (hMW sl hib fun h => he ⟨rfl, h⟩).symm
      · cases sl <;> simp [honMHOcc, hO u hu, hb.sacStarted, hb.sacProdCommitted,
          hb.sacCoinCommitted, hb.syncMaskCommitted]
  · intro hi0 u sl hib hs
    rw [hbI] at hs ⊢
    by_cases he : u = w ∧ sl = slM
    · rcases he with ⟨rfl, rfl⟩
      simp [hMVNew]
    · rw [Function.update_of_ne (mpGMWMultiSlot_ne_of hib hslM (not_and_or.mp he))] at hs ⊢
      rw [hI.np.mhVal i hi hi0 u sl hib hs]
      by_cases hu : u = w
      · subst hu
        rw [hMVW sl hib fun h => he ⟨rfl, h⟩]
      · cases sl <;> simp [honMHVal, hO u hu, hcs, hb.sacMask, hb.sacProd, hb.sacCoinBit, hsmb]
  · intro e rl hri
    rw [hbitsP e rl hri, Function.update_of_ne (mpGMWPairSlot_ne_zero κ w slP).symm,
      hI.occ.pairZeroOcc e rl (hri.symm ▸ hi), hri, hzc]
  · intro e rl hri u sl hib
    rw [hbitsP e rl hri]
    by_cases he : u = w ∧ sl = slP
    · rcases he with ⟨rfl, rfl⟩
      simp [hPNew e rl hri]
    · rw [Function.update_of_ne (mpGMWPairSlot_ne_of hib hslP (not_and_or.mp he)),
        hI.occ.pairOcc e rl (hri.symm ▸ hi) u sl hib, hri]
      by_cases hu : u = w
      · subst hu
        exact (hPW e rl hri sl hib fun h => he ⟨rfl, h⟩).symm
      · cases sl <;> simp [honPairOcc, hO u hu, hb.sacStarted, hb.syncMaskCommitted, hoc e]
  · intro hi0 e rl hri u sl hib b hbv hs
    rw [hbitsP e rl hri] at hs ⊢
    by_cases he : u = w ∧ sl = slP
    · rcases he with ⟨rfl, rfl⟩
      rw [Function.update_self, hPVNew e rl hri b hbv]
    · rw [Function.update_of_ne (mpGMWPairSlot_ne_of hib hslP (not_and_or.mp he))] at hs ⊢
      refine hI.np.pairVal e rl (hri.symm ▸ hi) (hri.symm ▸ hi0) u sl hib b ?_ hs
      rw [hri]
      by_cases hu : u = w
      · subst hu
        exact (hPVW e rl hri sl hib fun h => he ⟨rfl, h⟩) ▸ hbv
      · revert hbv
        cases sl <;> simp [honPairDirectVal, hO u hu, hcs, hb.sacMask, hsmb]

private theorem startWire_gate_inv (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w : ℕ} (hw : w < c) (hns : (s.st.party i).started w = false)
    {op : AuthGMWWireOp n} (hwcF : sF.wireCmd w i = some op)
    (hdeps : ∀ u ∈ op.deps, (s.st.party i).ready u = true)
    {p' : AuthGMWPartyState n} {s' : AuthGMWSimState n} (hst : s'.st = s.st.updParty i p')
    (hsub : SubMono s s') (hmhS : MHSound κ c (pivot C hH) s'.mh)
    (hhmS : HMSound κ c C (pivot C hH) s'.hm) (hb : StartWireBaseEq (s.st.party i) p')
    (hzc : p'.zeroCommitted = (s.st.party i).zeroCommitted)
    (hsP : p'.started = Function.update (s.st.party i).started w true)
    (hwcP : p'.wireCmd = Function.update (s.st.party i).wireCmd w (some op))
    (hscP : ∀ u, p'.shareCommitted u = true → u = w ∨ (s.st.party i).shareCommitted u = true)
    (hscM : ∀ u, (s.st.party i).shareCommitted u = true → p'.shareCommitted u = true)
    (hscW : p'.shareCommitted w = true → ∃ g, op = .gate g ∧ ∀ u₁ u₂, g ≠ .and u₁ u₂)
    (hO : ∀ u, u ≠ w → p'.started u = (s.st.party i).started u ∧
      p'.wireCmd u = (s.st.party i).wireCmd u ∧
      p'.shareCommitted u = (s.st.party i).shareCommitted u ∧
      p'.share u = (s.st.party i).share u ∧ p'.locAnd u = (s.st.party i).locAnd u)
    {slM : AuthGMWMultiSlot n} (hslM : slM.inBounds κ)
    {slP : AuthGMWPairSlot} (hslP : slP.inBounds κ) {v : Bool}
    (hnoneM : (s.mh.bank i).bits (mpGMWMultiSlot n κ w slM) = none)
    (hbitsM : ∀ k, (s'.mh.bank k).bits =
      ((mhCommit s.mh i (mpGMWMultiSlot n κ w slM) v).bank k).bits)
    (hmhOp : ∀ k ∈ C, (s'.mh.bank k).opened = (s.mh.bank k).opened)
    (hotherB : ∀ e rl, edgeParty e rl ≠ i →
      ((s'.hm e).hcomAnd.hcom.bank rl).bits = ((s.hm e).hcomAnd.hcom.bank rl).bits)
    (hbitsP : ∀ e rl, edgeParty e rl = i → ((s'.hm e).hcomAnd.hcom.bank rl).bits =
      Function.update ((s.hm e).hcomAnd.hcom.bank rl).bits (mpGMWPairSlot κ w slP) (some v))
    (hmulMeta : ∀ e m, ((s'.hm e).mulSlots m).outCommitted = ((s.hm e).mulSlots m).outCommitted ∧
      ((s'.hm e).mulSlots m).shares = ((s.hm e).mulSlots m).shares)
    (hmrO : ∀ e rl, edgeParty e rl ≠ i → ∀ m,
      ((s'.hm e).mulSlots m).req rl = ((s.hm e).mulSlots m).req rl)
    (hmrS : ∀ e rl, edgeParty e rl = i → ∀ u mid, mid.inBounds κ →
      ((s'.hm e).mulSlots (mpGMWMulId κ u mid)).req rl =
        honMulReq κ i (edgeParty e (1 - rl)) rl p' u mid)
    (hhmOp : ∀ e rl, ((s'.hm e).hcomAnd.hcom.bank rl).opened =
      ((s.hm e).hcomAnd.hcom.bank rl).opened)
    (hpSacD : s'.pivotSacD = s.pivotSacD) (hpSacV : s'.pivotSacV = s.pivotSacV)
    (hpOpenD : s'.pivotOpenD = s.pivotOpenD)
    (hcs : p'.crossShare = (s.st.party i).crossShare)
    (hsmb : p'.syncMaskBit = (s.st.party i).syncMaskBit) (hMNew : honMHOcc i p' w slM = true)
    (hMW : ∀ sl, sl.inBounds κ → sl ≠ slM → honMHOcc i p' w sl = honMHOcc i (s.st.party i) w sl)
    (hPNew : ∀ e rl, edgeParty e rl = i →
      honPairOcc κ i (edgeParty e (1 - rl)) p' (s'.hm e) rl w slP = true)
    (hPW : ∀ e rl, edgeParty e rl = i → ∀ sl, sl.inBounds κ → sl ≠ slP →
      honPairOcc κ i (edgeParty e (1 - rl)) p' (s'.hm e) rl w sl =
        honPairOcc κ i (edgeParty e (1 - rl)) (s.st.party i) (s.hm e) rl w sl)
    (hMVNew : honMHVal i p' w slM = v)
    (hMVW : ∀ sl, sl.inBounds κ → sl ≠ slM → honMHVal i p' w sl = honMHVal i (s.st.party i) w sl)
    (hPVNew : ∀ e rl, edgeParty e rl = i → ∀ b,
      honPairDirectVal i (edgeParty e (1 - rl)) p' w slP = some b → b = v)
    (hPVW : ∀ e rl, edgeParty e rl = i → ∀ sl, sl.inBounds κ → sl ≠ slP →
      honPairDirectVal i (edgeParty e (1 - rl)) p' w sl =
        honPairDirectVal i (edgeParty e (1 - rl)) (s.st.party i) w sl)
    (hlocVal : i ≠ pivot C hH → ∀ u u₁ u₂, p'.started u = true →
      p'.wireCmd u = some (.gate (.and u₁ u₂)) → p'.locAnd u = (p'.share u₁ && p'.share u₂)) :
    Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  have ⟨hmhOther, hmhSelf, hmhVal, hpzSelf, hpSelf, hpvVal⟩ := startWire_gate_slots hI hi hw
    hslM hslP hnoneM hbitsM hbitsP (fun e m => (hmulMeta e m).1) hO hb hzc hcs hsmb hMNew hMW
    hPNew hPW hMVNew hMVW hPVNew hPVW
  exact startWire_inv hI hi hw hns hwcF hdeps hst hpSacD hpSacV hpOpenD hsub hmhS hhmS hb hzc hsP
    hwcP hscP hscM hscW (fun u hu => (hO u hu).2.2.2.1) hmhOther hmhSelf hmhOp hotherB hpzSelf
    hmulMeta hpSelf hmrO hmrS hhmOp hmhVal hpvVal hlocVal

private theorem linGate_open_ok (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w : ℕ} {g : AuthGMWGateOp} (hw : w < c) (hns : (s.st.party i).started w = false)
    (hdeps : ∀ u ∈ (AuthGMWWireOp.gate (n := n) g).deps, (s.st.party i).ready u = true)
    {ids : List ℕ} {exp : Bool} (hgo : mpGMWGateOpen κ i w (.gate g) = some (ids, exp)) :
    (i ≠ pivot C hH →
      let mh1 := mhCommit s.mh i (mpGMWMultiSlot n κ w .share)
        (mpGMWLocalShare i (s.st.party i).share g)
      (mh1.bank i).allCommitted ids = true ∧ xorBits (mh1.bank i).bits ids = exp) ∧
    (∀ ω : Coins n κ c,
      let rMH := mkRealMH κ c C (pivot C hH) s sF ω
      let pR := mkRealParty κ c C (pivot C hH) s sF ω i
      let mh1R := mhCommit rMH i (mpGMWMultiSlot n κ w .share) (mpGMWLocalShare i pR.share g)
      mhSetOpened mh1R i ids exp = (mh1R.stepInput i (.openLin ids)).2) := by
  have hcore : ∀ {mh : MultiHComState n} {f : ℕ → Bool},
      mpGMWMultiSlot n κ w .share < (mh.bank i).cap →
      (mh.bank i).bits (mpGMWMultiSlot n κ w .share) = none →
      (∀ u ∈ (AuthGMWWireOp.gate (n := n) g).deps,
        u ≠ w ∧ (mh.bank i).bits (mpGMWMultiSlot n κ u .share) = some (f u)) →
      let mh1 := mhCommit mh i (mpGMWMultiSlot n κ w .share) (mpGMWLocalShare i f g)
      (mh1.bank i).allCommitted ids = true ∧ xorBits (mh1.bank i).bits ids = exp := by
    intro mh f hlt hnone hdep
    have hmh1 := mhCommit_step_eq (mh := mh) (i := i) (id := mpGMWMultiSlot n κ w .share)
      (mpGMWLocalShare i f g) hlt hnone
    have hnew : ((mhCommit mh i (mpGMWMultiSlot n κ w .share)
        (mpGMWLocalShare i f g)).bank i).bits (mpGMWMultiSlot n κ w .share) =
        some (mpGMWLocalShare i f g) := by simp [hmh1]
    have hdep1 : ∀ u ∈ (AuthGMWWireOp.gate (n := n) g).deps,
        ((mhCommit mh i (mpGMWMultiSlot n κ w .share) (mpGMWLocalShare i f g)).bank i).bits
          (mpGMWMultiSlot n κ u .share) = some (f u) := fun u hu => by
      obtain ⟨huw, hbu⟩ := hdep u hu
      simpa [hmh1, mpGMWMultiSlot_ne_of (n := n) (κ := κ) (s₁ := .share) (s₂ := .share)
        trivial trivial (.inl huw)] using hbu
    cases g <;> simp only [mpGMWGateOpen, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hgo <;>
      obtain ⟨rfl, rfl⟩ := hgo
    case const =>
      rw [hmh1]
      simp [MultiHComBank.allCommitted, xorBits, mpGMWLocalShare]
    case not w₁ =>
      by_cases h0 : i.val = 0 <;>
        (simp only [mpGMWLocalShare, h0, ↓reduceIte] at hnew hdep1
         simp [MultiHComBank.allCommitted, xorBits, hnew,
           hdep1 w₁ (by simp [AuthGMWWireOp.deps]), mpGMWLocalShare, h0])
    case xor w₁ w₂ =>
      simp only [mpGMWLocalShare] at hnew hdep1
      simp [MultiHComBank.allCommitted, xorBits, hnew, hdep1 w₁ (by simp [AuthGMWWireOp.deps]),
        hdep1 w₂ (by simp [AuthGMWWireOp.deps]), mpGMWLocalShare]
      cases f w₁ <;> cases f w₂ <;> rfl
  have hp := hI.pwf i hi
  have hnsc := hp.not_sc_of_not_started hns
  have hnone : (s.mh.bank i).bits (mpGMWMultiSlot n κ w .share) = none := by
    simpa [honMHOcc, hnsc] using hI.occ.mhOcc i hi w .share trivial
  have hneDep : ∀ u ∈ (AuthGMWWireOp.gate (n := n) g).deps, u ≠ w := fun u hu h =>
    Bool.false_ne_true ((hp.not_ready_of_not_sc hnsc).symm.trans (h ▸ hdeps u hu))
  refine ⟨fun hi0 => hcore ((hI.mh.cap i).symm ▸ mpGMWMultiSlot_lt (sl := .share) hw trivial)
      hnone fun u hu => ⟨hneDep u hu, hI.np_mhShare hi hi0 (hp.readyShareCom u (hdeps u hu))⟩,
    fun ω => ?_⟩
  have hok := hcore (f := (mkRealParty κ c C (pivot C hH) s sF ω i).share)
    (((mkRealMH_meta κ c C (pivot C hH) s sF ω i).1.trans (hI.mh.cap i)).symm ▸
      mpGMWMultiSlot_lt (sl := .share) hw trivial)
    (Option.not_isSome_iff_eq_none.mp fun h => by
      rw [mkRealMH_bits_isSome, hnone] at h
      cases h)
    fun u hu => ⟨hneDep u hu, by
      have hscu := hp.readyShareCom u (hdeps u hu)
      by_cases hi0 : i = pivot C hH
      · subst hi0
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
          ((hI.occ.mhOcc _ (pivot_notMem hH) u .share trivial).trans hscu)
        simp [mkRealMH, liftMH, hb, realMHBit0, decodeMultiSlot_encode (sl := .share) trivial,
          mkRealParty, pivot_notMem hH]
      · rw [mkRealMH_bank_of_ne κ c C hi0]
        simpa [mkRealParty, hi, hi0] using hI.np_mhShare hi hi0 hscu⟩
  exact (hok.2 ▸ congrArg Prod.snd (MultiHComState.stepInput_openLin_eq hok.1)).symm

private theorem locAnd0_eq_of_nonAnd {s' : AuthGMWSimState n} {ω : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω) (hI : Inv κ c C hH s sF)
    {w : ℕ} {op : AuthGMWWireOp n} (hna : isAndCmd (some op) = false)
    (hns : (s.st.party (pivot C hH)).started w = false)
    (hsP : (s'.st.party (pivot C hH)).started =
      Function.update (s.st.party (pivot C hH)).started w true)
    (hwcW : (s'.st.party (pivot C hH)).wireCmd w = some op) :
    realLocAnd0 κ (pivot C hH) s' sF = realLocAnd0 κ (pivot C hH) s sF := by
  funext u
  by_cases hu : u = w
  · subst hu
    simp only [realLocAnd0, hsP, Function.update_self, ↓reduceIte, hwcW, hns, Bool.false_eq_true]
    rcases op with _ | (_ | _ | _ | _) <;> simp [isAndCmd] at hna ⊢
  · cases h : (s.st.party (pivot C hH)).started u
    · simp [realLocAnd0, hsP, Function.update_of_ne hu, h]
    · exact hS.locAnd0_eq hI h

private theorem startWire_locAnd_of_ne (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    (hi0 : i ≠ pivot C hH) {p' : AuthGMWPartyState n} {w u u₁ u₂ : ℕ} (hu : u ≠ w)
    (hO : ∀ v, v ≠ w → p'.started v = (s.st.party i).started v ∧
      p'.wireCmd v = (s.st.party i).wireCmd v ∧ p'.locAnd v = (s.st.party i).locAnd v)
    (hshP : ∀ v, (s.st.party i).ready v = true → p'.share v = (s.st.party i).share v)
    (h1 : p'.started u = true) (h2 : p'.wireCmd u = some (.gate (.and u₁ u₂))) :
    p'.locAnd u = (p'.share u₁ && p'.share u₂) := by
  have h1' : (s.st.party i).started u = true := (hO u hu).1 ▸ h1
  have h2' : (s.st.party i).wireCmd u = some (.gate (.and u₁ u₂)) := (hO u hu).2.1 ▸ h2
  have hp := hI.pwf i hi
  rw [(hO u hu).2.2, hshP u₁ (hp.startedDeps u _ h1' h2' u₁ (by simp [AuthGMWWireOp.deps])),
    hshP u₂ (hp.startedDeps u _ h1' h2' u₂ (by simp [AuthGMWWireOp.deps]))]
  exact hI.np.locAndEq i hi hi0 u u₁ u₂ h1' h2'

private theorem startWire_gate_mulReq {i peer : Fin n} {rl : Fin 2}
    {p p' : AuthGMWPartyState n} (hp : PartyWF κ c i p) {w u : ℕ} {g : AuthGMWGateOp}
    (hns : p.started w = false) (hsP : p'.started = Function.update p.started w true)
    (hwcP : p'.wireCmd = Function.update p.wireCmd w (some (.gate g)))
    (hssP : p'.sacStarted = p.sacStarted) (hosP : p'.openStarted = p.openStarted)
    (mid : AuthGMWMulId) (hold : Option MulSpec)
    (hmul : hold = honMulReq κ i peer rl p u mid) : (if u = w ∧ mid = .ab then
        match g with | .and w₁ w₂ => some (mpGMWSpecAB κ w w₁ w₂) | _ => hold
      else if u = w ∧ mid = .ba then
        match g with | .and w₁ w₂ => some (mpGMWSpecBA κ w w₁ w₂) | _ => hold
      else hold) = honMulReq κ i peer rl p' u mid := by
  subst hmul
  by_cases hu : u = w
  · subst hu
    have hss : ∀ t, p.sacStarted (u, t) = false := fun t =>
      Bool.eq_false_iff.mpr fun h => by simp [(hp.sacStartedWF u t h).1] at hns
    cases g <;> cases mid <;> simp [honMulReq, hsP, hwcP, hssP, hosP, hns, hss]
  · cases mid <;> simp [honMulReq, hsP, hwcP, hssP, hosP, hu]

private theorem liftMH_commit_slot (hI : Inv κ c C hH s sF) {s' : AuthGMWSimState n}
    {ω : Coins n κ c} (hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω) (i : Fin n)
    (w : ℕ) (sl : AuthGMWMultiSlot n) (vS vR : Bool)
    (h0 : i = pivot C hH → realMHBit0 κ c C (pivot C hH) s' sF ω (mpGMWMultiSlot n κ w sl) = vR)
    (hne : i ≠ pivot C hH → vS = vR) :
    liftMH κ c C (pivot C hH) s' sF ω (mhCommit s.mh i (mpGMWMultiSlot n κ w sl) vS) =
      mhCommit (mkRealMH κ c C (pivot C hH) s sF ω) i (mpGMWMultiSlot n κ w sl) vR := by
  rw [liftMH_commit _ _ _ _ _ _ _ _ _ _ vS vR
    (fun hi0 _ _ => h0 hi0) (fun hi0 _ _ => hne hi0), hS.liftMH_base hI]

private theorem liftEdge_commit_slot (hI : Inv κ c C hH s sF) {s' : AuthGMWSimState n}
    {ω : Coins n κ c} (hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω) (i : Fin n)
    (w : ℕ) (sl : AuthGMWPairSlot) (hsl : sl.inBounds κ) (hni : sl ≠ .inShare)
    (hnp : sl ≠ .pad 1) (vS vR : Bool) (e : Fin (pairCount n)) (rl : Fin 2)
    (hri : edgeParty e rl = i)
    (h0 : i = pivot C hH →
      realPairBit0 κ c C (pivot C hH) s' sF ω e rl (mpGMWPairSlot κ w sl) = vR)
    (hne : i ≠ pivot C hH → vS = vR) :
    liftEdge κ c C (pivot C hH) s' sF ω e
        (hmStep rl (.commit (mpGMWPairSlot κ w sl) vS) (s.hm e)) =
      hmStep rl (.commit (mpGMWPairSlot κ w sl) vR) (mkRealHMEdge κ c C (pivot C hH) s sF ω e) := by
  rw [liftEdge_commit κ c C (pivot C hH) s' sF ω e (s.hm e) rl (mpGMWPairSlot κ w sl) vS vR
    (fun h _ _ => h0 (hri ▸ h))
    (fun h _ _ => by
      rw [hne (hri ▸ h)]
      split_ifs
      · exact realPeerPairBit_of_ne κ c (pivot C hH) s' sF ω (edgeParty e rl) w hsl hni hnp vR
      · rfl),
    hS.liftEdge_base hI e]

/-! ### `initZero` -/

private theorem initZero_inv (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    (hnz : (s.st.party i).zeroCommitted = false) :
    let p' := { s.st.party i with zeroCommitted := true }
    let hm' := applyPairPeers i (fun role _ => hmStep role (.commit mpGMWPairZero false)) s.hm
    let s' := { s with st := s.st.updParty i p', hm := hm' }
    SubMono s s' ∧ Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  let p' := { s.st.party i with zeroCommitted := true }
  let s' := { s with
    st := s.st.updParty i p'
    hm := applyPairPeers i (fun role _ => hmStep role (.commit mpGMWPairZero false)) s.hm }
  obtain ⟨hhmS, hmono, hcom, hother, hmul, hop⟩ :=
    applyPairPeers_commit_sound hI mpGMWPairZero false
    (fun e rl _ => (hI.hm.cap e rl).symm ▸ Nat.add_pos_left Nat.zero_lt_one _)
    (fun e rl hri => by simpa [hri, hnz] using hI.occ.pairZeroOcc e rl (hri.symm ▸ hi))
  have hsub : SubMono s s' := SubMono.of_edge (fun _ _ _ h => h) hmono
  have hslot : ∀ e rl, edgeParty e rl = i → ∀ u sl,
      ((s'.hm e).hcomAnd.hcom.bank rl).bits (mpGMWPairSlot κ u sl) =
        ((s.hm e).hcomAnd.hcom.bank rl).bits (mpGMWPairSlot κ u sl) := fun e rl hri u sl => by
    dsimp only [s']
    rw [hcom e rl hri]
    simp [HComMulState.setBankBit]
  have hocc := hI.occ.of_updParty hsub (p' := p') rfl (fun _ _ _ => rfl)
    (fun _ u sl hib => by cases sl <;> exact hI.occ.mhOcc i hi u _ hib)
    (fun e rl _ => hother e rl)
    (fun _ e rl hri => by simp [s', hcom e rl hri, HComMulState.setBankBit, p'])
    (fun e rl _ _ m => (congrFun (hmul e) m).symm ▸ rfl)
    (fun _ e rl hri u sl hib => by
      rw [hslot e rl hri, hI.occ.pairOcc e rl (hri.symm ▸ hi) u sl hib, hri]
      cases sl <;> simp [s', honPairOcc, p', hmul e])
    (fun e rl _ _ m => (congrFun (hmul e) m).symm ▸ rfl)
    (fun _ e rl hri u mid hib => by
      rw [hmul e, hI.occ.mulReq e rl (hri.symm ▸ hi) u mid hib, hri]
      cases mid <;> rfl)
    (fun _ u h1 h2 j h => hmul _ ▸ hI.occ.inOwnerDeliv i hi u h1 h2 j h)
    (fun _ u o h1 h2 h => hmul _ ▸ hI.occ.inOtherDeliv i hi u o h1 h2 h)
    (fun _ u u₁ u₂ h1 h2 j h => ⟨hmul _ ▸ (hI.occ.andDeliv i hi u u₁ u₂ h1 h2 j h).1,
      hmul _ ▸ (hI.occ.andDeliv i hi u u₁ u₂ h1 h2 j h).2⟩)
    (fun _ u t h1 j h => ⟨hmul _ ▸ (hI.occ.sacProdDeliv i hi u t h1 j h).1,
      hmul _ ▸ (hI.occ.sacProdDeliv i hi u t h1 j h).2⟩)
    (fun _ u r h h1 => hmul _ ▸ hI.occ.openSentDeliv i hi u r h h1)
    (hI.occ.linOpenInv_of_same rfl (fun _ => rfl) rfl fun e rl _ _ _ => congrFun (hop e rl) _)
    (fun _ _ h => h)
  have hpm : ∀ j (h : i ≠ j) m, pairMulShare s'.hm i j h m = pairMulShare s.hm i j h m :=
    fun j h m => by simp [s', pairMulShare, hmul]
  have hnp := NonPivotBits.of_updParty hI hsub (p' := p') rfl (fun _ _ _ _ => rfl)
    (fun e rl _ _ => hother e rl)
    (fun _ e rl hri _ => by simp [s', hcom e rl hri, HComMulState.setBankBit])
    (fun _ hi0 u sl hib hs => by cases sl <;> exact hI.np.mhVal i hi hi0 u _ hib hs)
    (fun _ hi0 e rl hri u sl hib b hb hs => by
      rw [hslot e rl hri] at hs ⊢
      exact hI.np.pairVal e rl (hri.symm ▸ hi) (hri.symm ▸ hi0) u sl hib b
        (by
          rw [hri]
          cases sl <;> exact hb) hs)
    (fun _ hi0 u h1 h2 => by simpa only [p', hpm] using hI.np.inOwnerShare i hi hi0 u h1 h2)
    (fun _ hi0 u u₁ u₂ h1 h2 => hI.np.locAndEq i hi hi0 u u₁ u₂ h1 h2)
    (fun _ hi0 u u₁ u₂ h1 h2 => by simpa only [p', hpm] using hI.np.andShare i hi hi0 u u₁ u₂ h1 h2)
    (fun _ hi0 u u₁ u₂ t h1 h2 => by
      simpa only [p', hpm] using hI.np.sacProdEq i hi hi0 u u₁ u₂ t h1 h2)
  obtain ⟨hss, hbud⟩ := syncSac_and_budget_of_updParty hI hsub (p' := p') rfl
    (fun _ _ _ _ h => h) (fun e rl _ _ _ h => by rwa [hop e rl]) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ h => h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) rfl rfl
  exact ⟨hsub, ⟨hI.ideal.of_updParty_same rfl rfl rfl rfl rfl rfl rfl, hI.mh, hhmS,
    pwf_updParty hI.pwf (fun _ => { hI.pwf i hi with }), hocc, hnp, hss⟩, hbud⟩

/-- Single-step simulation for `.initZero i`. -/
theorem step_initZero (hI : Inv κ (cap κ) C hH s sF) (i : Fin n) :
    StepOK cap κ C hH (.inr (.inr (.outer (.initZero i)))) s sF := by
  by_cases hi : i ∈ C
  · exact step_net_noop hI (rep := .ack) (fun _ => by simp [realNetStep, hi])
      (by simp [simNet, hi, simRun_pure])
  · cases hzc : (s.st.party i).zeroCommitted
    · obtain ⟨hsub, hInv', hbud⟩ := initZero_inv hI hi hzc
      let p' := { s.st.party i with zeroCommitted := true }
      let s' := { s with
        st := s.st.updParty i p'
        hm := applyPairPeers i (fun role _ => hmStep role (.commit mpGMWPairZero false)) s.hm }
      refine step_net_det (s' := s') (sF' := sF) (rep := .ack) (fun ω => ?_) ?_ hInv' hbud
      · have hf := mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hi
        have hS := wireStart_pivotStable hI hsub (p' := p') rfl rfl rfl {}
          (fun _ _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) ω
        dsimp only [realNetStep, mkRealSnap]
        rw [ite_eq_right hi, ite_eq_left (by simp [hf.zeroCommitted, hzc])]
        refine congrArg (fun x => PMF.pure (AuthGMWNetR.ack, x)) (RealSnap.ext ?_
          (hS.mkRealMH_eq_of_eq hI rfl).symm ?_)
        · exact startWire_snap_st_same hS hI hi (p' := p') rfl {} (fun _ => rfl)
            (fun hi0 => by
              subst hi0
              exact hS.locAnd0_fun_eq hI (by simp [updParty_self]))
            (fun hi0 => by
              subst hi0
              simp [mkRealParty, pivot_notMem hH, p'])
            (fun hi0 => by simp [mkRealParty, hi, hi0, p'])
        · dsimp only
          refine (hS.mkRealHM_applyPairPeers hI
            (gS := fun role _ => hmStep role (.commit mpGMWPairZero false)) rfl
            fun e rl _ => ?_).symm
          rw [liftEdge_commit _ _ _ _ _ _ _ _ _ _ _ false false
            (fun _ _ _ => rfl) (fun _ _ _ => by split_ifs <;> rfl), hS.liftEdge_base hI e]
      · simp [simNet, hi, hzc, simRun_pure, s', p']
    · refine step_net_noop hI (rep := .ack) (fun ω => ?_) ?_
      · have hf := mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hi
        simp [realNetStep, hi, mkRealSnap, hf.zeroCommitted, hzc]
      · simp [simNet, hi, hzc, simRun_pure]

/-! ### `startWire` — `.input` -/

private theorem startInput_mulReq_old (hI : Inv κ c C hH s sF) {i owner : Fin n} (hi : i ∉ C)
    {w : ℕ} (hns : (s.st.party i).started w = false) {e : Fin (pairCount n)} {rl : Fin 2}
    (hri : edgeParty e rl = i) {u : ℕ} {mid : AuthGMWMulId} (hib : mid.inBounds κ)
    (he : ¬(u = w ∧ mid = .input)) :
    ((s.hm e).mulSlots (mpGMWMulId κ u mid)).req rl =
      honMulReq κ i (edgeParty e (1 - rl)) rl { s.st.party i with
        wireCmd := Function.update (s.st.party i).wireCmd w (some (.input owner))
        started := Function.update (s.st.party i).started w true } u mid := by
  have hss : ∀ t, (s.st.party i).sacStarted (w, t) = false := fun t =>
    Bool.eq_false_iff.mpr fun h => by simp [((hI.pwf i hi).sacStartedWF w t h).1] at hns
  rw [hI.occ.mulReq e rl (hri.symm ▸ hi) u mid hib, hri]
  by_cases hu : u = w
  · subst hu
    cases mid with
    | input => exact absurd ⟨rfl, rfl⟩ he
    | ab | ba => simp [honMulReq, hns]
    | pad _ => rfl
    | sacAY t | sacYA t => simp [honMulReq, hss t]
  · cases mid <;> simp [honMulReq, Function.update_of_ne hu]

private theorem startInput_hm_props (hI : Inv κ c C hH s sF) {i owner : Fin n} (hi : i ∉ C)
    {w : ℕ} (hw : w < c) (hns : (s.st.party i).started w = false) :
    let p' := { s.st.party i with
      wireCmd := Function.update (s.st.party i).wireCmd w (some (.input owner))
      started := Function.update (s.st.party i).started w true }
    let req := HComMulInput.reqMul (mpGMWMulId κ w .input) (mpGMWSpecIn κ w)
    let hm' :=
      if hio : i = owner then applyPairPeers i (fun role _ => hmStep role req) s.hm
      else updPair i owner hio (fun role => hmStep role req) s.hm
    HMSound κ c C (pivot C hH) hm' ∧ (∀ e, HMEdgeMono (s.hm e) (hm' e)) ∧
    (∀ e, (hm' e).hcomAnd = (s.hm e).hcomAnd) ∧
    (∀ e m, ((hm' e).mulSlots m).outCommitted = ((s.hm e).mulSlots m).outCommitted ∧
      ((hm' e).mulSlots m).shares = ((s.hm e).mulSlots m).shares) ∧
    (∀ e rl, edgeParty e rl ≠ i → ∀ m,
      ((hm' e).mulSlots m).req rl = ((s.hm e).mulSlots m).req rl) ∧
    (∀ e rl, edgeParty e rl = i → ∀ u mid, mid.inBounds κ →
      ((hm' e).mulSlots (mpGMWMulId κ u mid)).req rl =
        honMulReq κ i (edgeParty e (1 - rl)) rl p' u mid) := by
  intro p' req
  have hhit : ∀ e rl, edgeParty e rl = i → (i = owner ∨ edgeParty e (1 - rl) = owner) →
      ∀ u mid, mid.inBounds κ →
      ((hmStep rl req (s.hm e)).mulSlots (mpGMWMulId κ u mid)).req rl =
        honMulReq κ i (edgeParty e (1 - rl)) rl p' u mid := fun e rl hri hor u mid hib => by
    rw [hmReqMul_step_eq ((hI.hm.edgeCap e).symm ▸ mpGMWMulId_lt hw trivial)
      ((hI.hm.edgeCap e).symm ▸ mpGMWSpecIn_inBounds hw) (by
        rw [hI.occ.mulReq e rl (hri.symm ▸ hi) w .input trivial, hri]
        simp [honMulReq, hns])]
    by_cases he : u = w ∧ mid = .input
    · rcases he with ⟨rfl, rfl⟩
      rcases hor with rfl | rfl <;> simp [HComMulState.setMul, honMulReq, p']
    · simp only [HComMulState.setMul,
        Function.update_of_ne (mpGMWMulId_ne_of hib (m₂ := .input) trivial (not_and_or.mp he))]
      exact startInput_mulReq_old hI hi hns hri hib he
  have hmulMeta (rl h m) : ((hmStep rl req h).mulSlots m).outCommitted =
      (h.mulSlots m).outCommitted ∧ ((hmStep rl req h).mulSlots m).shares = (h.mulSlots m).shares :=
    ⟨(hmReqMul_mulMeta h rl _ _ m).2.1, (hmReqMul_mulMeta h rl _ _ m).1⟩
  by_cases hio : i = owner
  · simp only [dite_eq_left hio]
    refine ⟨hI.hm.applyPairPeers i _ fun _ rl _ hE => hE.reqMul rl _ _,
      hmEdgeMono_applyPairPeers i _ s.hm fun rl _ hs => HMEdgeMono.reqMul hs rl _ _,
      fun e => applyPairPeers_proj HComMulState.hcomAnd e fun _ _ => hmReqMul_hcomAnd _ _ _ _,
      fun e m => ⟨applyPairPeers_proj (fun h => (h.mulSlots m).outCommitted) e
        fun rl _ => (hmulMeta rl _ m).1, applyPairPeers_proj (fun h => (h.mulSlots m).shares) e
        fun rl _ => (hmulMeta rl _ m).2⟩,
      fun e rl hrl m => applyPairPeers_proj (fun h => (h.mulSlots m).req rl) e fun role hrole =>
        hmReqMul_req_of_ne (s.hm e) (fun (h : rl = role) => hrl (h ▸ hrole)) _ _ m,
      fun e rl hri u mid hib => by
        rw [applyPairPeers_of_edgeParty hri]
        exact hhit e rl hri (.inl hio) u mid hib⟩
  · simp only [dite_eq_right hio]
    let e0 := findPair i owner hio
    refine ⟨hI.hm.update e0 ((hmSound_iff_edge.mp hI.hm e0).reqMul (pairRoleOf i owner) _ _),
      hmEdgeMono_updPair hio _ s.hm fun rl hs => HMEdgeMono.reqMul hs rl _ _,
      fun e => by by_cases he : e = e0 <;> simp [updPair, e0, he, req, hmReqMul_hcomAnd],
      fun e m => by by_cases he : e = e0 <;> simp [updPair, e0, he, (hmulMeta _ _ m).1,
        (hmulMeta _ _ m).2],
      fun e rl hrl m => by
        by_cases he : e = e0
        · subst he
          simpa [updPair, e0] using hmReqMul_req_of_ne (s.hm e0)
            (fun (h : rl = pairRoleOf i owner) => hrl (h ▸ edgeParty_findPair_self hio)) _ _ m
        · simp [updPair, e0, he],
      fun e rl hri u mid hib => by
        by_cases he : e = e0
        · subst he
          have hrl := edgeParty_inj e0 (hri.trans (edgeParty_findPair_self hio).symm)
          subst hrl
          simpa [updPair, e0] using
            hhit _ (pairRoleOf i owner) hri (.inr (edgeParty_findPair_other hio)) u mid hib
        · simp only [updPair, e0, Function.update_of_ne he]
          by_cases hwi : u = w ∧ mid = .input
          · rcases hwi with ⟨rfl, rfl⟩
            have hpo : edgeParty e (1 - rl) ≠ owner := fun hp =>
              he ((findPair_edgeParty hri).2.1 ▸ by simp [e0, hp])
            rw [hI.occ.mulReq e rl (hri.symm ▸ hi) _ _ hib, hri]
            simp [honMulReq, p', hns, Ne.symm hio, Ne.symm hpo]
          · exact startInput_mulReq_old hI hi hns hri hib hwi⟩

private theorem startInput_body (hI : Inv κ c C hH s sF) {i owner : Fin n} (hi : i ∉ C)
    {w : ℕ} (hw : w < c) (hns : (s.st.party i).started w = false)
    (hwcF : sF.wireCmd w i = some (.input owner)) (hzc : (s.st.party i).zeroCommitted = true) :
    let s' := simStartWireBody κ i w (.input owner) s
    Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) ∧
      ∀ ω,
        let r := mkRealSnap κ c C (pivot C hH) s sF ω
        let pR := r.st.party i
        let req := HComMulInput.reqMul (mpGMWMulId κ w .input) (mpGMWSpecIn κ w)
        let hmR := if hio : i = owner then applyPairPeers i (fun role _ => hmStep role req) r.hm
          else updPair i owner hio (fun role => hmStep role req) r.hm
        (⟨r.st.updParty i { pR with started := Function.update pR.started w true }, r.mh, hmR⟩ :
          RealSnap n) = mkRealSnap κ c C (pivot C hH) s' sF ω := by
  let p := s.st.party i
  let p' := { p with
    wireCmd := Function.update p.wireCmd w (some (.input owner))
    started := Function.update p.started w true }
  let req := HComMulInput.reqMul (mpGMWMulId κ w .input) (mpGMWSpecIn κ w)
  let hm' := if hio : i = owner then applyPairPeers i (fun role _ => hmStep role req) s.hm
    else updPair i owner hio (fun role => hmStep role req) s.hm
  let s' : AuthGMWSimState n := { s with st := s.st.updParty i p', hm := hm' }
  rw [show simStartWireBody κ i w (.input owner) s = s' by
    simp [simStartWireBody, hzc, p', p, hm', req, s']]
  have hnsc := (hI.pwf i hi).not_sc_of_not_started hns
  obtain ⟨hhmS, hmono, hhca, hmulMeta, hmrO, hmrS⟩ := startInput_hm_props hI hi hw hns
  have hsub : SubMono s s' := SubMono.of_edge (fun _ _ _ h => h) hmono
  have hoc (e m) : ((s'.hm e).mulSlots m).outCommitted = ((s.hm e).mulSlots m).outCommitted :=
    (hmulMeta e m).1
  obtain ⟨hInv', hbud⟩ := startWire_inv hI hi hw hns hwcF (by simp [AuthGMWWireOp.deps])
    (p' := p') (s' := s') rfl rfl rfl rfl hsub hI.mh hhmS {} rfl rfl rfl (fun _ h => .inr h)
    (fun _ h => h) (fun h => False.elim (Bool.false_ne_true (hnsc.symm.trans h)))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun u sl hib => by
      rw [hI.occ.mhOcc i hi u sl hib]
      by_cases hu : u = w <;> cases sl <;> simp [honMHOcc, p', p, hu, hns, hnsc, isAndCmd])
    (fun _ _ => rfl) (fun e rl _ => by rw [hhca e])
    (fun e rl hri => by rw [hhca e, hI.occ.pairZeroOcc e rl (hri.symm ▸ hi), hri]) hmulMeta
    (fun e rl hri u sl hib => by
      rw [hhca e, hI.occ.pairOcc e rl (hri.symm ▸ hi) u sl hib, hri]
      by_cases hu : u = w <;> cases sl <;>
        simp [honPairOcc, p', p, hu, hns, hnsc, isAndCmd, hoc e])
    hmrO hmrS (fun e rl => by rw [hhca e])
    (fun hi0 u sl hib hs => by cases sl <;> exact hI.np.mhVal i hi hi0 u _ hib hs)
    (fun hi0 e rl hri u sl hib b hbv hs => by
      rw [hhca e] at hs ⊢
      exact hI.np.pairVal e rl (hri.symm ▸ hi) (hri.symm ▸ hi0) u sl hib b
        (by cases sl <;> exact hri.symm ▸ hbv) hs)
    (fun hi0 u u₁ u₂ h1 h2 => startWire_locAnd_of_ne hI hi hi0 (w := w)
      (fun hu => by simp [p', hu] at h2) (fun v hv => by simp [p', p, hv]) (fun _ _ => rfl) h1 h2)
  refine ⟨hInv', hbud, fun ω => ?_⟩
  have hS := wireStart_pivotStable hI hsub (p' := p') rfl rfl rfl {}
    (fun _ _ _ h => update_option_mono (hI.ideal.wireCmdNotStarted i hi w hns) h)
    (fun _ u h => by by_cases hu : u = w <;> simp [p', p, hu, h]) (fun _ _ h => h) ω
  have hreqL : ∀ e rl, liftEdge κ c C (pivot C hH) s' sF ω e (hmStep rl req (s.hm e)) =
      hmStep rl req (mkRealHMEdge κ c C (pivot C hH) s sF ω e) := fun e rl => by
    rw [liftEdge_reqMul _ _ _ _ _ _ _ _ _ _ _ _
      (fun _ _ _ => (hmSound_iff_edge.mp hI.hm e).shares_none_of_req_none), hS.liftEdge_base hI e]
  refine RealSnap.ext (startWire_snap_st_same hS hI hi (p' := p') rfl {} (fun _ => rfl)
      (fun hi0 => by
        subst hi0
        exact locAnd0_eq_of_nonAnd hS hI (op := AuthGMWWireOp.input owner) rfl hns
          (by simp [s', p', p, updParty_self]) (by simp [s', p', p, updParty_self]))
      (fun hi0 => by simp [hi0, mkRealSnap, mkRealParty, pivot_notMem hH, p', p])
      (fun hi0 => by simp [mkRealSnap, mkRealParty, hi, hi0, p', p]))
    (hS.mkRealMH_eq_of_eq hI rfl).symm ?_
  dsimp only
  by_cases hio : i = owner
  · rw [dite_eq_left hio]
    exact (hS.mkRealHM_applyPairPeers hI (gS := fun role _ => hmStep role req)
      (by simp [s', hm', hio]) fun e rl _ => hreqL e rl).symm
  · rw [dite_eq_right hio]
    exact (hS.mkRealHM_updPair hI hio (gS := fun role => hmStep role req)
      (by simp [s', hm', hio]) (hreqL _ _)).symm

/-! ### `startWire` — `.gate (.and w₁ w₂)` -/

private theorem startAnd_edge_spec (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w w₁ w₂ : ℕ} (hw : w < c) (h₁ : w₁ < c) (h₂ : w₂ < c)
    (hns : (s.st.party i).started w = false) (loc : Bool)
    {e : Fin (pairCount n)} {rl : Fin 2} (hri : edgeParty e rl = i) :
    let h1 := hmStep rl (.commit (mpGMWPairSlot κ w .locAnd) loc) (s.hm e)
    let h2 := hmSimProveAnd rl (mpGMWPairSlot κ w₁ .share) (mpGMWPairSlot κ w₂ .share)
      (mpGMWPairSlot κ w .locAnd) h1
    let h3 := hmStep rl (.reqMul (mpGMWMulId κ w .ab) (mpGMWSpecAB κ w w₁ w₂)) h2
    let h4 := hmStep rl (.reqMul (mpGMWMulId κ w .ba) (mpGMWSpecBA κ w w₁ w₂)) h3
    h4.hcomAnd.hcom = ((s.hm e).setBankBit rl (mpGMWPairSlot κ w .locAnd) loc).hcomAnd.hcom ∧
    (∀ m, (h4.mulSlots m).outCommitted = ((s.hm e).mulSlots m).outCommitted ∧
      (h4.mulSlots m).shares = ((s.hm e).mulSlots m).shares) ∧
    (∀ r', r' ≠ rl → ∀ m, (h4.mulSlots m).req r' = ((s.hm e).mulSlots m).req r') ∧
    (∀ u mid, mid.inBounds κ →
      (h4.mulSlots (mpGMWMulId κ u mid)).req rl =
        if u = w ∧ mid = .ab then some (mpGMWSpecAB κ w w₁ w₂)
        else if u = w ∧ mid = .ba then some (mpGMWSpecBA κ w w₁ w₂)
        else ((s.hm e).mulSlots (mpGMWMulId κ u mid)).req rl) := by
  have h1Eq : hmStep rl (.commit (mpGMWPairSlot κ w .locAnd) loc) (s.hm e) =
      (s.hm e).setBankBit rl (mpGMWPairSlot κ w .locAnd) loc :=
    hmCommit_step_eq loc ((hI.hm.cap e rl).symm ▸ mpGMWPairSlot_lt hw trivial)
      (by simpa [hri, honPairOcc, hns] using hI.occ.pairOcc e rl (hri.symm ▸ hi) w .locAnd trivial)
  let h1 := (s.hm e).setBankBit rl (mpGMWPairSlot κ w .locAnd) loc
  let h2 := hmSimProveAnd rl (mpGMWPairSlot κ w₁ .share) (mpGMWPairSlot κ w₂ .share)
    (mpGMWPairSlot κ w .locAnd) h1
  have ⟨h2h, h2m, _, h2c⟩ : h2.hcomAnd.hcom = h1.hcomAnd.hcom ∧ h2.mulSlots = h1.mulSlots ∧
      h2.corrupt = h1.corrupt ∧ h2.cap = h1.cap := hmSimProveAnd_hcom_mul rl _ _ _ h1
  have h1m : h1.mulSlots = (s.hm e).mulSlots := rfl
  have hcap2 : h2.cap = 1 + mpGMWPairStride κ * c := by
    rw [h2c]
    change (((s.hm e).setBankBit rl _ loc).hcomAnd.hcom.bank 0).cap = _
    rw [HComMulState.setBankBit_bank_cap, hI.hm.cap e 0]
  have h3Eq := hmReqMul_step_eq (hcap2.symm ▸ mpGMWMulId_lt (mid := .ab) hw trivial)
    (hcap2.symm ▸ mpGMWSpecAB_inBounds hw h₁ h₂) (show (h2.mulSlots _).req rl = none by
      rw [h2m, h1m, hI.occ.mulReq e rl (hri.symm ▸ hi) w .ab trivial, hri]
      simp [honMulReq, hns])
  let h3 := hmStep rl (.reqMul (mpGMWMulId κ w .ab) (mpGMWSpecAB κ w w₁ w₂)) h2
  have hneBA : mpGMWMulId κ w .ba ≠ mpGMWMulId κ w .ab :=
    mpGMWMulId_ne_of trivial trivial (.inr (by simp))
  have hcap3 : h3.cap = 1 + mpGMWPairStride κ * c := by
    change (h3.hcomAnd.hcom.bank 0).cap = _
    rw [hmReqMul_hcomAnd]
    exact hcap2
  have h4Eq := hmReqMul_step_eq (hcap3.symm ▸ mpGMWMulId_lt (mid := .ba) hw trivial)
    (hcap3.symm ▸ mpGMWSpecBA_inBounds hw h₁ h₂) (show (h3.mulSlots _).req rl = none by
      simp only [h3, h3Eq, HComMulState.setMul, Function.update_of_ne hneBA]
      rw [h2m, h1m, hI.occ.mulReq e rl (hri.symm ▸ hi) w .ba trivial, hri]
      simp [honMulReq, hns])
  rw [h1Eq]
  refine ⟨?_, fun m => ?_, fun r' hr' m => ?_, fun u mid hib => ?_⟩
  · rw [hmReqMul_hcomAnd, hmReqMul_hcomAnd, h2h]
  · exact ⟨(hmReqMul_mulMeta h3 rl _ _ m).2.1.trans ((hmReqMul_mulMeta h2 rl _ _ m).2.1.trans
        (by rw [h2m, h1m])),
      (hmReqMul_mulMeta h3 rl _ _ m).1.trans ((hmReqMul_mulMeta h2 rl _ _ m).1.trans
        (by rw [h2m, h1m]))⟩
  · rw [hmReqMul_req_of_ne _ hr', hmReqMul_req_of_ne _ hr', h2m, h1m]
  · change ((hmStep rl _ h3).mulSlots (mpGMWMulId κ u mid)).req rl = _
    rw [h4Eq]
    by_cases hba : u = w ∧ mid = .ba
    · rcases hba with ⟨rfl, rfl⟩
      simp [HComMulState.setMul]
    · simp only [HComMulState.setMul,
        Function.update_of_ne (mpGMWMulId_ne_of hib (m₂ := .ba) trivial (not_and_or.mp hba)),
        h3, h3Eq]
      by_cases hab : u = w ∧ mid = .ab
      · rcases hab with ⟨rfl, rfl⟩
        simp
      · simp only [Function.update_of_ne
          (mpGMWMulId_ne_of hib (m₂ := .ab) trivial (not_and_or.mp hab)), hab, hba, ite_false]
        rw [h2m, h1m]

private theorem startAnd_inv (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w w₁ w₂ : ℕ} (hw : w < c) (hns : (s.st.party i).started w = false)
    (hr1 : (s.st.party i).ready w₁ = true) (hr2 : (s.st.party i).ready w₂ = true)
    (hwcF : sF.wireCmd w i = some (.gate (.and w₁ w₂))) :
    let s' := simStartWireBody κ i w (.gate (.and w₁ w₂)) s
    SubMono s s' ∧ Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  let p := s.st.party i
  let loc := p.share w₁ && p.share w₂
  let p' := { p with
    wireCmd := Function.update p.wireCmd w (some (.gate (.and w₁ w₂)))
    started := Function.update p.started w true, locAnd := Function.update p.locAnd w loc }
  let g : Fin 2 → Fin n → HComMulState → HComMulState := fun role _ h =>
    hmStep role (.reqMul (mpGMWMulId κ w .ba) (mpGMWSpecBA κ w w₁ w₂))
      (hmStep role (.reqMul (mpGMWMulId κ w .ab) (mpGMWSpecAB κ w w₁ w₂))
        (hmSimProveAnd role (mpGMWPairSlot κ w₁ .share) (mpGMWPairSlot κ w₂ .share)
          (mpGMWPairSlot κ w .locAnd) (hmStep role (.commit (mpGMWPairSlot κ w .locAnd) loc) h)))
  let s' := simStartWireBody κ i w (.gate (.and w₁ w₂)) s
  have hp := hI.pwf i hi
  have hnsc := hp.not_sc_of_not_started hns
  have hspec := fun {e role} (hrole : edgeParty e role = i) => startAnd_edge_spec hI hi hw
    (hp.startedLt w₁ (hp.shareComStarted w₁ (hp.readyShareCom w₁ hr1)))
    (hp.startedLt w₂ (hp.shareComStarted w₂ (hp.readyShareCom w₂ hr2))) hns loc hrole
  have hsub : SubMono s s' := SubMono.of_edge (fun _ _ _ h => mhCommit_bits_mono s.mh i _ loc h)
    (hmEdgeMono_applyPairPeers i g s.hm fun rl _ hs => (((HMEdgeMono.commit hs rl _ _).trans
      (HMEdgeMono.simProveAnd _ rl _ _ _)).trans (HMEdgeMono.reqMul _ rl _ _)).trans
      (HMEdgeMono.reqMul _ rl _ _))
  have hoc e m : ((s'.hm e).mulSlots m).outCommitted = ((s.hm e).mulSlots m).outCommitted :=
    applyPairPeers_proj (fun h => (h.mulSlots m).outCommitted) e fun _ r => ((hspec r).2.1 m).1
  refine ⟨hsub, startWire_gate_inv hI hi hw hns hwcF (by simp [AuthGMWWireOp.deps, hr1, hr2])
    (p' := p') (s' := s') rfl hsub (hI.mh.commit i _ loc) (hI.hm.applyPairPeers i g fun _ rl _ hE =>
      (((hE.commit rl _ _).simProveAnd rl _ _ _).reqMul rl _ _).reqMul rl _ _)
    {} rfl rfl rfl (fun _ h => .inr h) (fun _ h => h)
    (fun h => False.elim (Bool.false_ne_true (hnsc.symm.trans h))) (fun u hu => by simp [p', p, hu])
    (slM := .locAnd) trivial (slP := .locAnd) trivial (v := loc)
    (by simpa [honMHOcc, hns] using hI.occ.mhOcc i hi w .locAnd trivial) (fun _ => rfl)
    (fun k _ => mhCommit_opened s.mh i _ loc k)
    (fun e rl hrl => applyPairPeers_proj (fun h => (h.hcomAnd.hcom.bank rl).bits) e fun _ r => by
      rw [(hspec r).1, HComMulState.setBankBit_bank_of_ne _ fun (h : rl = _) => hrl (h.symm ▸ r)])
    (fun e rl hri => by
      change ((applyPairPeers i g s.hm e).hcomAnd.hcom.bank rl).bits = _
      rw [applyPairPeers_of_edgeParty hri, (hspec hri).1]
      simp [HComMulState.setBankBit])
    (fun e m => ⟨hoc e m, applyPairPeers_proj (fun h => (h.mulSlots m).shares) e fun _ hrole =>
      ((hspec hrole).2.1 m).2⟩)
    (fun e rl hrl m => applyPairPeers_proj (fun h => (h.mulSlots m).req rl) e fun _ hrole =>
      (hspec hrole).2.2.1 rl (fun h => hrl (h ▸ hrole)) m)
    (fun e rl hri u mid hib => by
      change ((applyPairPeers i g s.hm e).mulSlots _).req rl = _
      rw [applyPairPeers_of_edgeParty hri, (hspec hri).2.2.2 u mid hib]
      exact startWire_gate_mulReq (p' := p') (g := .and w₁ w₂) hp hns rfl rfl rfl rfl mid _
        (by rw [hI.occ.mulReq e rl (hri.symm ▸ hi) u mid hib, hri]))
    (fun e rl => applyPairPeers_proj (fun h => (h.hcomAnd.hcom.bank rl).opened) e fun _ hrole => by
      rw [(hspec hrole).1, HComMulState.setBankBit_opened])
    rfl rfl rfl rfl rfl (by simp [honMHOcc, p', isAndCmd])
    (fun sl _ hne => by cases sl <;> (try exact absurd rfl hne) <;> simp [honMHOcc, p', p, hnsc])
    (fun _ _ _ => by simp [honPairOcc, p', isAndCmd]) (fun e _ _ sl _ hne => by
      cases sl <;> (try exact absurd rfl hne) <;> simp [honPairOcc, p', p, hnsc, hoc e])
    (by simp [honMHVal, p']) (fun sl _ hne => by cases sl <;> (try exact absurd rfl hne) <;> rfl)
    (fun _ _ _ b hb => (Option.some.inj hb).symm.trans (Function.update_self w loc p.locAnd))
    (fun _ _ _ sl _ hne => by cases sl <;> (try exact absurd rfl hne) <;> rfl)
    (fun hi0 u u₁ u₂ h1 h2 => if hu : u = w then by
        subst hu
        obtain ⟨rfl, rfl⟩ : w₁ = u₁ ∧ w₂ = u₂ := by simpa [p'] using h2
        simp [p', loc]
      else startWire_locAnd_of_ne hI hi hi0 hu (fun v hv => by simp [p', p, hv])
        (fun _ _ => rfl) h1 h2)⟩

private theorem startAnd_edge_lift (hI : Inv κ c C hH s sF) (ω : Coins n κ c) {i : Fin n}
    (hi : i ∉ C) {w w₁ w₂ : ℕ} (hw : w < c) (hns : (s.st.party i).started w = false)
    (hr1 : (s.st.party i).ready w₁ = true) (hr2 : (s.st.party i).ready w₂ = true)
    {s' : AuthGMWSimState n} (hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω)
    {locS : Bool} (e : Fin (pairCount n)) {rl : Fin 2} (hri : edgeParty e rl = i)
    (h0 : i = pivot C hH → realPairBit0 κ c C (pivot C hH) s' sF ω e rl
      (mpGMWPairSlot κ w .locAnd) = ((mkRealParty κ c C (pivot C hH) s sF ω i).share w₁ &&
        (mkRealParty κ c C (pivot C hH) s sF ω i).share w₂))
    (hne : i ≠ pivot C hH → locS = ((mkRealParty κ c C (pivot C hH) s sF ω i).share w₁ &&
      (mkRealParty κ c C (pivot C hH) s sF ω i).share w₂)) :
    liftEdge κ c C (pivot C hH) s' sF ω e
      (hmStep rl (.reqMul (mpGMWMulId κ w .ba) (mpGMWSpecBA κ w w₁ w₂))
        (hmStep rl (.reqMul (mpGMWMulId κ w .ab) (mpGMWSpecAB κ w w₁ w₂))
          (hmSimProveAnd rl (mpGMWPairSlot κ w₁ .share) (mpGMWPairSlot κ w₂ .share)
            (mpGMWPairSlot κ w .locAnd)
            (hmStep rl (.commit (mpGMWPairSlot κ w .locAnd) locS) (s.hm e))))) =
      hmStep rl (.reqMul (mpGMWMulId κ w .ba) (mpGMWSpecBA κ w w₁ w₂))
        (hmStep rl (.reqMul (mpGMWMulId κ w .ab) (mpGMWSpecAB κ w w₁ w₂))
          (hmStep rl (.proveAnd (mpGMWPairSlot κ w₁ .share) (mpGMWPairSlot κ w₂ .share)
            (mpGMWPairSlot κ w .locAnd)) (hmStep rl (.commit (mpGMWPairSlot κ w .locAnd)
              ((mkRealParty κ c C (pivot C hH) s sF ω i).share w₁ &&
                (mkRealParty κ c C (pivot C hH) s sF ω i).share w₂))
              (mkRealHMEdge κ c C (pivot C hH) s sF ω e)))) := by
  let pR := mkRealParty κ c C (pivot C hH) s sF ω i
  let locR := pR.share w₁ && pR.share w₂
  have hE2 := ((hmSound_iff_edge.mp hI.hm e).commit rl (mpGMWPairSlot κ w .locAnd)
    locS).simProveAnd rl (mpGMWPairSlot κ w₁ .share) (mpGMWPairSlot κ w₂ .share)
    (mpGMWPairSlot κ w .locAnd)
  rw [liftEdge_reqMul _ _ _ _ _ _ _ _ _ _ _ _
      (fun _ _ _ => (hE2.reqMul rl _ _).shares_none_of_req_none),
    liftEdge_reqMul _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ => hE2.shares_none_of_req_none),
    liftEdge_simProveAnd, liftEdge_commit_slot hI hS i w .locAnd trivial (by simp) (by simp)
    locS locR e rl hri h0 hne]
  obtain ⟨_, _, _, hbk, _⟩ := mkRealHMEdge_meta κ c C (pivot C hH) s sF ω e
  have hcomR := hmCommit_step_eq (hs := mkRealHMEdge κ c C (pivot C hH) s sF ω e) (role := rl)
    (id := mpGMWPairSlot κ w .locAnd) locR
    (((hbk rl).1.trans (hI.hm.cap e rl)).symm ▸ mpGMWPairSlot_lt hw trivial) (by
      simpa [hri, honPairOcc, hns] using
        ((hbk rl).2.2.2.2.2 _).trans (hI.occ.pairOcc e rl (hri.symm ▸ hi) w .locAnd trivial))
  have hshBit : ∀ u, (s.st.party i).ready u = true →
      ((mkRealHMEdge κ c C (pivot C hH) s sF ω e).hcomAnd.hcom.bank rl).bits
        (mpGMWPairSlot κ u .share) = some (pR.share u) := fun u hru => by
    have hb := hI.mkRealHM_share_bit ω hi hri ((hI.pwf i hi).readyShareCom u hru)
    by_cases hi0 : i = pivot C hH <;> simpa [hi0, pR, mkRealParty, hi, pivot_notMem hH] using hb
  exact congrArg (fun x => hmStep rl _ (hmStep rl _ x)) (congrArg Prod.snd
    (HComMulState.stepInput_proveAnd_eq (by
      rw [hcomR]
      simp [HComAndState.andHolds, bitsAndHolds, HComMulState.setBankBit,
        hshBit w₁ hr1, hshBit w₂ hr2, locR]))).symm

private theorem startAnd_snap (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {i : Fin n} (hi : i ∉ C) {w w₁ w₂ : ℕ} (hw : w < c)
    (hns : (s.st.party i).started w = false)
    (hr1 : (s.st.party i).ready w₁ = true) (hr2 : (s.st.party i).ready w₂ = true)
    (hsub : SubMono s (simStartWireBody κ i w (.gate (.and w₁ w₂)) s)) :
    let r := mkRealSnap κ c C (pivot C hH) s sF ω
    let pR := r.st.party i
    let locR := pR.share w₁ && pR.share w₂
    (⟨r.st.updParty i { pR with
        started := Function.update pR.started w true
        locAnd := Function.update pR.locAnd w locR },
      mhCommit r.mh i (mpGMWMultiSlot n κ w .locAnd) locR,
      applyPairPeers i (fun role _ h =>
        hmStep role (.reqMul (mpGMWMulId κ w .ba) (mpGMWSpecBA κ w w₁ w₂))
          (hmStep role (.reqMul (mpGMWMulId κ w .ab) (mpGMWSpecAB κ w w₁ w₂))
            (hmStep role (.proveAnd (mpGMWPairSlot κ w₁ .share) (mpGMWPairSlot κ w₂ .share)
              (mpGMWPairSlot κ w .locAnd))
              (hmStep role (.commit (mpGMWPairSlot κ w .locAnd) locR) h)))) r.hm⟩ : RealSnap n) =
      mkRealSnap κ c C (pivot C hH) (simStartWireBody κ i w (.gate (.and w₁ w₂)) s) sF ω := by
  let p := s.st.party i
  let locS := p.share w₁ && p.share w₂
  let p' := { p with
    wireCmd := Function.update p.wireCmd w (some (.gate (.and w₁ w₂)))
    started := Function.update p.started w true, locAnd := Function.update p.locAnd w locS }
  let s' := simStartWireBody κ i w (.gate (.and w₁ w₂)) s
  let pR := mkRealParty κ c C (pivot C hH) s sF ω i
  let locR := pR.share w₁ && pR.share w₂
  have hS := wireStart_pivotStable hI hsub (p' := p') rfl rfl rfl {}
    (fun _ _ _ h => update_option_mono (hI.ideal.wireCmdNotStarted i hi w hns) h)
    (fun _ u h => by by_cases hu : u = w <;> simp [p', p, hu, h]) (fun _ _ h => h) ω
  have hloc0 : i = pivot C hH → realLocAnd0 κ (pivot C hH) s' sF w = locR := fun hi0 => by
    subst hi0
    have hsw : s'.st.party (pivot C hH) = p' := by
      simp [s', simStartWireBody, updParty_self, p', p, locS]
    dsimp (config := { zeta := false }) only [realLocAnd0]
    rw [hsw, ite_eq_left (by simp [p']),
      show p'.wireCmd w = some (.gate (.and w₁ w₂)) by simp [p']]
    dsimp (config := { zeta := false }) only
    rw [show s' = simStartWireBody κ (pivot C hH) w (.gate (.and w₁ w₂)) s from rfl,
      hS.readyShare0_eq hI hr1, hS.readyShare0_eq hI hr2]
    simp [locR, pR, mkRealParty, pivot_notMem hH, realShare0, hr1, hr2]
  dsimp only [mkRealSnap]
  refine RealSnap.ext (startWire_snap_st hS hI hi (p' := p') rfl {} (fun hi0 => by
      subst hi0
      have hloc : realLocAnd0 κ (pivot C hH) s' sF = Function.update pR.locAnd w locR := by
        refine Function.eq_update_iff.mpr ⟨hloc0 rfl, fun u hu => ?_⟩
        cases h : (s.st.party (pivot C hH)).started u
        · simp [realLocAnd0, s', simStartWireBody, updParty_self, hu, h, pR, mkRealParty,
            pivot_notMem hH]
        · exact (hS.locAnd0_eq hI h).trans (by simp [pR, mkRealParty, pivot_notMem hH])
      rw [hS.share0_fun_eq hI (by simp [simStartWireBody, updParty_self])
          (fun u hu => by simp [simStartWireBody, updParty_self, hI.pwf0.not_ready_of_not_sc hu]),
        hloc, hS.cross0_fun_eq hI (by simp [simStartWireBody, updParty_self])]
      simp [mkRealParty, pivot_notMem hH, p', p, pR, locR])
    (fun hi0 => by simp [mkRealParty, hi, hi0, p', p, locS]))
    (liftMH_commit_slot hI hS i w .locAnd locS locR (fun h0 => by
        simpa [s', realMHBit0, decodeMultiSlot_encode (sl := .locAnd) trivial] using hloc0 h0)
      (fun hi0 => by simp [locS, locR, pR, p, mkRealParty, hi, hi0])).symm ?_
  dsimp only
  exact (hS.mkRealHM_applyPairPeers hI
    (gS := fun role _ h => hmStep role (.reqMul (mpGMWMulId κ w .ba) (mpGMWSpecBA κ w w₁ w₂))
      (hmStep role (.reqMul (mpGMWMulId κ w .ab) (mpGMWSpecAB κ w w₁ w₂))
        (hmSimProveAnd role (mpGMWPairSlot κ w₁ .share) (mpGMWPairSlot κ w₂ .share)
          (mpGMWPairSlot κ w .locAnd)
          (hmStep role (.commit (mpGMWPairSlot κ w .locAnd) locS) h)))) rfl
    fun e rl hri => startAnd_edge_lift hI ω hi hw hns hr1 hr2 hS e hri (fun h0 => by
        simpa [s', realPairBit0, decodePairSlot_encode (sl := .locAnd) trivial] using hloc0 h0)
      (fun hi0 => by simp [locS, p, mkRealParty, hi, hi0])).symm

/-! ### `startWire` — linear gates (`const`, `not`, `xor`) -/

private theorem startLin_inv (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w : ℕ} {g : AuthGMWGateOp} (hg : ∀ u₁ u₂, g ≠ .and u₁ u₂)
    (hw : w < c) (hns : (s.st.party i).started w = false)
    (hdeps : ∀ u ∈ (AuthGMWWireOp.gate (n := n) g).deps, (s.st.party i).ready u = true)
    (hwcF : sF.wireCmd w i = some (.gate g)) :
    let p := s.st.party i
    let sh := mpGMWLocalShare i p.share g
    let mh1 := mhCommit s.mh i (mpGMWMultiSlot n κ w .share) sh
    let mh' := match mpGMWGateOpen κ i w (.gate g) with
      | some (ids, exp) => mhSetOpened mh1 i ids exp | none => mh1
    let hm' := applyPairPeers i
      (fun role _ => hmStep role (.commit (mpGMWPairSlot κ w .share) sh)) s.hm
    let p' := { p with
      wireCmd := Function.update p.wireCmd w (some (.gate g))
      started := Function.update p.started w true, share := Function.update p.share w sh
      shareCommitted := Function.update p.shareCommitted w true }
    let s' := { s with st := s.st.updParty i p', mh := mh', hm := hm' }
    SubMono s s' ∧ Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  intro p sh mh1 mh' hm' p' s'
  have hp := hI.pwf i hi
  have hnsc := hp.not_sc_of_not_started hns
  have hnr := hp.not_ready_of_not_sc hnsc
  have hna : isAndCmd (some (AuthGMWWireOp.gate (n := n) g)) = false := by
    cases g with | and u₁ u₂ => exact absurd rfl (hg u₁ u₂) | const _ | not _ | xor _ _ => rfl
  have hmhBits : ∀ k, (mh'.bank k).bits = (mh1.bank k).bits := fun k => by
    cases hgo : mpGMWGateOpen κ i w (.gate g) <;> simp [mh', hgo, mhSetOpened_bits]
  have hmhS : MHSound κ c (pivot C hH) mh' := by
    have h1 := hI.mh.commit i (mpGMWMultiSlot n κ w .share) sh
    cases hgo : mpGMWGateOpen κ i w (.gate g) with
    | none => simpa [mh', hgo] using h1
    | some ie => simpa [mh', hgo] using h1.setOpened i ie.1 ie.2 fun hi0 =>
        ((linGate_open_ok hI hi hw hns hdeps hgo).1 hi0).imp id Eq.symm
  obtain ⟨hhmS, hmono, hcom, hotherB, hmul, hop⟩ := applyPairPeers_commit_sound hI
    (mpGMWPairSlot κ w .share) sh
    (fun e rl _ => (hI.hm.cap e rl).symm ▸ mpGMWPairSlot_lt hw trivial)
    (fun e rl hri => by
      simpa [hri, honPairOcc, hnsc] using hI.occ.pairOcc e rl (hri.symm ▸ hi) w .share trivial)
  have hsub : SubMono s s' := SubMono.of_edge (fun k _ _ h =>
    hmhBits k ▸ mhCommit_bits_mono s.mh i _ sh h) hmono
  refine ⟨hsub, startWire_gate_inv hI hi hw hns hwcF hdeps (p' := p') (s' := s') rfl hsub hmhS
    hhmS {} rfl rfl rfl
    (fun u h => if hu : u = w then .inl hu else .inr (by simpa [p', hu] using h))
    (fun u h => by by_cases hu : u = w <;> simp [p', p, hu, h]) (fun _ => ⟨g, rfl, hg⟩)
    (fun u hu => by simp [p', p, hu]) (slM := .share) trivial (slP := .share) trivial (v := sh)
    (by simpa [honMHOcc, hnsc] using hI.occ.mhOcc i hi w .share trivial) hmhBits
    (fun k hk => by
      have hb : (s'.mh.bank k).opened = (mh1.bank k).opened := by
        cases hgo : mpGMWGateOpen κ i w (.gate g) <;>
          simp [s', mh', hgo, mhSetOpened_bank_of_ne mh1 (fun (h : k = i) => hi (h ▸ hk))]
      exact hb.trans (mhCommit_opened _ _ _ _ _))
    hotherB (fun e rl hri => by
      simp [s', hm', hcom e rl hri, HComMulState.setBankBit])
    (fun e m => ⟨congrArg (fun x => (x m).outCommitted) (hmul e),
      congrArg (fun x => (x m).shares) (hmul e)⟩)
    (fun e rl _ m => congrFun (congrArg (fun x => (x m).req) (hmul e)) rl)
    (fun e rl hri u mid hib => by
      rw [hmul e]
      have hmr := startWire_gate_mulReq (p' := p') (g := g) (peer := edgeParty e (1 - rl))
        (rl := rl) (u := u) hp hns rfl rfl rfl rfl mid
        (((s.hm e).mulSlots (mpGMWMulId κ u mid)).req rl)
        (by rw [hI.occ.mulReq e rl (hri.symm ▸ hi) u mid hib, hri])
      cases g <;> (try exact absurd rfl (hg _ _)) <;> simp only [ite_self] at hmr <;> exact hmr)
    hop rfl rfl rfl rfl rfl (by simp [honMHOcc, p'])
    (fun sl _ hne => by
      cases sl <;> (try exact absurd rfl hne) <;> simp [honMHOcc, p', p, hns, hnsc, hna])
    (fun _ _ _ => by simp [honPairOcc, p']) (fun e _ _ sl _ hne => by
      cases sl <;> (try exact absurd rfl hne) <;>
        simp [honPairOcc, p', p, hns, hnsc, hna, s', hm', hmul e])
    (by simp [honMHVal, p']) (fun sl _ hne => by cases sl <;> (try exact absurd rfl hne) <;> rfl)
    (fun _ _ _ b hb => (Option.some.inj hb).symm.trans (Function.update_self w sh p.share))
    (fun _ _ _ sl _ hne => by cases sl with | share => exact absurd rfl hne | _ => rfl)
    (fun hi0 u u₁ u₂ h1 h2 => startWire_locAnd_of_ne hI hi hi0 (w := w)
      (fun he => hg u₁ u₂ (by simpa [p', he] using h2)) (fun v hv => by simp [p', p, hv])
      (fun v hrv => Function.update_of_ne (fun (h : v = w) =>
        Bool.false_ne_true (hnr.symm.trans (h ▸ hrv))) _ _) h1 h2)⟩

private theorem startLin_realCross0 (hI : Inv κ c C hH s sF) (ω : Coins n κ c) {w : ℕ}
    {g : AuthGMWGateOp} (hg : ∀ u₁ u₂, g ≠ .and u₁ u₂)
    (hns : (s.st.party (pivot C hH)).started w = false)
    {s' : AuthGMWSimState n} (hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω)
    (hs' : s'.st.party (pivot C hH) = { s.st.party (pivot C hH) with
      wireCmd := Function.update (s.st.party (pivot C hH)).wireCmd w (some (.gate g))
      started := Function.update (s.st.party (pivot C hH)).started w true
      share := Function.update (s.st.party (pivot C hH)).share w
        (mpGMWLocalShare (pivot C hH) (s.st.party (pivot C hH)).share g)
      shareCommitted := Function.update (s.st.party (pivot C hH)).shareCommitted w true }) :
    (fun wk : ℕ × Fin n => realCross0 κ c C (pivot C hH) s' sF ω wk.1 wk.2) =
      (mkRealParty κ c C (pivot C hH) s sF ω (pivot C hH)).crossShare := funext fun ⟨u, k⟩ => by
  by_cases hu : u = w
  · subst hu
    cases g with
    | and u₁ u₂ => exact absurd rfl (hg u₁ u₂)
    | const _ | not _ | xor _ _ =>
      simp [realCross0, hs', hI.pwf0.not_sc_of_not_started hns, mkRealParty, pivot_notMem hH]
  · cases h : (s.st.party (pivot C hH)).shareCommitted u
    · simp [realCross0, hs', Function.update_of_ne hu, h, mkRealParty, pivot_notMem hH]
    · exact (hS.cross0_eq hI h k).trans (by simp [mkRealParty, pivot_notMem hH])

private theorem startLin_snap (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {i : Fin n} (hi : i ∉ C) {w : ℕ} {g : AuthGMWGateOp} (hg : ∀ u₁ u₂, g ≠ .and u₁ u₂)
    (hw : w < c) (hns : (s.st.party i).started w = false)
    (hdeps : ∀ u ∈ (AuthGMWWireOp.gate (n := n) g).deps, (s.st.party i).ready u = true) :
    let p := s.st.party i
    let shS := mpGMWLocalShare i p.share g
    let p' := { p with
      wireCmd := Function.update p.wireCmd w (some (.gate g))
      started := Function.update p.started w true, share := Function.update p.share w shS
      shareCommitted := Function.update p.shareCommitted w true }
    let mh1S := mhCommit s.mh i (mpGMWMultiSlot n κ w .share) shS
    let s' : AuthGMWSimState n := { s with
      st := s.st.updParty i p', mh := match mpGMWGateOpen κ i w (.gate g) with
        | some (ids, exp) => mhSetOpened mh1S i ids exp | none => mh1S
      hm := applyPairPeers i
        (fun role _ => hmStep role (.commit (mpGMWPairSlot κ w .share) shS)) s.hm }
    SubMono s s' →
    let r := mkRealSnap κ c C (pivot C hH) s sF ω
    let pR := r.st.party i
    let shR := mpGMWLocalShare i pR.share g
    let mh1R := mhCommit r.mh i (mpGMWMultiSlot n κ w .share) shR
    let mhR := match mpGMWGateOpen κ i w (.gate g) with
      | some (ids, _) => (mh1R.stepInput i (.openLin ids)).2 | none => mh1R
    (⟨r.st.updParty i { pR with
        started := Function.update pR.started w true, share := Function.update pR.share w shR
        shareCommitted := Function.update pR.shareCommitted w true },
      mhR, applyPairPeers i (fun role _ => hmStep role (.commit (mpGMWPairSlot κ w .share) shR))
        r.hm⟩ : RealSnap n) = mkRealSnap κ c C (pivot C hH) s' sF ω := by
  intro p shS p' mh1S s' hsub
  let pR := mkRealParty κ c C (pivot C hH) s sF ω i
  let shR := mpGMWLocalShare i pR.share g
  have hnsc := (hI.pwf i hi).not_sc_of_not_started hns
  have hnr := (hI.pwf i hi).not_ready_of_not_sc hnsc
  have hS := wireStart_pivotStable hI hsub (p' := p') rfl rfl rfl {}
    (fun _ _ _ h => update_option_mono (hI.ideal.wireCmdNotStarted i hi w hns) h)
    (fun _ u h => by by_cases hu : u = w <;> simp [p', p, hu, h])
    (fun _ u h => by by_cases hu : u = w <;> simp [p', p, hu, h]) ω
  have hsh0 : i = pivot C hH → realShare0 κ c C (pivot C hH) s' sF ω w = shR := fun hi0 => by
    subst hi0
    have hd : ∀ u ∈ (AuthGMWWireOp.gate (n := n) g).deps,
        realReadyShare0 κ (pivot C hH) s' sF u = pR.share u := fun u hu => by
      rw [hS.readyShare0_eq hI (hdeps u hu)]
      simp [pR, mkRealParty, pivot_notMem hH, realShare0, hdeps u hu]
    cases g with
    | and u₁ u₂ => exact absurd rfl (hg u₁ u₂)
    | const _ => simp [realShare0, s', p', p, updParty_self, hnr, shR, mpGMWLocalShare]
    | not w₁ => simp [realShare0, s', p', p, updParty_self, hnr, shR, mpGMWLocalShare,
        hd w₁ (by simp [AuthGMWWireOp.deps])]
    | xor w₁ w₂ => simp [realShare0, s', p', p, updParty_self, hnr, shR, mpGMWLocalShare,
        hd w₁ (by simp [AuthGMWWireOp.deps]), hd w₂ (by simp [AuthGMWWireOp.deps])]
  have hna : isAndCmd (some (AuthGMWWireOp.gate (n := n) g)) = false := by
    cases g with | and u₁ u₂ => exact absurd rfl (hg u₁ u₂) | const _ | not _ | xor _ _ => rfl
  dsimp only [mkRealSnap]
  refine RealSnap.ext (startWire_snap_st hS hI hi (p' := p') rfl {} (fun hi0 => by
      subst hi0
      have hsh : realShare0 κ c C (pivot C hH) s' sF ω = Function.update pR.share w shR := by
        refine Function.eq_update_iff.mpr ⟨hsh0 rfl, fun u hu => ?_⟩
        cases h : (s.st.party (pivot C hH)).shareCommitted u
        · simp [realShare0, s', p', p, updParty_self, hu, h, hI.pwf0.not_ready_of_not_sc h, pR,
            mkRealParty, pivot_notMem hH]
        · exact (hS.share0_eq hI h).trans (by simp [pR, mkRealParty, pivot_notMem hH])
      rw [hsh, locAnd0_eq_of_nonAnd hS hI (op := AuthGMWWireOp.gate g) hna hns
          (by simp [s', p', p, updParty_self]) (by simp [s', p', p, updParty_self]),
        startLin_realCross0 hI ω hg hns hS (by simp [s', updParty_self, p', p, shS])]
      simp [mkRealParty, pivot_notMem hH, p', p, pR, shR])
    (fun hi0 => by simp [mkRealParty, hi, hi0, p', p, shS])) ?_ ?_
  · have hlift1 := liftMH_commit_slot hI hS i w .share shS shR
      (fun h0 => by simp [realMHBit0, decodeMultiSlot_encode (sl := .share) trivial, hsh0 h0])
      (fun hi0 => by simp [shS, shR, pR, p, mkRealParty, hi, hi0])
    symm
    dsimp only [mkRealMH]
    change liftMH κ c C (pivot C hH) s' sF ω (match mpGMWGateOpen κ i w (.gate g) with
      | some (ids, exp) => mhSetOpened mh1S i ids exp | none => mh1S) = _
    cases hgo : mpGMWGateOpen κ i w (.gate g) with
    | none => exact hlift1
    | some ie =>
      rw [liftMH_setOpened, hlift1]
      exact (linGate_open_ok hI hi hw hns hdeps hgo).2 ω
  · dsimp only
    exact (hS.mkRealHM_applyPairPeers hI
      (gS := fun role _ => hmStep role (.commit (mpGMWPairSlot κ w .share) shS)) rfl
      fun e rl hri => liftEdge_commit_slot hI hS i w .share trivial (by simp) (by simp) shS shR
        e rl hri (fun h0 => by
          simp [realPairBit0, decodePairSlot_encode (sl := .share) trivial, hsh0 h0])
        (fun hi0 => by simp [shS, shR, pR, p, mkRealParty, hi, hi0])).symm

private theorem startWire_hgR (hH : (Finset.univ \ C).Nonempty) {i : Fin n} (hi : i ∉ C) (w : ℕ)
    (op : AuthGMWWireOp n) (ω : Coins n κ (cap κ)) :
    let p := s.st.party i
    (decide (w < cap κ) && !(mkRealParty κ (cap κ) C (pivot C hH) s sF ω i).aborted &&
        !(mkRealParty κ (cap κ) C (pivot C hH) s sF ω i).started w &&
        op.deps.all (mkRealParty κ (cap κ) C (pivot C hH) s sF ω i).ready &&
        decide ((mkRealParty κ (cap κ) C (pivot C hH) s sF ω i).wireCmd w = some op)) =
      ((decide (w < cap κ) && !p.aborted && !p.started w && op.deps.all p.ready) &&
        decide (sF.wireCmd w i = some op)) := by
  have hf := mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hi
  simp only [hf.aborted, hf.started, hf.ready, hf.wireCmd]

private theorem startWire_det {i : Fin n} (hi : i ∉ C) {w : ℕ} {op : AuthGMWWireOp n}
    (hideal : simRun cap C (simNet κ (cap κ) C (.startWire i w op) s) sF =
      PMF.pure ((.ack, simStartWireBody κ i w op s), sF))
    (hInv' : Inv κ (cap κ) C hH (simStartWireBody κ i w op s) sF)
    (hbud : totalBudget κ (cap κ) C (pivot C hH) (simStartWireBody κ i w op s, sF) ≤
      totalBudget κ (cap κ) C (pivot C hH) (s, sF))
    (hsp : ∀ ω, realStartWire κ (cap κ) i w op (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) =
      mkRealSnap κ (cap κ) C (pivot C hH) (simStartWireBody κ i w op s) sF ω) :
    StepOK cap κ C hH (.inr (.inr (.outer (.startWire i w op)))) s sF :=
  step_net_det (rep := .ack) (fun ω => by
    dsimp only [realNetStep]
    rw [ite_eq_right hi, hsp ω]) hideal hInv' hbud

/-- Single-step simulation for `.startWire i w op`. -/
theorem step_startWire (hI : Inv κ (cap κ) C hH s sF) (i : Fin n) (w : ℕ) (op : AuthGMWWireOp n) :
    StepOK cap κ C hH (.inr (.inr (.outer (.startWire i w op)))) s sF := by
  by_cases hi : i ∈ C
  · exact step_net_noop hI (rep := .ack) (fun _ => by simp [realNetStep, hi])
      (by simp [simNet, hi, simRun_pure])
  · let p := s.st.party i
    by_cases hg : (decide (w < cap κ) && !p.aborted && !p.started w && op.deps.all p.ready) = true
    · have hg' := hg
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at hg'
      rcases hg' with ⟨⟨⟨hw, _⟩, hns⟩, hdeps⟩
      have hbq : sF.onBackdoor (.queryWire w op) = (.wireStatus (fun k => op.inBounds sF.cap &&
          decide (sF.wireCmd w k = some op)) (sF.wires w).isSome sF.aborted, sF) := by
        simp [AuthGMWState.onBackdoor, hI.ideal.capF, hw]
      by_cases hwcF : sF.wireCmd w i = some op
      · have hideal : simRun cap C (simNet κ (cap κ) C (.startWire i w op) s) sF =
            PMF.pure ((.ack, simStartWireBody κ i w op s), sF) := by
          dsimp only [simNet]
          rw [ite_eq_right hi, ite_eq_left hg, simRun_bind, simRun_back, hbq, PMF.pure_bind]
          simp [wireVote, hI.ideal.capF.symm ▸ hI.ideal.cmdInBounds w i op hwcF, hwcF, simRun_pure]
        have hgT ω := (startWire_hgR hH hi w op ω).trans
          ((Bool.and_eq_true _ _).mpr ⟨hg, decide_eq_true hwcF⟩)
        cases op with
        | input owner =>
          cases hzc : p.zeroCommitted
          · exact step_net_noop hI (rep := .ack) (fun ω => by
                have hf := mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hi
                simp [realNetStep, realStartWire, mkRealSnap, hi, hf.zeroCommitted, hzc, p])
              (by simpa [simStartWireBody, hzc, p] using hideal)
          · obtain ⟨hInv', hbud, hsnap⟩ := startInput_body hI hi hw hns hwcF hzc
            exact startWire_det hi hideal hInv' hbud fun ω => by
              have hf := mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hi
              dsimp only [realStartWire, mkRealSnap]
              rw [ite_eq_left (hgT ω), ite_eq_left (by simp [hf.zeroCommitted, hzc, p])]
              exact hsnap ω
        | gate g =>
          cases g with
          | and w₁ w₂ =>
            have hr1 := hdeps w₁ (by simp [AuthGMWWireOp.deps])
            have hr2 := hdeps w₂ (by simp [AuthGMWWireOp.deps])
            obtain ⟨hsub, hInv', hbud⟩ := startAnd_inv hI hi hw hns hr1 hr2 hwcF
            exact startWire_det hi hideal hInv' hbud fun ω => by
              dsimp only [realStartWire, mkRealSnap]
              rw [ite_eq_left (hgT ω)]
              exact startAnd_snap hI ω hi hw hns hr1 hr2 hsub
          | const _ | not _ | xor _ _ =>
            obtain ⟨hsub, hInv', hbud⟩ := startLin_inv hI hi
              (fun _ _ h => by cases h) hw hns hdeps hwcF
            exact startWire_det hi hideal hInv' hbud fun ω => by
              dsimp only [realStartWire, mkRealSnap]
              rw [ite_eq_left (hgT ω)]
              exact startLin_snap hI ω hi (fun _ _ h => by cases h) hw hns hdeps hsub
      · exact step_net_noop hI (rep := .ack) (fun ω => by simp [realNetStep, realStartWire, hi,
          mkRealSnap, (mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hi).wireCmd, hwcF])
          (by dsimp only [simNet]
              rw [ite_eq_right hi, ite_eq_left hg, simRun_bind, simRun_back, hbq, PMF.pure_bind]
              simp [wireVote, hwcF, simRun_pure])
    · exact step_net_noop hI (rep := .ack) (fun ω => by
        dsimp only [realNetStep, realStartWire, mkRealSnap]
        rw [ite_eq_right hi, ite_eq_right fun h =>
          hg ((Bool.and_eq_true _ _).mp ((startWire_hgR hH hi w op ω).symm.trans h)).1])
        (by dsimp only [simNet]
            rw [ite_eq_right hi, ite_eq_right hg, simRun_pure])

/-! ### `abort` -/

private theorem abort_inv (hI : Inv κ c C hH s sF) (hC : C.Nonempty) :
    let s' := { s with st := authGMWSetAbort C s.st }
    let sF' := { sF with aborted := true }
    Inv κ c C hH s' sF' ∧
      totalBudget κ c C (pivot C hH) (s', sF') ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  dsimp only
  have hh0 : pivot C hH ∉ C := pivot_notMem hH
  have hpHon : ∀ i ∉ C, (authGMWSetAbort C s.st).party i = { s.st.party i with aborted := true } :=
    fun i hi => by simp [authGMWSetAbort, hC, hi]
  have hpub : (authGMWSetAbort C s.st).pub = s.st.pub := by simp [authGMWSetAbort, hC]
  have hsub : SubMono s { s with st := authGMWSetAbort C s.st } := SubMono.of_eq rfl rfl
  obtain ⟨hss, hbud⟩ := syncSac_and_budget_of_mono (sF' := { sF with aborted := true }) hI hsub
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ => by simp [hpub])
    (fun _ _ _ h => by simpa [hpub] using h)
    (fun v hv _ => by simp [hpHon v hv]) (fun _ => by simp [hpHon _ hh0])
    (fun i hi _ _ => by simp [hpHon i hi]) (fun _ _ h => by simpa [hpHon _ hh0] using h)
    (fun _ _ => by simp [hpHon _ hh0]) (fun _ _ => by simp [hpHon _ hh0])
    (fun _ _ => by simp [hpHon _ hh0]) (fun _ _ => by simp [hpHon _ hh0])
    (fun _ _ _ => by simp [hpHon _ hh0])
    (fun _ _ _ => ⟨by simp [hpHon _ hh0], rfl⟩) (fun _ _ _ => ⟨by simp [hpHon _ hh0], rfl⟩)
  rw [show authGMWSetAbort C s.st = { s.st with party := fun i =>
      { s.st.party i with aborted := (s.st.party i).aborted || decide (i ∉ C) } } from
    AuthGMWHybridState.ext
      (funext fun i => by by_cases hi : i ∈ C <;> simp [authGMWSetAbort, hC, hi])
      hpub]
    at hss hbud ⊢
  exact ⟨⟨{ hI.ideal with abortedEq := fun i hi => by simp [hi] }, hI.mh, hI.hm,
    fun i hi => { hI.pwf i hi with }, { hI.occ with }, { hI.np with }, hss⟩, hbud⟩

/-- Single-step simulation for `.abort`. -/
theorem step_abort (hI : Inv κ (cap κ) C hH s sF) :
    StepOK cap κ C hH (.inr (.inr (.outer .abort))) s sF := by
  by_cases hC : C.Nonempty
  · have hh0 : pivot C hH ∉ C := pivot_notMem hH
    let s' := { s with st := authGMWSetAbort C s.st }
    let sF' := { sF with aborted := true }
    have hpub : s'.st.pub = s.st.pub := by simp [s', authGMWSetAbort, hC]
    obtain ⟨hInv', hbud⟩ := abort_inv hI hC
    refine step_net_det (s' := s') (sF' := sF') (rep := .ack) (fun ω => ?_) ?_ hInv' hbud
    · have hpHon : ∀ i ∉ C, s'.st.party i = { s.st.party i with aborted := true } := fun i hi => by
        simp [s', authGMWSetAbort, hC, hi]
      have hS : PivotStable κ (cap κ) C (pivot C hH) s s' sF sF' ω ω :=
        { sub := SubMono.of_eq rfl rfl
          wiresMono := fun _ _ h => h
          inVal0Mono := fun _ _ _ => rfl
          inShiftEq := fun u h hh _ _ => by simp [inShift, hpHon h hh, sF']
          wc0Mono := fun _ _ h => by simpa [hpHon _ hh0] using h
          started0Mono := fun _ h => by simpa [hpHon _ hh0] using h
          sc0Mono := fun _ h => by simpa [hpHon _ hh0] using h
          ready0Mono := fun _ h => by simpa [hpHon _ hh0] using h
          ready0Jump := fun _ h0 h1 => by simp [hpHon _ hh0, h0] at h1
          sacProd0Mono := fun _ _ h => by simpa [hpHon _ hh0] using h
          sacMaskEq := fun _ _ _ => by
            simp [realSacMask0, realReadyShare0, s', sF', authGMWSetAbort, hC, hh0]
          padEq := fun _ _ _ => by
            simp [realPad0, realReadyShare0, s', sF', authGMWSetAbort, hC, hh0]
          sacCoinEq := fun _ _ _ => by simp [realSacCoin0, hpHon _ hh0]
          syncMaskMatch := fun _ _ hloc => by
            dsimp only [realSyncMask0]
            simp only [hloc, hpHon _ hh0, hpub] }
      obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := hS.pivot_vals_eq hI
        (by simp [hpHon _ hh0]) (by simp [hpHon _ hh0])
        (fun u h => by simp [hpHon _ hh0, hI.pwf0.not_ready_of_not_sc h]) (by simp [hpHon _ hh0])
        (fun u t h => by simp [hpHon _ hh0, hI.pwf0.not_sacDOpen_of_not_ss h])
        (by simp [hpHon _ hh0]) (by simp [hpHon _ hh0])
        (fun u t h => by simp [hpHon _ hh0, hI.pwf0.not_sacCoinOpen_of_not_cc h])
        (by simp [hpHon _ hh0])
      dsimp only [realNetStep, mkRealSnap]
      refine congrArg (fun x => PMF.pure (AuthGMWNetR.ack, x)) ?_
      refine RealSnap.ext (AuthGMWHybridState.ext (funext fun i => ?_)
          (by simp [authGMWSetAbort, hC, hpub]))
        (hS.mkRealMH_eq_of_eq hI rfl).symm (hS.mkRealHM_eq_of_eq hI rfl).symm
      by_cases hi : i ∈ C
      · simp [authGMWSetAbort, hC, mkRealParty, hi]
      · by_cases hi0 : i = pivot C hH
        · subst hi0
          simp only [authGMWSetAbort, hC, mkRealParty, hh0, ↓reduceIte]
          rw [v1, v2, v3, v4, v5, v6, v7, hpHon _ hh0]
        · simp only [authGMWSetAbort, hC, mkRealParty, hi, hi0, ↓reduceIte,
            hpHon i hi, sF']
    · dsimp only [simNet]
      rw [ite_eq_left hC, pivot?_eq_some hH]
      simp [simRun_map, simRun_back, AuthGMWState.onBackdoor, s', sF']
  · exact step_net_noop hI (rep := .ack) (fun ω => by
        simp [realNetStep, authGMWSetAbort, hC])
      (by
        dsimp only [simNet]
        rw [ite_eq_right hC, simRun_pure])

end WireStart

private example (cap : ℕ → ℕ) (κ w : ℕ) (op : AuthGMWWireOp 2) :
    let C : Finset (Fin 2) := {1}
    let hH : (Finset.univ \ C).Nonempty := ⟨0, by decide⟩
    let s := initState 2 κ (cap κ) C
    let sF : AuthGMWState 2 := { cap := cap κ }
    StepOK cap κ C hH (.inr (.inr (.outer (.initZero 0)))) s sF ∧
    StepOK cap κ C hH (.inr (.inr (.outer (.startWire 0 w op)))) s sF ∧
    StepOK cap κ C hH (.inr (.inr (.outer .abort))) s sF ∧
    StepOK cap κ (∅ : Finset (Fin 1)) ⟨0, by decide⟩ (.inr (.inr (.outer (.initZero 0))))
      (initState 1 κ (cap κ) ∅) { cap := cap κ } ∧
    StepOK cap κ (∅ : Finset (Fin 1)) ⟨0, by decide⟩ (.inr (.inr (.outer .abort)))
      (initState 1 κ (cap κ) ∅) { cap := cap κ } := by
  have h2 := Inv.init κ (cap κ) ({1} : Finset (Fin 2)) ⟨0, by decide⟩
  have h1 := Inv.init κ (cap κ) (∅ : Finset (Fin 1)) ⟨0, by decide⟩
  exact ⟨step_initZero h2 0, step_startWire h2 0 w op, step_abort h2, step_initZero h1 0,
    step_abort h1⟩

end Cslib.Crypto.Protocols.UC.AuthGMWSim

end
