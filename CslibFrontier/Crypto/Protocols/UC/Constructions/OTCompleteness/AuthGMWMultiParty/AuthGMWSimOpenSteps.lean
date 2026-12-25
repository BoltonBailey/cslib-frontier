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
# Simulation Steps for Wire Opening in `authGMWProtocol`

Discharges `StepOK` for `.startOpen`, `.sendOpen` (covering pivot-to-corrupt ideal extraction via
`authGMWAllOpenStarted`, pivot-to-honest lazy `.openPad` reveal, and non-pivot deterministic
opening), and `.finalizeOpen`.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_startOpen`: single-step simulation for `.startOpen`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_sendOpen`: single-step simulation for `.sendOpen`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_finalizeOpen`: single-step simulation for
  `.finalizeOpen`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWSim

open scoped ENNReal

section Open

variable {n : ℕ} {cap : ℕ → ℕ} {κ c : ℕ} {C : Finset (Fin n)}
  {hH : (Finset.univ \ C).Nonempty} {s : AuthGMWSimState n} {sF : AuthGMWState n}

/-! ### Shared ideal `openTo` + `deliverOpen` helpers -/

private theorem fin2_one_sub_ne (r : Fin 2) : 1 - r ≠ r := by
  fin_cases r <;> decide

private abbrev openToIdeal (w : ℕ) (r : Fin n) (P : Fin n → Prop) [DecidablePred P]
    (sF : AuthGMWState n) : AuthGMWState n :=
  { sF with
    openVote := fun u r' k => if u = w ∧ r' = r ∧ P k then true else sF.openVote u r' k }

private abbrev deliverOpenIdeal (C : Finset (Fin n)) (w : ℕ) (r : Fin n)
    (sF : AuthGMWState n) : AuthGMWState n :=
  { openToIdeal w r (· ∈ C) sF with
    opened := fun u r' => if u = w ∧ r' = r then true else sF.opened u r' }

private theorem applyCorruptInputs_openTo_eq (C : Finset (Fin n)) (w : ℕ) (r : Fin n)
    (sF : AuthGMWState n) (hw : w < sF.cap) :
    applyCorruptInputs C (fun _ => .openTo w r) sF = openToIdeal w r (· ∈ C) sF := by
  suffices ∀ (l : List (Fin n)) (s : AuthGMWState n), w < s.cap →
      l.foldl (fun acc j => if j ∈ C then (acc.onInput j (.openTo w r)).2 else acc) s =
        openToIdeal w r (fun k => k ∈ l ∧ k ∈ C) s by
    simpa only [applyCorruptInputs, List.mem_finRange, true_and] using
      this (List.finRange n) sF hw
  intro l
  induction l with
  | nil =>
    intro s _
    cases s
    simp
  | cons j rest ih =>
    intro s hw
    cases s with
    | mk cap wires inVal cmd ov opd ab =>
      let s0 : AuthGMWState n := ⟨cap, wires, inVal, cmd, ov, opd, ab⟩
      let s1 := openToIdeal w r (fun k => k = j ∧ k ∈ C) s0
      have hs1 : (if j ∈ C then (s0.onInput j (.openTo w r)).2 else s0) = s1 := by
        by_cases hjC : j ∈ C
        · simp only [hjC, ↓reduceIte, AuthGMWState.onInput, s0, s1, hw]
          congr 1
          funext u r' k
          by_cases hkj : k = j <;> simp [hkj, hjC]
        · simp only [hjC, ↓reduceIte, s0, s1]
          congr 1
          funext u r' k
          by_cases hkj : k = j <;> simp [hkj, hjC]
      rw [List.foldl_cons, hs1, ih s1 hw]
      dsimp only [s1, s0, openToIdeal]
      congr 1
      funext u r' k
      rcases eq_or_ne k j with rfl | hkj
      · by_cases hu : u = w <;> by_cases hr : r' = r <;> by_cases hjC : k ∈ C <;>
          simp [hu, hr, hjC]
      · simp [hkj]

private theorem deliverOpen_after_corrupt (hI : Inv κ c C hH s sF) {w : ℕ} {r : Fin n}
    (hw : w < c) (hab : sF.aborted = false) (hws : (sF.wires w).isSome = true)
    (hvotes : ∀ h ∉ C, sF.openVote w r h = true) :
    (applyCorruptInputs C (fun _ => .openTo w r) sF).onBackdoor (.deliverOpen w r) =
      (.ack, deliverOpenIdeal C w r sF) := by
  rw [applyCorruptInputs_openTo_eq C w r sF (hI.ideal.capF.symm ▸ hw)]
  have hallV : ∀ k : Fin n, (openToIdeal w r (· ∈ C) sF).openVote w r k = true := fun k => by
    by_cases hk : k ∈ C <;> simp [hk, hvotes]
  have hg : w < (openToIdeal w r (· ∈ C) sF).cap ∧
      (!(openToIdeal w r (· ∈ C) sF).aborted) = true ∧
      ((openToIdeal w r (· ∈ C) sF).wires w).isSome = true ∧
      ∀ k, (openToIdeal w r (· ∈ C) sF).openVote w r k = true :=
    ⟨hI.ideal.capF.symm ▸ hw, by simp [hab], hws, hallV⟩
  dsimp only [AuthGMWState.onBackdoor]
  rw [ite_eq_left hg]

private theorem idealWF_after_deliverOpen (hI : Inv κ c C hH s sF)
    {s' : AuthGMWSimState n} {w : ℕ} {r : Fin n} (hws : (sF.wires w).isSome = true)
    (hrd : ∀ j ∉ C, (s'.st.party j).ready = (s.st.party j).ready)
    (hab : ∀ j ∉ C, (s'.st.party j).aborted = (s.st.party j).aborted)
    (hs : ∀ j ∉ C, (s'.st.party j).started = (s.st.party j).started)
    (hwc : ∀ j ∉ C, (s'.st.party j).wireCmd = (s.st.party j).wireCmd)
    (hos : ∀ j ∉ C, (s'.st.party j).openStarted = (s.st.party j).openStarted)
    (hpub : s'.st.pub = s.st.pub)
    (hopEq : ∀ j ∉ C, ∀ u, ((s'.st.party j).opened u).isSome =
      (deliverOpenIdeal C w r sF).opened u j) :
    IdealWF c C s' (deliverOpenIdeal C w r sF) :=
  { hI.ideal with
    openedWire := fun u k h => by
      by_cases he : u = w ∧ k = r
      · exact he.1 ▸ hws
      · exact hI.ideal.openedWire u k (by simpa [he] using h)
    readyEq := fun j hj u => (congrFun (hrd j hj) u).trans (hI.ideal.readyEq j hj u)
    abortedEq := fun j hj => (hab j hj).trans (hI.ideal.abortedEq j hj)
    openedEq := hopEq
    wireCmdStarted := fun j hj u h => by
      rw [hwc j hj]
      exact hI.ideal.wireCmdStarted j hj u (by rwa [← hs j hj])
    wireCmdNotStarted := fun j hj u h => by
      rw [hwc j hj]
      exact hI.ideal.wireCmdNotStarted j hj u (by rwa [← hs j hj])
    openStartedVote := fun j hj u r' h => by
      simpa [hj] using hI.ideal.openStartedVote j hj u r' (by rwa [← hos j hj])
    openReadyStarted := fun j hj u r' => by
      rw [hpub, hos j hj, hI.ideal.openReadyStarted j hj u r'] }

private theorem hon_pad_req (hI : Inv κ c C hH s sF) {i j : Fin n} (hi : i ∉ C) (hne : i ≠ j)
    {w : ℕ} {rRole : Fin 2}
    (hos : (s.st.party i).openStarted (w, if rRole = pairRoleOf i j then i else j) = true) :
    ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w (.pad rRole))).req (pairRoleOf i j) =
      some (mpGMWSpecPad κ w rRole) := by
  rw [hI.occ.mulReq _ _ (by rwa [edgeParty_findPair_self hne]) w (.pad rRole) trivial,
    edgeParty_findPair_self hne, edgeParty_findPair_other hne]
  simp [honMulReq, hos]

private theorem open_inv_of_updParty (hI : Inv κ c C hH s sF) {s' : AuthGMWSimState n}
    {sF' : AuthGMWState n} {i : Fin n} (hi : i ∉ C) {os' sn' : ℕ × Fin n → Bool}
    {or' : Fin n × ℕ × Fin n → Bool} (hsub : SubMono s s')
    (hst : s'.st = { s.st.updParty i { s.st.party i with openStarted := os', openSent := sn' } with
      pub := { s.st.pub with openReady := or' } })
    (hmh : s'.mh = s.mh) (hpD : s'.pivotSacD = s.pivotSacD) (hpV : s'.pivotSacV = s.pivotSacV)
    (hideal : IdealWF c C s' sF') (hhmS : HMSound κ c C (pivot C hH) s'.hm)
    (hpwf' : PartyWF κ c i { s.st.party i with openStarted := os', openSent := sn' })
    (hbits : ∀ e rl, ((s'.hm e).hcomAnd.hcom.bank rl).bits = ((s.hm e).hcomAnd.hcom.bank rl).bits)
    (hoc : ∀ e m, ((s'.hm e).mulSlots m).outCommitted = ((s.hm e).mulSlots m).outCommitted)
    (hhmOp : ∀ e rl, edgeParty e rl ∈ C →
      ((s'.hm e).hcomAnd.hcom.bank rl).opened = ((s.hm e).hcomAnd.hcom.bank rl).opened)
    (hmrO : ∀ e rl, edgeParty e rl ≠ i → ∀ m,
      ((s'.hm e).mulSlots m).req rl = ((s.hm e).mulSlots m).req rl)
    (hmrS : ∀ e rl, edgeParty e rl = i → ∀ u mid, mid.inBounds κ →
      ((s'.hm e).mulSlots (mpGMWMulId κ u mid)).req rl =
        honMulReq κ i (edgeParty e (1 - rl)) rl
          { s.st.party i with openStarted := os', openSent := sn' } u mid)
    (hopenSent : ∀ u r' (hne : i ≠ r'), sn' (u, r') = true →
      ((s'.hm (findPair i r' hne)).mulSlots (mpGMWMulId κ u (.pad (pairRoleOf r' i)))).delivered
        (pairRoleOf i r') = true)
    (hlin : ∀ e rl, edgeParty e rl ∉ C → ∀ u rr d',
      ((s'.hm e).hcomAnd.hcom.bank rl).opened (mpGMWPairLinOpen κ u rr) = some d' →
        rr = 1 - rl ∧ (s'.st.party (edgeParty e rl)).openSent (u, edgeParty e (1 - rl)) = true ∧
          (edgeParty e rl = pivot C hH → edgeParty e (1 - rl) ∉ C →
            d' = s'.pivotOpenD (u, edgeParty e (1 - rl)))) :
    SubMono s s' ∧ Inv κ c C hH s' sF' ∧
      totalBudget κ c C (pivot C hH) (s', sF') ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  rcases s' with ⟨st', mh', hm', pSD, pSV, pOD⟩
  dsimp only at hst
  subst st'
  dsimp only at hsub hmh hpD hpV hbits hoc hhmOp hmrO hmrS hlin
  let p' := { s.st.party i with openStarted := os', openSent := sn' }
  let sMid : AuthGMWSimState n :=
    { st := s.st.updParty i p', mh := mh', hm := hm', pivotSacD := pSD, pivotSacV := pSV,
      pivotOpenD := pOD }
  have hpwf : ∀ j ∉ C, PartyWF κ c j ((s.st.updParty i p').party j) :=
    pwf_updParty hI.pwf (fun _ => hpwf')
  have hoccMid := hI.occ.of_updParty (s' := sMid) { hsub with } (p' := p') rfl
    (fun _ _ _ => by rw [show sMid.mh = s.mh from hmh])
    (fun _ u sl hib => by
      rw [show sMid.mh = s.mh from hmh]
      cases sl <;> exact hI.occ.mhOcc i hi u _ hib)
    (fun e rl _ _ => hbits e rl)
    (fun _ e rl hri => by rw [hbits e rl, hI.occ.pairZeroOcc e rl (hri.symm ▸ hi), hri])
    (fun e rl _ _ m => congrFun (hoc e m) rl)
    (fun _ e rl hri u sl hib => by
      rw [hbits e rl, hI.occ.pairOcc e rl (hri.symm ▸ hi) u sl hib, hri]
      have hoc' : ∀ m, ((hm' e).mulSlots m).outCommitted = ((s.hm e).mulSlots m).outCommitted :=
        hoc e
      cases sl <;> simp [sMid, honPairOcc, p', hoc'])
    (fun e rl _ => hmrO e rl) (fun _ => hmrS)
    (fun _ u h1 h2 j hne => hsub.hmDeliv _ _ _ (hI.occ.inOwnerDeliv i hi u h1 h2 j hne))
    (fun _ u o h1 h2 hne => hsub.hmDeliv _ _ _ (hI.occ.inOtherDeliv i hi u o h1 h2 hne))
    (fun _ u u₁ u₂ h1 h2 j hne =>
      And.imp (hsub.hmDeliv _ _ _) (hsub.hmDeliv _ _ _) (hI.occ.andDeliv i hi u u₁ u₂ h1 h2 j hne))
    (fun _ u t h1 j hne =>
      And.imp (hsub.hmDeliv _ _ _) (hsub.hmDeliv _ _ _) (hI.occ.sacProdDeliv i hi u t h1 j hne))
    (fun _ => hopenSent) hlin (fun _ _ h => h)
  have hnpMid := NonPivotBits.of_updParty_same_vals hI (s' := sMid) { hsub with } (p' := p') rfl
    (fun _ _ _ => by rw [show sMid.mh = s.mh from hmh]) (fun e rl _ _ => hbits e rl) rfl
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨hssMid, hbudMid⟩ := syncSac_and_budget_of_updParty (s' := sMid) (sF' := sF') hI
    { hsub with } (p' := p') rfl
    (fun _ _ _ _ h => by dsimp only [sMid]; rwa [hmh])
    (fun e rl hrC _ _ h => by dsimp only [sMid]; rwa [hhmOp e rl hrC])
    (fun _ => rfl) (fun _ => rfl)
    (hI.ss.sacCoinComInv_of_updParty (s' := sMid) { hsub with } (p' := p') rfl fun _ => rfl)
    (fun _ _ _ h => h)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hpD hpV
  exact ⟨hsub, ⟨hideal, hmh.symm ▸ hI.mh, hhmS, hpwf, { hoccMid with }, { hnpMid with },
    { hssMid with }⟩, hbudMid⟩

private theorem open_snap_st {s' : AuthGMWSimState n} {sF' : AuthGMWState n}
    {ω₁ ω₂ : Coins n κ c} (hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω₁ ω₂)
    (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C) {p' pR : AuthGMWPartyState n}
    (os' sn' : ℕ × Fin n → Bool) {or' : Fin n × ℕ × Fin n → Bool}
    (hp' : p' = { s.st.party i with openStarted := os', openSent := sn' })
    (hst : s'.st = { s.st.updParty i p' with pub := { s.st.pub with openReady := or' } })
    (hpR : pR = { mkRealParty κ c C (pivot C hH) s sF ω₁ i with
      openStarted := os', openSent := sn' })
    (hwrF : sF'.wires = sF.wires) (hivF : sF'.inputVal = sF.inputVal)
    (hwcF : sF'.wireCmd = sF.wireCmd)
    (hovF : ∀ u r' k, k ∉ C → sF'.openVote u r' k = sF.openVote u r' k)
    (hopF : ∀ u k, k ∉ C → sF'.opened u k = sF.opened u k) :
    { (mkRealSnap κ c C (pivot C hH) s sF ω₁).st.updParty i pR with
      pub := { s.st.pub with openReady := or' } } =
      (mkRealSnap κ c C (pivot C hH) s' sF' ω₂).st := by
  subst hp' hpR
  have hpj : ∀ {α : Type} (f : AuthGMWPartyState n → α),
      f { s.st.party i with openStarted := os', openSent := sn' } = f (s.st.party i) →
      ∀ j, f (s'.st.party j) = f (s.st.party j) := fun f hf => by
    rw [hst]
    exact updParty_proj s.st i _ f hf
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := hS.pivot_vals_eq hI (hpj _ rfl _) (hpj _ rfl _)
    (fun u h => (congrFun (hpj _ rfl _) u).trans (hI.pwf0.not_ready_of_not_sc h)) (hpj _ rfl _)
    (fun u t h => (congrFun (hpj _ rfl _) (u, t)).trans (hI.pwf0.not_sacDOpen_of_not_ss h))
    (hpj _ rfl _) (hpj _ rfl _)
    (fun u t h => (congrFun (hpj _ rfl _) (u, t)).trans (hI.pwf0.not_sacCoinOpen_of_not_cc h))
    (hpj _ rfl _)
  refine AuthGMWHybridState.ext (funext fun k => ?_) (by
    dsimp only [mkRealSnap]
    rw [hst])
  by_cases hkC : k ∈ C
  · simp [mkRealSnap, mkRealParty, hkC, updParty_of_ne _ (fun h : k = i => hi (h ▸ hkC))]
  · have hovK := funext fun wr : ℕ × Fin n => hovF wr.1 wr.2 k hkC
    have hopK (u : ℕ) : (if sF'.opened u k then sF'.wires u else none) =
        if sF.opened u k then sF.wires u else none := by simp [hopF u k hkC, hwrF]
    rcases eq_or_ne k (pivot C hH) with rfl | hk0
    · rcases eq_or_ne (pivot C hH) i with h0i | h0i
      · subst h0i
        simp [mkRealSnap, hst, updParty_self, mkRealParty, hkC, hwcF, hivF, hovK, hopK,
          v1, v2, v3, v4, v5, v6, v7]
      · simp [mkRealSnap, hst, updParty_of_ne _ h0i, mkRealParty, hkC, hwcF, hivF, hovK, hopK,
          v1, v2, v3, v4, v5, v6, v7]
    · rcases eq_or_ne k i with rfl | hki
      · simp [mkRealSnap, hst, updParty_self, mkRealParty, hkC, hk0, hwcF, hivF, hovK, hopK]
      · simp [mkRealSnap, hst, updParty_of_ne _ hki, mkRealParty, hkC, hk0, hwcF, hivF, hovK, hopK]

/-! ### `startOpen` -/

private abbrev startOpenHM (κ : ℕ) (i r : Fin n) (w : ℕ) (hm : PairMap n) : PairMap n :=
  if hir : i = r then
    applyPairPeers i (fun role j =>
      let rRole := pairRoleOf r j
      hmStep role (.reqMul (mpGMWMulId κ w (.pad rRole)) (mpGMWSpecPad κ w rRole))) hm
  else
    let rRole := pairRoleOf r i
    updPair i r hir (fun role =>
      hmStep role (.reqMul (mpGMWMulId κ w (.pad rRole)) (mpGMWSpecPad κ w rRole))) hm

private theorem reqMul_pad_req_eq (hI : Inv κ c C hH s sF) {e : Fin (pairCount n)}
    {role : Fin 2} {i : Fin n} (hi : i ∉ C) (hri : edgeParty e role = i)
    {w : ℕ} (hw : w < c) (rRole : Fin 2)
    (hnos : (s.st.party i).openStarted
      (w, if rRole = role then i else edgeParty e (1 - role)) = false) :
    let mId := mpGMWMulId κ w (.pad rRole)
    let sp := mpGMWSpecPad κ w rRole
    hmStep role (.reqMul mId sp) (s.hm e) =
      (s.hm e).setMul mId { (s.hm e).mulSlots mId with
        req := Function.update ((s.hm e).mulSlots mId).req role (some sp) } := by
  refine congrArg Prod.snd (HComMulState.stepInput_reqMul_eq ?_ ?_ ?_)
  · rw [hI.hm.edgeCap e]
    exact mpGMWMulId_lt hw trivial
  · rw [hI.hm.edgeCap e]
    exact mpGMWSpecPad_inBounds hw rRole
  · rw [hI.occ.mulReq e role (hri.symm ▸ hi) w (.pad rRole) trivial, hri]
    simp [honMulReq, hnos]

private theorem startOpen_pad_req (hI : Inv κ c C hH s sF) {i r : Fin n} (hi : i ∉ C)
    {w : ℕ} (hw : w < c) (hnos : (s.st.party i).openStarted (w, r) = false)
    {e : Fin (pairCount n)} {rl : Fin 2} (hri : edgeParty e rl = i)
    (rRole : Fin 2) (htgt : (if rRole = rl then i else edgeParty e (1 - rl)) = r)
    (u : ℕ) (mid : AuthGMWMulId) (hib : mid.inBounds κ) :
    ((hmStep rl (.reqMul (mpGMWMulId κ w (.pad rRole)) (mpGMWSpecPad κ w rRole))
        (s.hm e)).mulSlots (mpGMWMulId κ u mid)).req rl =
      honMulReq κ i (edgeParty e (1 - rl)) rl
        { s.st.party i with
          openStarted := Function.update (s.st.party i).openStarted (w, r) true } u mid := by
  rw [reqMul_pad_req_eq hI hi hri hw rRole (by rwa [htgt])]
  have hold := hI.occ.mulReq e rl (hri.symm ▸ hi) u mid hib
  rw [hri] at hold
  have hpe : i ≠ edgeParty e (1 - rl) := hri ▸ edgeParty_ne_other e rl
  by_cases he : u = w ∧ mid = .pad rRole
  · rcases he with ⟨rfl, rfl⟩
    simp [HComMulState.setMul, honMulReq, htgt]
  · have hne : mpGMWMulId κ u mid ≠ mpGMWMulId κ w (.pad rRole) :=
      mpGMWMulId_ne_of hib trivial (not_and_or.mp he)
    simp only [HComMulState.setMul, Function.update_of_ne hne, hold]
    cases mid with
    | pad rr =>
      have hpair : (u, if rr = rl then i else edgeParty e (1 - rl)) ≠ (w, r) := by
        intro hp
        rcases Prod.mk.inj hp with ⟨rfl, hq⟩
        refine he ⟨rfl, congrArg AuthGMWMulId.pad ?_⟩
        fin_cases rl <;> fin_cases rr <;> fin_cases rRole <;> simp_all
      simp [honMulReq, Function.update_of_ne hpair]
    | input | ab | ba | sacAY _ | sacYA _ => rfl

private theorem startOpen_hm_props (hI : Inv κ c C hH s sF) {i r : Fin n} (hi : i ∉ C)
    {w : ℕ} (hw : w < c) (hnos : (s.st.party i).openStarted (w, r) = false) :
    let p' := { s.st.party i with
      openStarted := Function.update (s.st.party i).openStarted (w, r) true }
    let hm' := startOpenHM κ i r w s.hm
    HMSound κ c C (pivot C hH) hm' ∧
    (∀ e, HMEdgeMono (s.hm e) (hm' e)) ∧
    (∀ e, (hm' e).hcomAnd = (s.hm e).hcomAnd) ∧
    (∀ e m, ((hm' e).mulSlots m).outCommitted = ((s.hm e).mulSlots m).outCommitted) ∧
    (∀ e rl, edgeParty e rl ≠ i → ∀ m,
      ((hm' e).mulSlots m).req rl = ((s.hm e).mulSlots m).req rl) ∧
    (∀ e rl, edgeParty e rl = i → ∀ u mid, mid.inBounds κ →
      ((hm' e).mulSlots (mpGMWMulId κ u mid)).req rl =
        honMulReq κ i (edgeParty e (1 - rl)) rl p' u mid) := by
  have hreqOther : ∀ (hs : HComMulState) (role rl : Fin 2) (mId : ℕ) (sp : MulSpec) (m : ℕ),
      rl ≠ role → ((hmStep role (.reqMul mId sp) hs).mulSlots m).req rl = (hs.mulSlots m).req rl :=
    fun hs role rl mId sp m hne => by
      dsimp only [hmStep, HComMulState.stepInput]
      split_ifs
      · by_cases hm : m = mId <;> simp [HComMulState.setMul, hm, hne]
      · rfl
  dsimp only [startOpenHM]
  rcases eq_or_ne i r with rfl | hir
  · simp only [↓reduceDIte]
    refine ⟨hI.hm.applyPairPeers i _ fun _ rl _ hE => hE.reqMul rl _ _,
      hmEdgeMono_applyPairPeers i _ s.hm fun rl _ hs => HMEdgeMono.reqMul hs rl _ _,
      fun e => by
        rcases applyPairPeers_cases i _ s.hm e with ⟨_, _, he⟩ | ⟨_, he⟩
        · rw [he, hmReqMul_hcomAnd]
        · rw [he],
      fun e m => by
        rcases applyPairPeers_cases i _ s.hm e with ⟨_, _, he⟩ | ⟨_, he⟩
        · rw [he, (hmReqMul_mulMeta _ _ _ _ m).2.1]
        · rw [he],
      fun e rl hrl m => ?_, fun e rl hri u mid hib => ?_⟩
    · rcases applyPairPeers_cases i _ s.hm e with ⟨role, hrole, he⟩ | ⟨_, he⟩
      · exact he ▸ hreqOther _ role rl _ _ m fun h => hrl (h ▸ hrole)
      · rw [he]
    · rw [applyPairPeers_of_edgeParty hri]
      obtain ⟨_, _, hrp⟩ := findPair_edgeParty hri
      exact startOpen_pad_req hI hi hw hnos hri (pairRoleOf i (edgeParty e (1 - rl)))
        (by simp [hrp]) u mid hib
  · simp only [dite_eq_right hir]
    refine ⟨hI.hm.update (findPair i r hir)
        ((hmSound_iff_edge.mp hI.hm (findPair i r hir)).reqMul (pairRoleOf i r) _ _),
      hmEdgeMono_updPair hir _ s.hm fun rl hs => HMEdgeMono.reqMul hs rl _ _,
      fun e => by by_cases he : e = findPair i r hir <;> simp [updPair, he, hmReqMul_hcomAnd],
      fun e m => by
        by_cases he : e = findPair i r hir <;> simp [updPair, he, (hmReqMul_mulMeta _ _ _ _ m).2.1],
      fun e rl hrl m => ?_, fun e rl hri u mid hib => ?_⟩
    · rcases eq_or_ne e (findPair i r hir) with rfl | he
      · simpa [updPair] using
          hreqOther _ (pairRoleOf i r) rl _ _ m fun h => hrl (h ▸ edgeParty_findPair_self hir)
      · simp [updPair, he]
    · rcases eq_or_ne e (findPair i r hir) with rfl | he
      · obtain rfl : rl = pairRoleOf i r :=
          edgeParty_inj _ (hri.trans (edgeParty_findPair_self hir).symm)
        simp only [updPair, Function.update_self]
        refine startOpen_pad_req hI hi hw hnos hri (pairRoleOf r i) ?_ u mid hib
        rw [pairRoleOf_comm hir, ite_eq_right (fin2_one_sub_ne _), edgeParty_findPair_other hir]
      · simp only [updPair, Function.update_of_ne he]
        rw [hI.occ.mulReq e rl (hri.symm ▸ hi) u mid hib, hri]
        cases mid with
        | pad rr =>
          have hpair : (u, if rr = rl then i else edgeParty e (1 - rl)) ≠ (w, r) := fun hp => by
            have hq := (Prod.mk.inj hp).2
            by_cases h : rr = rl
            · exact hir (by simpa [h] using hq)
            · obtain ⟨_, hfp, _⟩ := findPair_edgeParty hri
              simp only [h, ↓reduceIte] at hq
              exact he (by simpa only [hq] using hfp.symm)
          simp [honMulReq, Function.update_of_ne hpair]
        | input | ab | ba | sacAY _ | sacYA _ => rfl

private theorem startOpen_ideal (hI : Inv κ c C hH s sF) {i r : Fin n} (hi : i ∉ C)
    {w : ℕ} (hm' : PairMap n) (hov : sF.openVote w r i = true) :
    let p' := { s.st.party i with
      openStarted := Function.update (s.st.party i).openStarted (w, r) true }
    let s' := { s with st := authGMWUpdOpenReady (s.st.updParty i p') i w r, hm := hm' }
    IdealWF c C s' sF := by
  intro p' s'
  have hpj : ∀ {α : Type} (f : AuthGMWPartyState n → α), f p' = f (s.st.party i) →
      ∀ j, f (s'.st.party j) = f (s.st.party j) := updParty_proj s.st i p'
  exact { hI.ideal with
    readyEq := fun j hj u => (congrFun (hpj (·.ready) rfl j) u).trans (hI.ideal.readyEq j hj u)
    abortedEq := fun j hj => (hpj (·.aborted) rfl j).trans (hI.ideal.abortedEq j hj)
    openedEq := fun j hj u =>
      (congrArg Option.isSome (congrFun (hpj (·.opened) rfl j) u)).trans (hI.ideal.openedEq j hj u)
    wireCmdStarted := fun j hj u h => by
      rw [hpj (·.wireCmd) rfl j]
      exact hI.ideal.wireCmdStarted j hj u (by rwa [← hpj (·.started) rfl j])
    wireCmdNotStarted := fun j hj u h => by
      rw [hpj (·.wireCmd) rfl j]
      exact hI.ideal.wireCmdNotStarted j hj u (by rwa [← hpj (·.started) rfl j])
    openStartedVote := fun j hj u r' h => by
      rcases eq_or_ne j i with rfl | hji
      · by_cases he : (u, r') = (w, r)
        · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
          exact hov
        · exact hI.ideal.openStartedVote j hj u r' (by
            simpa [s', authGMWUpdOpenReady, p', updParty_self, he] using h)
      · exact hI.ideal.openStartedVote j hj u r' (by
          simpa [s', authGMWUpdOpenReady, p', updParty_of_ne _ hji] using h)
    openReadyStarted := fun j hj u r' => by
      dsimp only [s', authGMWUpdOpenReady, AuthGMWHybridState.updParty]
      rcases eq_or_ne j i with rfl | hji
      · by_cases he : (u, r') = (w, r)
        · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
          simp [p']
        · have hne : (j, u, r') ≠ (j, w, r) := fun h => he (by cases h; rfl)
          simp [p', he, hne, hI.ideal.openReadyStarted j hj u r']
      · have hne : (j, u, r') ≠ (i, w, r) := fun h => hji (Prod.mk.inj h).1
        simp [hji, hne, hI.ideal.openReadyStarted j hj u r'] }

private theorem startOpen_inv (hI : Inv κ c C hH s sF) {i r : Fin n} (hi : i ∉ C)
    {w : ℕ} (hw : w < c) (hrd : (s.st.party i).ready w = true)
    (hnos : (s.st.party i).openStarted (w, r) = false) (hov : sF.openVote w r i = true) :
    let p' := { s.st.party i with
      openStarted := Function.update (s.st.party i).openStarted (w, r) true }
    let s' := { s with
      st := authGMWUpdOpenReady (s.st.updParty i p') i w r, hm := startOpenHM κ i r w s.hm }
    SubMono s s' ∧ Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  intro p' s'
  let sMid : AuthGMWSimState n :=
    { s with st := s.st.updParty i p', hm := startOpenHM κ i r w s.hm }
  obtain ⟨hhmS, hmono, hhca, hoc, hmrO, hmrS⟩ := startOpen_hm_props hI hi hw hnos
  have hsub : SubMono s s' := SubMono.of_edge (fun _ _ _ h => h) hmono
  have hp := hI.pwf i hi
  have hpwf' : PartyWF κ c i p' :=
    { hp with
      openStartedWF := fun u r' h => by
        by_cases he : (u, r') = (w, r)
        · exact (Prod.mk.inj he).1 ▸ hrd
        · exact hp.openStartedWF u r' (by simpa [p', he] using h)
      openSentWF := fun u r' h => by
        obtain ⟨h1, h2⟩ := hp.openSentWF u r' h
        exact ⟨by by_cases he : (u, r') = (w, r) <;> simp [p', he, h1], h2⟩ }
  exact open_inv_of_updParty hI hi hsub rfl rfl rfl rfl
    (startOpen_ideal hI hi (startOpenHM κ i r w s.hm) hov) hhmS hpwf'
    (fun e _ => by rw [hhca e]) hoc (fun e _ _ => by rw [hhca e]) hmrO hmrS
    (fun u r' hne h1 => hsub.hmDeliv _ _ _ (hI.occ.openSentDeliv i hi u r' hne h1))
    (fun e rl hrl u rr d' hd' => hI.occ.linOpenInv_of_same (s' := sMid) rfl
      (fun _ => rfl) rfl (fun e _ _ _ _ => by rw [hhca e]) e rl hrl u rr d' hd')

private theorem startOpen_guard_mkReal (ω : Coins n κ c) {i r : Fin n} (hi : i ∉ C) (w : ℕ) :
    (decide (w < c) && !(mkRealParty κ c C (pivot C hH) s sF ω i).aborted &&
      (mkRealParty κ c C (pivot C hH) s sF ω i).ready w &&
      (mkRealParty κ c C (pivot C hH) s sF ω i).zeroCommitted &&
      (mkRealParty κ c C (pivot C hH) s sF ω i).openVote (w, r) &&
      !(mkRealParty κ c C (pivot C hH) s sF ω i).openStarted (w, r)) =
    (decide (w < c) && !(s.st.party i).aborted && (s.st.party i).ready w &&
      (s.st.party i).zeroCommitted && sF.openVote w r i &&
      !(s.st.party i).openStarted (w, r)) := by
  have hf := mkRealParty_flags κ c (pivot C hH) s sF ω hi
  rw [hf.aborted, hf.ready, hf.zeroCommitted, hf.openVote, hf.openStarted]

private theorem startOpen_corrupt (hI : Inv κ (cap κ) C hH s sF) {i : Fin n} (hi : i ∈ C)
    (w : ℕ) (r : Fin n) :
    StepOK cap κ C hH (.inr (.inr (.outer (.startOpen i w r)))) s sF := by
  by_cases hg : (decide (w < cap κ) && !s.st.pub.openReady (i, w, r)) = true
  · let s' : AuthGMWSimState n := { s with st := authGMWUpdOpenReady s.st i w r }
    have hsub : SubMono s s' := SubMono.of_eq rfl rfl
    have hideal : IdealWF (cap κ) C s' sF :=
      { hI.ideal with
        openReadyStarted := fun j hj u r' => by
          have hne : (j, u, r') ≠ (i, w, r) := fun h => hj ((Prod.mk.inj h).1 ▸ hi)
          simp [s', authGMWUpdOpenReady, Function.update_of_ne hne,
            hI.ideal.openReadyStarted j hj u r'] }
    have hInv' : Inv κ (cap κ) C hH s' sF :=
      ⟨hideal, hI.mh, hI.hm, hI.pwf, { hI.occ with }, { hI.np with }, { hI.ss with }⟩
    refine step_net_det (s' := s') (sF' := sF) (rep := .ack) (fun ω => ?_)
      (by simp only [simNet, simOpen, hi, ↓reduceIte, hg, simRun_map_pure, s']) hInv' le_rfl
    have hS : PivotStable κ (cap κ) C (pivot C hH) s s' sF sF ω ω :=
      { PivotStable.of_same_pivot hI (.refl s) rfl rfl rfl rfl
          (fun _ _ h => h) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) ω with sub := hsub }
    dsimp only [realNetStep, realOpenStep, mkRealSnap]
    rw [ite_eq_left hi, ite_eq_left hg]
    exact congrArg (fun x => PMF.pure (AuthGMWNetR.ack, x)) (RealSnap.ext
      (AuthGMWHybridState.ext (hS.mkRealParty_eq_of_eq hI rfl).symm rfl)
      (hS.mkRealMH_eq_of_eq hI rfl).symm (hS.mkRealHM_eq_of_eq hI rfl).symm)
  · refine step_net_noop hI (rep := .ack) (fun ω => ?_)
      (by simp only [simNet, simOpen, hi, ↓reduceIte, ite_eq_right hg, simRun_map_pure])
    dsimp only [realNetStep, realOpenStep, mkRealSnap]
    rw [ite_eq_left hi, ite_eq_right hg]

/-- Single-step simulation for `.startOpen i w r`. -/
theorem step_startOpen (hI : Inv κ (cap κ) C hH s sF) (i : Fin n) (w : ℕ) (r : Fin n) :
    StepOK cap κ C hH (.inr (.inr (.outer (.startOpen i w r)))) s sF := by
  by_cases hi : i ∈ C
  · exact startOpen_corrupt hI hi w r
  · by_cases hg : (decide (w < cap κ) && !(s.st.party i).aborted && (s.st.party i).ready w &&
        (s.st.party i).zeroCommitted && !(s.st.party i).openStarted (w, r)) = true
    · obtain ⟨⟨⟨⟨hw, hab⟩, hrd⟩, hzc⟩, hnos⟩ := by
        simpa only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] using hg
      have hbq : sF.onBackdoor (.queryOpen w r) =
          (.openStatus (fun k => sF.openVote w r k) (sF.opened w r) sF.aborted, sF) := by
        simp [AuthGMWState.onBackdoor, hI.ideal.capF, hw]
      cases hov : sF.openVote w r i
      · exact step_net_noop hI (rep := .ack)
          (fun ω => by simp [realNetStep, realOpenStep, hi, mkRealSnap,
            startOpen_guard_mkReal (hH := hH) ω hi, hov])
          (by simp only [simNet, simOpen, hi, ↓reduceIte, hg, simRun_map, simRun_bind, simRun_back,
            hbq, PMF.pure_bind, openVote, hov, Bool.false_eq_true, simRun_pure, PMF.pure_map])
      · obtain ⟨hsub, hInv', hbud⟩ := startOpen_inv hI hi hw hrd hnos hov
        let p' := { s.st.party i with
          openStarted := Function.update (s.st.party i).openStarted (w, r) true }
        let sMid := { s with st := s.st.updParty i p', hm := startOpenHM κ i r w s.hm }
        let s' := { sMid with st := authGMWUpdOpenReady sMid.st i w r }
        refine step_net_det (s' := s') (sF' := sF) (rep := .ack) (fun ω => ?_)
          (by simp only [simNet, simOpen, hi, ↓reduceIte, hg, simRun_map, simRun_bind, simRun_back,
            hbq, PMF.pure_bind, openVote, hov, simRun_pure, PMF.pure_map, s', sMid, p']) hInv' hbud
        have hS : PivotStable κ (cap κ) C (pivot C hH) s s' sF sF ω ω :=
          { PivotStable.of_updParty_no_reveal (ω := ω) (ω' := ω) hI (s' := sMid) { hsub with }
              (p' := p') rfl rfl rfl (fun _ _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
              (fun _ => rfl) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
              (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl)
              (fun _ => rfl) (fun _ _ h => h) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
              (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) with sub := hsub }
        dsimp only [realNetStep, realOpenStep, mkRealSnap]
        rw [ite_eq_right hi, ite_eq_left ((startOpen_guard_mkReal (hH := hH) ω hi w).trans
          (by simp [hw, hab, hrd, hzc, hov, hnos]))]
        have hf := mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hi
        refine congrArg (fun x => PMF.pure (AuthGMWNetR.ack, x)) (RealSnap.ext
          (open_snap_st hS hI hi _ _ rfl rfl (by simp [hf.openStarted, hf.openSent])
            rfl rfl rfl (fun _ _ _ _ => rfl) (fun _ _ _ => rfl))
          (hS.mkRealMH_eq_of_eq hI rfl).symm ?_)
        dsimp only
        by_cases hir : i = r
        · rw [dite_eq_left hir]
          refine (hS.mkRealHM_applyPairPeers hI (gS := fun role j =>
            hmStep role (.reqMul (mpGMWMulId κ w (.pad (pairRoleOf r j)))
              (mpGMWSpecPad κ w (pairRoleOf r j)))) (dite_eq_left hir) fun e _ _ => ?_).symm
          rw [liftEdge_reqMul _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ _ =>
            (hmSound_iff_edge.mp hI.hm e).shares_none_of_req_none), hS.liftEdge_base hI e]
        · rw [dite_eq_right hir]
          refine (hS.mkRealHM_updPair hI hir (gS := fun role =>
            hmStep role (.reqMul (mpGMWMulId κ w (.pad (pairRoleOf r i)))
              (mpGMWSpecPad κ w (pairRoleOf r i)))) (dite_eq_right hir) ?_).symm
          rw [liftEdge_reqMul _ _ _ _ _ _ _ _ _ _ _ _
            (fun _ _ _ => (hmSound_iff_edge.mp hI.hm _).shares_none_of_req_none),
            hS.liftEdge_base hI _]
    · refine step_net_noop hI (rep := .ack) (fun ω => ?_)
        (by simp only [simNet, simOpen, hi, ↓reduceIte, ite_eq_right hg, simRun_map_pure])
      dsimp only [realNetStep, realOpenStep, mkRealSnap]
      rw [ite_eq_right hi, ite_eq_right fun h => hg (by
        rw [startOpen_guard_mkReal (hH := hH) ω hi w] at h
        simp_all)]

/-! ### `sendOpen` -/

private theorem sendOpen_inv (hI : Inv κ c C hH s sF) {sender r : Fin n} (hs : sender ∉ C)
    (hne : sender ≠ r) {w : ℕ} {d : Bool} {pO' : ℕ × Fin n → Bool} {sF' : AuthGMWState n}
    (hos : (s.st.party sender).openStarted (w, r) = true)
    (hns : (s.st.party sender).openSent (w, r) = false)
    (hdel : ((s.hm (findPair sender r hne)).mulSlots
      (mpGMWMulId κ w (.pad (pairRoleOf r sender)))).delivered (pairRoleOf sender r) = true)
    (hideal : IdealWF c C { simSendOpenBody κ sender r hne w d s with pivotOpenD := pO' } sF')
    (hopenOk : sender ≠ pivot C hH →
      ((s.hm (findPair sender r hne)).hcomAnd.hcom.bank (pairRoleOf sender r)).allCommitted
        (mpGMWPairLinOpen κ w (pairRoleOf r sender)) = true ∧
      d = xorBits ((s.hm (findPair sender r hne)).hcomAnd.hcom.bank (pairRoleOf sender r)).bits
        (mpGMWPairLinOpen κ w (pairRoleOf r sender)))
    (hpO_ne : ∀ wr, (sender ≠ pivot C hH ∨ wr ≠ (w, r)) → pO' wr = s.pivotOpenD wr)
    (hpO_eq : sender = pivot C hH → r ∉ C → pO' (w, r) = d) :
    let s' := { simSendOpenBody κ sender r hne w d s with pivotOpenD := pO' }
    SubMono s s' ∧ Inv κ c C hH s' sF' ∧
      totalBudget κ c C (pivot C hH) (s', sF') ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  intro s'
  let p' := { s.st.party sender with
    openSent := Function.update (s.st.party sender).openSent (w, r) true }
  have hbits : ∀ e rl, ((s'.hm e).hcomAnd.hcom.bank rl).bits =
      ((s.hm e).hcomAnd.hcom.bank rl).bits := fun e rl => by
    by_cases he : e = findPair sender r hne <;>
      simp [s', simSendOpenBody, updPair, he, hmSetOpened_bits]
  have hmul : ∀ e, (s'.hm e).mulSlots = (s.hm e).mulSlots := fun e => by
    by_cases he : e = findPair sender r hne <;> simp [s', simSendOpenBody, updPair, he, hmSetOpened]
  have hsub : SubMono s s' := SubMono.of_edge (fun _ _ _ h => h)
    (hmEdgeMono_updPair hne _ s.hm fun rl hs' => HMEdgeMono.setOpened hs' rl _ _)
  have hhmS : HMSound κ c C (pivot C hH) s'.hm :=
    hI.hm.update (findPair sender r hne) ((hmSound_iff_edge.mp hI.hm _).setOpened
      (pairRoleOf sender r) _ d fun h => hopenOk (by rwa [edgeParty_findPair_self hne] at h))
  have hpwf' : PartyWF κ c sender p' := { hI.pwf sender hs with
    openSentWF := fun u r' h => by
      rcases eq_or_ne (u, r') (w, r) with he | he
      · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
        exact ⟨hos, hne⟩
      · exact (hI.pwf sender hs).openSentWF u r' (by simpa [p', he] using h) }
  refine open_inv_of_updParty hI hs hsub rfl rfl rfl rfl hideal hhmS hpwf' hbits
    (fun e _ => by rw [hmul e]) (fun e rl hrC => updPair_opened_of_ne hne
      (fun _ _ _ h => by rw [hmSetOpened_bank_of_ne _ h]) (fun h => hs (h ▸ hrC)))
    (fun e _ _ _ => by rw [hmul e]) (fun e rl hri u mid hib => by
      rw [hmul e, hI.occ.mulReq e rl (hri.symm ▸ hs) u mid hib, hri]
      cases mid <;> rfl)
    (fun u r' h h1 => by
      rw [hmul]
      rcases eq_or_ne (u, r') (w, r) with he | he
      · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
        exact hdel
      · exact hI.occ.openSentDeliv sender hs u r' h (by simpa [he] using h1))
    (fun e rl hrl u rr d' hd' => ?_)
  by_cases hnew : e = findPair sender r hne ∧ rl = pairRoleOf sender r ∧
      mpGMWPairLinOpen κ u rr = mpGMWPairLinOpen κ w (pairRoleOf r sender)
  · obtain ⟨rfl, rfl, hl⟩ := hnew
    obtain ⟨rfl, rfl⟩ := mpGMWPairLinOpen_inj hl
    have hdd : d = d' := Option.some.inj
      (by simpa [s', simSendOpenBody, updPair, hmSetOpened] using hd')
    exact ⟨pairRoleOf_comm hne, by simp [s', simSendOpenBody, edgeParty_findPair_self hne,
        edgeParty_findPair_other hne, updParty_self], fun h0 hrC => by
      simpa only [s', edgeParty_findPair_other hne, hdd] using
        (hpO_eq (edgeParty_findPair_self hne ▸ h0) (edgeParty_findPair_other hne ▸ hrC)).symm⟩
  · have hold : ((s.hm e).hcomAnd.hcom.bank rl).opened (mpGMWPairLinOpen κ u rr) = some d' := by
      rcases eq_or_ne e (findPair sender r hne) with rfl | he
      · rcases eq_or_ne rl (pairRoleOf sender r) with rfl | hr
        · have hl : mpGMWPairLinOpen κ u rr ≠ mpGMWPairLinOpen κ w (pairRoleOf r sender) :=
            fun h => hnew ⟨rfl, rfl, h⟩
          simpa [s', simSendOpenBody, updPair, hmSetOpened, hl] using hd'
        · simpa [s', simSendOpenBody, updPair, hmSetOpened_bank_of_ne _ hr] using hd'
      · simpa [s', simSendOpenBody, updPair, he] using hd'
    obtain ⟨h1, h2, h3⟩ := hI.occ.linOpenInv e rl hrl u rr d' hold
    refine ⟨h1, ?_, fun h0 hkC => (h3 h0 hkC).trans (hpO_ne _ ?_).symm⟩
    · rcases eq_or_ne (edgeParty e rl) sender with hsi | hsi
      · by_cases hpq : (u, edgeParty e (1 - rl)) = (w, r) <;>
          simp [s', simSendOpenBody, hsi, hpq, updParty_self, hsi ▸ h2]
      · simpa [s', simSendOpenBody, updParty_of_ne _ hsi] using h2
    · rcases eq_or_ne sender (pivot C hH) with rfl | hsi
      · exact .inr fun hpq => by simp [h0, (Prod.mk.inj hpq).1, (Prod.mk.inj hpq).2, hns] at h2
      · exact .inl hsi

private theorem sendOpen_real_openLin (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {sender r : Fin n} (hs : sender ∉ C) (hne : sender ≠ r) {w : ℕ} {shB padB : Bool}
    (hrd : (s.st.party sender).ready w = true)
    (hsh : (if sender = pivot C hH then realShare0 κ c C (pivot C hH) s sF ω w
      else (s.st.party sender).share w) = shB)
    (hpad : ((mkRealHMEdge κ c C (pivot C hH) s sF ω (findPair sender r hne)).hcomAnd.hcom.bank
      (pairRoleOf sender r)).bits (mpGMWPairSlot κ w (.pad (pairRoleOf r sender))) = some padB) :
    hmStep (pairRoleOf sender r) (.openLin (mpGMWPairLinOpen κ w (pairRoleOf r sender)))
        (mkRealHMEdge κ c C (pivot C hH) s sF ω (findPair sender r hne)) =
      hmSetOpened (mkRealHMEdge κ c C (pivot C hH) s sF ω (findPair sender r hne))
        (pairRoleOf sender r) (mpGMWPairLinOpen κ w (pairRoleOf r sender)) (shB ^^ padB) := by
  have hsc := (hI.pwf sender hs).readyShareCom w hrd
  have hsb := hI.mkRealHM_share_bit ω hs (edgeParty_findPair_self hne) hsc
  rw [hsh] at hsb
  exact hmOpenLin_eq
    (by simp [HComState.allCommitted, mpGMWPairLinOpen, hsb, hpad])
    (by simp [xorBits, mpGMWPairLinOpen, hsb, hpad])

private theorem mkRealHM_pivot_pad_bit (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {r : Fin n} (hne : pivot C hH ≠ r) {w : ℕ}
    (hdel : ((s.hm (findPair (pivot C hH) r hne)).mulSlots
      (mpGMWMulId κ w (.pad (pairRoleOf r (pivot C hH))))).delivered
      (pairRoleOf (pivot C hH) r) = true) :
    ((mkRealHMEdge κ c C (pivot C hH) s sF ω (findPair (pivot C hH) r hne)).hcomAnd.hcom.bank
      (pairRoleOf (pivot C hH) r)).bits
      (mpGMWPairSlot κ w (.pad (pairRoleOf r (pivot C hH)))) =
      some (realMulShare0 κ c C (pivot C hH) s sF ω hne
        (mpGMWMulId κ w (.pad (pairRoleOf r (pivot C hH))))) := by
  have hh0 : pivot C hH ∉ C := pivot_notMem hH
  obtain ⟨_, _, _, _, hbits⟩ := hI.deliv_outBit (by rwa [edgeParty_findPair_self hne])
    (mid := .pad (pairRoleOf r (pivot C hH))) trivial hdel
  have hb := mkRealHM_hon_bit κ c C (pivot C hH) s sF ω
    (by rwa [edgeParty_findPair_self hne]) (hbits (pairRoleOf (pivot C hH) r))
  rw [edgeParty_findPair_self hne, ite_eq_left rfl, realPairBit0_mulOut _ _ _ _ _ _ _ _ _ w
    (mid := .pad (pairRoleOf r (pivot C hH))) trivial] at hb
  simpa only [mulIdOutSlot, realMulShare0] using hb

private theorem sendOpen_guard_mkReal (ω : Coins n κ c) {sender r : Fin n} (hs : sender ∉ C)
    (w : ℕ) :
    (decide (w < c) && !(mkRealParty κ c C (pivot C hH) s sF ω sender).aborted &&
      (mkRealParty κ c C (pivot C hH) s sF ω sender).openStarted (w, r) &&
      !(mkRealParty κ c C (pivot C hH) s sF ω sender).openSent (w, r) &&
      authGMWAllOpenStarted s.st.pub w r) =
    (decide (w < c) && !(s.st.party sender).aborted &&
      (s.st.party sender).openStarted (w, r) && !(s.st.party sender).openSent (w, r) &&
      authGMWAllOpenStarted s.st.pub w r) := by
  have hf := mkRealParty_flags κ c (pivot C hH) s sF ω hs
  rw [hf.aborted, hf.openStarted, hf.openSent]

private theorem sendOpen_snap (hI : Inv κ c C hH s sF)
    {sender r : Fin n} (hs : sender ∉ C) (hne : sender ≠ r)
    {w : ℕ} {pad padB d : Bool} {pO' : ℕ × Fin n → Bool}
    {sF' : AuthGMWState n} {ω₁ ω₂ : Coins n κ c}
    (hg : (decide (w < c) && !(s.st.party sender).aborted &&
      (s.st.party sender).openStarted (w, r) && !(s.st.party sender).openSent (w, r) &&
      authGMWAllOpenStarted s.st.pub w r) = true)
    (hrd : (s.st.party sender).ready w = true)
    (hpad : authGMWExtractMulShare (pairReply s.hm sender r hne
      (.queryMul (mpGMWMulId κ w (.pad (pairRoleOf r sender))))) = some pad)
    (hsub : SubMono s { simSendOpenBody κ sender r hne w d s with pivotOpenD := pO' })
    (hwrF : sF'.wires = sF.wires) (hivF : sF'.inputVal = sF.inputVal)
    (hwcF : sF'.wireCmd = sF.wireCmd)
    (hovF : ∀ u r' k, k ∉ C → sF'.openVote u r' k = sF.openVote u r' k)
    (hopF : ∀ u k, k ∉ C → sF'.opened u k = sF.opened u k)
    (hω : ∀ k : CoinKey n κ c, (∀ wi ri, k ≠ .openPad wi ri) → ω₂ k = ω₁ k)
    (hpadEq : ∀ u h, h ∉ C →
      realPad0 κ c (pivot C hH)
        { simSendOpenBody κ sender r hne w d s with pivotOpenD := pO' } sF' ω₂ u h =
      realPad0 κ c (pivot C hH) s sF ω₁ u h)
    (hpbR : ((mkRealHMEdge κ c C (pivot C hH) s sF ω₁
        (findPair sender r hne)).hcomAnd.hcom.bank (pairRoleOf sender r)).bits
        (mpGMWPairSlot κ w (.pad (pairRoleOf r sender))) = some padB)
    (hdEq : ((if sender = pivot C hH then realReadyShare0 κ (pivot C hH) s sF w
      else (s.st.party sender).share w) ^^ padB) = d) :
    let s' := { simSendOpenBody κ sender r hne w d s with pivotOpenD := pO' }
    realNetStep κ c C (.sendOpen sender w r) (mkRealSnap κ c C (pivot C hH) s sF ω₁) =
      PMF.pure (.ack, mkRealSnap κ c C (pivot C hH) s' sF' ω₂) := by
  intro s'
  let p' := { s.st.party sender with
    openSent := Function.update (s.st.party sender).openSent (w, r) true }
  have hpj : ∀ {α : Type} (f : AuthGMWPartyState n → α), f p' = f (s.st.party sender) →
      ∀ j, f (s'.st.party j) = f (s.st.party j) := fun f hf => updParty_proj s.st sender p' f hf
  have hS : PivotStable κ c C (pivot C hH) s s' sF sF' ω₁ ω₂ :=
    { sub := hsub, wiresMono := fun _ _ h => hwrF.symm ▸ h, inVal0Mono := fun _ _ _ => by rw [hivF]
      inShiftEq := fun _ _ _ _ _ => by simp [inShift, hpj (·.wireCmd) rfl, hivF]
      wc0Mono := fun _ _ h => by rwa [hpj (·.wireCmd) rfl]
      started0Mono := fun _ h => by rwa [hpj (·.started) rfl]
      sc0Mono := fun _ h => by rwa [hpj (·.shareCommitted) rfl]
      ready0Mono := fun _ h => by rwa [hpj (·.ready) rfl]
      ready0Jump := fun _ h0 h1 => by simp [hpj (·.ready) rfl, h0] at h1
      sacProd0Mono := fun _ _ h => by simpa [hpj (·.sacProdCommitted) rfl] using h
      sacMaskEq := fun _ _ _ => by
        simp only [realSacMask0, realReadyShare0, hwrF, hpj (·.sacStarted) rfl,
          hpj (·.sacDOpened) rfl, hpj (·.wireCmd) rfl, hpj (·.sacCoinVal) rfl]
        split_ifs <;> first | rfl | exact hω (.sacMask _ _) fun _ _ => by simp
      padEq := fun u h hh _ _ => hpadEq u h hh
      sacCoinEq := fun _ _ _ => by
        simp only [realSacCoin0, hpj (·.sacCoinCommitted) rfl,
          hpj (·.sacCoinOpened) rfl, hpj (·.sacCoinBit) rfl]
        split_ifs <;> first | rfl | exact hω (.sacCoin _ _) fun _ _ => by simp
      syncMaskMatch := fun sk _ hloc => by
        simp only [realSyncMask0, hloc, hpj (·.syncMaskCommitted) rfl,
          show s'.st.pub = s.st.pub from rfl]
        split_ifs <;> try rfl
        cases s.st.pub.syncChallenge sk <;> cases s.st.pub.syncResponse sk <;>
          simp [hω (.syncMask _ _ _ _) fun _ _ => by simp] }
  dsimp only [realNetStep, realOpenStep, mkRealSnap]
  rw [dite_eq_left hne, ite_eq_right hs, ite_eq_left ((sendOpen_guard_mkReal ω₁ hs w).trans hg),
    extractMulShare_mkRealHM_of_some κ c C (pivot C hH) s sF ω₁ hne hpad]
  have hf := mkRealParty_flags κ c (pivot C hH) s sF ω₁ hs
  refine congrArg (fun x => PMF.pure (AuthGMWNetR.ack, x)) (RealSnap.ext
    (open_snap_st hS hI hs _ _ rfl rfl (by simp [hf.openStarted, hf.openSent])
      hwrF hivF hwcF hovF hopF) (hS.mkRealMH_eq_of_eq hI rfl).symm ?_)
  dsimp only
  refine (hS.mkRealHM_updPair hI hne (gS := fun role h =>
    hmSetOpened h role (mpGMWPairLinOpen κ w (pairRoleOf r sender)) d) rfl ?_).symm
  rw [liftEdge_setOpened, hS.liftEdge_base hI, ← hdEq]
  refine (sendOpen_real_openLin hI ω₁ hs hne hrd ?_ hpbR).symm
  rcases eq_or_ne sender (pivot C hH) with rfl | hs0 <;> simp [realShare0, *]

private theorem sendOpen_pivot_corrupt (hI : Inv κ (cap κ) C hH s sF)
    {w : ℕ} {r : Fin n} {pad : Bool} (hne : pivot C hH ≠ r) (hrC : r ∈ C)
    (hg : (decide (w < cap κ) && !(s.st.party (pivot C hH)).aborted &&
      (s.st.party (pivot C hH)).openStarted (w, r) && !(s.st.party (pivot C hH)).openSent (w, r) &&
      authGMWAllOpenStarted s.st.pub w r) = true)
    (hpad : authGMWExtractMulShare (pairReply s.hm (pivot C hH) r hne
      (.queryMul (mpGMWMulId κ w (.pad (pairRoleOf r (pivot C hH)))))) = some pad) :
    StepOK cap κ C hH (.inr (.inr (.outer (.sendOpen (pivot C hH) w r)))) s sF := by
  have hh0 : pivot C hH ∉ C := pivot_notMem hH
  obtain ⟨⟨⟨⟨hw, hab0⟩, hos⟩, hns⟩, hallOs⟩ := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] using hg
  have hrd0 := hI.pwf0.openStartedWF w r hos
  have habF : sF.aborted = false := (hI.ideal.abortedEq _ hh0).symm.trans hab0
  have hws : (sF.wires w).isSome = true := (hI.ideal.readyEq _ hh0 w).symm.trans hrd0
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hws
  have hvotes : ∀ h ∉ C, sF.openVote w r h = true := fun h hh => by
    have hk := (authGMWAllOpenStarted_eq_true_iff s.st.pub w r).mp hallOs h
    rw [hI.ideal.openReadyStarted h hh w r] at hk
    exact hI.ideal.openStartedVote h hh w r hk
  let sF' := deliverOpenIdeal C w r sF
  have hdelF := deliverOpen_after_corrupt hI hw habF hws hvotes
  have hqO : sF'.onInput r (.queryOpen w) = (some (.opened v), sF') := by
    simp [AuthGMWState.onInput, sF', hI.ideal.capF.symm ▸ hw, hv]
  let rRole := pairRoleOf r (pivot C hH)
  let sh0 := v ^^ xorPeers (pivot C hH) fun k => mhBit s.mh k (mpGMWMultiSlot n κ w .share)
  let rPad := pairMulShare s.hm r (pivot C hH) hne.symm (mpGMWMulId κ w (.pad rRole))
  let s' := simSendOpenBody κ (pivot C hH) r hne w (sh0 ^^ rPad) s
  obtain ⟨_, hdel, _, _, _⟩ := (extractMulShare_eq_some_iff hne).mp hpad
  have hopHon : ∀ u j, j ∉ C → sF'.opened u j = sF.opened u j := fun u j hj => by
    simp [sF', show j ≠ r from fun h => hj (h ▸ hrC)]
  have hideal : IdealWF (cap κ) C s' sF' := by
    let p' := { s.st.party (pivot C hH) with
      openSent := Function.update (s.st.party (pivot C hH)).openSent (w, r) true }
    dsimp only [s', simSendOpenBody]
    exact idealWF_after_deliverOpen hI hws
      (fun j _ => updParty_proj s.st (pivot C hH) p' AuthGMWPartyState.ready rfl j)
      (fun j _ => updParty_proj s.st (pivot C hH) p' AuthGMWPartyState.aborted rfl j)
      (fun j _ => updParty_proj s.st (pivot C hH) p' AuthGMWPartyState.started rfl j)
      (fun j _ => updParty_proj s.st (pivot C hH) p' AuthGMWPartyState.wireCmd rfl j)
      (fun j _ => updParty_proj s.st (pivot C hH) p' AuthGMWPartyState.openStarted rfl j) rfl
      (fun j hj u => by
        rw [updParty_proj s.st (pivot C hH) p' AuthGMWPartyState.opened rfl j, hopHon u j hj]
        exact hI.ideal.openedEq j hj u)
  obtain ⟨hsub, hInv', hbud⟩ := sendOpen_inv hI hh0 hne hos hns hdel (pO' := s.pivotOpenD)
    hideal (fun h => absurd rfl h) (fun _ _ => rfl) (fun _ h => absurd hrC h)
  refine step_net_det (s' := s') (sF' := sF') (rep := .ack) (fun ω => ?_) ?_ hInv' hbud
  · obtain ⟨_, uv, _, huv, _⟩ := hI.hm.delivSound _ _ _ hdel
    have hreq := hon_pad_req hI hh0 hne (w := w) (rRole := rRole)
      (by simpa [rRole, pairRoleOf_comm hne, fin2_one_sub_ne] using hos)
    have hpbR : ((mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω
        (findPair (pivot C hH) r hne)).hcomAnd.hcom.bank (pairRoleOf (pivot C hH) r)).bits
        (mpGMWPairSlot κ w (.pad rRole)) = some rPad := by
      rw [mkRealHM_pivot_pad_bit hI ω hne hdel,
        realMulShare0_zero_eq κ (cap κ) C (pivot C hH) s sF ω hne (mid := .pad rRole)
          trivial rfl rfl hreq huv (.inl hrC)]
    exact sendOpen_snap hI hh0 hne hg hrd0 hpad hsub rfl rfl rfl
      (fun _ _ _ hk => by simp [sF', hk]) hopHon (fun _ _ => rfl)
      (fun u h hh => by
        have hhr : (u, h) ≠ (w, r) := fun he => hh ((Prod.mk.inj he).2 ▸ hrC)
        simp [realPad0, realReadyShare0, simSendOpenBody, updParty_self,
          Function.update_of_ne hhr, sF'])
      hpbR (by simp [realReadyShare0, hv, sh0])
  · dsimp only [simNet, simOpen]
    rw [dite_eq_left hne, ite_eq_right hh0, ite_eq_left hg, hpad]
    dsimp only
    rw [isPivot_pivot hH, ite_eq_left rfl, ite_eq_left hrC, simRun_map, simRun_bind,
      simRun_forCorrupt, PMF.pure_bind, simRun_bind, simRun_back, hdelF, PMF.pure_bind,
      simRun_bind, simRun_party_mem cap hrC, hqO, PMF.pure_bind, simRun_pure, PMF.pure_map]

private theorem sendOpen_pivot_honest (hI : Inv κ (cap κ) C hH s sF)
    {w : ℕ} {r : Fin n} {pad : Bool} (hne : pivot C hH ≠ r) (hrC : r ∉ C)
    (hg : (decide (w < cap κ) && !(s.st.party (pivot C hH)).aborted &&
      (s.st.party (pivot C hH)).openStarted (w, r) && !(s.st.party (pivot C hH)).openSent (w, r) &&
      authGMWAllOpenStarted s.st.pub w r) = true)
    (hpad : authGMWExtractMulShare (pairReply s.hm (pivot C hH) r hne
      (.queryMul (mpGMWMulId κ w (.pad (pairRoleOf r (pivot C hH)))))) = some pad) :
    StepOK cap κ C hH (.inr (.inr (.outer (.sendOpen (pivot C hH) w r)))) s sF := by
  have hh0 : pivot C hH ∉ C := pivot_notMem hH
  have hg' := hg
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg'
  rcases hg' with ⟨⟨⟨⟨hw, _⟩, hos⟩, hns⟩, _⟩
  have hrd0 := hI.pwf0.openStartedWF w r hos
  obtain ⟨hr0, hr1⟩ := pairRoleOf_pivot_honest hH hrC hne.symm
  obtain ⟨_, hdel, _, _, _⟩ := (extractMulShare_eq_some_iff hne).mp hpad
  let s' : Bool → AuthGMWSimState n := fun d =>
    { simSendOpenBody κ (pivot C hH) r hne w d s with
      pivotOpenD := Function.update s.pivotOpenD (w, r) d }
  have hinv : ∀ d, SubMono s (s' d) ∧ Inv κ (cap κ) C hH (s' d) sF ∧
      totalBudget κ (cap κ) C (pivot C hH) (s' d, sF) ≤
        totalBudget κ (cap κ) C (pivot C hH) (s, sF) := fun d =>
    sendOpen_inv hI hh0 hne hos hns hdel
      (hI.ideal.of_updParty_same rfl rfl rfl rfl rfl rfl rfl) (fun h => absurd rfl h)
      (fun _ h => Function.update_of_ne (h.resolve_left (fun hf => hf rfl)) _ _)
      (fun _ _ => Function.update_self _ _ _)
  let key : CoinKey n κ (cap κ) := .openPad ⟨w, hw⟩ r
  let sh0 := realReadyShare0 κ (pivot C hH) s sF w
  refine step_net_reveal_xor (rep := fun _ => .ack) (s' := s') key (fun _ => sh0)
    (fun ω b => ?_) ?_ (fun d => (hinv d).2.1) (fun d => (hinv d).2.2)
  · let ω' := Function.update ω key b
    obtain ⟨_, uv, _, huv, _⟩ := hI.hm.delivSound _ _ _ hdel
    have hpbR : ((mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω'
        (findPair (pivot C hH) r hne)).hcomAnd.hcom.bank (pairRoleOf (pivot C hH) r)).bits
        (mpGMWPairSlot κ w (.pad (pairRoleOf r (pivot C hH)))) = some b := by
      rw [mkRealHM_pivot_pad_bit hI ω' hne hdel]
      congr 1
      dsimp only [realMulShare0, realEdgeMulShare0]
      rw [huv]
      dsimp only [realMulShares]
      rw [decodeMulId_encode (mid := .pad (pairRoleOf r (pivot C hH))) trivial,
        edgeParty_findPair_other hne, ite_eq_left hrC, hr1]
      dsimp only
      rw [ite_eq_left rfl, hr0]
      simp [roleShare, realPad0, hns, hw, ω', key]
    refine sendOpen_snap hI hh0 hne hg hrd0 hpad (hinv (b ^^ sh0)).1 rfl rfl rfl
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun k hk => (Function.update_of_ne (hk _ _) _ _).symm) (fun u h _ => ?_) hpbR
      (by simp [sh0, Bool.xor_comm])
    by_cases he : (u, h) = (w, r)
    · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
      simp only [realPad0, simSendOpenBody, updParty_self, Function.update_self,
        ↓reduceIte, hns, Bool.false_eq_true, dite_eq_left hw, key]
      change (sh0 ^^ (b ^^ sh0)) = b
      cases sh0 <;> cases b <;> rfl
    · simp only [realPad0, realReadyShare0, simSendOpenBody, updParty_self,
        Function.update_of_ne he]
      cases (s.st.party (pivot C hH)).openSent (u, h)
      · by_cases hu : u < cap κ
        · have hkne : CoinKey.openPad (κ := κ) ⟨u, hu⟩ h ≠ key := fun hk => by
            simp only [key, CoinKey.openPad.injEq, Fin.mk.injEq] at hk
            exact he (Prod.ext hk.1 hk.2)
          simp [hu, Function.update_of_ne hkne]
        · simp [hu]
      · rfl
  · dsimp only [simNet, simOpen]
    rw [dite_eq_left hne, ite_eq_right hh0, ite_eq_left hg, hpad]
    dsimp only
    rw [isPivot_pivot hH, ite_eq_left rfl, ite_eq_right hrC, simRun_map_sample_pure]

private theorem sendOpen_nonpivot (hI : Inv κ (cap κ) C hH s sF)
    {sender r : Fin n} (hs : sender ∉ C) (hs0 : sender ≠ pivot C hH) (hne : sender ≠ r)
    {w : ℕ} {pad : Bool}
    (hg : (decide (w < cap κ) && !(s.st.party sender).aborted &&
      (s.st.party sender).openStarted (w, r) && !(s.st.party sender).openSent (w, r) &&
      authGMWAllOpenStarted s.st.pub w r) = true)
    (hpad : authGMWExtractMulShare (pairReply s.hm sender r hne
      (.queryMul (mpGMWMulId κ w (.pad (pairRoleOf r sender))))) = some pad) :
    StepOK cap κ C hH (.inr (.inr (.outer (.sendOpen sender w r)))) s sF := by
  obtain ⟨⟨⟨⟨_, _⟩, hos⟩, hns⟩, _⟩ := by
    simpa only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] using hg
  have hrd := (hI.pwf sender hs).openStartedWF w r hos
  obtain ⟨_, hdel, uv0, huv0, hpadEq⟩ := (extractMulShare_eq_some_iff hne).mp hpad
  obtain ⟨_, uv, _, huv, hbits⟩ := hI.deliv_outBit
    (by rwa [edgeParty_findPair_self hne]) (mid := .pad (pairRoleOf r sender)) trivial hdel
  cases Option.some.inj (huv.symm.trans huv0)
  have hpbS : ((s.hm (findPair sender r hne)).hcomAnd.hcom.bank (pairRoleOf sender r)).bits
      (mpGMWPairSlot κ w (.pad (pairRoleOf r sender))) = some pad := by
    simpa only [mulIdOutSlot, hpadEq] using hbits (pairRoleOf sender r)
  have hsbS : ((s.hm (findPair sender r hne)).hcomAnd.hcom.bank (pairRoleOf sender r)).bits
      (mpGMWPairSlot κ w .share) = some ((s.st.party sender).share w) :=
    hI.np_pairShare hs hs0 hne ((hI.pwf sender hs).readyShareCom w hrd)
  let s' := simSendOpenBody κ sender r hne w ((s.st.party sender).share w ^^ pad) s
  obtain ⟨hsub, hInv', hbud⟩ := sendOpen_inv hI hs hne hos hns hdel
    (d := (s.st.party sender).share w ^^ pad) (pO' := s.pivotOpenD)
    (hI.ideal.of_updParty_same rfl rfl rfl rfl rfl rfl rfl)
    (fun _ => ⟨by simp [HComState.allCommitted, mpGMWPairLinOpen, hsbS, hpbS],
      by simp [xorBits, mpGMWPairLinOpen, hsbS, hpbS]⟩)
    (fun _ _ => rfl) (fun h => absurd h hs0)
  refine step_net_det (s' := s') (sF' := sF) (rep := .ack) (fun ω => ?_)
    (by simp only [simNet, simOpen, dite_eq_left hne, hs, ↓reduceIte, hg, hpad,
      isPivot_of_ne hH hs0, Bool.false_eq_true, simRun_map_pure, s']) hInv' hbud
  have hpbR : ((mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω
      (findPair sender r hne)).hcomAnd.hcom.bank (pairRoleOf sender r)).bits
      (mpGMWPairSlot κ w (.pad (pairRoleOf r sender))) = some pad := by
    have hb := mkRealHM_hon_bit κ (cap κ) C (pivot C hH) s sF ω
      (by rwa [edgeParty_findPair_self hne]) hpbS
    rw [edgeParty_findPair_self hne, edgeParty_findPair_other hne, ite_eq_right hs0] at hb
    by_cases hr0 : r = pivot C hH
    · rwa [ite_eq_left hr0, realPeerPairBit_of_ne _ _ _ _ _ _ _ w
        (sl := .pad (pairRoleOf r sender)) trivial (by simp)
        (by simp [hr0, (pairRoleOf_pivot_honest hH hs hs0).1])] at hb
    · rwa [ite_eq_right hr0] at hb
  exact sendOpen_snap hI hs hne hg hrd hpad hsub rfl rfl rfl (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun u h _ => by simp [realPad0, realReadyShare0, simSendOpenBody,
      updParty_of_ne _ (Ne.symm hs0)])
    hpbR (by simp [hs0])

/-- Single-step simulation for `.sendOpen sender w r`. -/
theorem step_sendOpen (hI : Inv κ (cap κ) C hH s sF) (sender : Fin n) (w : ℕ) (r : Fin n) :
    StepOK cap κ C hH (.inr (.inr (.outer (.sendOpen sender w r)))) s sF := by
  by_cases hne : sender ≠ r
  · by_cases hs : sender ∈ C
    · exact step_net_noop hI (rep := .ack)
        (fun _ => by simp [realNetStep, realOpenStep, hne, hs])
        (by simp only [simNet, simOpen, dite_eq_left hne, hs, ↓reduceIte, simRun_map_pure])
    · by_cases hg : (decide (w < cap κ) && !(s.st.party sender).aborted &&
          (s.st.party sender).openStarted (w, r) && !(s.st.party sender).openSent (w, r) &&
          authGMWAllOpenStarted s.st.pub w r) = true
      · cases hpad : authGMWExtractMulShare (pairReply s.hm sender r hne
            (.queryMul (mpGMWMulId κ w (.pad (pairRoleOf r sender))))) with
        | none =>
          refine step_net_noop hI (rep := .ack) (fun ω => ?_)
            (by simp only [simNet, simOpen, dite_eq_left hne, hs, ↓reduceIte, hg, hpad,
              simRun_map_pure])
          have hnR : authGMWExtractMulShare (pairReply (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF
              ω) sender r hne (.queryMul (mpGMWMulId κ w (.pad (pairRoleOf r sender))))) = none :=
            Option.not_isSome_iff_eq_none.mp (by simp [extractMulShare_mkRealHM_isSome, hpad])
          dsimp only [realNetStep, realOpenStep, mkRealSnap]
          rw [dite_eq_left hne, ite_eq_right hs,
            ite_eq_left ((sendOpen_guard_mkReal (hH := hH) (sF := sF) ω hs w).trans hg), hnR]
        | some pad =>
          rcases eq_or_ne sender (pivot C hH) with rfl | hs0
          · by_cases hrC : r ∈ C
            · exact sendOpen_pivot_corrupt hI hne hrC hg hpad
            · exact sendOpen_pivot_honest hI hne hrC hg hpad
          · exact sendOpen_nonpivot hI hs hs0 hne hg hpad
      · refine step_net_noop hI (rep := .ack) (fun ω => ?_)
          (by simp only [simNet, simOpen, dite_eq_left hne, hs, ↓reduceIte, ite_eq_right hg,
            simRun_map_pure])
        dsimp only [realNetStep, realOpenStep, mkRealSnap]
        rw [dite_eq_left hne, ite_eq_right hs, ite_eq_right
          (fun h => hg ((sendOpen_guard_mkReal (hH := hH) (sF := sF) ω hs w).symm.trans h))]
  · exact step_net_noop hI (rep := .ack)
      (fun _ => by simp only [realNetStep, realOpenStep, dite_eq_right hne])
      (by simp only [simNet, simOpen, dite_eq_right hne, simRun_map_pure])

/-! ### `finalizeOpen` -/

private abbrev finalizeOpenSt (r : Fin n) (w : ℕ) (v : Option Bool) (st : AuthGMWHybridState n) :
    AuthGMWHybridState n :=
  { st with party := fun j =>
    { st.party j with
      opened := if j = r then Function.update (st.party j).opened w v else (st.party j).opened } }

private theorem updParty_opened_eq (r : Fin n) (w : ℕ) (v : Option Bool)
    (st : AuthGMWHybridState n) :
    st.updParty r { st.party r with opened := Function.update (st.party r).opened w v } =
      finalizeOpenSt r w v st := by
  refine AuthGMWHybridState.ext (funext fun j => ?_) rfl
  rcases eq_or_ne j r with rfl | hjr
  · simp [updParty_self]
  · simp [updParty_of_ne _ hjr, hjr]

private theorem finalizeOpen_peer_eq (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {w : ℕ} {r j : Fin n} (hrC : r ∉ C) (hne : r ≠ j)
    (hos : (s.st.party r).openStarted (w, r) = true)
    {padS d : Bool}
    (hpad : authGMWExtractMulShare (pairReply s.hm r j hne
      (.queryMul (mpGMWMulId κ w (.pad (pairRoleOf r j))))) = some padS)
    (hd : authGMWExtractPairOpened (mpGMWPairLinOpen κ w (pairRoleOf r j))
      (pairReply s.hm r j hne (.queryOpen (mpGMWPairLinOpen κ w (pairRoleOf r j)))) = some d) :
    (d ^^ pairMulShare (mkRealHMEdge κ c C (pivot C hH) s sF ω) r j hne
        (mpGMWMulId κ w (.pad (pairRoleOf r j)))) =
      realReadyVec κ (pivot C hH) s sF w j := by
  let rRole := pairRoleOf r j
  have hop := pair_opened_of_extract hne hd
  obtain ⟨_, hdel, _, _, _⟩ := (extractMulShare_eq_some_iff hne).mp hpad
  obtain ⟨_, uv, _, huv, hbits⟩ := hI.deliv_outBit
    (by rwa [edgeParty_findPair_self hne]) (mid := .pad rRole) trivial hdel
  rcases eq_or_ne j (pivot C hH) with rfl | hj0
  · obtain ⟨_, hr1⟩ := pairRoleOf_pivot_honest hH hrC hne
    have hlin := hI.occ.linOpenInv (findPair (pivot C hH) r hne.symm)
      (pairRoleOf (pivot C hH) r)
      (by simpa only [edgeParty_findPair_self hne.symm] using pivot_notMem hH) w rRole d hop
    rw [edgeParty_findPair_self hne.symm, edgeParty_findPair_other hne.symm] at hlin
    have hpm : pairMulShare (mkRealHMEdge κ c C (pivot C hH) s sF ω) r (pivot C hH) hne
        (mpGMWMulId κ w (.pad rRole)) = realPad0 κ c (pivot C hH) s sF ω w r := by
      have huv' : ((s.hm (findPair (pivot C hH) r hne.symm)).mulSlots
          (mpGMWMulId κ w (.pad rRole))).shares = some uv := by rwa [findPair_comm hne]
      dsimp only [pairMulShare, mkRealHMEdge, liftEdge]
      rw [findPair_comm hne.symm, pairIndex_findPair_self hne.symm]
      dsimp only
      rw [huv']
      dsimp only [Option.map_some, realMulShares]
      rw [decodeMulId_encode (mid := .pad rRole) trivial, edgeParty_findPair_other hne.symm,
        ite_eq_left hrC, show rRole = 1 from hr1]
      dsimp only
      rw [ite_eq_left rfl, hr1]
      rfl
    rw [hpm, hlin.2.2 rfl hrC]
    simp only [realPad0, hlin.2.1, ↓reduceIte, realReadyVec]
    rw [Bool.xor_comm (s.pivotOpenD (w, r)), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · have hrd0 := (hI.ready_iff_pivot hrC w).symm.trans ((hI.pwf r hrC).openStartedWF w r hos)
    have hps := hI.ready_pairShare_eq hrd0 hne.symm hj0 (.inr hrC)
    have hxor := (hI.hm.openSound (findPair j r hne.symm) (pairRoleOf j r)
      (by rwa [edgeParty_findPair_self hne.symm]) _ d hop).2
    have hpmJ : pairMulShare s.hm j r hne.symm (mpGMWMulId κ w (.pad rRole)) =
        roleShare (1 - pairRoleOf r j) uv := by
      rw [pairMulShare_eq_of_shares hne.symm (by rwa [findPair_comm hne]), pairRoleOf_comm hne]
    have hpbJ : pairBit s.hm j r hne.symm (mpGMWPairSlot κ w (.pad rRole)) =
        some (pairMulShare s.hm j r hne.symm (mpGMWMulId κ w (.pad rRole))) := by
      simpa only [pairBit, pairBank, findPair_comm hne, pairRoleOf_comm hne, mulIdOutSlot, hpmJ]
        using hbits (1 - pairRoleOf r j)
    simp only [mpGMWPairLinOpen, xorBits, List.foldl_cons, List.foldl_nil, Bool.false_xor] at hxor
    change d = ((pairBit s.hm j r hne.symm (mpGMWPairSlot κ w .share)).getD false ^^
      (pairBit s.hm j r hne.symm (mpGMWPairSlot κ w (.pad rRole))).getD false) at hxor
    rw [hps, hpbJ, Option.getD_some, Option.getD_some] at hxor
    have hreq := hon_pad_req hI hrC hne (w := w) (rRole := rRole) (by simpa [rRole] using hos)
    have hpadEq : pairMulShare (mkRealHMEdge κ c C (pivot C hH) s sF ω) r j hne
        (mpGMWMulId κ w (.pad rRole)) =
        pairMulShare s.hm j r hne.symm (mpGMWMulId κ w (.pad rRole)) := by
      rcases eq_or_ne r (pivot C hH) with rfl | hr0
      · rw [pairMulShare_mkRealHM_pivot]
        refine realMulShare0_zero_eq κ c C (pivot C hH) s sF ω hne (mid := .pad rRole) trivial
          rfl rfl hreq huv ?_
        by_cases hjC : j ∈ C
        · exact .inl hjC
        · exact .inr ⟨by simp, by simp [rRole, (pairRoleOf_pivot_honest hH hjC hj0).1]⟩
      · rw [pairMulShare_mkRealHM_of_ne_pivot κ c C s sF ω hne hr0 hj0]
        exact hI.zero_mul_eq_of_ne_pivot hrC hr0 hj0 hne rfl rfl hreq huv
    rw [hxor, hpadEq]
    simp [realReadyVec, hj0]

private theorem collectPeerOpen_isSome_mkReal (ω : Coins n κ c) (w : ℕ) (r : Fin n) :
    (collectPeerOpen κ w (mkRealHMEdge κ c C (pivot C hH) s sF ω) r).isSome =
      (collectPeerOpen κ w s.hm r).isSome := by
  refine foldOptXorPeers_isSome_congr r fun j h => ?_
  dsimp only
  rw [pairReply_mkRealHM_ne_mul κ c C (pivot C hH) s sF ω h (.queryOpen _)
    (fun _ he => by cases he)]
  have hm := extractMulShare_mkRealHM_isSome κ c C (pivot C hH) s sF ω h
    (mpGMWMulId κ w (.pad (pairRoleOf r j)))
  cases h1 : authGMWExtractMulShare (pairReply (mkRealHMEdge κ c C (pivot C hH) s sF ω) r j h
      (.queryMul (mpGMWMulId κ w (.pad (pairRoleOf r j))))) <;>
    cases h2 : authGMWExtractMulShare (pairReply s.hm r j h
      (.queryMul (mpGMWMulId κ w (.pad (pairRoleOf r j))))) <;>
    cases authGMWExtractPairOpened (mpGMWPairLinOpen κ w (pairRoleOf r j))
      (pairReply s.hm r j h (.queryOpen (mpGMWPairLinOpen κ w (pairRoleOf r j)))) <;>
    simp [h1, h2] at hm ⊢

private theorem finalizeOpen_snap (ω : Coins n κ c) {w : ℕ} {r : Fin n} {v : Bool}
    (hrC : r ∉ C) (hv : sF.wires w = some v) :
    let s' := { s with st := finalizeOpenSt r w (some false) s.st }
    let sF' := deliverOpenIdeal C w r sF
    { mkRealSnap κ c C (pivot C hH) s sF ω with
        st := finalizeOpenSt r w (some v) (mkRealSnap κ c C (pivot C hH) s sF ω).st } =
      mkRealSnap κ c C (pivot C hH) s' sF' ω := by
  intro s' sF'
  refine RealSnap.ext ?_ rfl rfl
  refine AuthGMWHybridState.ext (funext fun k => ?_) rfl
  by_cases hkC : k ∈ C
  · simp [mkRealSnap, mkRealParty, hkC, show k ≠ r from fun h => hrC (h ▸ hkC)]
  · have hovK : (fun wr : ℕ × Fin n => sF'.openVote wr.1 wr.2 k) =
        fun wr => sF.openVote wr.1 wr.2 k := funext fun wr => by simp [sF', hkC]
    have hopK : (fun u => if sF'.opened u k then sF'.wires u else none) =
        if k = r then
          Function.update (fun u => if sF.opened u k then sF.wires u else none) w (some v)
        else fun u => if sF.opened u k then sF.wires u else none := by
      funext u
      rcases eq_or_ne k r with rfl | hkr
      · by_cases hu : u = w <;> simp [sF', hu, hv]
      · simp [sF', hkr]
    rcases eq_or_ne k (pivot C hH) with rfl | hk0
    · simp only [mkRealSnap, mkRealParty, hkC, ↓reduceIte, hovK, hopK]
      split_ifs <;> rfl
    · simp only [mkRealSnap, mkRealParty, hkC, hk0, ↓reduceIte, hovK, hopK]
      split_ifs <;> rfl

private theorem finalizeOpen_guard_mkReal (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {r : Fin n} (hrC : r ∉ C) (w : ℕ) :
    (decide (w < c) && !(mkRealParty κ c C (pivot C hH) s sF ω r).aborted &&
      (mkRealParty κ c C (pivot C hH) s sF ω r).openStarted (w, r) &&
      ((mkRealParty κ c C (pivot C hH) s sF ω r).opened w).isNone) =
    (decide (w < c) && !(s.st.party r).aborted && (s.st.party r).openStarted (w, r) &&
      ((s.st.party r).opened w).isNone) := by
  have hf := mkRealParty_flags κ c (pivot C hH) s sF ω hrC
  rw [hf.aborted, hf.openStarted, hI.ideal.mkRealParty_opened_isNone hrC ω w]

private theorem collectPeerOpen_mkReal_eq (hI : Inv κ c C hH s sF) {w : ℕ} {r : Fin n}
    {pvS v : Bool} (hrC : r ∉ C) (hos : (s.st.party r).openStarted (w, r) = true)
    (hv : sF.wires w = some v) (hcol : collectPeerOpen κ w s.hm r = some pvS) :
    (∀ h ∉ C, sF.openVote w r h = true) ∧
    ∀ ω : Coins n κ c, ∃ pvR,
      collectPeerOpen κ w (mkRealHMEdge κ c C (pivot C hH) s sF ω) r = some pvR ∧
      ((mkRealParty κ c C (pivot C hH) s sF ω r).share w ^^ pvR) = v := by
  have hrd := (hI.pwf r hrC).openStartedWF w r hos
  have hallS := ((foldOptXorPeers_eq_some_iff r _ pvS).mp hcol).1
  have hpeerSome : ∀ j (hne : r ≠ j), ∃ padS d,
      authGMWExtractMulShare (pairReply s.hm r j hne
        (.queryMul (mpGMWMulId κ w (.pad (pairRoleOf r j))))) = some padS ∧
      authGMWExtractPairOpened (mpGMWPairLinOpen κ w (pairRoleOf r j))
        (pairReply s.hm r j hne
          (.queryOpen (mpGMWPairLinOpen κ w (pairRoleOf r j)))) = some d := fun j hne => by
    have hj := hallS j hne
    dsimp only at hj
    cases h1 : authGMWExtractMulShare (pairReply s.hm r j hne
        (.queryMul (mpGMWMulId κ w (.pad (pairRoleOf r j))))) <;>
      cases h2 : authGMWExtractPairOpened (mpGMWPairLinOpen κ w (pairRoleOf r j))
        (pairReply s.hm r j hne
          (.queryOpen (mpGMWPairLinOpen κ w (pairRoleOf r j)))) <;>
      simp [h1, h2] at hj
    exact ⟨_, _, rfl, rfl⟩
  refine ⟨fun h hh => ?_, fun ω => ?_⟩
  · by_cases hrh : r = h
    · exact hrh ▸ hI.ideal.openStartedVote r hrC w r hos
    · obtain ⟨_, d, _, hd⟩ := hpeerSome h hrh
      have hlin := hI.occ.linOpenInv (findPair h r (Ne.symm hrh)) (pairRoleOf h r)
        (by rwa [edgeParty_findPair_self (Ne.symm hrh)]) w (pairRoleOf r h) d
        (pair_opened_of_extract hrh hd)
      rw [edgeParty_findPair_self (Ne.symm hrh), edgeParty_findPair_other (Ne.symm hrh)] at hlin
      exact hI.ideal.openStartedVote h hh w r ((hI.pwf h hh).openSentWF w r hlin.2.1).1
  · obtain ⟨pvR, hpvR⟩ := Option.isSome_iff_exists.mp
      (show (collectPeerOpen κ w (mkRealHMEdge κ c C (pivot C hH) s sF ω) r).isSome = true by
        rw [collectPeerOpen_isSome_mkReal, hcol]
        rfl)
    have hpvEq : pvR = xorPeers r (realReadyVec κ (pivot C hH) s sF w) := by
      rw [((foldOptXorPeers_eq_some_iff r _ pvR).mp hpvR).2]
      refine xorPeers_congr fun j hj => ?_
      rw [dite_eq_left hj.symm]
      obtain ⟨padS, d, hpadS, hd⟩ := hpeerSome j hj.symm
      dsimp only
      rw [extractMulShare_mkRealHM_of_some κ c C (pivot C hH) s sF ω hj.symm hpadS,
        pairReply_mkRealHM_ne_mul κ c C (pivot C hH) s sF ω hj.symm (.queryOpen _)
          (fun _ he => by cases he), hd]
      exact finalizeOpen_peer_eq hI ω hrC hj.symm hos hpadS hd
    have hself : (mkRealParty κ c C (pivot C hH) s sF ω r).share w =
        realReadyVec κ (pivot C hH) s sF w r := by
      rcases eq_or_ne r (pivot C hH) with rfl | hr0
      · simp [mkRealParty, hrC, realShare0, hrd, realReadyVec]
      · simp [mkRealParty, hrC, hr0, realReadyVec, mhBit,
          hI.np_mhShare hrC hr0 ((hI.pwf r hrC).readyShareCom w hrd)]
    refine ⟨pvR, hpvR, ?_⟩
    rw [hself, hpvEq, xorPeers_eq_parityOn, ← parityOn_eq_xor_erase (Finset.mem_univ r),
      parityOn_realReadyVec, hv, Option.getD_some]

/-- Single-step simulation for `.finalizeOpen w r`. -/
theorem step_finalizeOpen (hI : Inv κ (cap κ) C hH s sF) (w : ℕ) (r : Fin n) :
    StepOK cap κ C hH (.inr (.inr (.outer (.finalizeOpen w r)))) s sF := by
  by_cases hrC : r ∈ C
  · exact step_net_noop hI (rep := .ack)
      (fun _ => by simp [realNetStep, realOpenStep, hrC])
      (by simp only [simNet, simOpen, hrC, ↓reduceIte, simRun_map_pure])
  · by_cases hg : (decide (w < cap κ) && !(s.st.party r).aborted &&
        (s.st.party r).openStarted (w, r) && ((s.st.party r).opened w).isNone) = true
    · cases hcol : collectPeerOpen κ w s.hm r with
      | none =>
        refine step_net_noop hI (rep := .ack) (fun ω => ?_)
          (by simp only [simNet, simOpen, hrC, ↓reduceIte, hg, hcol, simRun_map_pure])
        have hcR : collectPeerOpen κ w (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω) r = none :=
          Option.not_isSome_iff_eq_none.mp fun h => by
            rw [collectPeerOpen_isSome_mkReal, hcol] at h
            cases h
        dsimp only [realNetStep, realOpenStep, mkRealSnap]
        rw [ite_eq_right hrC,
          ite_eq_left ((finalizeOpen_guard_mkReal hI ω hrC w).trans hg), hcR]
      | some pvS =>
        have hg' := hg
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg'
        rcases hg' with ⟨⟨⟨hw, hab⟩, hos⟩, _⟩
        have habF : sF.aborted = false := (hI.ideal.abortedEq r hrC).symm.trans hab
        have hws : (sF.wires w).isSome = true :=
          (hI.ideal.readyEq r hrC w).symm.trans ((hI.pwf r hrC).openStartedWF w r hos)
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hws
        obtain ⟨hvotes, hcolR⟩ := collectPeerOpen_mkReal_eq hI hrC hos hv hcol
        let sF' := deliverOpenIdeal C w r sF
        let s' := { s with st := finalizeOpenSt r w (some false) s.st }
        have hdelF := deliverOpen_after_corrupt hI hw habF hws hvotes
        have hideal : IdealWF (cap κ) C s' sF' :=
          idealWF_after_deliverOpen hI hws (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            (fun _ _ => rfl) (fun _ _ => rfl) rfl (fun j hj u => by
              rcases eq_or_ne j r with rfl | hjr
              · by_cases hu : u = w <;> simp [s', hu, hI.ideal.openedEq j hj u]
              · simp [s', hjr, hI.ideal.openedEq j hj u])
        have hInv' : Inv κ (cap κ) C hH s' sF' :=
          ⟨hideal, hI.mh, hI.hm, fun j hj => { hI.pwf j hj with },
            { hI.occ with }, { hI.np with }, { hI.ss with }⟩
        refine step_net_det (s' := s') (sF' := sF') (rep := .ack) (fun ω => ?_) ?_ hInv' le_rfl
        · obtain ⟨pvR, hpvR, hsum⟩ := hcolR ω
          dsimp only [realNetStep, realOpenStep, mkRealSnap]
          rw [ite_eq_right hrC,
            ite_eq_left ((finalizeOpen_guard_mkReal hI ω hrC w).trans hg), hpvR]
          dsimp only
          rw [hsum, updParty_opened_eq]
          exact congrArg (fun x => PMF.pure (AuthGMWNetR.ack, x))
            (finalizeOpen_snap ω hrC hv)
        · dsimp only [simNet, simOpen]
          rw [ite_eq_right hrC, ite_eq_left hg, hcol, simRun_map, simRun_bind, simRun_forCorrupt,
            PMF.pure_bind, simRun_bind, simRun_back, hdelF, PMF.pure_bind, simRun_pure,
            PMF.pure_map, updParty_opened_eq]
    · refine step_net_noop hI (rep := .ack) (fun ω => ?_)
        (by simp only [simNet, simOpen, hrC, ↓reduceIte, ite_eq_right hg, simRun_map_pure])
      dsimp only [realNetStep, realOpenStep, mkRealSnap]
      rw [ite_eq_right hrC,
        ite_eq_right (fun h => hg ((finalizeOpen_guard_mkReal hI ω hrC w).symm.trans h))]

end Open

private example (cap : ℕ → ℕ) (κ w : ℕ) :
    let C : Finset (Fin 2) := {1}
    let hH : (Finset.univ \ C).Nonempty := ⟨0, by decide⟩
    let s := initState 2 κ (cap κ) C
    let sF : AuthGMWState 2 := { cap := cap κ }
    StepOK cap κ C hH (.inr (.inr (.outer (.startOpen 0 w 1)))) s sF ∧
    StepOK cap κ C hH (.inr (.inr (.outer (.sendOpen 0 w 1)))) s sF ∧
    StepOK cap κ C hH (.inr (.inr (.outer (.finalizeOpen w 0)))) s sF ∧
    StepOK cap κ (∅ : Finset (Fin 1)) ⟨0, by decide⟩ (.inr (.inr (.outer (.startOpen 0 w 0))))
      (initState 1 κ (cap κ) ∅) { cap := cap κ } ∧
    StepOK cap κ (∅ : Finset (Fin 1)) ⟨0, by decide⟩ (.inr (.inr (.outer (.finalizeOpen w 0))))
      (initState 1 κ (cap κ) ∅) { cap := cap κ } := by
  have h2 := Inv.init κ (cap κ) ({1} : Finset (Fin 2)) ⟨0, by decide⟩
  have h1 := Inv.init κ (cap κ) (∅ : Finset (Fin 1)) ⟨0, by decide⟩
  exact ⟨step_startOpen h2 0 w 1, step_sendOpen h2 0 w 1, step_finalizeOpen h2 w 0,
    step_startOpen h1 0 w 0, step_finalizeOpen h1 w 0⟩

end Cslib.Crypto.Protocols.UC.AuthGMWSim

end
