/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimInv
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWRealStepEval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimFrame
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimLift
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimSound
import CslibFrontier.Tactic.PMFSwap

/-!
# Cross-Functionality Sync Step Discharges for `authGMWProtocol`

Discharges `StepOK` for the four cross-functionality consistency-check scheduling queries:
`syncCommitMask` (absorbing the pivot's mask into `CoinKey.syncMask`), `syncChallenge` (including
the adaptive Markov halving step on equivocating corrupt senders via `closeTo_unifBool_halve`),
`syncRespond` (revealing the pivot's masked sync coin via `step_net_reveal_xor`), and `syncVerify`.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_syncCommitMask`: `syncCommitMask` step discharge.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_syncChallenge`: `syncChallenge` step discharge.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_syncRespond`: `syncRespond` step discharge.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_syncVerify`: `syncVerify` step discharge.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWSim

open Cslib.Probability
open scoped ENNReal

section Sync

variable {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
  {hH : (Finset.univ \ C).Nonempty} {s : AuthGMWSimState n} {sF : AuthGMWState n}

/-! ### Shared `CoinKey.syncMask`, `PivotStable`, and invariant-frame helpers -/

private theorem syncKey_eta {sk : AuthGMWSyncKey n} {i : Fin n} (hi : sk.sender = i) :
    (⟨i, sk.verifier, sk.kind, sk.wire, sk.round⟩ : AuthGMWSyncKey n) = sk := by
  cases sk
  cases hi
  rfl

private theorem syncKey_mk_ne {sk : AuthGMWSyncKey n} (v' : Fin n) (k' : AuthGMWSyncKind)
    (w' r' : ℕ) (h : ¬ (v' = sk.verifier ∧ k' = sk.kind ∧ w' = sk.wire ∧ r' = sk.round)) :
    (⟨sk.sender, v', k', w', r'⟩ : AuthGMWSyncKey n) ≠ sk := by
  intro he
  cases sk
  cases he
  exact h ⟨rfl, rfl, rfl, rfl⟩

private def syncMaskKey {c : ℕ} (sk : AuthGMWSyncKey n) (hw : sk.wire < c) (hr : sk.round < κ + 1)
    (hk : sk.kind.inBounds κ) : CoinKey n κ c :=
  .syncMask sk.verifier ⟨sk.kind.toNat, syncKind_toNat_lt hk⟩ ⟨sk.wire, hw⟩ ⟨sk.round, hr⟩

private theorem syncMask_key_ne {c : ℕ} {sk₁ sk₂ : AuthGMWSyncKey n}
    (hs : sk₁.sender = sk₂.sender) (hne : sk₁ ≠ sk₂)
    {hk₁ : sk₁.kind.toNat < κ + 4} {hw₁ : sk₁.wire < c} {hr₁ : sk₁.round < κ + 1}
    {hk₂ : sk₂.kind.toNat < κ + 4} {hw₂ : sk₂.wire < c} {hr₂ : sk₂.round < κ + 1} :
    CoinKey.syncMask (n := n) (κ := κ) (c := c) sk₁.verifier ⟨sk₁.kind.toNat, hk₁⟩
        ⟨sk₁.wire, hw₁⟩ ⟨sk₁.round, hr₁⟩ ≠
      CoinKey.syncMask sk₂.verifier ⟨sk₂.kind.toNat, hk₂⟩ ⟨sk₂.wire, hw₂⟩ ⟨sk₂.round, hr₂⟩ := by
  intro h
  simp only [CoinKey.syncMask.injEq, Fin.mk.injEq] at h
  obtain ⟨hv, hk, hw, hr⟩ := h
  have hke : sk₁.kind = sk₂.kind := by
    simpa only [decodeSyncKind_toNat] using congrArg decodeSyncKind hk
  apply hne
  cases sk₁
  cases sk₂
  simp_all

private theorem realSyncMask0_congr {c : ℕ} {s' : AuthGMWSimState n} {ω ω' : Coins n κ c}
    {sk' : AuthGMWSyncKey n}
    (hm : (s'.st.party (pivot C hH)).syncMaskCommitted sk' =
      (s.st.party (pivot C hH)).syncMaskCommitted sk')
    (hch : s'.st.pub.syncChallenge sk' = s.st.pub.syncChallenge sk')
    (hrp : s'.st.pub.syncResponse sk' = s.st.pub.syncResponse sk')
    (hloc : realSyncLocalBit0 κ c C (pivot C hH) s' sF ω' sk'.wire sk'.verifier sk'.kind =
      realSyncLocalBit0 κ c C (pivot C hH) s sF ω sk'.wire sk'.verifier sk'.kind)
    (hω : ∀ hk hw hr,
      ω' (.syncMask sk'.verifier ⟨sk'.kind.toNat, hk⟩ ⟨sk'.wire, hw⟩ ⟨sk'.round, hr⟩) =
        ω (.syncMask sk'.verifier ⟨sk'.kind.toNat, hk⟩ ⟨sk'.wire, hw⟩ ⟨sk'.round, hr⟩)) :
    realSyncMask0 κ c C (pivot C hH) s' sF ω' sk' =
      realSyncMask0 κ c C (pivot C hH) s sF ω sk' := by
  dsimp only [realSyncMask0]
  simp only [hm, hch, hrp, hloc]
  split_ifs with h
  · cases s.st.pub.syncChallenge sk' <;> cases s.st.pub.syncResponse sk' <;>
      simp [hω h.2.2.2 h.2.1 h.2.2.1]
  · rfl

private theorem syncLocalBit0_update_syncMask {c : ℕ} (h₀ : Fin n) (ω : Coins n κ c)
    (v : Fin n) (ki : Fin (κ + 4)) (wi : Fin c) (ri : Fin (κ + 1)) (b : Bool)
    (w : ℕ) (ver : Fin n) (k : AuthGMWSyncKind) :
    realSyncLocalBit0 κ c C h₀ s sF (Function.update ω (.syncMask v ki wi ri) b) w ver k =
      realSyncLocalBit0 κ c C h₀ s sF ω w ver k := by
  let ω' := Function.update ω (.syncMask v ki wi ri) b
  have hsm : ∀ w' t', realSacMask0 κ c h₀ s sF ω' w' t' = realSacMask0 κ c h₀ s sF ω w' t' := by
    intro w' t'
    dsimp only [realSacMask0]
    split_ifs <;> simp [ω']
  have hpd : ∀ w' r', realPad0 κ c h₀ s sF ω' w' r' = realPad0 κ c h₀ s sF ω w' r' := by
    intro w' r'
    dsimp only [realPad0]
    split_ifs <;> simp [ω']
  have hmi : ∀ id, realMulInputBit0 κ c h₀ s sF ω' id = realMulInputBit0 κ c h₀ s sF ω id := by
    intro id
    dsimp only [realMulInputBit0]
    cases decodePairSlot κ id with
    | none => rfl
    | some p => cases p.2 <;> simp [hsm]
  have hms0 : ∀ {j : Fin n} (hne : h₀ ≠ j) mId,
      realMulShare0 κ c C h₀ s sF ω' hne mId = realMulShare0 κ c C h₀ s sF ω hne mId :=
    fun _ _ => by simp only [realMulShare0, realEdgeMulShare0, realMulShares, hmi, hpd]
  have hcr : ∀ w', realCross0 κ c C h₀ s sF ω' w' = realCross0 κ c C h₀ s sF ω w' :=
    fun _ => funext fun _ => by simp only [realCross0, hms0]
  change realSyncLocalBit0 κ c C h₀ s sF ω' w ver k = _
  cases k <;> simp only [realSyncLocalBit0, realShare0, hms0, hcr, hsm]

private theorem pivotStable_sync {c : ℕ} (hI : Inv κ c C hH s sF) {s' : AuthGMWSimState n}
    {ω ω' : Coins n κ c} {smc smb : AuthGMWSyncKey n → Bool} (hm : SubMono s s')
    (his : ∀ w h, h ∉ C → ∀ hne : pivot C hH ≠ h,
      ((s.hm (findPair (pivot C hH) h hne)).mulSlots (mpGMWMulId κ w .input)).shares.isSome =
        true → inShift s' sF w h = inShift s sF w h)
    (hp0 : s'.st.party (pivot C hH) = { s.st.party (pivot C hH) with
      syncMaskCommitted := smc, syncMaskBit := smb })
    (hpD : s'.pivotSacD = s.pivotSacD) (hpO : s'.pivotOpenD = s.pivotOpenD)
    (hω : ∀ k : CoinKey n κ c, (∀ v ki wi ri, k ≠ .syncMask v ki wi ri) → ω' k = ω k)
    (hsm : ∀ sk, (s.st.party (pivot C hH)).syncMaskCommitted sk = true →
      realSyncLocalBit0 κ c C (pivot C hH) s' sF ω' sk.wire sk.verifier sk.kind =
        realSyncLocalBit0 κ c C (pivot C hH) s sF ω sk.wire sk.verifier sk.kind →
      realSyncMask0 κ c C (pivot C hH) s' sF ω' sk =
        realSyncMask0 κ c C (pivot C hH) s sF ω sk) :
    PivotStable κ c C (pivot C hH) s s' sF sF ω ω' :=
  { sub := hm, wiresMono := fun _ _ h => h, inVal0Mono := fun _ _ _ => rfl, inShiftEq := his
    wc0Mono := fun _ _ h => by simpa [hp0] using h
    started0Mono := fun _ h => by simpa [hp0] using h
    sc0Mono := fun _ h => by simpa [hp0] using h
    ready0Mono := fun _ h => by simpa [hp0] using h
    ready0Jump := fun _ h0 h1 => by simp [hp0, h0] at h1
    sacProd0Mono := fun _ _ h => by simpa [hp0] using h
    sacMaskEq := fun w' t' hss => by
      simp only [realSacMask0, hp0, hpD]
      by_cases hd : (s.st.party (pivot C hH)).sacDOpened (w', t') = true
      · obtain ⟨hst, _, w₁, _, hwc⟩ := hI.pwf0.sacStartedWF w' t' hss
        have hr1 := hI.pwf0.startedDeps w' _ hst hwc w₁ (by simp [AuthGMWWireOp.deps])
        simp [hd, hwc, realReadyShare0_eq_of_mono hI hm (fun _ _ h => h) hr1]
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact hω _ fun _ _ _ _ => by simp
        · rfl
    padEq := fun w' h' _ _ _ => by
      simp only [realPad0, hp0, hpO]
      by_cases hos : (s.st.party (pivot C hH)).openSent (w', h') = true
      · have hr' := hI.pwf0.openStartedWF w' h' (hI.pwf0.openSentWF w' h' hos).1
        simp [hos, realReadyShare0_eq_of_mono hI hm (fun _ _ h => h) hr']
      · simp only [hos, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact hω _ fun _ _ _ _ => by simp
        · rfl
    sacCoinEq := fun w' t' _ => by
      simp only [realSacCoin0, hp0]
      split_ifs
      · rfl
      · exact hω _ fun _ _ _ _ => by simp
      · rfl
    syncMaskMatch := hsm }

private theorem mkRealSt_updParty_pivot_sync {c : ℕ} {s' : AuthGMWSimState n}
    {ω ω' : Coins n κ c} (hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω')
    (hI : Inv κ c C hH s sF) {smc smb sv : AuthGMWSyncKey n → Bool}
    {p' : AuthGMWPartyState n}
    (hp' : p' = { s.st.party (pivot C hH) with
      syncMaskCommitted := smc, syncMaskBit := smb, syncVerified := sv })
    (hst : s'.st = s.st.updParty (pivot C hH) p')
    {smbR : AuthGMWSyncKey n → Bool}
    (hsm : realSyncMask0 κ c C (pivot C hH) s' sF ω' = smbR) :
    (mkRealSnap κ c C (pivot C hH) s' sF ω').st =
      (mkRealSnap κ c C (pivot C hH) s sF ω).st.updParty (pivot C hH)
        { mkRealParty κ c C (pivot C hH) s sF ω (pivot C hH) with
          syncMaskCommitted := smc, syncMaskBit := smbR, syncVerified := sv } := by
  have hp0 : s'.st.party (pivot C hH) = { s.st.party (pivot C hH) with
      syncMaskCommitted := smc, syncMaskBit := smb, syncVerified := sv } := by
    rw [hst, updParty_self, hp']
  exact mkRealSt_updParty_pivot hst (by
    simp only [mkRealParty, pivot_notMem hH, ↓reduceIte, hp0, hsm,
      hS.share0_fun_eq hI (by simp [hp0]) (fun w h => by simp [hp0, hI.pwf0.not_ready_of_not_sc h]),
      hS.locAnd0_fun_eq hI (by simp [hp0]), hS.cross0_fun_eq hI (by simp [hp0]),
      hS.sacMask0_fun_eq hI (by simp [hp0])
        (fun w t h => by simp [hp0, hI.pwf0.not_sacDOpen_of_not_ss h]),
      hS.sacProd0_fun_eq hI (by simp [hp0]),
      hS.sacCoin0_fun_eq hI (by simp [hp0])
        (fun w t h => by simp [hp0, hI.pwf0.not_sacCoinOpen_of_not_cc h])])

private theorem step_sync_noop {q : AuthGMWNetQ n} (hI : Inv κ (cap κ) C hH s sF)
    (rep : AuthGMWNetR)
    (hreal : ∀ ω, realSyncStep κ (cap κ) C q (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) =
      PMF.pure (rep, mkRealSnap κ (cap κ) C (pivot C hH) s sF ω))
    (hideal : simSync κ (cap κ) C q s = pure (rep, s))
    (hrealNet : ∀ r, realNetStep κ (cap κ) C q r = realSyncStep κ (cap κ) C q r := by
      intro _
      rfl)
    (hsimNet : simNet κ (cap κ) C q s = simSync κ (cap κ) C q s := by rfl) :
    StepOK cap κ C hH (.inr (.inr (.outer q))) s sF :=
  step_net_noop hI (fun ω => (hrealNet _).trans (hreal ω))
    (by rw [hsimNet, hideal, simRun_pure])

/-! ### `syncCommitMask` -/

private theorem upd_setBankBit_bits {e₀ : Fin (pairCount n)} {r₀ : Fin 2} {id₀ : ℕ} {mb : Bool}
    (e : Fin (pairCount n)) (r : Fin 2) (id : ℕ) :
    ((Function.update s.hm e₀ ((s.hm e₀).setBankBit r₀ id₀ mb) e).hcomAnd.hcom.bank r).bits id =
      if e = e₀ ∧ r = r₀ ∧ id = id₀ then some mb else ((s.hm e).hcomAnd.hcom.bank r).bits id := by
  by_cases he : e = e₀
  · subst he
    by_cases hr : r = r₀
    · subst hr
      by_cases hid : id = id₀ <;> simp [HComMulState.setBankBit, hid]
    · simp [HComMulState.setBankBit, hr]
  · simp [he]

private theorem syncCommit_pair_slot {sk : AuthGMWSyncKey n} (hne : sk.sender ≠ sk.verifier)
    (hk : sk.kind.inBounds κ) (hr : sk.round < κ + 1) (mb : Bool)
    {e : Fin (pairCount n)} {r : Fin 2} (hri : edgeParty e r = sk.sender)
    {w : ℕ} {sl : AuthGMWPairSlot} (hsl : sl.inBounds κ) :
    ((Function.update s.hm (findPair sk.sender sk.verifier hne)
        ((s.hm (findPair sk.sender sk.verifier hne)).setBankBit
          (pairRoleOf sk.sender sk.verifier)
          (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)) mb) e).hcomAnd.hcom.bank r).bits
        (mpGMWPairSlot κ w sl) =
      if edgeParty e (1 - r) = sk.verifier ∧ w = sk.wire ∧ sl = .mask sk.kind sk.round then
        some mb
      else ((s.hm e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl) := by
  rw [upd_setBankBit_bits]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨rfl, rfl, hid⟩
    exact ⟨edgeParty_findPair_other hne, mpGMWPairSlot_inj hsl ⟨hk, hr⟩ hid⟩
  · rintro ⟨hpv, rfl, rfl⟩
    obtain ⟨_, hfp, _⟩ := findPair_edgeParty hri
    have he : e = findPair sk.sender sk.verifier hne := by
      rw [← hfp]
      simp [hpv]
    exact ⟨he, edgeParty_inj _ (hri.trans (he ▸ (edgeParty_findPair_self hne).symm)), rfl⟩

private theorem syncCommit_mh_slot {sk : AuthGMWSyncKey n}
    (hk : sk.kind.inBounds κ) (hr : sk.round < κ + 1) (mb : Bool)
    (hmLt : mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round) <
      (s.mh.bank sk.sender).cap)
    (hmNone : (s.mh.bank sk.sender).bits
      (mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round)) = none)
    {w : ℕ} {sl : AuthGMWMultiSlot n} (hsl : sl.inBounds κ) :
    ((mhCommit s.mh sk.sender (mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round))
        mb).bank sk.sender).bits (mpGMWMultiSlot n κ w sl) =
      if w = sk.wire ∧ sl = .mask sk.verifier sk.kind sk.round then some mb
      else (s.mh.bank sk.sender).bits (mpGMWMultiSlot n κ w sl) := by
  dsimp only [mhCommit]
  rw [congrArg Prod.snd (MultiHComState.stepInput_commit_eq hmLt hmNone)]
  simp only [Function.update_self]
  by_cases hws : w = sk.wire ∧ sl = .mask sk.verifier sk.kind sk.round
  · rcases hws with ⟨rfl, rfl⟩
    simp
  · rw [Function.update_of_ne (fun h => hws (mpGMWMultiSlot_inj hsl ⟨hk, hr⟩ h)), ite_eq_right hws]

private theorem syncCommit_occ {c : ℕ} (hI : Inv κ c C hH s sF) {sk : AuthGMWSyncKey n}
    (hne : sk.sender ≠ sk.verifier) (hi : sk.sender ∉ C)
    (hk : sk.kind.inBounds κ) (hr : sk.round < κ + 1) (mb : Bool)
    (hsub : SubMono s (simSyncCommitBody κ sk hne mb s))
    (hmLt : mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round) <
      (s.mh.bank sk.sender).cap)
    (hmNone : (s.mh.bank sk.sender).bits
      (mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round)) = none)
    (hhmEq : (simSyncCommitBody κ sk hne mb s).hm =
      Function.update s.hm (findPair sk.sender sk.verifier hne)
        ((s.hm (findPair sk.sender sk.verifier hne)).setBankBit
          (pairRoleOf sk.sender sk.verifier)
          (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)) mb))
    (hmulEq : ∀ e, ((simSyncCommitBody κ sk hne mb s).hm e).mulSlots = (s.hm e).mulSlots)
    (hhmOther : ∀ e r, edgeParty e r ≠ sk.sender →
      (((simSyncCommitBody κ sk hne mb s).hm e).hcomAnd.hcom.bank r).bits =
        ((s.hm e).hcomAnd.hcom.bank r).bits)
    (hhmOp : ∀ e r, (((simSyncCommitBody κ sk hne mb s).hm e).hcomAnd.hcom.bank r).opened =
      ((s.hm e).hcomAnd.hcom.bank r).opened) :
    HonestOcc κ C (pivot C hH) (simSyncCommitBody κ sk hne mb s) := by
  let p' := { s.st.party sk.sender with
    syncMaskCommitted := Function.update (s.st.party sk.sender).syncMaskCommitted sk true
    syncMaskBit := Function.update (s.st.party sk.sender).syncMaskBit sk mb }
  refine hI.occ.of_updParty hsub (i := sk.sender) (p' := p') rfl
    (fun j _ hj => by simp [simSyncCommitBody, mhCommit_bank_of_ne _ hj])
    (fun _ w sl hsl => by
      dsimp only [simSyncCommitBody]
      rw [syncCommit_mh_slot hk hr mb hmLt hmNone hsl]
      by_cases hws : w = sk.wire ∧ sl = .mask sk.verifier sk.kind sk.round
      · rcases hws with ⟨rfl, rfl⟩
        simp [p', honMHOcc]
      · rw [ite_eq_right hws, hI.occ.mhOcc _ hi w sl hsl]
        cases sl with
        | mask v' k' r' =>
          simp [p', honMHOcc, Function.update_of_ne
            (syncKey_mk_ne v' k' w r' fun ⟨h1, h2, h3, h4⟩ => hws ⟨h3, by simp [h1, h2, h4]⟩)]
        | _ => rfl)
    (fun e r _ => hhmOther e r)
    (fun _ e r hri => by
      rw [hhmEq, upd_setBankBit_bits,
        ite_eq_right (by simp [(mpGMWPairSlot_ne_zero κ sk.wire _).symm])]
      simpa [hri, p'] using hI.occ.pairZeroOcc e r (hri.symm ▸ hi))
    (fun e _ _ _ _ => by rw [hmulEq e])
    (fun _ e r hri w sl hsl => by
      rw [hhmEq, syncCommit_pair_slot hne hk hr mb hri hsl]
      by_cases hws : edgeParty e (1 - r) = sk.verifier ∧ w = sk.wire ∧ sl = .mask sk.kind sk.round
      · rcases hws with ⟨hpv, rfl, rfl⟩
        simp [hpv, p', honPairOcc]
      · rw [ite_eq_right hws, hI.occ.pairOcc e r (hri.symm ▸ hi) w sl hsl, hri]
        cases sl with
        | mask k' r' =>
          simp [p', honPairOcc, Function.update_of_ne
            (syncKey_mk_ne (edgeParty e (1 - r)) k' w r' fun ⟨h1, h2, h3, h4⟩ =>
              hws ⟨h1, h3, by simp [h2, h4]⟩)]
        | _ => simp [p', honPairOcc, hhmEq ▸ hmulEq e])
    (fun e _ _ _ _ => by rw [hmulEq e])
    (fun _ e r hri w mid hm' => by
      rw [hmulEq e, hI.occ.mulReq e r (hri.symm ▸ hi) w mid hm', hri]
      cases mid <;> rfl)
    (fun _ w h1 h2 j h => hmulEq _ ▸ hI.occ.inOwnerDeliv _ hi w h1 h2 j h)
    (fun _ w o h1 h2 h => hmulEq _ ▸ hI.occ.inOtherDeliv _ hi w o h1 h2 h)
    (fun _ w w₁ w₂ h1 h2 j h => hmulEq _ ▸ hI.occ.andDeliv _ hi w w₁ w₂ h1 h2 j h)
    (fun _ w t h1 j h => hmulEq _ ▸ hI.occ.sacProdDeliv _ hi w t h1 j h)
    (fun _ w r h h1 => hmulEq _ ▸ hI.occ.openSentDeliv _ hi w r h h1)
    (hI.occ.linOpenInv_of_same (i := sk.sender) (p' := p') rfl (fun _ => rfl) rfl
      fun e r _ _ _ => by rw [hhmOp e r])
    (fun _ sk' hm' => by by_cases hsk : sk' = sk <;> simp [p', hsk, hm'])

private theorem syncCommit_np {c : ℕ} (hI : Inv κ c C hH s sF) {sk : AuthGMWSyncKey n}
    (hne : sk.sender ≠ sk.verifier) (hi : sk.sender ∉ C)
    (hk : sk.kind.inBounds κ) (hr : sk.round < κ + 1) (mb : Bool)
    (hsub : SubMono s (simSyncCommitBody κ sk hne mb s))
    (hmLt : mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round) <
      (s.mh.bank sk.sender).cap)
    (hmNone : (s.mh.bank sk.sender).bits
      (mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round)) = none)
    (hhmEq : (simSyncCommitBody κ sk hne mb s).hm =
      Function.update s.hm (findPair sk.sender sk.verifier hne)
        ((s.hm (findPair sk.sender sk.verifier hne)).setBankBit
          (pairRoleOf sk.sender sk.verifier)
          (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)) mb))
    (hmulEq : ∀ e, ((simSyncCommitBody κ sk hne mb s).hm e).mulSlots = (s.hm e).mulSlots)
    (hhmOther : ∀ e r, edgeParty e r ≠ sk.sender →
      (((simSyncCommitBody κ sk hne mb s).hm e).hcomAnd.hcom.bank r).bits =
        ((s.hm e).hcomAnd.hcom.bank r).bits) :
    NonPivotBits κ C (pivot C hH) (simSyncCommitBody κ sk hne mb s) := by
  let p' := { s.st.party sk.sender with
    syncMaskCommitted := Function.update (s.st.party sk.sender).syncMaskCommitted sk true
    syncMaskBit := Function.update (s.st.party sk.sender).syncMaskBit sk mb }
  refine NonPivotBits.of_updParty hI hsub (i := sk.sender) (p' := p') rfl
    (fun j _ _ hj => by simp [simSyncCommitBody, mhCommit_bank_of_ne _ hj])
    (fun e r _ _ => hhmOther e r)
    (fun _ e r hri hz => hsub.hmBits e r _ false
      (hI.np.pairZeroVal e r (hri.symm ▸ hi) (by rwa [hri])))
    (fun _ hi0 w sl hsl hso => by
      dsimp only [simSyncCommitBody] at hso ⊢
      rw [syncCommit_mh_slot hk hr mb hmLt hmNone hsl] at hso ⊢
      by_cases hws : w = sk.wire ∧ sl = .mask sk.verifier sk.kind sk.round
      · rcases hws with ⟨rfl, rfl⟩
        simp [p', honMHVal]
      · rw [ite_eq_right hws] at hso ⊢
        rw [hI.np.mhVal _ hi hi0 w sl hsl hso]
        cases sl with
        | mask v' k' r' =>
          simp [p', honMHVal, Function.update_of_ne
            (syncKey_mk_ne v' k' w r' fun ⟨h1, h2, h3, h4⟩ => hws ⟨h3, by simp [h1, h2, h4]⟩)]
        | _ => rfl)
    (fun _ hi0 e r hri w sl hsl b hb hso => by
      rw [hhmEq, syncCommit_pair_slot hne hk hr mb hri hsl] at hso ⊢
      by_cases hws : edgeParty e (1 - r) = sk.verifier ∧ w = sk.wire ∧ sl = .mask sk.kind sk.round
      · rcases hws with ⟨hpv, rfl, rfl⟩
        simp only [hpv, p', honPairDirectVal, Function.update_self, Option.some.injEq] at hb
        simp [hpv, hb]
      · rw [ite_eq_right hws] at hso ⊢
        refine hI.np.pairVal e r (hri.symm ▸ hi) (hri.symm ▸ hi0) w sl hsl b ?_ hso
        rw [hri]
        cases sl with
        | mask k' r' =>
          simpa [p', honPairDirectVal, Function.update_of_ne
            (syncKey_mk_ne (edgeParty e (1 - r)) k' w r' fun ⟨h1, h2, h3, h4⟩ =>
              hws ⟨h1, h3, by simp [h2, h4]⟩)] using hb
        | _ => exact hb)
    (fun _ hi0 w h1 h2 => by
      simpa only [pairMulShare, hmulEq] using hI.np.inOwnerShare _ hi hi0 w h1 h2)
    (fun _ hi0 => hI.np.locAndEq _ hi hi0)
    (fun _ hi0 w w₁ w₂ h1 h2 => by
      simpa only [pairMulShare, hmulEq] using hI.np.andShare _ hi hi0 w w₁ w₂ h1 h2)
    (fun _ hi0 w w₁ w₂ t h1 h2 => by
      simpa only [pairMulShare, hmulEq] using hI.np.sacProdEq _ hi hi0 w w₁ w₂ t h1 h2)

private theorem syncCommit_inv {c : ℕ} (hI : Inv κ c C hH s sF) {sk : AuthGMWSyncKey n}
    (hne : sk.sender ≠ sk.verifier) (hi : sk.sender ∉ C) (hval : sk.valid κ c = true)
    (hsr : authGMWSyncSlotReady (s.st.party sk.sender) sk.wire sk.kind = true)
    (hnm : (s.st.party sk.sender).syncMaskCommitted sk = false) (mb : Bool) :
    let s' := simSyncCommitBody κ sk hne mb s
    SubMono s s' ∧ Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  intro s'
  let p' := { s.st.party sk.sender with
    syncMaskCommitted := Function.update (s.st.party sk.sender).syncMaskCommitted sk true
    syncMaskBit := Function.update (s.st.party sk.sender).syncMaskBit sk mb }
  obtain ⟨_, hw, hr, hk⟩ := (syncKey_valid_iff sk).mp hval
  have he0 := edgeParty_findPair_self hne
  have hmLt : mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round) <
      (s.mh.bank sk.sender).cap := hI.mh.cap sk.sender ▸ mpGMWMultiSlot_lt hw ⟨hk, hr⟩
  have hmNone : (s.mh.bank sk.sender).bits
      (mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round)) = none :=
    Option.not_isSome_iff_eq_none.mp (by
      simpa [honMHOcc, hnm] using
        hI.occ.mhOcc _ hi sk.wire (.mask sk.verifier sk.kind sk.round) ⟨hk, hr⟩)
  have hpNone : ((s.hm (findPair sk.sender sk.verifier hne)).hcomAnd.hcom.bank
      (pairRoleOf sk.sender sk.verifier)).bits
      (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)) = none :=
    Option.not_isSome_iff_eq_none.mp (by
      rw [hI.occ.pairOcc _ _ (he0.symm ▸ hi) sk.wire (.mask sk.kind sk.round) ⟨hk, hr⟩,
        he0, edgeParty_findPair_other hne]
      simp [honPairOcc, hnm])
  have hhmEq : s'.hm = Function.update s.hm (findPair sk.sender sk.verifier hne)
      ((s.hm (findPair sk.sender sk.verifier hne)).setBankBit
        (pairRoleOf sk.sender sk.verifier)
        (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)) mb) := by
    dsimp only [s', simSyncCommitBody, updPair]
    rw [hmStep, HComMulState.stepInput_commit_eq (hI.hm.cap _ _ ▸ mpGMWPairSlot_lt hw ⟨hk, hr⟩)
      hpNone]
  have hsub : SubMono s s' := SubMono.of_edge (fun _ _ _ h => mhCommit_bits_mono _ _ _ _ h)
    (hmEdgeMono_updPair hne _ s.hm fun role hs => HMEdgeMono.commit hs role _ mb)
  have hmulEq : ∀ e, (s'.hm e).mulSlots = (s.hm e).mulSlots := fun e => by
    rw [hhmEq]
    by_cases he : e = findPair sk.sender sk.verifier hne <;> simp [he, HComMulState.setBankBit]
  have hhmOther : ∀ e r, edgeParty e r ≠ sk.sender →
      ((s'.hm e).hcomAnd.hcom.bank r).bits = ((s.hm e).hcomAnd.hcom.bank r).bits :=
    fun e r hri => funext fun id => by
      rw [hhmEq, upd_setBankBit_bits, ite_eq_right fun ⟨h1, h2, _⟩ => hri (h1 ▸ h2 ▸ he0)]
  have hhmOp : ∀ e r, ((s'.hm e).hcomAnd.hcom.bank r).opened =
      ((s.hm e).hcomAnd.hcom.bank r).opened := fun e r => by
    rw [hhmEq]
    by_cases he : e = findPair sk.sender sk.verifier hne <;>
      simp [he, HComMulState.setBankBit_opened]
  obtain ⟨hss, hbud⟩ := syncSac_and_budget_of_updParty (sF' := sF) hI hsub (i := sk.sender)
    (p' := p') rfl (fun k _ _ _ h => by simpa [s', simSyncCommitBody, mhCommit_opened] using h)
    (fun e r _ _ _ h => (hhmOp e r).symm ▸ h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ h => h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) rfl rfl
  have hpwf' : PartyWF κ c sk.sender p' :=
    { hI.pwf _ hi with
      syncMaskWF := fun sk' hm' => by
        rw [show authGMWSyncSlotReady p' sk'.wire sk'.kind =
          authGMWSyncSlotReady (s.st.party sk.sender) sk'.wire sk'.kind by cases sk'.kind <;> rfl]
        rcases eq_or_ne sk' sk with rfl | hsk
        · exact ⟨rfl, hval, hsr⟩
        · exact (hI.pwf _ hi).syncMaskWF sk' (by simpa [p', Function.update_of_ne hsk] using hm') }
  exact ⟨hsub, ⟨hI.ideal.of_updParty_same rfl rfl rfl rfl rfl rfl rfl, hI.mh.commit _ _ mb,
    hhmEq.symm ▸ hI.hm.update _ (((hmSound_iff_edge.mp hI.hm) _).setBankBit mb hpNone),
    pwf_updParty hI.pwf fun _ => hpwf',
    syncCommit_occ hI hne hi hk hr mb hsub hmLt hmNone hhmEq hmulEq hhmOther hhmOp,
    syncCommit_np hI hne hi hk hr mb hsub hmLt hmNone hhmEq hmulEq hhmOther, hss⟩, hbud⟩

private theorem syncCommit_sub_eq {c : ℕ} (hI : Inv κ c C hH s sF)
    {sk : AuthGMWSyncKey n} (hne : sk.sender ≠ sk.verifier)
    (hk : sk.kind.inBounds κ) (hr : sk.round < κ + 1)
    {bSim bReal : Bool} {ω ω' : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s (simSyncCommitBody κ sk hne bSim s) sF sF ω ω')
    (h0 : sk.sender = pivot C hH →
      realSyncMask0 κ c C (pivot C hH) (simSyncCommitBody κ sk hne bSim s) sF ω' sk = bReal)
    (hne0 : sk.sender ≠ pivot C hH → bSim = bReal) :
    let s' := simSyncCommitBody κ sk hne bSim s
    mhCommit (mkRealMH κ c C (pivot C hH) s sF ω) sk.sender
        (mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round)) bReal =
      mkRealMH κ c C (pivot C hH) s' sF ω' ∧
    updPair sk.sender sk.verifier hne
        (fun role => hmStep role (.commit (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)) bReal))
        (mkRealHMEdge κ c C (pivot C hH) s sF ω) =
      mkRealHMEdge κ c C (pivot C hH) s' sF ω' := by
  refine ⟨?_, ?_⟩
  · symm
    dsimp only [mkRealMH]
    refine (liftMH_commit _ _ _ _ _ _ _ _ _ _ bSim bReal (fun hi0 _ _ => ?_)
      (fun hni _ _ => hne0 hni)).trans ?_
    · dsimp only [realMHBit0]
      rw [decodeMultiSlot_encode (sl := .mask sk.verifier sk.kind sk.round) ⟨hk, hr⟩]
      dsimp only
      rw [syncKey_eta hi0]
      exact h0 hi0
    · rw [hS.liftMH_base hI]
      rfl
  · symm
    refine hS.mkRealHM_updPair hI hne
      (gS := fun role => hmStep role (.commit (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round))
        bSim)) rfl ?_
    refine (liftEdge_commit _ _ _ _ _ _ _ _ _ _ _ bSim bReal (fun hi0 _ _ => ?_)
      (fun hni _ _ => ?_)).trans (by rw [hS.liftEdge_base hI])
    · rw [edgeParty_findPair_self hne] at hi0
      dsimp only [realPairBit0]
      rw [decodePairSlot_encode (sl := .mask sk.kind sk.round) ⟨hk, hr⟩]
      dsimp only
      rw [edgeParty_findPair_other hne, syncKey_eta hi0]
      exact h0 hi0
    · rw [edgeParty_findPair_self hne] at hni
      rw [hne0 hni]
      split_ifs
      · exact realPeerPairBit_of_ne _ _ _ _ _ _ _ sk.wire
          (show AuthGMWPairSlot.inBounds κ (.mask sk.kind sk.round) from ⟨hk, hr⟩)
          (by simp) (by simp) bReal
      · rfl

private theorem syncCommit_pivot_snap {c : ℕ} (hI : Inv κ c C hH s sF)
    {sk : AuthGMWSyncKey n} (hne : sk.sender ≠ sk.verifier)
    (hi0 : sk.sender = pivot C hH) (hw : sk.wire < c) (hr : sk.round < κ + 1)
    (hk : sk.kind.inBounds κ) (hnm : (s.st.party sk.sender).syncMaskCommitted sk = false)
    (hsub : SubMono s (simSyncCommitBody κ sk hne false s)) (ω : Coins n κ c) (mb : Bool) :
    let s' := simSyncCommitBody κ sk hne false s
    let key := syncMaskKey sk hw hr hk
    let snap := mkRealSnap κ c C (pivot C hH) s sF ω
    (⟨snap.st.updParty sk.sender { snap.st.party sk.sender with
        syncMaskCommitted := Function.update (snap.st.party sk.sender).syncMaskCommitted sk true
        syncMaskBit := Function.update (snap.st.party sk.sender).syncMaskBit sk mb },
      mhCommit snap.mh sk.sender
        (mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round)) mb,
      updPair sk.sender sk.verifier hne
        (fun role => hmStep role (.commit (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)) mb))
        snap.hm⟩ : RealSnap n) =
      mkRealSnap κ c C (pivot C hH) s' sF (Function.update ω key mb) := by
  let s' := simSyncCommitBody κ sk hne false s
  let key := syncMaskKey sk hw hr hk
  let ω' := Function.update ω key mb
  have hp0 : s'.st.party (pivot C hH) = { s.st.party (pivot C hH) with
      syncMaskCommitted := Function.update (s.st.party (pivot C hH)).syncMaskCommitted sk true
      syncMaskBit := Function.update (s.st.party (pivot C hH)).syncMaskBit sk false } := by
    simp [s', simSyncCommitBody, hi0, updParty_self]
  have hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω' :=
    pivotStable_sync hI hsub (inShift_eq_of_updParty_wcMono hI rfl fun _ _ _ _ h => h) hp0 rfl rfl
      (fun _ h => Function.update_of_ne (h _ _ _ _) _ _) fun sk' hm' hloc => by
        have hneK : sk' ≠ sk := fun h => by
          rw [h, ← hi0, hnm] at hm'
          cases hm'
        exact realSyncMask0_congr (by simp [hp0, hneK]) rfl rfl hloc fun _ _ _ =>
          Function.update_of_ne
            (syncMask_key_ne ((hI.pwf0.syncMaskWF sk' hm').1.trans hi0.symm) hneK) _ _
  have hrespNone : s.st.pub.syncResponse sk = none := by
    cases hz : s.st.pub.syncResponse sk with
    | none => rfl
    | some z =>
      have := (hI.occ.respHon sk z (hi0.symm ▸ pivot_notMem hH) hz).2
      simp [hnm] at this
  have hsmNew : realSyncMask0 κ c C (pivot C hH) s' sF ω' sk = mb := by
    dsimp only [realSyncMask0]
    rw [dite_eq_left ⟨by simp [hp0], hw, hr, syncKind_toNat_lt hk⟩]
    change (match s.st.pub.syncChallenge sk, s.st.pub.syncResponse sk with
      | some ch, some z => _ | _, _ => _) = mb
    rw [hrespNone]
    cases s.st.pub.syncChallenge sk <;> simp [ω', key, syncMaskKey]
  have hsmFun : realSyncMask0 κ c C (pivot C hH) s' sF ω' =
      Function.update (realSyncMask0 κ c C (pivot C hH) s sF ω) sk mb := funext fun sk' => by
    by_cases hsk : sk' = sk
    · subst hsk
      simp [hsmNew]
    · rw [Function.update_of_ne hsk]
      cases h : (s.st.party (pivot C hH)).syncMaskCommitted sk'
      · simp [realSyncMask0, hp0, hsk, h]
      · exact hS.syncMask0_eq hI h
  obtain ⟨hmhR, hhmR⟩ := syncCommit_sub_eq hI hne hk hr hS (fun _ => hsmNew) (fun h => absurd hi0 h)
  have hstR := mkRealSt_updParty_pivot_sync hS hI rfl (by
    dsimp only [s', simSyncCommitBody]
    rw [hi0]) hsmFun
  exact RealSnap.ext (by simpa [mkRealSnap, mkRealParty, pivot_notMem hH, hi0] using hstR.symm)
    hmhR hhmR

/-- Discharge `StepOK` for `.syncCommitMask sk`. -/
theorem step_syncCommitMask (hI : Inv κ (cap κ) C hH s sF) (sk : AuthGMWSyncKey n) :
    StepOK cap κ C hH (.inr (.inr (.outer (.syncCommitMask sk)))) s sF := by
  by_cases hne : sk.sender ≠ sk.verifier
  · have hgdEq : ∀ ω, (decide (sk.sender ∉ C) && sk.valid κ (cap κ) &&
        authGMWSyncSlotReady (mkRealParty κ (cap κ) C (pivot C hH) s sF ω sk.sender)
          sk.wire sk.kind &&
        !(mkRealParty κ (cap κ) C (pivot C hH) s sF ω sk.sender).syncMaskCommitted sk) =
        (decide (sk.sender ∉ C) && sk.valid κ (cap κ) &&
          authGMWSyncSlotReady (s.st.party sk.sender) sk.wire sk.kind &&
          !(s.st.party sk.sender).syncMaskCommitted sk) := fun ω => by
      by_cases hi : sk.sender ∈ C
      · simp [hi]
      · rw [hI.syncSlotReady_mkReal hi ω,
          (mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hi).syncMaskCommitted]
    by_cases hg : (decide (sk.sender ∉ C) && sk.valid κ (cap κ) &&
        authGMWSyncSlotReady (s.st.party sk.sender) sk.wire sk.kind &&
        !(s.st.party sk.sender).syncMaskCommitted sk) = true
    · have hg' := hg
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg'
      rcases hg' with ⟨⟨⟨hi, hval⟩, hsr⟩, hnm⟩
      obtain ⟨_, hw, hr, hk⟩ := (syncKey_valid_iff sk).mp hval
      by_cases hi0 : sk.sender = pivot C hH
      · obtain ⟨hsub, hInv', hbud⟩ := syncCommit_inv hI hne hi hval hsr hnm false
        refine step_net_absorb (rep := .ack) (s' := simSyncCommitBody κ sk hne false s)
          (syncMaskKey sk hw hr hk) (fun ω => ?_)
          (by
            simp only [simNet, simSync, dite_eq_left hne, hg, ↓reduceIte]
            simp only [hi0, isPivot_pivot hH, ↓reduceIte, simRun_pure]) hInv' hbud
        simp only [realNetStep, realSyncStep, dite_eq_left hne, mkRealSnap, hgdEq ω, hg, ↓reduceIte]
        exact congrArg (PMF.map · unifBool.eval) (funext fun mb =>
          Prod.ext rfl (syncCommit_pivot_snap hI hne hi0 hw hr hk hnm hsub ω mb))
      · have hinv := fun mb => syncCommit_inv hI hne hi hval hsr hnm mb
        refine step_net_unif (rep := fun _ => .ack)
          (s' := fun mb => simSyncCommitBody κ sk hne mb s) (fun ω => ?_)
          (by simp only [simNet, simSync, dite_eq_left hne, hg, ↓reduceIte, isPivot_of_ne hH hi0,
            Bool.false_eq_true, simRun_sample_pure])
          (fun mb => (hinv mb).2.1) (fun mb => (hinv mb).2.2)
        simp only [realNetStep, realSyncStep, dite_eq_left hne, mkRealSnap, hgdEq ω, hg, ↓reduceIte]
        refine congrArg (PMF.map · unifBool.eval) (funext fun mb => Prod.ext rfl ?_)
        have hS := PivotStable.of_same_pivot hI (hinv mb).1
          (updParty_of_ne _ (Ne.symm hi0) _) rfl rfl rfl (fun _ _ h => h) (fun _ _ _ => rfl)
          (inShift_eq_of_updParty_wcMono hI rfl (fun _ _ _ _ h => h)) ω
        obtain ⟨hmhR, hhmR⟩ := syncCommit_sub_eq hI hne hk hr hS
          (fun h => absurd h hi0) (fun _ => rfl)
        let pr := mkRealParty κ (cap κ) C (pivot C hH) s sF ω sk.sender
        have hstR := hS.mkRealSt_updParty_other hI hi hi0 rfl
          (pR := { pr with
            syncMaskCommitted := Function.update pr.syncMaskCommitted sk true
            syncMaskBit := Function.update pr.syncMaskBit sk mb })
          (by simp [pr, mkRealParty, hi, hi0])
        exact RealSnap.ext hstR.symm hmhR hhmR
    · exact step_sync_noop hI .ack
        (fun ω => by simp only [realSyncStep, dite_eq_left hne, mkRealSnap, hgdEq ω,
          ite_eq_right hg])
        (by simp only [simSync, dite_eq_left hne, ite_eq_right hg])
  · exact step_sync_noop hI .ack (fun _ => by simp only [realSyncStep, dite_eq_right hne])
      (by simp only [simSync, dite_eq_right hne])

/-! ### `syncChallenge` (with adaptive Markov halving) -/

private theorem syncChalReady_com {c : ℕ} (hI : Inv κ c C hH s sF)
    {sk : AuthGMWSyncKey n} (hne : sk.verifier ≠ sk.sender)
    (hcr : syncChalReady κ sk hne s.mh s.hm = true) :
    ((s.mh.bank sk.sender).bits
      (mpGMWMultiSlot n κ sk.wire (sk.kind.multiSlot sk.verifier))).isSome = true ∧
    ((s.mh.bank sk.sender).bits
      (mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round))).isSome = true ∧
    (pairBit s.hm sk.sender sk.verifier hne.symm
      (mpGMWPairSlot κ sk.wire sk.kind.pairSlot)).isSome = true ∧
    (pairBit s.hm sk.sender sk.verifier hne.symm
      (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round))).isSome = true := by
  simp only [syncChalReady, Bool.and_eq_true, decide_eq_true_eq] at hcr
  obtain ⟨⟨⟨hq1, hq2⟩, hq3⟩, hq4⟩ := hcr
  exact ⟨hI.mh_isSome_of_queryCommit hq1, hI.mh_isSome_of_queryCommit hq2,
    hI.pair_isSome_of_queryCommit hne hq3, hI.pair_isSome_of_queryCommit hne hq4⟩

private theorem mkRealSnap_setSyncCh {c : ℕ} (hI : Inv κ c C hH s sF)
    (sk : AuthGMWSyncKey n) (ch : Bool) (hnone : s.st.pub.syncChallenge sk = none)
    (ω : Coins n κ c) :
    let s' := { s with st := authGMWUpdSyncCh s.st sk ch }
    { mkRealSnap κ c C (pivot C hH) s sF ω with
      st := authGMWUpdSyncCh (mkRealSnap κ c C (pivot C hH) s sF ω).st sk ch } =
      mkRealSnap κ c C (pivot C hH) s' sF ω := by
  let s' := { s with st := authGMWUpdSyncCh s.st sk ch }
  have hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω :=
    pivotStable_sync hI (.of_eq rfl rfl) (fun _ _ _ _ _ => rfl) rfl rfl rfl (fun _ _ => rfl)
      fun sk' hm' hloc => by
        by_cases hsk : sk' = sk
        · subst hsk
          have hsd : sk'.sender ∉ C := (hI.pwf0.syncMaskWF sk' hm').1.symm ▸ pivot_notMem hH
          have hrn : s.st.pub.syncResponse sk' = none := by
            cases hz : s.st.pub.syncResponse sk' with
            | none => rfl
            | some z =>
              have := (hI.occ.respHon sk' z hsd hz).1
              simp [hnone] at this
          simp [realSyncMask0, s', authGMWUpdSyncCh, hnone, hrn]
        · exact realSyncMask0_congr rfl (by simp [s', authGMWUpdSyncCh, hsk]) rfl hloc
            fun _ _ _ => rfl
  exact RealSnap.ext
    (AuthGMWHybridState.ext (hS.mkRealParty_eq_of_eq hI rfl).symm rfl)
    (hS.mkRealMH_eq_of_eq hI rfl).symm (hS.mkRealHM_eq_of_eq hI rfl).symm

private theorem syncSlot_setCh_of_ne (sk : AuthGMWSyncKey n) (ch : Bool)
    {sd v : Fin n} {k : AuthGMWSyncKind} {w : ℕ}
    (hne : sd ≠ sk.sender ∨ v ≠ sk.verifier ∨ k ≠ sk.kind ∨ w ≠ sk.wire) :
    let s' := { s with st := authGMWUpdSyncCh s.st sk ch }
    (syncAlive κ s' sd v k w ↔ syncAlive κ s sd v k w) ∧
    syncRem κ s' sd v k w = syncRem κ s sd v k w ∧
    syncSlotBudget κ s' sd v k w = syncSlotBudget κ s sd v k w := by
  intro s'
  have hch : ∀ t, s'.st.pub.syncChallenge ⟨sd, v, k, w, t⟩ =
      s.st.pub.syncChallenge ⟨sd, v, k, w, t⟩ := fun t => by
    refine Function.update_of_ne (fun h => ?_) _ _
    cases h
    rcases hne with h | h | h | h <;> exact h rfl
  have hal : syncAlive κ s' sd v k w ↔ syncAlive κ s sd v k w :=
    ⟨fun ha t ht => by simpa only [hch t] using ha t ht,
     fun ha t ht => by simpa only [hch t] using ha t ht⟩
  have hrem : syncRem κ s' sd v k w = syncRem κ s sd v k w :=
    congrArg Finset.card (Finset.filter_congr fun t _ => by rw [hch t])
  refine ⟨hal, hrem, ?_⟩
  dsimp only [syncSlotBudget]
  rw [hrem]
  classical
  exact if_congr (not_congr hal) rfl (if_congr Iff.rfl rfl rfl)

private theorem syncRem_setCh_eq (sk : AuthGMWSyncKey n) (ch : Bool)
    (ht : sk.round < κ + 1) (hnone : s.st.pub.syncChallenge sk = none) :
    syncRem κ s sk.sender sk.verifier sk.kind sk.wire =
      syncRem κ { s with st := authGMWUpdSyncCh s.st sk ch }
        sk.sender sk.verifier sk.kind sk.wire + 1 := by
  cases sk with
  | mk sd v k w r =>
    dsimp only [syncRem, authGMWUpdSyncCh] at ht hnone ⊢
    rw [← Finset.card_insert_of_notMem (a := r) (by simp)]
    refine congrArg Finset.card (Finset.ext fun t => ?_)
    by_cases htr : t = r
    · subst htr
      simp [ht, hnone]
    · simp [htr]

private theorem inv_setSyncCh {c : ℕ} (hI : Inv κ c C hH s sF)
    (sk : AuthGMWSyncKey n) (ch : Bool) (hval : sk.valid κ c = true)
    (hnone : s.st.pub.syncChallenge sk = none)
    (hcom : sk.sender ∈ C → sk.verifier ∉ C → ∃ hne : sk.sender ≠ sk.verifier,
      ((s.mh.bank sk.sender).bits
        (mpGMWMultiSlot n κ sk.wire (sk.kind.multiSlot sk.verifier))).isSome = true ∧
      ((s.mh.bank sk.sender).bits
        (mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round))).isSome = true ∧
      (pairBit s.hm sk.sender sk.verifier hne
        (mpGMWPairSlot κ sk.wire sk.kind.pairSlot)).isSome = true ∧
      (pairBit s.hm sk.sender sk.verifier hne
        (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round))).isSome = true)
    (hnoSelf : sk.sender ∈ C → sk.verifier ∉ C →
      syncEquiv κ s sk.sender sk.verifier sk.kind sk.wire →
      syncAlive κ { s with st := authGMWUpdSyncCh s.st sk ch }
        sk.sender sk.verifier sk.kind sk.wire →
      0 < syncRem κ { s with st := authGMWUpdSyncCh s.st sk ch }
        sk.sender sk.verifier sk.kind sk.wire) :
    Inv κ c C hH { s with st := authGMWUpdSyncCh s.st sk ch } sF :=
  { hI with
    ideal := { hI.ideal with }
    np := { hI.np with }
    occ := { hI.occ with
      respHon := fun sk' z hs hz => by
        obtain ⟨hc, hm⟩ := hI.occ.respHon sk' z hs hz
        refine ⟨?_, hm⟩
        by_cases hsk : sk' = sk
        · subst hsk
          simp [authGMWUpdSyncCh]
        · simpa [authGMWUpdSyncCh, Function.update_of_ne hsk] using hc }
    ss := { hI.ss with
      syncChalCom := fun sk' hsd hv hc => by
        by_cases hsk : sk' = sk
        · subst hsk
          exact ⟨hval, hcom hsd hv⟩
        · exact hI.ss.syncChalCom sk' hsd hv
            (by simpa [authGMWUpdSyncCh, Function.update_of_ne hsk] using hc)
      syncVerInv := fun sk' hsd hv hvv => by
        obtain ⟨hv', ch', z, hc, hz, hne, hmO, hpO⟩ := hI.ss.syncVerInv sk' hsd hv hvv
        have hsk : sk' ≠ sk := fun h => by
          rw [h, hnone] at hc
          cases hc
        exact ⟨hv', ch', z, by simpa [authGMWUpdSyncCh, Function.update_of_ne hsk] using hc,
          hz, hne, hmO, hpO⟩
      noBadSync := fun sd hsd v hv w hw k hk heq ha => by
        by_cases hEq : sd = sk.sender ∧ v = sk.verifier ∧ k = sk.kind ∧ w = sk.wire
        · rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
          exact hnoSelf hsd hv heq ha
        · have hne : sd ≠ sk.sender ∨ v ≠ sk.verifier ∨ k ≠ sk.kind ∨ w ≠ sk.wire := by tauto
          have hsb := syncSlot_setCh_of_ne (s := s) (κ := κ) sk ch hne
          rw [hsb.2.1]
          exact hI.ss.noBadSync sd hsd v hv w hw k hk heq (hsb.1.mp ha) } }

private theorem syncBudget_split {c : ℕ} (sk : AuthGMWSyncKey n)
    (hsd : sk.sender ∈ C) (hv : sk.verifier ∉ C) (hw : sk.wire < c) (hk : sk.kind.inBounds κ) :
    ∃ other : ℝ≥0∞, ∀ st : AuthGMWSimState n,
      (st = s ∨ ∃ ch, st = { s with st := authGMWUpdSyncCh s.st sk ch }) →
      totalBudget κ c C (pivot C hH) (st, sF) =
        syncSlotBudget κ st sk.sender sk.verifier sk.kind sk.wire + other := by
  let ki0 : Fin (κ + 4) := ⟨sk.kind.toNat, syncKind_toNat_lt hk⟩
  have hvM : sk.verifier ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
  have hwM : sk.wire ∈ Finset.range c := Finset.mem_range.mpr hw
  let o1 := ∑ ki ∈ Finset.univ.erase ki0,
    syncSlotBudget κ s sk.sender sk.verifier (decodeSyncKind ki.val) sk.wire
  let o2 := ∑ w' ∈ (Finset.range c).erase sk.wire, ∑ ki : Fin (κ + 4),
    syncSlotBudget κ s sk.sender sk.verifier (decodeSyncKind ki.val) w'
  let o3 := ∑ v' ∈ (Finset.univ \ C).erase sk.verifier, ∑ w' ∈ Finset.range c, ∑ ki : Fin (κ + 4),
    syncSlotBudget κ s sk.sender v' (decodeSyncKind ki.val) w'
  let o4 := ∑ sd' ∈ C.erase sk.sender, ∑ v' ∈ Finset.univ \ C, ∑ w' ∈ Finset.range c,
    ∑ ki : Fin (κ + 4), syncSlotBudget κ s sd' v' (decodeSyncKind ki.val) w'
  refine ⟨o1 + o2 + o3 + o4 + sacBudget κ c C (pivot C hH) s, fun st hst => ?_⟩
  dsimp only [totalBudget, syncBudget]
  rw [← Finset.add_sum_erase C _ hsd, ← Finset.add_sum_erase (Finset.univ \ C) _ hvM,
    ← Finset.add_sum_erase (Finset.range c) _ hwM,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ki0),
    show decodeSyncKind ki0.val = sk.kind from decodeSyncKind_toNat sk.kind]
  rcases hst with rfl | ⟨ch, rfl⟩
  · simp only [o1, o2, o3, o4, add_assoc]
  · have hto : ∀ m, (decodeSyncKind m).toNat = m := fun m => match m with
      | 0 | 1 | 2 => rfl | k + 3 => Nat.add_comm 3 k
    have e1 : _ = o1 := Finset.sum_congr rfl fun ki hki =>
      (syncSlot_setCh_of_ne sk ch (.inr (.inr (.inl fun h => (Finset.mem_erase.mp hki).1
        (Fin.ext (by simpa [ki0, hto] using congrArg AuthGMWSyncKind.toNat h)))))).2.2
    have e2 : _ = o2 := Finset.sum_congr rfl fun w' hw' => Finset.sum_congr rfl fun _ _ =>
      (syncSlot_setCh_of_ne sk ch (.inr (.inr (.inr (Finset.mem_erase.mp hw').1)))).2.2
    have e3 : _ = o3 := Finset.sum_congr rfl fun v' hv' => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ =>
        (syncSlot_setCh_of_ne sk ch (.inr (.inl (Finset.mem_erase.mp hv').1))).2.2
    have e4 : _ = o4 := Finset.sum_congr rfl fun sd' hsd' => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        (syncSlot_setCh_of_ne sk ch (.inl (Finset.mem_erase.mp hsd').1)).2.2
    have hsac : sacBudget κ c C (pivot C hH) { s with st := authGMWUpdSyncCh s.st sk ch } =
        sacBudget κ c C (pivot C hH) s := by
      dsimp only [sacBudget]
      classical
      exact if_congr Iff.rfl rfl (Finset.sum_congr rfl fun _ _ =>
        if_congr Iff.rfl rfl (if_congr Iff.rfl rfl rfl))
    rw [e1, e2, e3, e4, hsac]
    simp only [add_assoc]

private theorem syncChal_hon_steps (hI : Inv κ (cap κ) C hH s sF)
    (sk : AuthGMWSyncKey n) (cCorrupt : Bool) (hne : sk.verifier ≠ sk.sender)
    (hval : sk.valid κ (cap κ) = true) (hnone : s.st.pub.syncChallenge sk = none)
    (hv : sk.verifier ∉ C) (hcr : syncChalReady κ sk hne s.mh s.hm = true) :
    (∀ ω, realNetStep κ (cap κ) C (.syncChallenge sk cCorrupt)
        (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) =
      unifBool.eval.map fun ch => (.pubBit (some ch),
        mkRealSnap κ (cap κ) C (pivot C hH) { s with st := authGMWUpdSyncCh s.st sk ch } sF ω)) ∧
    simRun cap C (simNet κ (cap κ) C (.syncChallenge sk cCorrupt) s) sF =
      unifBool.eval.map fun ch =>
        ((.pubBit (some ch), { s with st := authGMWUpdSyncCh s.st sk ch }), sF) := by
  refine ⟨fun ω => ?_, ?_⟩
  · simp only [realNetStep, realSyncStep, dite_eq_left hne, mkRealSnap, hval, hnone,
      Option.isNone_none, Bool.and_self, ↓reduceIte, hv, syncChalReady_mkReal, hcr]
    exact congrArg (PMF.map · unifBool.eval) (funext fun ch =>
      Prod.ext rfl (mkRealSnap_setSyncCh hI sk ch hnone ω))
  · simp only [simNet, simSync, dite_eq_left hne, hval, hnone, Option.isNone_none, Bool.and_self,
      ↓reduceIte, hv, hcr, simRun_sample_pure]

/-- Halving case of honest `syncChallenge` on an equivocating, alive corrupt sender. -/
private theorem step_syncChallenge_halve (hI : Inv κ (cap κ) C hH s sF)
    (sk : AuthGMWSyncKey n) (cCorrupt : Bool) (hne : sk.verifier ≠ sk.sender)
    (hval : sk.valid κ (cap κ) = true) (hnone : s.st.pub.syncChallenge sk = none)
    (hv : sk.verifier ∉ C) (hcr : syncChalReady κ sk hne s.mh s.hm = true)
    (hsd : sk.sender ∈ C)
    (heq : syncEquiv κ s sk.sender sk.verifier sk.kind sk.wire)
    (ha : syncAlive κ s sk.sender sk.verifier sk.kind sk.wire) :
    StepOK cap κ C hH (.inr (.inr (.outer (.syncChallenge sk cCorrupt)))) s sF := by
  let sSet : Bool → AuthGMWSimState n := fun ch => { s with st := authGMWUpdSyncCh s.st sk ch }
  obtain ⟨hreal, hideal⟩ := syncChal_hon_steps hI sk cCorrupt hne hval hnone hv hcr
  obtain ⟨_, hw, ht, hk⟩ := (syncKey_valid_iff sk).mp hval
  have hcom := syncChalReady_com hI hne hcr
  have ⟨_, bM, bP, hbM, hbP, hbne⟩ := heq
  obtain ⟨rM, hrM⟩ := Option.isSome_iff_exists.mp hcom.2.1
  obtain ⟨rP, hrP⟩ := Option.isSome_iff_exists.mp hcom.2.2.2
  let badCh : Bool := (rM == rP)
  have hnaBad : ¬ syncAlive κ (sSet badCh) sk.sender sk.verifier sk.kind sk.wire := fun hal =>
    hal sk.round ht ⟨badCh, by simp [sSet, authGMWUpdSyncCh], hne.symm, bM, bP, rM, rP,
      hbM, hbP, hrM, hrP, by
        cases bM <;> cases bP <;> cases rM <;> cases rP <;>
          first | exact absurd rfl hbne | simp [badCh]⟩
  obtain ⟨other, hsplit⟩ := syncBudget_split (s := s) (sF := sF) (hH := hH) sk hsd hv hw hk
  let m := syncRem κ (sSet (!badCh)) sk.sender sk.verifier sk.kind sk.wire
  have htot : totalBudget κ (cap κ) C (pivot C hH) (s, sF) = ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) + other := by
    rw [hsplit s (.inl rfl), ← syncRem_setCh_eq sk (!badCh) ht hnone]
    simp [syncSlotBudget, ha, heq]
  intro β k₁ k₂ hcont
  let rep : Bool → AuthGMWRealR n := fun ch => .inr (.inl (.pubBit (some ch)))
  have hlhs : (authGMWKernel cap κ C (pivot C hH) (s, sF)).bind (fun t =>
        (Machine.closeEval (((RealM cap κ C).handle
          (.inr (.inr (.outer (.syncChallenge sk cCorrupt))))).run t)).bind k₁) =
      unifBool.eval.bind fun ch =>
        (authGMWKernel cap κ C (pivot C hH) (sSet ch, sF)).bind fun t => k₁ (rep ch, t) := by
    have h1 : ∀ ω, (Machine.closeEval (((RealM cap κ C).handle
          (.inr (.inr (.outer (.syncChallenge sk cCorrupt))))).run
          (mkReal cap κ C (pivot C hH) ω (s, sF)))).bind k₁ =
        unifBool.eval.bind fun ch =>
          k₁ (rep ch, mkReal cap κ C (pivot C hH) ω (sSet ch, sF)) := fun ω => by
      dsimp only [RealM, mkReal]
      rw [closeEval_real_net cap κ C _ _, hreal ω, PMF.map_comp, PMF.bind_map]
      rfl
    dsimp only [authGMWKernel]
    simp only [PMF.bind_map, Function.comp_def, h1]
    pmf_swap
  have hrhs : (Machine.closeEval (((IdealM cap κ C).handle
        (.inr (.inr (.outer (.syncChallenge sk cCorrupt))))).run (s, sF))).bind k₂ =
      unifBool.eval.bind fun ch => k₂ (rep ch, (sSet ch, sF)) := by
    rw [show Machine.closeEval _ = _ from closeEval_ideal_net cap κ C _ s sF, hideal, PMF.map_comp]
    exact PMF.bind_map _ _ _
  rw [hlhs, hrhs, htot]
  refine closeTo_unifBool_halve _ _ badCh m other ?_ (fun hmPos => ?_)
  · have hb : totalBudget κ (cap κ) C (pivot C hH) (sSet badCh, sF) = other := by
      rw [hsplit (sSet badCh) (.inr ⟨badCh, rfl⟩)]
      simp [syncSlotBudget, hnaBad]
    exact hb ▸ hcont (rep badCh) (sSet badCh, sF)
      (inv_setSyncCh hI sk badCh hval hnone (fun _ _ => ⟨hne.symm, hcom⟩)
        fun _ _ _ h => absurd h hnaBad)
  · refine (hcont (rep (!badCh)) (sSet (!badCh), sF)
      (inv_setSyncCh hI sk (!badCh) hval hnone (fun _ _ => ⟨hne.symm, hcom⟩)
        fun _ _ _ _ => hmPos)).mono ?_
    rw [hsplit (sSet (!badCh)) (.inr ⟨!badCh, rfl⟩)]
    refine add_le_add ?_ le_rfl
    have heq' : syncEquiv κ (sSet (!badCh)) sk.sender sk.verifier sk.kind sk.wire :=
      ⟨hne.symm, bM, bP, hbM, hbP, hbne⟩
    simp only [syncSlotBudget, heq', ↓reduceIte, m]
    split_ifs <;> simp

/-- Discharge `StepOK` for `.syncChallenge sk cCorrupt`. -/
theorem step_syncChallenge (hI : Inv κ (cap κ) C hH s sF)
    (sk : AuthGMWSyncKey n) (cCorrupt : Bool) :
    StepOK cap κ C hH (.inr (.inr (.outer (.syncChallenge sk cCorrupt)))) s sF := by
  let sSet : Bool → AuthGMWSimState n := fun ch => { s with st := authGMWUpdSyncCh s.st sk ch }
  by_cases hne : sk.verifier ≠ sk.sender
  · by_cases hg : (sk.valid κ (cap κ) && (s.st.pub.syncChallenge sk).isNone) = true
    · obtain ⟨hval, hnB⟩ := Bool.and_eq_true_iff.mp hg
      have hnone := Option.isNone_iff_eq_none.mp hnB
      by_cases hv : sk.verifier ∈ C
      · refine step_net_det (rep := .pubBit (some cCorrupt)) (s' := sSet cCorrupt) (fun ω => by
            simp only [realNetStep, realSyncStep, dite_eq_left hne, mkRealSnap, hg, ↓reduceIte, hv]
            exact congrArg (fun x => PMF.pure (AuthGMWNetR.pubBit (some cCorrupt), x))
              (mkRealSnap_setSyncCh hI sk cCorrupt hnone ω))
          (by simp only [simNet, simSync, dite_eq_left hne, hg, ↓reduceIte, hv, simRun_pure, sSet])
          (inv_setSyncCh hI sk cCorrupt hval hnone (fun _ h => absurd hv h)
            (fun _ h => absurd hv h))
          (add_le_add (syncBudget_le_of_mono (s' := sSet cCorrupt) hI (.of_eq rfl rfl)
            fun sk' _ hv' => Function.update_of_ne (fun (h : sk' = sk) => hv' (h ▸ hv)) _ _).2
            le_rfl)
      · by_cases hcr : syncChalReady κ sk hne s.mh s.hm = true
        · by_cases hHalve : sk.sender ∈ C ∧
              syncEquiv κ s sk.sender sk.verifier sk.kind sk.wire ∧
              syncAlive κ s sk.sender sk.verifier sk.kind sk.wire
          · exact step_syncChallenge_halve hI sk cCorrupt hne hval hnone hv hcr
              hHalve.1 hHalve.2.1 hHalve.2.2
          · obtain ⟨hreal, hideal⟩ := syncChal_hon_steps hI sk cCorrupt hne hval hnone hv hcr
            have hcom := syncChalReady_com hI hne hcr
            have halRev : ∀ ch, syncAlive κ (sSet ch) sk.sender sk.verifier sk.kind sk.wire →
                syncAlive κ s sk.sender sk.verifier sk.kind sk.wire :=
              fun ch ha' t ht ⟨ch₀, hc₀, rest⟩ => ha' t ht ⟨ch₀, by
                have htk : (⟨sk.sender, sk.verifier, sk.kind, sk.wire, t⟩ : AuthGMWSyncKey n) ≠
                    sk := fun h => by cases (h ▸ hc₀).symm.trans hnone
                simpa [sSet, authGMWUpdSyncCh, htk] using hc₀, rest⟩
            refine step_net_unif (rep := fun ch => .pubBit (some ch)) (s' := sSet) hreal hideal
              (fun ch => inv_setSyncCh hI sk ch hval hnone (fun _ _ => ⟨hne.symm, hcom⟩)
                fun hsd _ heq ha' => absurd ⟨hsd, heq, halRev ch ha'⟩ hHalve) fun ch => ?_
            by_cases hsd : sk.sender ∈ C
            · obtain ⟨_, hw, _, hk⟩ := (syncKey_valid_iff sk).mp hval
              obtain ⟨other, hsplit⟩ := syncBudget_split (s := s) (sF := sF) (hH := hH)
                sk hsd hv hw hk
              rw [hsplit (sSet ch) (.inr ⟨ch, rfl⟩), hsplit s (.inl rfl)]
              refine add_le_add ?_ le_rfl
              by_cases ha' : syncAlive κ (sSet ch) sk.sender sk.verifier sk.kind sk.wire
              · have hneq : ¬ syncEquiv κ s sk.sender sk.verifier sk.kind sk.wire :=
                  fun heq => hHalve ⟨hsd, heq, halRev ch ha'⟩
                simp [syncSlotBudget, ha', halRev ch ha', hneq, show ¬ syncEquiv κ (sSet ch) _ _ _ _
                  from hneq]
              · simp [syncSlotBudget, ha']
            · exact add_le_add (syncBudget_le_of_mono (s' := sSet ch) hI (.of_eq rfl rfl)
                fun sk' hsd' _ =>
                  Function.update_of_ne (fun (h : sk' = sk) => hsd (h ▸ hsd')) _ _).2 le_rfl
        · exact step_sync_noop hI (.pubBit none)
            (fun ω => by simp only [realSyncStep, dite_eq_left hne, mkRealSnap, hg, ↓reduceIte, hv,
              syncChalReady_mkReal, ite_eq_right hcr])
            (by simp only [simSync, dite_eq_left hne, hg, ↓reduceIte, hv, ite_eq_right hcr])
    · exact step_sync_noop hI (.pubBit (s.st.pub.syncChallenge sk))
        (fun _ => by simp [realSyncStep, mkRealSnap, hne, hg]) (by simp [simSync, hne, hg])
  · exact step_sync_noop hI (.pubBit none) (fun _ => by simp [realSyncStep, hne])
      (by simp [simSync, hne])

/-! ### `syncRespond` -/

private theorem pivotStable_updSyncResp_of_ne {c : ℕ} (hI : Inv κ c C hH s sF)
    {s' : AuthGMWSimState n} {sk : AuthGMWSyncKey n} {z : Bool} (hm : SubMono s s')
    (hi0 : sk.sender ≠ pivot C hH) (hpt : s'.st.party = s.st.party)
    (hpub : s'.st.pub = (authGMWUpdSyncResp s.st sk z).pub)
    (hpD : s'.pivotSacD = s.pivotSacD) (hpO : s'.pivotOpenD = s.pivotOpenD)
    (ω : Coins n κ c) :
    PivotStable κ c C (pivot C hH) s s' sF sF ω ω :=
  pivotStable_sync hI hm (fun _ _ _ _ _ => by simp [inShift, hpt]) (by rw [hpt]) hpD hpO
    (fun _ _ => rfl) fun sk' hm' hloc => by
      have hsk : sk' ≠ sk := fun e => hi0 (e ▸ (hI.pwf0.syncMaskWF sk' hm').1)
      exact realSyncMask0_congr (by rw [hpt]) (by simp [hpub, authGMWUpdSyncResp])
        (by simp [hpub, authGMWUpdSyncResp, hsk]) hloc fun _ _ _ => rfl

private theorem syncRespond_hon_inv {c : ℕ} (hI : Inv κ c C hH s sF)
    {sk : AuthGMWSyncKey n} (hne : sk.sender ≠ sk.verifier) (hi : sk.sender ∉ C)
    (hval : sk.valid κ c = true) {ch : Bool} (hch : s.st.pub.syncChallenge sk = some ch)
    (hmc : (s.st.party sk.sender).syncMaskCommitted sk = true) (z : Bool)
    (hmhOk : sk.sender ≠ pivot C hH →
      (s.mh.bank sk.sender).allCommitted
          (mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch) = true ∧
        z = xorBits (s.mh.bank sk.sender).bits
          (mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch))
    (hhmOk : sk.sender ≠ pivot C hH →
      (pairBank s.hm sk.sender sk.verifier hne).allCommitted
          (mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch) = true ∧
        z = xorBits (pairBank s.hm sk.sender sk.verifier hne).bits
          (mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch)) :
    let s' := simSyncRespondBody κ sk hne ch z s
    SubMono s s' ∧ Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  intro s'
  obtain ⟨_, _, hr, hk⟩ := (syncKey_valid_iff sk).mp hval
  have hmhBits : ∀ j, (s'.mh.bank j).bits = (s.mh.bank j).bits := mhSetOpened_bits _ _ _ _
  have hhmEq : ∀ e, (∀ r, ((s'.hm e).hcomAnd.hcom.bank r).bits =
      ((s.hm e).hcomAnd.hcom.bank r).bits) ∧ (s'.hm e).mulSlots = (s.hm e).mulSlots := fun e => by
    by_cases he : e = findPair sk.sender sk.verifier hne <;>
      simp [s', simSyncRespondBody, updPair, he, hmSetOpened_bits,
        show ∀ hs r ids v, (hmSetOpened hs r ids v).mulSlots = hs.mulSlots from fun _ _ _ _ => rfl]
  have hpms : pairMulShare s'.hm = pairMulShare s.hm := by
    funext a b hab m
    simp only [pairMulShare, (hhmEq _).2]
  have hsub : SubMono s s' := SubMono.of_edge (fun k _ _ h => by rwa [hmhBits k])
    (hmEdgeMono_updPair hne _ s.hm fun role hs => HMEdgeMono.setOpened hs role _ z)
  obtain ⟨hss, hbud⟩ := syncSac_and_budget_of_mono (sF' := sF) hI hsub
    (fun k hkC _ _ h => (congrFun (congrArg MultiHComBank.opened
      (mhSetOpened_bank_of_ne _ (fun (e : k = sk.sender) => hi (e ▸ hkC)) _ _)) _).trans h)
    (fun e r hrC _ _ h => (congrFun (updPair_opened_of_ne hne
      (g := fun role hs => hmSetOpened hs role (mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch) z)
      (fun _ _ _ hrr => by rw [hmSetOpened_bank_of_ne _ hrr])
      (fun e' => hi (e' ▸ hrC))) _).trans h)
    (fun _ _ _ => rfl)
    (fun sk' _ hsd' h => (Function.update_of_ne (fun (e : sk' = sk) => hi (e ▸ hsd')) _ _).trans h)
    (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ h => h) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩)
  refine ⟨hsub, ⟨{ hI.ideal with }, hI.mh.setOpened sk.sender _ z hmhOk,
    hI.hm.update _ (((hmSound_iff_edge.mp hI.hm) _).setOpened _ _ z
      fun h => hhmOk (edgeParty_findPair_self hne ▸ h)), hI.pwf,
    { mhOcc := fun j hj w sl hsl => (hmhBits j).symm ▸ hI.occ.mhOcc j hj w sl hsl
      pairZeroOcc := fun e r hr' => ((hhmEq e).1 r).symm ▸ hI.occ.pairZeroOcc e r hr'
      pairOcc := fun e r hr' w sl hsl => by
        rw [(hhmEq e).1 r, hI.occ.pairOcc e r hr' w sl hsl]
        cases sl <;> simp [honPairOcc, (hhmEq e).2, show s'.st.party = s.st.party from rfl]
      mulReq := fun e r hr' w mid hm' => (hhmEq e).2 ▸ hI.occ.mulReq e r hr' w mid hm'
      inOwnerDeliv := fun j hj w h1 h2 k h => (hhmEq _).2 ▸ hI.occ.inOwnerDeliv j hj w h1 h2 k h
      inOtherDeliv := fun j hj w o h1 h2 h => (hhmEq _).2 ▸ hI.occ.inOtherDeliv j hj w o h1 h2 h
      andDeliv := fun j hj w w₁ w₂ h1 h2 k h => (hhmEq _).2 ▸ hI.occ.andDeliv j hj w w₁ w₂ h1 h2 k h
      sacProdDeliv := fun j hj w t h1 k h => (hhmEq _).2 ▸ hI.occ.sacProdDeliv j hj w t h1 k h
      openSentDeliv := fun j hj w r h h1 => (hhmEq _).2 ▸ hI.occ.openSentDeliv j hj w r h h1
      linOpenInv := fun e r hr' w rRole d ho => hI.occ.linOpenInv e r hr' w rRole d (by
        by_cases h : e = findPair sk.sender sk.verifier hne ∧ r = pairRoleOf sk.sender sk.verifier
        · simpa [s', simSyncRespondBody, updPair, h.1, h.2, hmSetOpened,
            Function.update_of_ne (mpGMWPairLinOpen_ne_pairCheck rRole hk hr ch)] using ho
        · by_cases he : e = findPair sk.sender sk.verifier hne <;>
            simp_all [s', simSyncRespondBody, updPair, hmSetOpened])
      respHon := fun sk' z' hs' hz' => by
        rcases eq_or_ne sk' sk with rfl | hsk
        · exact ⟨by simp [s', simSyncRespondBody, authGMWUpdSyncResp, hch], hmc⟩
        · exact hI.occ.respHon sk' z' hs'
            (by simpa [s', simSyncRespondBody, authGMWUpdSyncResp, hsk] using hz') },
    { mhVal := fun j hj hj0 w sl hsl hs =>
        (hmhBits j).symm ▸ hI.np.mhVal j hj hj0 w sl hsl (hmhBits j ▸ hs)
      pairZeroVal := fun e r hr' hz => ((hhmEq e).1 r).symm ▸ hI.np.pairZeroVal e r hr' hz
      pairVal := fun e r hr' hr0 w sl hsl b hb hs =>
        ((hhmEq e).1 r).symm ▸ hI.np.pairVal e r hr' hr0 w sl hsl b hb ((hhmEq e).1 r ▸ hs)
      inOwnerShare := hpms.symm ▸ hI.np.inOwnerShare
      locAndEq := hI.np.locAndEq
      andShare := hpms.symm ▸ hI.np.andShare
      sacProdEq := hpms.symm ▸ hI.np.sacProdEq },
    hss⟩, hbud⟩

private theorem syncSlotReady_occ {c : ℕ} (hI : Inv κ c C hH s sF)
    {sk : AuthGMWSyncKey n} (hne : sk.sender ≠ sk.verifier) (hi : sk.sender ∉ C)
    (hk : sk.kind.inBounds κ)
    (hsr : authGMWSyncSlotReady (s.st.party sk.sender) sk.wire sk.kind = true) :
    ((s.mh.bank sk.sender).bits
      (mpGMWMultiSlot n κ sk.wire (sk.kind.multiSlot sk.verifier))).isSome = true ∧
    (pairBit s.hm sk.sender sk.verifier hne
      (mpGMWPairSlot κ sk.wire sk.kind.pairSlot)).isSome = true := by
  have he0 := edgeParty_findPair_self hne
  rw [hI.occ.mhOcc _ hi _ _ (syncKind_multiSlot_inBounds hk)]
  dsimp only [pairBit, pairBank]
  rw [hI.occ.pairOcc _ _ (he0.symm ▸ hi) _ _ (syncKind_pairSlot_inBounds hk), he0]
  cases hkind : sk.kind <;> simp only [hkind, authGMWSyncSlotReady] at hsr
  · simp [honMHOcc, honPairOcc, AuthGMWSyncKind.multiSlot, AuthGMWSyncKind.pairSlot, hsr]
  all_goals
    split at hsr
    · simp_all [honMHOcc, honPairOcc, AuthGMWSyncKind.multiSlot, AuthGMWSyncKind.pairSlot, isAndCmd]
    · cases hsr

private theorem hmOpenLin_eq {hs : HComMulState} {role : Fin 2} {ids : List ℕ} {v : Bool}
    (hall : (hs.hcomAnd.hcom.bank role).allCommitted ids = true)
    (hv : xorBits (hs.hcomAnd.hcom.bank role).bits ids = v) :
    hmStep role (.openLin ids) hs = hmSetOpened hs role ids v := by
  subst hv
  exact congrArg Prod.snd (HComMulState.stepInput_openLin_eq hall)

private theorem syncRespond_real_step {c : ℕ} (hI : Inv κ c C hH s sF)
    {sk : AuthGMWSyncKey n} (zCorrupt : Bool) (hne : sk.sender ≠ sk.verifier)
    (hg : (sk.valid κ c && (s.st.pub.syncResponse sk).isNone) = true)
    {ch loc mb : Bool} (hch : s.st.pub.syncChallenge sk = some ch) (hsd : sk.sender ∉ C)
    {ω₁ ω₂ : Coins n κ c}
    (hrdyR : (authGMWSyncSlotReady
        (mkRealParty κ c C (pivot C hH) s sF ω₁ sk.sender) sk.wire sk.kind &&
      (mkRealParty κ c C (pivot C hH) s sF ω₁ sk.sender).syncMaskCommitted sk) = true)
    (hS : PivotStable κ c C (pivot C hH) s
      (simSyncRespondBody κ sk hne ch (mb ^^ (ch && loc)) s) sF sF ω₁ ω₂)
    (hmhD : ((mkRealMH κ c C (pivot C hH) s sF ω₁).bank sk.sender).bits
      (mpGMWMultiSlot n κ sk.wire (sk.kind.multiSlot sk.verifier)) = some loc)
    (hmhM : ((mkRealMH κ c C (pivot C hH) s sF ω₁).bank sk.sender).bits
      (mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round)) = some mb)
    (hpD : ((mkRealHMEdge κ c C (pivot C hH) s sF ω₁
        (findPair sk.sender sk.verifier hne)).hcomAnd.hcom.bank
        (pairRoleOf sk.sender sk.verifier)).bits
      (mpGMWPairSlot κ sk.wire sk.kind.pairSlot) = some loc)
    (hpM : ((mkRealHMEdge κ c C (pivot C hH) s sF ω₁
        (findPair sk.sender sk.verifier hne)).hcomAnd.hcom.bank
        (pairRoleOf sk.sender sk.verifier)).bits
      (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)) = some mb)
    (hzR : ((mkRealParty κ c C (pivot C hH) s sF ω₁ sk.sender).syncMaskBit sk ^^
      (ch && authGMWSyncLocalBit (mkRealParty κ c C (pivot C hH) s sF ω₁ sk.sender)
        sk.wire sk.verifier sk.kind)) = (mb ^^ (ch && loc))) :
    realNetStep κ c C (.syncRespond sk zCorrupt) (mkRealSnap κ c C (pivot C hH) s sF ω₁) =
      PMF.pure (.pubBit (some (mb ^^ (ch && loc))),
        mkRealSnap κ c C (pivot C hH)
          (simSyncRespondBody κ sk hne ch (mb ^^ (ch && loc)) s) sF ω₂) := by
  obtain ⟨hxm, hxp⟩ := honestSyncCheck_eq κ sk.wire sk.round sk.verifier sk.kind
    loc mb ch _ _ hmhD hmhM hpD hpM
  simp only [realNetStep, realSyncStep, dite_eq_left hne, mkRealSnap, hg, ↓reduceIte,
    hch, hsd, hrdyR, hzR]
  rw [mhOpenLin_eq
    (by cases ch <;> simp [MultiHComBank.allCommitted, mpGMWSyncCheckIds, hmhD, hmhM]) hxm]
  refine congrArg (fun x => PMF.pure (AuthGMWNetR.pubBit (some (mb ^^ (ch && loc))), x)) ?_
  refine RealSnap.ext
    (AuthGMWHybridState.ext (hS.mkRealParty_eq_of_eq hI rfl).symm rfl)
    (hS.mkRealMH_setOpened hI sk.sender _ _ rfl).symm ?_
  symm
  dsimp only
  refine hS.mkRealHM_updPair hI hne
    (gS := fun role hs => hmSetOpened hs role
      (mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch) (mb ^^ (ch && loc))) rfl ?_
  rw [liftEdge_setOpened, hS.liftEdge_base hI]
  exact (hmOpenLin_eq
    (by cases ch <;> simp [HComState.allCommitted, mpGMWPairCheckIds, hpD, hpM]) hxp).symm

private theorem step_syncRespond_pivot (hI : Inv κ (cap κ) C hH s sF)
    {sk : AuthGMWSyncKey n} (zCorrupt : Bool) (hne : sk.sender ≠ sk.verifier)
    (hg : (sk.valid κ (cap κ) && (s.st.pub.syncResponse sk).isNone) = true)
    (hval : sk.valid κ (cap κ) = true) (hrn : s.st.pub.syncResponse sk = none)
    (hw : sk.wire < cap κ) (hr : sk.round < κ + 1) (hk : sk.kind.inBounds κ)
    {ch : Bool} (hch : s.st.pub.syncChallenge sk = some ch) (hsd : sk.sender ∉ C)
    (hi0 : sk.sender = pivot C hH)
    (hrdy : (authGMWSyncSlotReady (s.st.party sk.sender) sk.wire sk.kind &&
      (s.st.party sk.sender).syncMaskCommitted sk) = true)
    (hmc : (s.st.party sk.sender).syncMaskCommitted sk = true)
    (hmDS : ((s.mh.bank sk.sender).bits
      (mpGMWMultiSlot n κ sk.wire (sk.kind.multiSlot sk.verifier))).isSome = true)
    (hmMS : ((s.mh.bank sk.sender).bits
      (mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round))).isSome = true)
    (hpDS : (pairBit s.hm sk.sender sk.verifier hne
      (mpGMWPairSlot κ sk.wire sk.kind.pairSlot)).isSome = true)
    (hpMS : (pairBit s.hm sk.sender sk.verifier hne
      (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round))).isSome = true)
    (hrdyR : ∀ ω, (authGMWSyncSlotReady
      (mkRealParty κ (cap κ) C (pivot C hH) s sF ω sk.sender) sk.wire sk.kind &&
      (mkRealParty κ (cap κ) C (pivot C hH) s sF ω sk.sender).syncMaskCommitted sk) = true) :
    StepOK cap κ C hH (.inr (.inr (.outer (.syncRespond sk zCorrupt)))) s sF := by
  have he0 := edgeParty_findPair_self hne
  have he1 := edgeParty_findPair_other hne
  let key := syncMaskKey sk hw hr hk
  let mkS := fun z => simSyncRespondBody κ sk hne ch z s
  have hinv := fun z => syncRespond_hon_inv hI hne hsd hval hch hmc z
    (fun h => absurd hi0 h) (fun h => absurd hi0 h)
  refine step_net_reveal_xor (rep := fun z => .pubBit (some z)) (s' := mkS) key
    (fun ω => ch && realSyncLocalBit0 κ (cap κ) C (pivot C hH) s sF ω sk.wire sk.verifier sk.kind)
    (fun ω b => ?_)
    (by
      simp only [simNet, simSync, dite_eq_left hne, hg, ↓reduceIte, hch, hsd, hrdy]
      simp only [hi0, isPivot_pivot hH, ↓reduceIte, simRun_sample_pure, mkS])
    (fun z => (hinv z).2.1) (fun z => (hinv z).2.2)
  let ωb := Function.update ω key b
  let loc := realSyncLocalBit0 κ (cap κ) C (pivot C hH) s sF ω sk.wire sk.verifier sk.kind
  have hlocEq : realSyncLocalBit0 κ (cap κ) C (pivot C hH) s sF ωb sk.wire sk.verifier sk.kind =
      loc := syncLocalBit0_update_syncMask (pivot C hH) ω _ _ _ _ b _ _ _
  have hmbEq : realSyncMask0 κ (cap κ) C (pivot C hH) s sF ωb sk = b := by
    dsimp only [realSyncMask0]
    rw [dite_eq_left ⟨hi0 ▸ hmc, hw, hr, syncKind_toNat_lt hk⟩, hch, hrn]
    simp [ωb, key, syncMaskKey]
  have hS : PivotStable κ (cap κ) C (pivot C hH) s (mkS (b ^^ (ch && loc))) sF sF ωb ω :=
    pivotStable_sync hI (hinv _).1 (fun _ _ _ _ _ => rfl) rfl rfl rfl
      (fun _ h => (Function.update_of_ne (h _ _ _ _) _ _).symm) fun sk' hm' hloc' => by
        by_cases hsk : sk' = sk
        · subst hsk
          rw [hmbEq]
          dsimp only [realSyncMask0]
          rw [dite_eq_left ⟨hm', hw, hr, syncKind_toNat_lt hk⟩, hloc', hlocEq]
          simp only [mkS, simSyncRespondBody, authGMWUpdSyncResp, hch, Function.update_self]
          cases b <;> cases (ch && loc) <;> rfl
        · exact realSyncMask0_congr rfl rfl
            (by simp [mkS, simSyncRespondBody, authGMWUpdSyncResp, hsk]) hloc' fun _ _ _ =>
              (Function.update_of_ne
                (syncMask_key_ne ((hI.pwf0.syncMaskWF sk' hm').1.trans hi0.symm) hsk) _ _).symm
  obtain ⟨_, u1⟩ := Option.isSome_iff_exists.mp hmDS
  obtain ⟨_, u2⟩ := Option.isSome_iff_exists.mp hmMS
  obtain ⟨_, u3⟩ := Option.isSome_iff_exists.mp hpDS
  obtain ⟨_, u4⟩ := Option.isSome_iff_exists.mp hpMS
  refine syncRespond_real_step (ω₁ := ωb) (loc := loc) hI zCorrupt hne hg hch hsd
    (hrdyR ωb) hS ?_ ?_ ?_ ?_ ?_
  · rw [hi0] at u1 ⊢
    simp [mkRealMH, liftMH, u1, realMHBit0_syncData _ _ _ _ _ _ _ _ _ hk, hlocEq]
  · rw [hi0] at u2 ⊢
    simp [mkRealMH, liftMH, u2, realMHBit0,
      decodeMultiSlot_encode (sl := .mask sk.verifier sk.kind sk.round) ⟨hk, hr⟩,
      syncKey_eta hi0, hmbEq]
  · rw [mkRealHM_hon_bit _ _ _ _ _ _ _ (he0.symm ▸ hsd) u3, he0, he1,
      realPairBit0_syncData _ _ _ _ _ _ _ _ _ _ hk, he1]
    simp [hi0, hlocEq]
  · rw [mkRealHM_hon_bit _ _ _ _ _ _ _ (he0.symm ▸ hsd) u4, he0, he1, ite_eq_left hi0]
    simp only [realPairBit0, decodePairSlot_encode (sl := .mask sk.kind sk.round) ⟨hk, hr⟩,
      he1, syncKey_eta hi0, hmbEq]
  · rw [hi0, syncLocalBit_mkRealParty_pivot _ _ (pivot_notMem hH), hlocEq]
    simp [mkRealParty, pivot_notMem hH, hmbEq]

private theorem step_syncRespond_hon (hI : Inv κ (cap κ) C hH s sF)
    {sk : AuthGMWSyncKey n} (zCorrupt : Bool) (hne : sk.sender ≠ sk.verifier)
    (hg : (sk.valid κ (cap κ) && (s.st.pub.syncResponse sk).isNone) = true)
    (hrn : s.st.pub.syncResponse sk = none)
    {ch : Bool} (hch : s.st.pub.syncChallenge sk = some ch) (hsd : sk.sender ∉ C)
    (hrdy : (authGMWSyncSlotReady (s.st.party sk.sender) sk.wire sk.kind &&
      (s.st.party sk.sender).syncMaskCommitted sk) = true)
    (hrdyR : ∀ ω, (authGMWSyncSlotReady
      (mkRealParty κ (cap κ) C (pivot C hH) s sF ω sk.sender) sk.wire sk.kind &&
      (mkRealParty κ (cap κ) C (pivot C hH) s sF ω sk.sender).syncMaskCommitted sk) = true) :
    StepOK cap κ C hH (.inr (.inr (.outer (.syncRespond sk zCorrupt)))) s sF := by
  have hval := (Bool.and_eq_true_iff.mp hg).1
  obtain ⟨hsr, hmc⟩ := Bool.and_eq_true_iff.mp hrdy
  obtain ⟨_, hw, hr, hk⟩ := (syncKey_valid_iff sk).mp hval
  obtain ⟨hmDS, hpDS⟩ := syncSlotReady_occ hI hne hsd hk hsr
  have he0 := edgeParty_findPair_self hne
  have he1 := edgeParty_findPair_other hne
  have hmMS := (hI.occ.mhOcc _ hsd sk.wire (.mask sk.verifier sk.kind sk.round) ⟨hk, hr⟩).trans hmc
  have hpMS : (pairBit s.hm sk.sender sk.verifier hne
      (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round))).isSome = true := by
    dsimp only [pairBit, pairBank]
    rw [hI.occ.pairOcc _ _ (he0.symm ▸ hsd) sk.wire (.mask sk.kind sk.round) ⟨hk, hr⟩, he0, he1]
    exact hmc
  by_cases hi0 : sk.sender = pivot C hH
  · exact step_syncRespond_pivot hI zCorrupt hne hg hval hrn hw hr hk hch hsd hi0 hrdy hmc
      hmDS hmMS hpDS hpMS hrdyR
  · let loc := authGMWSyncLocalBit (s.st.party sk.sender) sk.wire sk.verifier sk.kind
    let mb := (s.st.party sk.sender).syncMaskBit sk
    have hmhD : (s.mh.bank sk.sender).bits
        (mpGMWMultiSlot n κ sk.wire (sk.kind.multiSlot sk.verifier)) = some loc :=
      (hI.np.mhVal _ hsd hi0 sk.wire _ (syncKind_multiSlot_inBounds hk) hmDS).trans
        (by cases h : sk.kind <;>
          simp [h, loc, authGMWSyncLocalBit, honMHVal, AuthGMWSyncKind.multiSlot])
    have hmhM := hI.np.mhVal _ hsd hi0 sk.wire (.mask sk.verifier sk.kind sk.round) ⟨hk, hr⟩ hmMS
    have hpD := hI.np.pairVal _ _ (he0.symm ▸ hsd) (he0.symm ▸ hi0) sk.wire _
      (syncKind_pairSlot_inBounds hk) loc
      (by cases h : sk.kind <;>
        simp [he0, he1, h, loc, authGMWSyncLocalBit, honPairDirectVal, AuthGMWSyncKind.pairSlot])
      hpDS
    have hpM := hI.np.pairVal _ _ (he0.symm ▸ hsd) (he0.symm ▸ hi0) sk.wire (.mask sk.kind sk.round)
      ⟨hk, hr⟩ mb (by simp [he0, he1, honPairDirectVal, mb]) hpMS
    obtain ⟨hxm, hxp⟩ := honestSyncCheck_eq κ sk.wire sk.round sk.verifier sk.kind
      loc mb ch _ _ hmhD hmhM hpD hpM
    let s' := simSyncRespondBody κ sk hne ch (mb ^^ (ch && loc)) s
    obtain ⟨hsub, hInv', hbud⟩ := syncRespond_hon_inv hI hne hsd hval hch hmc _
      (fun _ => ⟨by cases ch <;> simp [MultiHComBank.allCommitted, mpGMWSyncCheckIds,
        hmhD, hmhM], hxm.symm⟩)
      (fun _ => ⟨by cases ch <;> simp [HComState.allCommitted, mpGMWPairCheckIds, pairBank,
        hpD, hpM], hxp.symm⟩)
    refine step_net_det (rep := .pubBit (some (mb ^^ (ch && loc)))) (s' := s') (fun ω => ?_)
      (by simp only [simNet, simSync, dite_eq_left hne, hg, ↓reduceIte, hch, hsd, hrdy,
        isPivot_of_ne hH hi0, Bool.false_eq_true, simRun_pure, s', mb, loc]) hInv' hbud
    have hS := pivotStable_updSyncResp_of_ne hI (s' := s') (sk := sk) (z := mb ^^ (ch && loc))
      hsub hi0 rfl rfl rfl rfl ω
    refine syncRespond_real_step hI zCorrupt hne hg hch hsd (hrdyR ω) hS
      (by rwa [mkRealMH_bank_of_ne _ _ _ hi0]) (by rwa [mkRealMH_bank_of_ne _ _ _ hi0]) ?_ ?_ ?_
    · rw [mkRealHM_hon_bit _ _ _ _ _ _ _ (he0.symm ▸ hsd) hpD]
      simp [he0, hi0, realPeerPairBit_of_ne _ _ _ _ _ _ _ sk.wire
        (syncKind_pairSlot_inBounds hk)
        (by cases sk.kind <;> simp [AuthGMWSyncKind.pairSlot])
        (by cases sk.kind <;> simp [AuthGMWSyncKind.pairSlot])]
    · rw [mkRealHM_hon_bit _ _ _ _ _ _ _ (he0.symm ▸ hsd) hpM]
      simp [he0, hi0, realPeerPairBit_of_ne _ _ _ _ _ _ _ sk.wire
        (show AuthGMWPairSlot.inBounds κ (.mask sk.kind sk.round) from ⟨hk, hr⟩)
        (by simp) (by simp)]
    · dsimp only [mb, loc]
      cases sk.kind <;> simp [mkRealParty, hsd, hi0, authGMWSyncLocalBit]

/-- Discharge `StepOK` for `.syncRespond sk zCorrupt`. -/
theorem step_syncRespond (hI : Inv κ (cap κ) C hH s sF)
    (sk : AuthGMWSyncKey n) (zCorrupt : Bool) :
    StepOK cap κ C hH (.inr (.inr (.outer (.syncRespond sk zCorrupt)))) s sF := by
  by_cases hne : sk.sender ≠ sk.verifier
  · by_cases hg : (sk.valid κ (cap κ) && (s.st.pub.syncResponse sk).isNone) = true
    · have hrn := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp hg).2
      cases hch : s.st.pub.syncChallenge sk with
      | none =>
        exact step_sync_noop hI (.pubBit none)
          (fun _ => by simp only [realSyncStep, dite_eq_left hne, mkRealSnap, hg, ↓reduceIte, hch])
          (by simp only [simSync, dite_eq_left hne, hg, ↓reduceIte, hch])
      | some ch =>
        by_cases hsd : sk.sender ∈ C
        · let s' := { s with st := authGMWUpdSyncResp s.st sk zCorrupt }
          obtain ⟨hss, hbud⟩ := syncSac_and_budget_of_mono (s' := s') (sF' := sF) hI
            (.of_eq rfl rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h) (fun _ _ _ => rfl)
            (fun _ _ _ h => update_option_mono hrn h)
            (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ h => h)
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
            (fun _ _ _ => rfl) (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩)
          refine step_net_det (rep := .pubBit (some zCorrupt)) (s' := s') (fun ω => ?_)
            (by simp only [simNet, simSync, dite_eq_left hne, hg, ↓reduceIte, hch, hsd,
              simRun_pure, s'])
            { hI with
              ideal := { hI.ideal with }, np := { hI.np with }
              occ := { hI.occ with
                respHon := fun sk' z' hs' hz' => hI.occ.respHon sk' z' hs' (by
                  simpa [s', authGMWUpdSyncResp,
                    show sk' ≠ sk from fun e => hs' (e ▸ hsd)] using hz') }
              ss := hss } hbud
          have hS := pivotStable_updSyncResp_of_ne hI (s' := s') (sk := sk) (z := zCorrupt)
            (.of_eq rfl rfl) (fun e => pivot_notMem hH (e ▸ hsd)) rfl rfl rfl rfl ω
          simp only [realNetStep, realSyncStep, dite_eq_left hne, mkRealSnap, hg, ↓reduceIte,
            hch, hsd]
          exact congrArg (fun x => PMF.pure (AuthGMWNetR.pubBit (some zCorrupt), x))
            (RealSnap.ext (AuthGMWHybridState.ext (hS.mkRealParty_eq_of_eq hI rfl).symm rfl)
              (hS.mkRealMH_eq_of_eq hI rfl).symm (hS.mkRealHM_eq_of_eq hI rfl).symm)
        · have hrdyEq : ∀ ω, (authGMWSyncSlotReady
              (mkRealParty κ (cap κ) C (pivot C hH) s sF ω sk.sender) sk.wire sk.kind &&
              (mkRealParty κ (cap κ) C (pivot C hH) s sF ω sk.sender).syncMaskCommitted sk) =
              (authGMWSyncSlotReady (s.st.party sk.sender) sk.wire sk.kind &&
                (s.st.party sk.sender).syncMaskCommitted sk) := fun ω => by
            rw [hI.syncSlotReady_mkReal hsd ω,
              (mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hsd).syncMaskCommitted]
          by_cases hrdy : (authGMWSyncSlotReady (s.st.party sk.sender) sk.wire sk.kind &&
              (s.st.party sk.sender).syncMaskCommitted sk) = true
          · exact step_syncRespond_hon hI zCorrupt hne hg hrn hch hsd hrdy
              fun ω => (hrdyEq ω).trans hrdy
          · exact step_sync_noop hI (.pubBit none)
              (fun ω => by simp only [realSyncStep, dite_eq_left hne, mkRealSnap, hg, ↓reduceIte,
                hch, hsd, hrdyEq ω, ite_eq_right hrdy])
              (by simp only [simSync, dite_eq_left hne, hg, ↓reduceIte, hch, hsd,
                ite_eq_right hrdy])
    · exact step_sync_noop hI (.pubBit (s.st.pub.syncResponse sk))
        (fun _ => by simp [realSyncStep, mkRealSnap, hne, hg]) (by simp [simSync, hne, hg])
  · exact step_sync_noop hI (.pubBit none) (fun _ => by simp [realSyncStep, hne])
      (by simp [simSync, hne])

/-! ### `syncVerify` -/

private theorem syncVerify_inv {c : ℕ} (hI : Inv κ c C hH s sF) {sk : AuthGMWSyncKey n}
    (hne : sk.verifier ≠ sk.sender) (hv : sk.verifier ∉ C) (hval : sk.valid κ c = true)
    {ch z : Bool} (hch : s.st.pub.syncChallenge sk = some ch)
    (hz : s.st.pub.syncResponse sk = some z)
    (hvr : syncVerReady κ sk hne ch z s.mh s.hm = true) :
    let p' := { s.st.party sk.verifier with
      syncVerified := Function.update (s.st.party sk.verifier).syncVerified sk true }
    let s' := { s with st := s.st.updParty sk.verifier p' }
    Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  intro p' s'
  simp only [syncVerReady, Bool.and_eq_true, decide_eq_true_eq] at hvr
  obtain ⟨hqm, hqp⟩ := hvr
  have hpr : ∀ {α : Type} (f : AuthGMWPartyState n → α),
      f p' = f (s.st.party sk.verifier) → ∀ j, f (s'.st.party j) = f (s.st.party j) :=
    fun f hf => updParty_proj s.st sk.verifier p' f hf
  have hwc := hpr AuthGMWPartyState.wireCmd rfl (pivot C hH)
  have hco := hpr AuthGMWPartyState.sacCoinOpened rfl (pivot C hH)
  have hcb := hpr AuthGMWPartyState.sacCoinBit rfl (pivot C hH)
  obtain ⟨hnb, hsacB⟩ := sacBudget_le_of_mono (s' := s') hI (.of_eq rfl rfl)
    (fun _ _ h => by rwa [hwc]) (fun _ _ => by rw [hco]) (fun _ _ _ => by rw [hcb])
  refine ⟨{
    ideal := hI.ideal.of_updParty_same rfl rfl rfl rfl rfl rfl rfl, mh := hI.mh, hm := hI.hm
    pwf := pwf_updParty hI.pwf fun _ => (hI.pwf _ hv).of_same_flags
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    occ := hI.occ.of_updParty_same_occ rfl (fun _ => rfl) rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    np := NonPivotBits.of_updParty_same_vals hI (.of_eq rfl rfl) rfl (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)
    ss := { hI.ss with
      syncVerInv := fun sk' hsd' hv' hvv => by
        rcases eq_or_ne sk' sk with rfl | hsk
        · exact ⟨hval, ch, z, hch, hz, hne.symm,
            mh_opened_of_queryOpen hqm, pair_opened_of_queryOpen hne hqp⟩
        · exact hI.ss.syncVerInv sk' hsd' hv'
            (hpr (fun p => p.syncVerified sk') (by simp [p', hsk]) _ ▸ hvv)
      readySync := fun w hr => hI.ss.readySync w (hpr AuthGMWPartyState.ready rfl _ ▸ hr)
      sacCoinComInv := fun j hj w t hc =>
        hI.ss.sacCoinComInv j hj w t (hpr AuthGMWPartyState.sacCoinCommitted rfl j ▸ hc)
      sacCoinOpenInv := fun w t ho => hI.ss.sacCoinOpenInv w t (hco ▸ ho)
      sacDOpenInv := fun w t hd => by
        simpa only [sacCoinSum, hcb, hpr AuthGMWPartyState.sacCoinVal rfl _] using
          hI.ss.sacDOpenInv w t (hpr AuthGMWPartyState.sacDOpened rfl _ ▸ hd)
      sacVOpenInv := fun w t w₁ w₂ hv' hww => by
        simpa only [hpr AuthGMWPartyState.sacCoinVal rfl _,
          hpr AuthGMWPartyState.sacDVal rfl _] using
          hI.ss.sacVOpenInv w t w₁ w₂ (hpr AuthGMWPartyState.sacVOpened rfl _ ▸ hv') (hwc ▸ hww)
      sacVerInv := fun w t w₁ w₂ hv' hww => by
        simpa only [sacCoinSum, hcb] using
          hI.ss.sacVerInv w t w₁ w₂ (hpr AuthGMWPartyState.sacVerified rfl _ ▸ hv') (hwc ▸ hww)
      noBadSac := hnb } }, add_le_add le_rfl hsacB⟩

/-- Discharge `StepOK` for `.syncVerify sk`. -/
theorem step_syncVerify (hI : Inv κ (cap κ) C hH s sF) (sk : AuthGMWSyncKey n) :
    StepOK cap κ C hH (.inr (.inr (.outer (.syncVerify sk)))) s sF := by
  have hgdEq : ∀ ω, (decide (sk.verifier ∉ C) && sk.valid κ (cap κ) &&
      !(mkRealParty κ (cap κ) C (pivot C hH) s sF ω sk.verifier).syncVerified sk) =
      (decide (sk.verifier ∉ C) && sk.valid κ (cap κ) &&
        !(s.st.party sk.verifier).syncVerified sk) := fun ω => by
    by_cases hv : sk.verifier ∈ C
    · simp [hv]
    · rw [(mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hv).syncVerified]
  by_cases hfire : ∃ (hne : sk.verifier ≠ sk.sender) (ch z : Bool),
      (decide (sk.verifier ∉ C) && sk.valid κ (cap κ) &&
        !(s.st.party sk.verifier).syncVerified sk) = true ∧
      s.st.pub.syncChallenge sk = some ch ∧ s.st.pub.syncResponse sk = some z ∧
      syncVerReady κ sk hne ch z s.mh s.hm = true
  · obtain ⟨hne, ch, z, hg, hch, hz, hvr⟩ := hfire
    have hg' := hg
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg'
    obtain ⟨⟨hv, hval⟩, _⟩ := hg'
    let p' := { s.st.party sk.verifier with
      syncVerified := Function.update (s.st.party sk.verifier).syncVerified sk true }
    let s' := { s with st := s.st.updParty sk.verifier p' }
    obtain ⟨hInv', hbud⟩ := syncVerify_inv hI hne hv hval hch hz hvr
    refine step_net_det (rep := .ack) (s' := s') (fun ω => ?_)
      (by simp only [simNet, simSync, dite_eq_left hne, hg, ↓reduceIte, hch, hz, hvr,
        simRun_pure, s', p']) hInv' hbud
    have hS := PivotStable.of_updParty_no_reveal hI (.of_eq rfl rfl) (s' := s') rfl rfl rfl
      (fun _ _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ => rfl) (fun _ _ _ h => h)
      (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ h => h) ω
    simp only [realNetStep, realSyncStep, dite_eq_left hne, mkRealSnap, hgdEq ω, hg,
      ↓reduceIte, hch, hz, syncVerReady_mkReal, hvr]
    refine congrArg (fun x => PMF.pure (AuthGMWNetR.ack, x))
      (RealSnap.ext ?_ (hS.mkRealMH_eq_of_eq hI rfl).symm (hS.mkRealHM_eq_of_eq hI rfl).symm)
    by_cases h0 : sk.verifier = pivot C hH
    · have hstR := mkRealSt_updParty_pivot_sync hS hI (p' := p') (by rw [← h0]) (by rw [← h0])
        (hS.syncMask0_fun_eq hI (by simp [s', p', h0, updParty_self]))
      simpa [mkRealSnap, mkRealParty, pivot_notMem hH, h0] using hstR.symm
    · exact (hS.mkRealSt_updParty_other hI hv h0 rfl (by simp [mkRealParty, hv, h0, p'])).symm
  · refine step_sync_noop hI .ack (fun ω => ?_) ?_
    · dsimp only [realSyncStep, mkRealSnap]
      by_cases hne : sk.verifier ≠ sk.sender
      · rw [dite_eq_left hne, hgdEq ω]
        by_cases hg : (decide (sk.verifier ∉ C) && sk.valid κ (cap κ) &&
            !(s.st.party sk.verifier).syncVerified sk) = true
        · rw [ite_eq_left hg]
          cases hch : s.st.pub.syncChallenge sk <;> cases hz : s.st.pub.syncResponse sk <;>
            try rfl
          dsimp only
          rw [syncVerReady_mkReal, ite_eq_right fun hvr => hfire ⟨hne, _, _, hg, hch, hz, hvr⟩]
        · rw [ite_eq_right hg]
      · rw [dite_eq_right hne]
    · dsimp only [simSync]
      split_ifs with hne hg
      · cases hch : s.st.pub.syncChallenge sk <;> cases hz : s.st.pub.syncResponse sk <;> try rfl
        dsimp only
        rw [ite_eq_right fun hvr => hfire ⟨hne, _, _, hg, hch, hz, hvr⟩]
      all_goals rfl

end Sync

private example (cap : ℕ → ℕ) (κ : ℕ) (sk2 : AuthGMWSyncKey 2) (sk1 : AuthGMWSyncKey 1)
    (b1 b2 : Bool) :
    let C : Finset (Fin 2) := {1}
    let hH : (Finset.univ \ C).Nonempty := ⟨0, by decide⟩
    let s := initState 2 κ (cap κ) C
    let sF : AuthGMWState 2 := { cap := cap κ }
    StepOK cap κ C hH (.inr (.inr (.outer (.syncCommitMask sk2)))) s sF ∧
    StepOK cap κ C hH (.inr (.inr (.outer (.syncChallenge sk2 b1)))) s sF ∧
    StepOK cap κ C hH (.inr (.inr (.outer (.syncRespond sk2 b2)))) s sF ∧
    StepOK cap κ C hH (.inr (.inr (.outer (.syncVerify sk2)))) s sF ∧
    StepOK cap κ (∅ : Finset (Fin 1)) ⟨0, by decide⟩
      (.inr (.inr (.outer (.syncCommitMask sk1)))) (initState 1 κ (cap κ) ∅) { cap := cap κ } ∧
    StepOK cap κ (∅ : Finset (Fin 1)) ⟨0, by decide⟩
      (.inr (.inr (.outer (.syncChallenge sk1 b1)))) (initState 1 κ (cap κ) ∅) { cap := cap κ } ∧
    StepOK cap κ (∅ : Finset (Fin 1)) ⟨0, by decide⟩
      (.inr (.inr (.outer (.syncRespond sk1 b2)))) (initState 1 κ (cap κ) ∅) { cap := cap κ } ∧
    StepOK cap κ (∅ : Finset (Fin 1)) ⟨0, by decide⟩
      (.inr (.inr (.outer (.syncVerify sk1)))) (initState 1 κ (cap κ) ∅) { cap := cap κ } := by
  have h2 := Inv.init κ (cap κ) ({1} : Finset (Fin 2)) ⟨0, by decide⟩
  have h1 := Inv.init κ (cap κ) (∅ : Finset (Fin 1)) ⟨0, by decide⟩
  exact ⟨step_syncCommitMask h2 sk2, step_syncChallenge h2 sk2 b1, step_syncRespond h2 sk2 b2,
    step_syncVerify h2 sk2, step_syncCommitMask h1 sk1, step_syncChallenge h1 sk1 b1,
    step_syncRespond h1 sk1 b2, step_syncVerify h1 sk1⟩

end Cslib.Crypto.Protocols.UC.AuthGMWSim

end
