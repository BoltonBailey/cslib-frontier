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
# Simulation Steps for `finishInputShare` and `finishAndShare` in `authGMWProtocol`

Discharges `StepOK` for `.finishInputShare` (both owner, cancelling the non-pivot honest input shift
`inShift` via `xorPeers_update_xor`, and non-owner, checking `mpGMWPairLinIn`) and `.finishAndShare`
(checking `mpGMWPairLinCross` and `mpGMWLinAnd`).

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_finishInputShare`: single-step simulation for
  `.finishInputShare`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_finishAndShare`: single-step simulation for
  `.finishAndShare`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWSim

open scoped ENNReal

section WireFinish

variable {n : ℕ} {cap : ℕ → ℕ} {κ c : ℕ} {C : Finset (Fin n)}
  {hH : (Finset.univ \ C).Nonempty} {s : AuthGMWSimState n} {sF : AuthGMWState n}

/-! ### Shared helpers -/

private abbrev finishParty (w : ℕ) (sh : Bool) (cr : ℕ × Fin n → Bool)
    (p : AuthGMWPartyState n) : AuthGMWPartyState n :=
  { p with
    shareCommitted := Function.update p.shareCommitted w true
    share := Function.update p.share w sh
    crossShare := cr }

private structure FinishFrame (κ : ℕ) (s s' : AuthGMWSimState n) (i : Fin n) (w : ℕ)
    (sh : Bool) (cr : ℕ × Fin n → Bool) : Prop where
  hstEq : s'.st = s.st.updParty i (finishParty w sh cr (s.st.party i))
  hsub : SubMono s s'
  hmhO : ∀ j, j ≠ i → (s'.mh.bank j).bits = (s.mh.bank j).bits
  hhmO : ∀ e rl, edgeParty e rl ≠ i →
    ((s'.hm e).hcomAnd.hcom.bank rl).bits = ((s.hm e).hcomAnd.hcom.bank rl).bits
  hmul : ∀ e, (s'.hm e).mulSlots = (s.hm e).mulSlots
  hmhW_sh : (s'.mh.bank i).bits (mpGMWMultiSlot n κ w .share) = some sh
  hmhW_cr : ∀ j, (s'.mh.bank i).bits (mpGMWMultiSlot n κ w (.cross j)) =
    if (i ≠ j) ∧ isAndCmd ((s.st.party i).wireCmd w) then some (cr (w, j))
    else (s.mh.bank i).bits (mpGMWMultiSlot n κ w (.cross j))
  hmhOther : ∀ u sl, sl.inBounds κ → (u ≠ w ∨ (sl ≠ .share ∧ ∀ j, sl ≠ .cross j)) →
    (s'.mh.bank i).bits (mpGMWMultiSlot n κ u sl) =
      (s.mh.bank i).bits (mpGMWMultiSlot n κ u sl)
  hhmW_sh : ∀ e rl, edgeParty e rl = i →
    ((s'.hm e).hcomAnd.hcom.bank rl).bits (mpGMWPairSlot κ w .share) = some sh
  hhmW_cr : ∀ e rl, edgeParty e rl = i →
    ((s'.hm e).hcomAnd.hcom.bank rl).bits (mpGMWPairSlot κ w .cross) =
      if isAndCmd ((s.st.party i).wireCmd w) then some (cr (w, edgeParty e (1 - rl)))
      else ((s.hm e).hcomAnd.hcom.bank rl).bits (mpGMWPairSlot κ w .cross)
  hhmOther : ∀ e rl, edgeParty e rl = i → ∀ u sl, sl.inBounds κ →
    (u ≠ w ∨ (sl ≠ .share ∧ sl ≠ .cross)) →
    ((s'.hm e).hcomAnd.hcom.bank rl).bits (mpGMWPairSlot κ u sl) =
      ((s.hm e).hcomAnd.hcom.bank rl).bits (mpGMWPairSlot κ u sl)
  hhmZero : ∀ e rl, edgeParty e rl = i →
    ((s'.hm e).hcomAnd.hcom.bank rl).bits mpGMWPairZero =
      ((s.hm e).hcomAnd.hcom.bank rl).bits mpGMWPairZero
  hcrNe : ∀ u, u ≠ w → ∀ j, cr (u, j) = (s.st.party i).crossShare (u, j)
  hpO : s'.pivotOpenD = s.pivotOpenD

private theorem finishFrame_of_bits {κ : ℕ} {s s' : AuthGMWSimState n} {i : Fin n} {w : ℕ}
    {sh : Bool} {cr : ℕ × Fin n → Bool}
    (hstEq : s'.st = s.st.updParty i (finishParty w sh cr (s.st.party i)))
    (hpO : s'.pivotOpenD = s.pivotOpenD)
    (hcrNe : ∀ u, u ≠ w → ∀ j, cr (u, j) = (s.st.party i).crossShare (u, j))
    (hsub : SubMono s s')
    (hmhO : ∀ j, j ≠ i → (s'.mh.bank j).bits = (s.mh.bank j).bits)
    (hhmO : ∀ e rl, edgeParty e rl ≠ i →
      ((s'.hm e).hcomAnd.hcom.bank rl).bits = ((s.hm e).hcomAnd.hcom.bank rl).bits)
    (hmul : ∀ e, (s'.hm e).mulSlots = (s.hm e).mulSlots)
    (hmSh : (s'.mh.bank i).bits (mpGMWMultiSlot n κ w .share) = some sh)
    (hmCr : isAndCmd ((s.st.party i).wireCmd w) = true → ∀ j, i ≠ j →
      (s'.mh.bank i).bits (mpGMWMultiSlot n κ w (.cross j)) = some (cr (w, j)))
    (hmKeep : ∀ id, id ≠ mpGMWMultiSlot n κ w .share →
      (∀ j, i ≠ j → isAndCmd ((s.st.party i).wireCmd w) = true →
        id ≠ mpGMWMultiSlot n κ w (.cross j)) →
      (s'.mh.bank i).bits id = (s.mh.bank i).bits id)
    (hpSh : ∀ e rl, edgeParty e rl = i →
      ((s'.hm e).hcomAnd.hcom.bank rl).bits (mpGMWPairSlot κ w .share) = some sh)
    (hpCr : ∀ e rl, edgeParty e rl = i → isAndCmd ((s.st.party i).wireCmd w) = true →
      ((s'.hm e).hcomAnd.hcom.bank rl).bits (mpGMWPairSlot κ w .cross) =
        some (cr (w, edgeParty e (1 - rl))))
    (hpKeep : ∀ e rl, edgeParty e rl = i → ∀ id, id ≠ mpGMWPairSlot κ w .share →
      (isAndCmd ((s.st.party i).wireCmd w) = true → id ≠ mpGMWPairSlot κ w .cross) →
      ((s'.hm e).hcomAnd.hcom.bank rl).bits id = ((s.hm e).hcomAnd.hcom.bank rl).bits id) :
    FinishFrame κ s s' i w sh cr :=
  { hstEq := hstEq
    hsub := hsub
    hmhO := hmhO
    hhmO := hhmO
    hmul := hmul
    hmhW_sh := hmSh
    hmhW_cr := fun j => by
      by_cases hc : i ≠ j ∧ isAndCmd ((s.st.party i).wireCmd w) = true
      · simp [hc, hmCr hc.2 j hc.1]
      · simp only [hc, ↓reduceIte]
        rw [not_and] at hc
        exact hmKeep _
          (mpGMWMultiSlot_ne_of (s₁ := .cross j) (s₂ := .share) trivial trivial (.inr (by simp)))
          (fun k hik ha => mpGMWMultiSlot_ne_of (s₁ := .cross j) (s₂ := .cross k) trivial trivial
            (.inr fun h => absurd ha (hc (AuthGMWMultiSlot.cross.inj h ▸ hik))))
    hmhOther := fun u sl hib hne =>
      hmKeep _ (mpGMWMultiSlot_ne_of hib trivial (hne.imp id fun h => h.1))
        (fun j _ _ => mpGMWMultiSlot_ne_of hib trivial (hne.imp id fun h => h.2 j))
    hhmW_sh := hpSh
    hhmW_cr := fun e rl hri => by
      by_cases ha : isAndCmd ((s.st.party i).wireCmd w) = true
      · simp [ha, hpCr e rl hri ha]
      · simp only [ha]
        exact hpKeep e rl hri _
          (mpGMWPairSlot_ne_of (s₁ := .cross) (s₂ := .share) trivial trivial (.inr (by simp)))
          (fun h => absurd h ha)
    hhmOther := fun e rl hri u sl hib hne =>
      hpKeep e rl hri _ (mpGMWPairSlot_ne_of hib trivial (hne.imp id fun h => h.1))
        (fun _ => mpGMWPairSlot_ne_of hib trivial (hne.imp id fun h => h.2))
    hhmZero := fun e rl hri => hpKeep e rl hri _ (mpGMWPairSlot_ne_zero κ w .share).symm
      (fun _ => (mpGMWPairSlot_ne_zero κ w .cross).symm)
    hcrNe := hcrNe
    hpO := hpO }

private theorem finishShare_pwf {i : Fin n} {p : AuthGMWPartyState n} (hp : PartyWF κ c i p)
    {w : ℕ} (hst : p.started w = true) (sh : Bool) (cr : ℕ × Fin n → Bool) :
    PartyWF κ c i (finishParty w sh cr p) := by
  have hscM : ∀ u, p.shareCommitted u = true →
      (finishParty w sh cr p).shareCommitted u = true := fun u hu => by
    by_cases huw : u = w <;> simp [huw, hu]
  exact
    { startedLt := fun u h => hp.startedLt u h
      startedDeps := fun u o hu hwo d hd => hp.startedDeps u o hu hwo d hd
      shareComStarted := fun u hu => by
        by_cases huw : u = w
        · exact huw ▸ hst
        · exact hp.shareComStarted u (by simpa [finishParty, huw] using hu)
      readyShareCom := fun u h => hscM u (hp.readyShareCom u h)
      readySacVer := fun u u₁ u₂ hr hw' t ht => hp.readySacVer u u₁ u₂ hr hw' t ht
      sacStartedWF := fun u t h => hp.sacStartedWF u t h
      sacProdWF := fun u t h => hp.sacProdWF u t h
      sacCoinComWF := fun u t h =>
        let ⟨a, b⟩ := hp.sacCoinComWF u t h
        ⟨hscM u a, b⟩
      sacCoinOpenWF := fun u t h => hp.sacCoinOpenWF u t h
      sacDOpenWF := fun u t h => hp.sacDOpenWF u t h
      sacVOpenWF := fun u t h => hp.sacVOpenWF u t h
      sacVerWF := fun u t h => hp.sacVerWF u t h
      syncMaskWF := fun sk h => by
        obtain ⟨a, b, d⟩ := hp.syncMaskWF sk h
        exact ⟨a, b, syncSlotReady_mono (p := p) (p' := finishParty w sh cr p)
          (fun _ h' => h') hscM (fun _ _ h' => h') (fun _ _ h' => h') d⟩
      openStartedWF := fun u r h => hp.openStartedWF u r h
      openSentWF := fun u r h => hp.openSentWF u r h }

private theorem finish_guard_mkReal (ω : Coins n κ c) {i : Fin n} (hi : i ∉ C) (w : ℕ) :
    (decide (w < c) && !(mkRealParty κ c C (pivot C hH) s sF ω i).aborted &&
      (mkRealParty κ c C (pivot C hH) s sF ω i).started w &&
      !(mkRealParty κ c C (pivot C hH) s sF ω i).shareCommitted w) =
    (decide (w < c) && !(s.st.party i).aborted && (s.st.party i).started w &&
      !(s.st.party i).shareCommitted w) := by
  have hf := mkRealParty_flags κ c (pivot C hH) s sF ω hi
  rw [hf.aborted, hf.started, hf.shareCommitted]

/-- Dispatch for `finishInputShare`/`finishAndShare`: a corrupt `i` or a failed share guard is a
no-op, leaving only the guarded honest case. -/
private theorem step_finish_of_guard (hI : Inv κ (cap κ) C hH s sF) {i : Fin n} {w : ℕ}
    {q : AuthGMWNetQ n} (hq : q = .finishInputShare i w ∨ q = .finishAndShare i w)
    (hgo : i ∉ C → (decide (w < cap κ) && !(s.st.party i).aborted && (s.st.party i).started w &&
        !(s.st.party i).shareCommitted w) = true → w < cap κ →
      (s.st.party i).started w = true → (s.st.party i).shareCommitted w = false →
      StepOK cap κ C hH (.inr (.inr (.outer q))) s sF) :
    StepOK cap κ C hH (.inr (.inr (.outer q))) s sF := by
  by_cases hi : i ∈ C
  · rcases hq with rfl | rfl <;> exact step_net_noop hI (rep := .ack)
      (fun _ => by simp [realNetStep, hi]) (by simp [simNet, hi, simRun_pure])
  by_cases hg : (decide (w < cap κ) && !(s.st.party i).aborted && (s.st.party i).started w &&
      !(s.st.party i).shareCommitted w) = true
  · have hg' := hg
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg'
    exact hgo hi hg hg'.1.1.1 hg'.1.2 hg'.2
  rcases hq with rfl | rfl <;> refine step_net_noop hI (rep := .ack) (fun ω => ?_)
    (by simp [simNet, simFinishInput, simFinishAnd, hi, hg, simRun_pure]) <;>
    dsimp only [realNetStep, realFinishInput, realFinishAnd, mkRealSnap] <;>
    rw [ite_eq_right hi, finish_guard_mkReal ω hi w, ite_eq_right hg]

private theorem pairMulShare_mkRealHM_peer_input (ω : Coins n κ c) {i : Fin n} (hi : i ∉ C)
    (hi0 : i ≠ pivot C hH) {w : ℕ} {uv : Bool × Bool}
    (huv : ((s.hm (findPair i (pivot C hH) hi0)).mulSlots (mpGMWMulId κ w .input)).shares =
      some uv) :
    pairMulShare (mkRealHMEdge κ c C (pivot C hH) s sF ω) i (pivot C hH) hi0
        (mpGMWMulId κ w .input) =
      (pairMulShare s.hm i (pivot C hH) hi0 (mpGMWMulId κ w .input) ^^ inShift s sF w i) := by
  have hfp : findPair i (pivot C hH) hi0 = findPair (pivot C hH) i hi0.symm :=
    findPair_comm hi0.symm
  have hr : pairRoleOf i (pivot C hH) = 1 - pairRoleOf (pivot C hH) i := pairRoleOf_comm hi0.symm
  have huv' : ((s.hm (findPair (pivot C hH) i hi0.symm)).mulSlots
      (mpGMWMulId κ w .input)).shares = some uv := hfp ▸ huv
  have hsame : ∀ (r : Fin 2) (b : Bool), roleShare r (b, b) = b := fun r b => by
    fin_cases r <;> rfl
  dsimp only [pairMulShare, mkRealHMEdge, liftEdge]
  rw [hfp, pairIndex_findPair_self hi0.symm]
  dsimp only
  rw [huv']
  dsimp only [Option.map_some, realMulShares]
  rw [decodeMulId_encode (mid := .input) trivial, edgeParty_findPair_other hi0.symm,
    ite_eq_left hi, hsame, hr]

private theorem pairMulShare_mkRealHM_nonPivot_nonIn (ω : Coins n κ c) {i j : Fin n}
    (hi0 : i ≠ pivot C hH) (hne : i ≠ j) {w : ℕ} {mid : AuthGMWMulId} (hm : mid.inBounds κ)
    (hni : mid ≠ .input) (hnp : mid ≠ .pad 1) :
    pairMulShare (mkRealHMEdge κ c C (pivot C hH) s sF ω) i j hne (mpGMWMulId κ w mid) =
      pairMulShare s.hm i j hne (mpGMWMulId κ w mid) := by
  rcases eq_or_ne j (pivot C hH) with rfl | hj0
  · refine pairMulShare_mkRealHM_peer_eq κ c C s sF ω hi0 _ (.inr ?_)
    cases mid with
    | input => exact absurd rfl hni
    | pad r =>
      have hr1 : r ≠ 1 := fun h => hnp (by rw [h])
      simp [decodeMulId_encode (mid := .pad r) trivial, hr1]
    | ab | ba | sacAY t | sacYA t => simp [decodeMulId_encode hm]
  · exact pairMulShare_mkRealHM_of_ne_pivot κ c C s sF ω hne hi0 hj0 _

private theorem updPair_applyPairPeers_eq {i owner : Fin n} (hio : i ≠ owner)
    (f : Fin 2 → HComMulState → HComMulState) (g : Fin 2 → HComMulState → HComMulState)
    (hm : PairMap n) :
    updPair i owner hio g (applyPairPeers i (fun rl _ => f rl) hm) =
      applyPairPeers i (fun rl j h => if j = owner then g rl (f rl h) else f rl h) hm := by
  funext e
  by_cases he : e = findPair i owner hio
  · subst he
    simp only [updPair, Function.update_self,
      applyPairPeers_of_edgeParty (edgeParty_findPair_self hio),
      edgeParty_findPair_other hio, ↓reduceIte]
  · simp only [updPair, Function.update_of_ne he]
    rcases applyPairPeers_cases i (fun rl _ => f rl) hm e with ⟨rl, hri, h1⟩ | ⟨hni, h1⟩
    · have hpo : edgeParty e (1 - rl) ≠ owner := fun hp => by
        obtain ⟨_, hfp, _⟩ := findPair_edgeParty hri
        apply he
        rw [← hfp]
        simp only [hp]
      rw [h1, applyPairPeers_of_edgeParty hri, ite_eq_right hpo]
    · rw [h1]
      rcases applyPairPeers_cases i
          (fun rl j h => if j = owner then g rl (f rl h) else f rl h) hm e with
        ⟨rl, hri, _⟩ | ⟨_, h2⟩
      · exact absurd hri (hni rl)
      · exact h2.symm

private theorem collectPeerMul_spec {hm : PairMap n} {i : Fin n} {mId : ℕ} {mx : Bool}
    (hcol : collectPeerMul hm i mId = some mx) :
    (∀ j (hne : i ≠ j),
      (authGMWExtractMulShare (pairReply hm i j hne (.queryMul mId))).isSome = true) ∧
    (∀ j (hne : i ≠ j),
      ((hm (findPair i j hne)).mulSlots mId).delivered (pairRoleOf i j) = true) ∧
    mx = xorPeers i fun j => if h : i ≠ j then pairMulShare hm i j h mId else false := by
  obtain ⟨hallS, hmxEq⟩ := (foldOptXorPeers_eq_some_iff i _ mx).mp hcol
  refine ⟨hallS, fun j hne => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hallS j hne)
    exact ((extractMulShare_eq_some_iff hne).mp hb).2.1
  · rw [hmxEq]
    refine xorPeers_congr fun j hj => ?_
    rw [dite_eq_left hj.symm, dite_eq_left hj.symm]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hallS j hj.symm)
    obtain ⟨_, _, uv, huv, hrb⟩ := (extractMulShare_eq_some_iff hj.symm).mp hb
    rw [hb, Option.getD_some, pairMulShare_eq_of_shares hj.symm huv, hrb]

private theorem collectPeerCross_mul_spec {hm : PairMap n} {i : Fin n} {m1 m2 : ℕ}
    (hc : (collectPeerCross hm i m1 m2).1 = true) :
    (∀ j (hne : i ≠ j),
      ((hm (findPair i j hne)).mulSlots m1).delivered (pairRoleOf i j) = true ∧
      ((hm (findPair i j hne)).mulSlots m2).delivered (pairRoleOf i j) = true) ∧
    (∀ j, (collectPeerCross hm i m1 m2).2 j = if h : i ≠ j then
      pairMulShare hm i j h m1 ^^ pairMulShare hm i j h m2 else false) := by
  obtain ⟨hok, hval⟩ := collectPeerCross_spec hm i m1 m2
  have hall := hok.mp hc
  refine ⟨fun j hne => ?_, fun j => ?_⟩
  · obtain ⟨b1, hb1⟩ := Option.isSome_iff_exists.mp (hall j hne).1
    obtain ⟨b2, hb2⟩ := Option.isSome_iff_exists.mp (hall j hne).2
    exact ⟨((extractMulShare_eq_some_iff hne).mp hb1).2.1,
      ((extractMulShare_eq_some_iff hne).mp hb2).2.1⟩
  · rw [hval hc j]
    by_cases h : i ≠ j
    · rw [dite_eq_left h, dite_eq_left h]
      obtain ⟨b1, hb1⟩ := Option.isSome_iff_exists.mp (hall j h).1
      obtain ⟨b2, hb2⟩ := Option.isSome_iff_exists.mp (hall j h).2
      obtain ⟨_, _, uv1, huv1, hr1⟩ := (extractMulShare_eq_some_iff h).mp hb1
      obtain ⟨_, _, uv2, huv2, hr2⟩ := (extractMulShare_eq_some_iff h).mp hb2
      rw [hb1, hb2, Option.getD_some, Option.getD_some,
        pairMulShare_eq_of_shares h huv1, pairMulShare_eq_of_shares h huv2, hr1, hr2]
    · simp [h]

private theorem share0_update_eq {s' : AuthGMWSimState n} {ω : Coins n κ c}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω) (hI : Inv κ c C hH s sF)
    {w : ℕ} {shR : Bool}
    (hscP : (s'.st.party (pivot C hH)).shareCommitted =
      Function.update (s.st.party (pivot C hH)).shareCommitted w true)
    (hrdP : (s'.st.party (pivot C hH)).ready = (s.st.party (pivot C hH)).ready)
    (hw : realShare0 κ c C (pivot C hH) s' sF ω w = shR) :
    realShare0 κ c C (pivot C hH) s' sF ω =
      Function.update (realShare0 κ c C (pivot C hH) s sF ω) w shR := by
  funext u
  rcases eq_or_ne u w with rfl | hu
  · simp [hw]
  · rw [Function.update_of_ne hu]
    cases h : (s.st.party (pivot C hH)).shareCommitted u
    · simp [realShare0, hscP, hrdP, Function.update_of_ne hu, h, hI.pwf0.not_ready_of_not_sc h]
    · exact hS.share0_eq hI h

private theorem finishShare_pivotStable (hI : Inv κ c C hH s sF) {s' : AuthGMWSimState n}
    (hsub : SubMono s s') {i : Fin n} {w : ℕ} {sh : Bool} {cr : ℕ × Fin n → Bool}
    (hst : s'.st = s.st.updParty i (finishParty w sh cr (s.st.party i)))
    (hpD : s'.pivotSacD = s.pivotSacD) (hpO : s'.pivotOpenD = s.pivotOpenD) (ω : Coins n κ c) :
    PivotStable κ c C (pivot C hH) s s' sF sF ω ω :=
  PivotStable.of_updParty_no_reveal hI hsub hst hpD hpO (fun _ _ _ h => h) (fun _ _ h => h)
    (fun _ u h => by by_cases hu : u = w <;> simp [hu, h]) (fun _ => rfl)
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ h => h) ω

private theorem finishShare_mkRealSt (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {i : Fin n} (hi : i ∉ C) {w : ℕ} {shS shR : Bool} {crS : ℕ × Fin n → Bool}
    (crR : ℕ × Fin n → Bool) {s' : AuthGMWSimState n}
    (hS : PivotStable κ c C (pivot C hH) s s' sF sF ω ω)
    (hst : s'.st = s.st.updParty i (finishParty w shS crS (s.st.party i)))
    (hsh0 : i = pivot C hH → realShare0 κ c C (pivot C hH) s' sF ω w = shR)
    (hshNe : i ≠ pivot C hH → shS = shR)
    (hcrW : i = pivot C hH → ∀ k, realCross0 κ c C (pivot C hH) s' sF ω w k = crR (w, k))
    (hcrNeW : i = pivot C hH →
      ∀ u, u ≠ w → ∀ k, crR (u, k) = realCross0 κ c C (pivot C hH) s sF ω u k)
    (hcrNe : i ≠ pivot C hH → crS = crR) :
    (mkRealSnap κ c C (pivot C hH) s sF ω).st.updParty i
      { mkRealParty κ c C (pivot C hH) s sF ω i with
        shareCommitted :=
          Function.update (mkRealParty κ c C (pivot C hH) s sF ω i).shareCommitted w true
        share := Function.update (mkRealParty κ c C (pivot C hH) s sF ω i).share w shR
        crossShare := crR } =
    (mkRealSnap κ c C (pivot C hH) s' sF ω).st := by
  let p' := finishParty w shS crS (s.st.party i)
  by_cases hi0 : i = pivot C hH
  · subst hi0
    refine (mkRealSt_updParty_pivot (p' := p') hst ?_).symm
    have hp0Eq : s'.st.party (pivot C hH) = p' := by rw [hst, updParty_self]
    have v1 := share0_update_eq hS hI (hp0Eq ▸ rfl) (hp0Eq ▸ rfl) (hsh0 rfl)
    have v2 := hS.locAnd0_fun_eq hI (hp0Eq ▸ rfl)
    have v3 : (fun wk : ℕ × Fin n =>
        realCross0 κ c C (pivot C hH) s' sF ω wk.1 wk.2) = crR := by
      funext ⟨u, k⟩
      rcases eq_or_ne u w with rfl | hu
      · exact hcrW rfl k
      · rw [hcrNeW rfl u hu k]
        cases h : (s.st.party (pivot C hH)).shareCommitted u
        · simp [realCross0, hst, updParty_self, finishParty, Function.update_of_ne hu, h]
        · exact hS.cross0_eq hI h k
    have v4 := hS.syncMask0_fun_eq hI (hp0Eq ▸ rfl)
    have v5 := hS.sacMask0_fun_eq hI (hp0Eq ▸ rfl)
      (fun u t h => hp0Eq ▸ hI.pwf0.not_sacDOpen_of_not_ss h)
    have v6 := hS.sacProd0_fun_eq hI (hp0Eq ▸ rfl)
    have v7 := hS.sacCoin0_fun_eq hI (hp0Eq ▸ rfl)
      (fun u t h => hp0Eq ▸ hI.pwf0.not_sacCoinOpen_of_not_cc h)
    dsimp only [mkRealParty]
    rw [ite_eq_right (pivot_notMem hH), ite_eq_left rfl, v1, v2, v3, v4, v5, v6, v7, hp0Eq]
    simp [p', pivot_notMem hH]
  · refine (hS.mkRealSt_updParty_other hI hi hi0 hst ?_).symm
    simp [mkRealParty, hi, hi0, hshNe hi0, hcrNe hi0]

private theorem mkRealMH_locAnd (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {i : Fin n} (hi : i ∉ C) {w w₁ w₂ : ℕ}
    (hst : (s.st.party i).started w = true)
    (hwc : (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂))) :
    ((mkRealMH κ c C (pivot C hH) s sF ω).bank i).bits (mpGMWMultiSlot n κ w .locAnd) =
      some ((mkRealParty κ c C (pivot C hH) s sF ω i).locAnd w) := by
  have hsome : ((s.mh.bank i).bits (mpGMWMultiSlot n κ w .locAnd)).isSome = true := by
    rw [hI.occ.mhOcc i hi w .locAnd trivial]
    simp [honMHOcc, hst, hwc, isAndCmd]
  by_cases hi0 : i = pivot C hH
  · subst hi0
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
    simp [mkRealMH, liftMH, hb, realMHBit0, decodeMultiSlot_encode (sl := .locAnd) trivial,
      mkRealParty, hi]
  · rw [mkRealMH_bank_of_ne κ c C hi0]
    simpa [mkRealParty, hi, hi0, honMHVal] using hI.np.mhVal i hi hi0 w .locAnd trivial hsome

private theorem mkRealHM_deliv_outBit (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {i : Fin n} (hi : i ∉ C) {w : ℕ} {e : Fin (pairCount n)} {rl : Fin 2}
    (hri : edgeParty e rl = i) {mid : AuthGMWMulId} (hm : mid.inBounds κ)
    (hd : ((s.hm e).mulSlots (mpGMWMulId κ w mid)).delivered rl = true)
    (hni : edgeParty e (1 - rl) = pivot C hH → i ≠ pivot C hH →
      (mid = .input → inShift s sF w i = false) ∧ mid ≠ .pad 1) :
    let hne : i ≠ edgeParty e (1 - rl) := (findPair_edgeParty hri).1
    ((mkRealHMEdge κ c C (pivot C hH) s sF ω e).hcomAnd.hcom.bank rl).bits
        (mpGMWPairSlot κ w (mulIdOutSlot mid)) =
      some (pairMulShare (mkRealHMEdge κ c C (pivot C hH) s sF ω) i (edgeParty e (1 - rl)) hne
        (mpGMWMulId κ w mid)) := by
  dsimp only
  obtain ⟨hne, hfp, hrp⟩ := findPair_edgeParty hri
  obtain ⟨_, uv, _, huv, hbits⟩ := hI.deliv_outBit (hri.symm ▸ hi) hm hd
  have hb := mkRealHM_hon_bit κ c C (pivot C hH) s sF ω (hri.symm ▸ hi) (hbits rl)
  rw [hri] at hb
  by_cases hi0 : i = pivot C hH
  · subst hi0
    simp only [↓reduceIte, realPairBit0_mulOut _ _ _ _ _ _ _ _ _ w hm] at hb
    simpa [pairMulShare_mkRealHM_pivot, realMulShare0, hfp, hrp] using hb
  · rw [ite_eq_right hi0] at hb
    have hpmS : pairMulShare s.hm i (edgeParty e (1 - rl)) hne (mpGMWMulId κ w mid) =
        roleShare rl uv := by
      rw [pairMulShare_eq_of_shares hne (by rwa [hfp]), hrp]
    by_cases hj0 : edgeParty e (1 - rl) = pivot C hH
    · obtain ⟨hin, hnp⟩ := hni hj0 hi0
      rw [ite_eq_left hj0] at hb
      cases mid with
      | input =>
        have hpmc : ∀ hm' {a b : Fin n} (ha : i ≠ a) (hb' : i ≠ b), a = b →
            pairMulShare hm' i a ha (mpGMWMulId κ w .input) =
              pairMulShare hm' i b hb' (mpGMWMulId κ w .input) := fun _ _ _ _ _ h => by
          cases h
          rfl
        have hfc : ∀ a (ha : i ≠ a), edgeParty e (1 - rl) = a → findPair i a ha = e := by
          intro a ha h
          subst h
          exact hfp
        rw [hpmc (mkRealHMEdge κ c C (pivot C hH) s sF ω) hne hi0 hj0,
          pairMulShare_mkRealHM_peer_input ω hi hi0 (hfc (pivot C hH) hi0 hj0 ▸ huv),
          hpmc s.hm hi0 hne hj0.symm, hpmS, hin rfl, Bool.xor_false]
        simpa [realPeerPairBit, mulIdOutSlot,
          decodePairSlot_encode (sl := .inShare) trivial, hin rfl] using hb
      | pad r =>
        rw [pairMulShare_mkRealHM_nonPivot_nonIn ω hi0 hne hm (by simp) hnp, hpmS]
        have hr1 : r ≠ 1 := fun h => hnp (by rw [h])
        simpa [realPeerPairBit, mulIdOutSlot, decodePairSlot_encode (sl := .pad r) trivial,
          hr1] using hb
      | ab | ba | sacAY t | sacYA t =>
        rw [pairMulShare_mkRealHM_nonPivot_nonIn ω hi0 hne hm (by simp) (by simp), hpmS]
        dsimp only [realPeerPairBit] at hb
        rw [decodePairSlot_encode (mulIdOutSlot_inBounds hm)] at hb
        simpa [mulIdOutSlot] using hb
    · rw [ite_eq_right hj0] at hb
      rw [pairMulShare_mkRealHM_of_ne_pivot κ c C s sF ω _ hi0 hj0, hpmS]
      exact hb

private theorem finishShare_occ (hI : Inv κ c C hH s sF) {s' : AuthGMWSimState n}
    {i : Fin n} (hi : i ∉ C) {w : ℕ} {sh : Bool} {cr : ℕ × Fin n → Bool}
    (hf : FinishFrame κ s s' i w sh cr)
    (hinOwn : (s.st.party i).wireCmd w = some (.input i) → ∀ j (hne : i ≠ j),
      ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w .input)).delivered
        (pairRoleOf i j) = true)
    (hinOth : ∀ owner, (s.st.party i).wireCmd w = some (.input owner) → ∀ hne : i ≠ owner,
      ((s.hm (findPair i owner hne)).mulSlots (mpGMWMulId κ w .input)).delivered
        (pairRoleOf i owner) = true)
    (handD : ∀ w₁ w₂, (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂)) → ∀ j (hne : i ≠ j),
      ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w .ab)).delivered (pairRoleOf i j) = true ∧
      ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w .ba)).delivered (pairRoleOf i j) = true)
    (hlin : ∀ e rl, edgeParty e rl ∉ C → ∀ u rr,
      ((s'.hm e).hcomAnd.hcom.bank rl).opened (mpGMWPairLinOpen κ u rr) =
        ((s.hm e).hcomAnd.hcom.bank rl).opened (mpGMWPairLinOpen κ u rr)) :
    HonestOcc κ C (pivot C hH) s' :=
  hI.occ.of_updParty hf.hsub hf.hstEq (fun j _ hj => hf.hmhO j hj)
    (fun _ u sl hib => by
      rcases eq_or_ne u w with rfl | hu
      · cases sl with
        | share => simp [hf.hmhW_sh, honMHOcc]
        | cross j =>
          rw [hf.hmhW_cr j]
          by_cases hc : (i ≠ j) ∧ isAndCmd ((s.st.party i).wireCmd u)
          · simp [hc, honMHOcc]
          · rw [ite_eq_right hc, hI.occ.mhOcc i hi u (.cross j) trivial]
            by_cases hij : i = j <;> simp [honMHOcc, hij, not_and.mp hc]
        | _ =>
          rw [hf.hmhOther u _ hib (.inr ⟨by simp, fun _ => by simp⟩), hI.occ.mhOcc i hi u _ hib]
          simp [honMHOcc]
      · rw [hf.hmhOther u sl hib (.inl hu), hI.occ.mhOcc i hi u sl hib]
        cases sl <;> simp [honMHOcc, Function.update_of_ne hu])
    (fun e rl _ hrl => hf.hhmO e rl hrl)
    (fun _ e rl hri => by
      rw [hf.hhmZero e rl hri, hI.occ.pairZeroOcc e rl (hri.symm ▸ hi), hri])
    (fun e _ _ _ _ => by rw [hf.hmul e])
    (fun _ e rl hri u sl hib => by
      rcases eq_or_ne u w with rfl | hu
      · cases sl with
        | share => simp [hf.hhmW_sh e rl hri, honPairOcc]
        | cross =>
          rw [hf.hhmW_cr e rl hri]
          by_cases ha : isAndCmd ((s.st.party i).wireCmd u) = true
          · simp [ha, honPairOcc]
          · rw [ite_eq_right ha, hI.occ.pairOcc e rl (hri.symm ▸ hi) u .cross trivial, hri]
            simp [honPairOcc, Bool.eq_false_iff.mpr ha]
        | _ =>
          rw [hf.hhmOther e rl hri u _ hib (.inr ⟨by simp, by simp⟩),
            hI.occ.pairOcc e rl (hri.symm ▸ hi) u _ hib, hri]
          simp [honPairOcc, hf.hmul e]
      · rw [hf.hhmOther e rl hri u sl hib (.inl hu),
          hI.occ.pairOcc e rl (hri.symm ▸ hi) u sl hib, hri]
        cases sl <;> simp [honPairOcc, Function.update_of_ne hu, hf.hmul e])
    (fun e _ _ _ _ => by rw [hf.hmul e])
    (fun _ e rl hri u mid hib => by
      rw [hf.hmul e, hI.occ.mulReq e rl (hri.symm ▸ hi) u mid hib, hri]
      cases mid <;> simp [honMulReq])
    (fun _ u h1 h2 j h => by
      rw [hf.hmul]
      rcases eq_or_ne u w with rfl | hu
      · exact hinOwn h2 j h
      · exact hI.occ.inOwnerDeliv i hi u (by simpa [finishParty, hu] using h1) h2 j h)
    (fun _ u ow h1 h2 h => by
      rw [hf.hmul]
      rcases eq_or_ne u w with rfl | hu
      · exact hinOth ow h2 h
      · exact hI.occ.inOtherDeliv i hi u ow (by simpa [finishParty, hu] using h1) h2 h)
    (fun _ u u₁ u₂ h1 h2 j h => by
      rw [hf.hmul]
      rcases eq_or_ne u w with rfl | hu
      · exact handD u₁ u₂ h2 j h
      · exact hI.occ.andDeliv i hi u u₁ u₂ (by simpa [finishParty, hu] using h1) h2 j h)
    (fun _ u t h1 j h => by simpa only [hf.hmul] using hI.occ.sacProdDeliv i hi u t h1 j h)
    (fun _ u r h h1 => by simpa only [hf.hmul] using hI.occ.openSentDeliv i hi u r h h1)
    (hI.occ.linOpenInv_of_same hf.hstEq (fun _ => rfl) hf.hpO hlin)
    (fun _ _ h => h)

private theorem finishShare_np (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w : ℕ} {sh : Bool} {cr : ℕ × Fin n → Bool} {s' : AuthGMWSimState n}
    (hnsc : (s.st.party i).shareCommitted w = false) (hf : FinishFrame κ s s' i w sh cr)
    (hinOwnW : i ≠ pivot C hH → (s.st.party i).wireCmd w = some (.input i) →
      sh = xorPeers i fun j =>
        if h : i ≠ j then pairMulShare s'.hm i j h (mpGMWMulId κ w .input) else false)
    (handW : i ≠ pivot C hH → ∀ w₁ w₂, (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂)) →
      sh = (((finishParty w sh cr (s.st.party i)).share w₁ &&
          (finishParty w sh cr (s.st.party i)).share w₂) ^^
        xorPeers i fun j =>
          if h : i ≠ j then
            pairMulShare s'.hm i j h (mpGMWMulId κ w .ab) ^^
              pairMulShare s'.hm i j h (mpGMWMulId κ w .ba)
          else false)) :
    NonPivotBits κ C (pivot C hH) s' := by
  have hp := hI.pwf i hi
  have hshR (u) (hr : (s.st.party i).ready u = true) :
      Function.update (s.st.party i).share w sh u = (s.st.party i).share u :=
    Function.update_of_ne (fun h => by simp [h, hp.not_ready_of_not_sc hnsc] at hr) _ _
  have hdep {u u₁ u₂} (hs : (s.st.party i).started u = true)
      (hw' : (s.st.party i).wireCmd u = some (.gate (.and u₁ u₂))) :=
    And.intro (hshR u₁ (hp.startedDeps u _ hs hw' u₁ (by simp [AuthGMWWireOp.deps])))
      (hshR u₂ (hp.startedDeps u _ hs hw' u₂ (by simp [AuthGMWWireOp.deps])))
  have hpm {j} (h : i ≠ j) (m) :
      pairMulShare s'.hm i j h m = pairMulShare s.hm i j h m := by simp [pairMulShare, hf.hmul]
  refine NonPivotBits.of_updParty hI hf.hsub hf.hstEq
    (fun j _ _ hj => hf.hmhO j hj) (fun e rl _ _ hrl => hf.hhmO e rl hrl)
    (fun _ e r hri _ => hf.hhmZero e r hri ▸ hI.np.pairZeroVal e r (hri.symm ▸ hi) (by rwa [hri]))
    (fun _ hi0 u sl hib hs => by
      rcases eq_or_ne u w with rfl | hu
      · cases sl with
        | share => simp [hf.hmhW_sh, honMHVal]
        | cross j =>
          rw [hf.hmhW_cr j] at hs ⊢
          split_ifs at hs ⊢
          · simp [honMHVal]
          · simp [hI.occ.mhOcc i hi u (.cross j) trivial, honMHOcc, hnsc] at hs
        | _ =>
          rw [hf.hmhOther u _ hib (.inr ⟨by simp, fun _ => by simp⟩)] at hs ⊢
          simp [hI.np.mhVal i hi hi0 u _ hib hs, honMHVal]
      · rw [hf.hmhOther u sl hib (.inl hu),
          hI.np.mhVal i hi hi0 u sl hib (by rwa [← hf.hmhOther u sl hib (.inl hu)])]
        cases sl <;> simp [honMHVal, hf.hcrNe u hu, Function.update_of_ne hu])
    (fun _ hi0 e rl hri u sl hib b hb hs => by
      rcases eq_or_ne u w with rfl | hu
      · cases sl with
        | share => simpa [hf.hhmW_sh e rl hri, honPairDirectVal, finishParty] using hb
        | cross =>
          rw [hf.hhmW_cr e rl hri] at hs ⊢
          split_ifs at hs ⊢
          · simpa [honPairDirectVal, finishParty, hri] using hb
          · simp [hI.occ.pairOcc e rl (hri.symm ▸ hi) u .cross trivial, hri, honPairOcc, hnsc] at hs
        | _ =>
          rw [hf.hhmOther e rl hri u _ hib (.inr ⟨by simp, by simp⟩)] at hs ⊢
          exact hI.np.pairVal e rl (hri.symm ▸ hi) (hri.symm ▸ hi0) u _ hib b (hri ▸ hb) hs
      · rw [hf.hhmOther e rl hri u sl hib (.inl hu)] at hs ⊢
        refine hI.np.pairVal e rl (hri.symm ▸ hi) (hri.symm ▸ hi0) u sl hib b ?_ hs
        cases sl with
        | share => simpa [hri, honPairDirectVal, Function.update_of_ne hu] using hb
        | cross => simpa [hri, honPairDirectVal, hf.hcrNe u hu] using hb
        | _ => exact hri ▸ hb)
    (fun _ hi0 u h1 h2 => by
      rcases eq_or_ne u w with rfl | hu
      · simpa using hinOwnW hi0 h2
      · simpa [hu, hpm] using hI.np.inOwnerShare i hi hi0 u (by simpa [hu] using h1) h2)
    (fun _ hi0 u u₁ u₂ h1 h2 => by simpa [hdep h1 h2] using hI.np.locAndEq i hi hi0 u u₁ u₂ h1 h2)
    (fun _ hi0 u u₁ u₂ h1 h2 => by
      rcases eq_or_ne u w with rfl | hu
      · simpa using handW hi0 u₁ u₂ h2
      · have h1' : (s.st.party i).shareCommitted u = true := by simpa [hu] using h1
        simpa [hu, hpm, hdep (hp.shareComStarted u h1') h2] using
          hI.np.andShare i hi hi0 u u₁ u₂ h1' h2)
    (fun _ hi0 u u₁ u₂ t h1 h2 => by
      simpa [hpm, (hdep (hp.sacStartedWF u t (hp.sacProdWF u t h1)).1 h2).2] using
        hI.np.sacProdEq i hi hi0 u u₁ u₂ t h1 h2)

private theorem finishShare_inv_of_frame (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w : ℕ} {sh : Bool} {cr : ℕ × Fin n → Bool} {s' : AuthGMWSimState n}
    (hst : (s.st.party i).started w = true) (hnsc : (s.st.party i).shareCommitted w = false)
    (hf : FinishFrame κ s s' i w sh cr)
    (hmhS : MHSound κ c (pivot C hH) s'.mh) (hhmS : HMSound κ c C (pivot C hH) s'.hm)
    (hpD : s'.pivotSacD = s.pivotSacD) (hpV : s'.pivotSacV = s.pivotSacV)
    (hmhOpC : ∀ k ∈ C, (s'.mh.bank k).opened = (s.mh.bank k).opened)
    (hhmOpC : ∀ e rl, edgeParty e rl ∈ C →
      ((s'.hm e).hcomAnd.hcom.bank rl).opened = ((s.hm e).hcomAnd.hcom.bank rl).opened)
    (hopLin : ∀ e rl, edgeParty e rl ∉ C → ∀ u rr,
      ((s'.hm e).hcomAnd.hcom.bank rl).opened (mpGMWPairLinOpen κ u rr) =
        ((s.hm e).hcomAnd.hcom.bank rl).opened (mpGMWPairLinOpen κ u rr))
    (hinOwn : (s.st.party i).wireCmd w = some (.input i) → ∀ j (hne : i ≠ j),
      ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w .input)).delivered
        (pairRoleOf i j) = true)
    (hinOth : ∀ owner, (s.st.party i).wireCmd w = some (.input owner) → ∀ hne : i ≠ owner,
      ((s.hm (findPair i owner hne)).mulSlots (mpGMWMulId κ w .input)).delivered
        (pairRoleOf i owner) = true)
    (handD : ∀ w₁ w₂, (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂)) → ∀ j (hne : i ≠ j),
      ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w .ab)).delivered (pairRoleOf i j) = true ∧
      ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w .ba)).delivered (pairRoleOf i j) = true)
    (hinOwnW : i ≠ pivot C hH → (s.st.party i).wireCmd w = some (.input i) →
      sh = xorPeers i fun j =>
        if h : i ≠ j then pairMulShare s'.hm i j h (mpGMWMulId κ w .input) else false)
    (handW : i ≠ pivot C hH → ∀ w₁ w₂, (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂)) →
      sh = (((finishParty w sh cr (s.st.party i)).share w₁ &&
          (finishParty w sh cr (s.st.party i)).share w₂) ^^
        xorPeers i fun j =>
          if h : i ≠ j then
            pairMulShare s'.hm i j h (mpGMWMulId κ w .ab) ^^
              pairMulShare s'.hm i j h (mpGMWMulId κ w .ba)
          else false)) :
    SubMono s s' ∧ Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  have hocc := finishShare_occ hI hi hf hinOwn hinOth handD hopLin
  have hnp := finishShare_np hI hi hnsc hf hinOwnW handW
  obtain ⟨hss, hbud⟩ := syncSac_and_budget_of_updParty hI hf.hsub hf.hstEq
    (fun k hk _ _ h => (hmhOpC k hk).symm ▸ h) (fun e rl hr _ _ h => (hhmOpC e rl hr).symm ▸ h)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ h => h)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hpD hpV
  exact ⟨hf.hsub, ⟨hI.ideal.of_updParty_same hf.hstEq rfl rfl rfl rfl rfl rfl,
    hmhS, hhmS,
    hf.hstEq.symm ▸ pwf_updParty hI.pwf (fun _ => finishShare_pwf (hI.pwf i hi) hst sh cr),
    hocc, hnp, hss⟩, hbud⟩

/-- Committing honest `i`'s `share`/`cross` pair slot of a not-yet-shared wire `w` is a plain bit
write, in any session `hs` agreeing with `s.hm e` on that slot's capacity and occupancy. -/
private theorem hmCommit_fresh (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C) {w : ℕ}
    (hw : w < c) (hnsc : (s.st.party i).shareCommitted w = false) {e : Fin (pairCount n)}
    {rl : Fin 2} (hri : edgeParty e rl = i) {sl : AuthGMWPairSlot}
    (hsl : sl = .share ∨ sl = .cross) {hs : HComMulState}
    (hcap : (hs.hcomAnd.hcom.bank rl).cap = ((s.hm e).hcomAnd.hcom.bank rl).cap)
    (hsome : ((hs.hcomAnd.hcom.bank rl).bits (mpGMWPairSlot κ w sl)).isSome =
      (((s.hm e).hcomAnd.hcom.bank rl).bits (mpGMWPairSlot κ w sl)).isSome) (b : Bool) :
    hmStep rl (.commit (mpGMWPairSlot κ w sl) b) hs =
      hs.setBankBit rl (mpGMWPairSlot κ w sl) b := by
  have hib : sl.inBounds κ := by rcases hsl with rfl | rfl <;> trivial
  refine congrArg Prod.snd (HComMulState.stepInput_commit_eq
    ((hcap.trans (hI.hm.cap e rl)).symm ▸ mpGMWPairSlot_lt hw hib) ?_)
  rw [← Option.not_isSome_iff_eq_none, hsome, hI.occ.pairOcc e rl (hri.symm ▸ hi) w sl hib, hri]
  rcases hsl with rfl | rfl <;> simp [honPairOcc, hnsc]

private theorem linIn_open_ok {hs : HComMulState} {r0 : Fin 2} {w : ℕ} {sh : Bool}
    (hc : hmStep r0 (.commit (mpGMWPairSlot κ w .share) sh) hs =
      hs.setBankBit r0 (mpGMWPairSlot κ w .share) sh)
    (hin : (hs.hcomAnd.hcom.bank r0).bits (mpGMWPairSlot κ w .inShare) = some sh) :
    ((hmStep r0 (.commit (mpGMWPairSlot κ w .share) sh) hs).hcomAnd.hcom.bank r0).allCommitted
        (mpGMWPairLinIn κ w) = true ∧
      xorBits ((hmStep r0 (.commit (mpGMWPairSlot κ w .share) sh) hs).hcomAnd.hcom.bank r0).bits
        (mpGMWPairLinIn κ w) = false := by
  rw [hc]
  constructor <;>
    simp [HComState.allCommitted, xorBits, mpGMWPairLinIn, HComMulState.setBankBit, hin]

private theorem linCross_open_ok {hs : HComMulState} {r0 : Fin 2} {w : ℕ} {b1 b2 : Bool}
    (hc : hmStep r0 (.commit (mpGMWPairSlot κ w .cross) (b1 ^^ b2)) hs =
      hs.setBankBit r0 (mpGMWPairSlot κ w .cross) (b1 ^^ b2))
    (hab : (hs.hcomAnd.hcom.bank r0).bits (mpGMWPairSlot κ w .mulAB) = some b1)
    (hba : (hs.hcomAnd.hcom.bank r0).bits (mpGMWPairSlot κ w .mulBA) = some b2) :
    ((hmStep r0 (.commit (mpGMWPairSlot κ w .cross) (b1 ^^ b2)) hs).hcomAnd.hcom.bank
        r0).allCommitted (mpGMWPairLinCross κ w) = true ∧
      xorBits ((hmStep r0 (.commit (mpGMWPairSlot κ w .cross) (b1 ^^ b2)) hs).hcomAnd.hcom.bank
        r0).bits (mpGMWPairLinCross κ w) = false := by
  rw [hc]
  cases b1 <;> cases b2 <;> constructor <;>
    simp [HComState.allCommitted, xorBits, mpGMWPairLinCross, HComMulState.setBankBit, hab, hba]

private theorem mkRealHM_linCross_ok (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {i : Fin n} (hi : i ∉ C) {w : ℕ} (hw : w < c)
    (hnsc : (s.st.party i).shareCommitted w = false)
    {e : Fin (pairCount n)} {rl : Fin 2} (hri : edgeParty e rl = i) {cr : Bool}
    (hdel : ((s.hm (findPair i (edgeParty e (1 - rl)) (findPair_edgeParty hri).1)).mulSlots
        (mpGMWMulId κ w .ab)).delivered (pairRoleOf i (edgeParty e (1 - rl))) = true ∧
      ((s.hm (findPair i (edgeParty e (1 - rl)) (findPair_edgeParty hri).1)).mulSlots
        (mpGMWMulId κ w .ba)).delivered (pairRoleOf i (edgeParty e (1 - rl))) = true)
    (hcr : cr = (pairMulShare (mkRealHMEdge κ c C (pivot C hH) s sF ω) i
        (edgeParty e (1 - rl)) (findPair_edgeParty hri).1 (mpGMWMulId κ w .ab) ^^
      pairMulShare (mkRealHMEdge κ c C (pivot C hH) s sF ω) i
        (edgeParty e (1 - rl)) (findPair_edgeParty hri).1 (mpGMWMulId κ w .ba))) :
    hmStep rl (.openLin (mpGMWPairLinCross κ w))
        (hmStep rl (.commit (mpGMWPairSlot κ w .cross) cr)
          (mkRealHMEdge κ c C (pivot C hH) s sF ω e)) =
      hmSetOpened (hmStep rl (.commit (mpGMWPairSlot κ w .cross) cr)
        (mkRealHMEdge κ c C (pivot C hH) s sF ω e))
        rl (mpGMWPairLinCross κ w) false := by
  obtain ⟨_, hfp, hrp⟩ := findPair_edgeParty hri
  have ha := mkRealHM_deliv_outBit hI ω hi hri (mid := .ab) trivial
    (by simpa [hfp, hrp] using hdel.1) (fun _ _ => by simp)
  have hb := mkRealHM_deliv_outBit hI ω hi hri (mid := .ba) trivial
    (by simpa [hfp, hrp] using hdel.2) (fun _ _ => by simp)
  simp only [mulIdOutSlot] at ha hb
  obtain ⟨_, _, _, hbk, _⟩ := mkRealHMEdge_meta κ c C (pivot C hH) s sF ω e
  subst hcr
  obtain ⟨hallR, hxorR⟩ := linCross_open_ok
    (hmCommit_fresh hI hi hw hnsc hri (.inr rfl) (hbk rl).1 ((hbk rl).2.2.2.2.2 _) _) ha hb
  exact hmOpenLin_eq hallR hxorR

private theorem finishAnd_mh_open_ok (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C) {w : ℕ}
    (hw : w < c) (hnsc : (s.st.party i).shareCommitted w = false) {mh : MultiHComState n}
    (cr : Fin n → Bool) (sh : Bool) (hcap : (mh.bank i).cap = (s.mh.bank i).cap)
    (hsome : ∀ id, ((mh.bank i).bits id).isSome = ((s.mh.bank i).bits id).isSome) :
    let mh1 := mhCommitCrossAll κ w i cr mh
    let mh2 := mhCommit mh1 i (mpGMWMultiSlot n κ w .share) sh
    (∀ k ≠ i, mh2.bank k = mh.bank k) ∧
    (mh2.bank i).bits (mpGMWMultiSlot n κ w .share) = some sh ∧
    (∀ j, i ≠ j → (mh2.bank i).bits (mpGMWMultiSlot n κ w (.cross j)) = some (cr j)) ∧
    (∀ id, id ≠ mpGMWMultiSlot n κ w .share →
      (∀ j, i ≠ j → id ≠ mpGMWMultiSlot n κ w (.cross j)) →
      (mh2.bank i).bits id = (mh.bank i).bits id) ∧
    (∀ loc, (mh.bank i).bits (mpGMWMultiSlot n κ w .locAnd) = some loc →
      sh = (loc ^^ xorPeers i cr) →
      (mh2.bank i).allCommitted (mpGMWLinAnd κ w i) = true ∧
        xorBits (mh2.bank i).bits (mpGMWLinAnd κ w i) = false) := by
  dsimp only
  set mh2 := mhCommit (mhCommitCrossAll κ w i cr mh) i (mpGMWMultiSlot n κ w .share) sh with hmh2
  have hfresh : ∀ sl : AuthGMWMultiSlot n, sl.inBounds κ → honMHOcc i (s.st.party i) w sl = false →
      (mh.bank i).bits (mpGMWMultiSlot n κ w sl) = none := fun sl hib h => by
    rw [← Option.not_isSome_iff_eq_none, hsome, hI.occ.mhOcc i hi w sl hib, h]
    decide
  have hlt : ∀ sl : AuthGMWMultiSlot n, sl.inBounds κ → mpGMWMultiSlot n κ w sl < (mh.bank i).cap :=
    fun _ hib => (hcap.trans (hI.mh.cap i)).symm ▸ mpGMWMultiSlot_lt hw hib
  obtain ⟨ho, hc, _, _, _, _, hset, hkeep⟩ := mhCommitCrossAll_spec κ w i cr mh
    (fun j _ => hlt (.cross j) trivial)
    (fun j _ => hfresh (.cross j) trivial (by simp [honMHOcc, hnsc]))
  have hneSC : ∀ j, mpGMWMultiSlot n κ w .share ≠ mpGMWMultiSlot n κ w (.cross j) := fun j =>
    mpGMWMultiSlot_ne_of (s₁ := .share) (s₂ := .cross j) trivial trivial (.inr (by simp))
  have h2Eq : mhCommit (mhCommitCrossAll κ w i cr mh) i (mpGMWMultiSlot n κ w .share) sh = _ :=
    congrArg Prod.snd (MultiHComState.stepInput_commit_eq (hc.symm ▸ hlt _ trivial)
      ((hkeep _ fun j _ => hneSC j).trans (hfresh .share trivial hnsc)))
  have hmSh : (mh2.bank i).bits (mpGMWMultiSlot n κ w .share) = some sh := by simp [hmh2, h2Eq]
  have hmCr : ∀ j, i ≠ j → (mh2.bank i).bits (mpGMWMultiSlot n κ w (.cross j)) = some (cr j) :=
    fun j hj => by simp [hmh2, h2Eq, hset j hj]
  have hmKeep : ∀ id, id ≠ mpGMWMultiSlot n κ w .share →
      (∀ j, i ≠ j → id ≠ mpGMWMultiSlot n κ w (.cross j)) →
      (mh2.bank i).bits id = (mh.bank i).bits id := fun id h1 h2 => by
    simp [hmh2, h2Eq, Function.update_of_ne h1, hkeep id h2]
  refine ⟨fun k hk => by simp [hmh2, h2Eq, Function.update_of_ne hk, ho k hk], hmSh, hmCr, hmKeep,
    fun loc hloc0 hsh => ?_⟩
  have hloc : (mh2.bank i).bits (mpGMWMultiSlot n κ w .locAnd) = some loc := by
    rw [hmKeep _
        (mpGMWMultiSlot_ne_of (s₁ := .locAnd) (s₂ := .share) trivial trivial (.inr (by simp)))
        (fun j _ => mpGMWMultiSlot_ne_of (s₁ := .locAnd) (s₂ := .cross j) trivial trivial
          (.inr (by simp)))]
    exact hloc0
  have hmem : ∀ j ∈ (List.finRange n).filter (· ≠ i), i ≠ j := fun j hj =>
    Ne.symm (of_decide_eq_true (List.mem_filter.mp hj).2)
  refine ⟨?_, ?_⟩
  · rw [MultiHComBank.allCommitted, List.all_eq_true]
    intro id hid
    simp only [mpGMWLinAnd, List.mem_cons, List.mem_map] at hid
    rcases hid with rfl | rfl | ⟨j, hj, rfl⟩
    · simp [hmSh]
    · simp [hloc]
    · simp [hmCr j (hmem j hj)]
  · have : Std.Associative (α := Bool) (· ^^ ·) := ⟨Bool.xor_assoc⟩
    have hx := List.foldl_assoc (op := (· ^^ ·)) (a₁ := (loc ^^ xorPeers i cr) ^^ loc)
      (a₂ := false) (l := ((List.finRange n).filter (· ≠ i)).map cr)
    simp only [List.foldl_map, Bool.xor_false] at hx
    simp only [xorBits, mpGMWLinAnd, List.foldl_cons, Bool.false_xor, hmSh, hloc, Option.getD_some,
      hsh, List.foldl_map]
    refine (List.foldl_ext _ (fun a j => a ^^ cr j) _ fun a j hj => ?_).trans (hx.trans ?_)
    · rw [hmCr j (hmem j hj), Option.getD_some]
    · change (((loc ^^ xorPeers i cr) ^^ loc) ^^ xorPeers i cr) = false
      cases loc <;> cases xorPeers i cr <;> rfl

/-! ### `finishInputShare` -/

private theorem finishInput_inv (hI : Inv κ c C hH s sF) {i owner : Fin n} (hi : i ∉ C)
    {w : ℕ} {sh : Bool} {hm' : PairMap n} (hw : w < c)
    (hst : (s.st.party i).started w = true) (hnsc : (s.st.party i).shareCommitted w = false)
    (hwc : (s.st.party i).wireCmd w = some (.input owner))
    (hhmS : HMSound κ c C (pivot C hH) hm')
    (hmono : ∀ e, HMEdgeMono (s.hm e) (hm' e))
    (hbits : ∀ e rl, ((hm' e).hcomAnd.hcom.bank rl).bits =
      ((applyPairPeers i (fun role _ => hmStep role (.commit (mpGMWPairSlot κ w .share) sh))
        s.hm e).hcomAnd.hcom.bank rl).bits)
    (hmul : ∀ e, (hm' e).mulSlots = (s.hm e).mulSlots)
    (hopC : ∀ e rl, edgeParty e rl ∈ C →
      ((hm' e).hcomAnd.hcom.bank rl).opened = ((s.hm e).hcomAnd.hcom.bank rl).opened)
    (hopLin : ∀ e rl, edgeParty e rl ∉ C → ∀ u rr,
      ((hm' e).hcomAnd.hcom.bank rl).opened (mpGMWPairLinOpen κ u rr) =
        ((s.hm e).hcomAnd.hcom.bank rl).opened (mpGMWPairLinOpen κ u rr))
    (hdelOwn : i = owner → ∀ j (hne : i ≠ j),
      ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w .input)).delivered
        (pairRoleOf i j) = true)
    (hdelOth : ∀ hne : i ≠ owner,
      ((s.hm (findPair i owner hne)).mulSlots (mpGMWMulId κ w .input)).delivered
        (pairRoleOf i owner) = true)
    (hshOwn : i ≠ pivot C hH → i = owner →
      sh = xorPeers i fun j =>
        if h : i ≠ j then pairMulShare s.hm i j h (mpGMWMulId κ w .input) else false) :
    let s' := { s with
      st := authGMWUpdShare s.st i w sh
      mh := mhCommit s.mh i (mpGMWMultiSlot n κ w .share) sh
      hm := hm' }
    SubMono s s' ∧ Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  let s' := { s with
    st := authGMWUpdShare s.st i w sh
    mh := mhCommit s.mh i (mpGMWMultiSlot n κ w .share) sh
    hm := hm' }
  have hsub : SubMono s s' :=
    SubMono.of_edge (fun _ _ _ h => mhCommit_bits_mono s.mh i _ sh h) hmono
  have hmhEq : s'.mh = { bank := Function.update s.mh.bank i ({ s.mh.bank i with
      bits := Function.update (s.mh.bank i).bits (mpGMWMultiSlot n κ w .share) (some sh) }) } :=
    congrArg Prod.snd (MultiHComState.stepInput_commit_eq
      ((hI.mh.cap i).symm ▸ mpGMWMultiSlot_lt hw trivial)
      (Option.not_isSome_iff_eq_none.mp fun h => by
        rw [hI.occ.mhOcc i hi w .share trivial] at h
        simp [honMHOcc, hnsc] at h))
  have hselfB : ∀ e rl, edgeParty e rl = i →
      ((hm' e).hcomAnd.hcom.bank rl).bits =
        Function.update ((s.hm e).hcomAnd.hcom.bank rl).bits
          (mpGMWPairSlot κ w .share) (some sh) := fun e rl hri => by
    rw [hbits e rl, applyPairPeers_of_edgeParty hri,
      hmCommit_fresh hI hi hw hnsc hri (.inl rfl) rfl rfl]
    simp [HComMulState.setBankBit]
  have hotherB : ∀ e rl, edgeParty e rl ≠ i →
      ((hm' e).hcomAnd.hcom.bank rl).bits = ((s.hm e).hcomAnd.hcom.bank rl).bits :=
    fun e rl hrl => (hbits e rl).trans
      ((applyPairPeers_commit_props i s.hm _ (fun _ => sh)).2.2.2 e rl hrl)
  have hf := finishFrame_of_bits (κ := κ) (s := s) (s' := s') (i := i) (w := w) (sh := sh)
    (cr := (s.st.party i).crossShare) rfl rfl (fun _ _ _ => rfl) hsub
    (fun j hj => by simp [hmhEq, hj]) hotherB hmul (by simp [hmhEq])
    (fun ha _ _ => by simp [hwc, isAndCmd] at ha)
    (fun id h1 _ => by simp [hmhEq, Function.update_of_ne h1])
    (fun e rl hri => by simp [s', hselfB e rl hri])
    (fun _ _ _ ha => by simp [hwc, isAndCmd] at ha)
    (fun e rl hri id h1 _ => by simp [s', hselfB e rl hri, Function.update_of_ne h1])
  exact finishShare_inv_of_frame hI hi hst hnsc hf (hI.mh.commit i _ sh) hhmS rfl rfl
    (fun k _ => mhCommit_opened s.mh i _ sh k) hopC hopLin
    (fun h2 => hdelOwn (AuthGMWWireOp.input.inj (Option.some.inj (hwc.symm.trans h2))).symm)
    (fun ow h2 h => by
      have ho : owner = ow := AuthGMWWireOp.input.inj (Option.some.inj (hwc.symm.trans h2))
      subst ho
      exact hdelOth h)
    (fun _ _ h2 => by simp [hwc] at h2)
    (fun hi0 h2 => by
      have hio : owner = i := AuthGMWWireOp.input.inj (Option.some.inj (hwc.symm.trans h2))
      simpa [s', pairMulShare, hmul] using hshOwn hi0 hio.symm)
    (fun _ _ _ h2 => by simp [hwc] at h2)

private theorem realFinishInput_eval (hI : Inv κ (cap κ) C hH s sF) (ω : Coins n κ (cap κ))
    {i owner : Fin n} (hi : i ∉ C) {w : ℕ}
    (hg : (decide (w < cap κ) && !(s.st.party i).aborted && (s.st.party i).started w &&
      !(s.st.party i).shareCommitted w) = true)
    (hst : (s.st.party i).started w = true)
    (hwc : (s.st.party i).wireCmd w = some (.input owner)) :
    let r := mkRealSnap κ (cap κ) C (pivot C hH) s sF ω
    realNetStep κ (cap κ) C (.finishInputShare i w) r = PMF.pure (.ack,
      if h : i = owner then
        match collectPeerMul r.hm i (mpGMWMulId κ w .input) with
        | some maskXor =>
          let sh := ((r.st.party i).inputVal w).getD false ^^ maskXor
          ⟨authGMWUpdShare r.st i w sh, mhCommit r.mh i (mpGMWMultiSlot n κ w .share) sh,
            applyPairPeers i (fun role _ =>
              hmStep role (.commit (mpGMWPairSlot κ w .share) sh)) r.hm⟩
        | none => r
      else
        match authGMWExtractMulShare
            (pairReply r.hm i owner h (.queryMul (mpGMWMulId κ w .input))) with
        | some rv =>
          let hm1 := applyPairPeers i (fun role _ =>
            hmStep role (.commit (mpGMWPairSlot κ w .share) rv)) r.hm
          let hm2 := updPair i owner h
            (fun role => hmStep role (.openLin (mpGMWPairLinIn κ w))) hm1
          ⟨authGMWUpdShare r.st i w rv, mhCommit r.mh i (mpGMWMultiSlot n κ w .share) rv, hm2⟩
        | none => r) := by
  dsimp only [realNetStep, realFinishInput, mkRealSnap]
  rw [ite_eq_right hi, finish_guard_mkReal ω hi w, ite_eq_left hg,
    hI.ideal.mkRealParty_wireCmd_of_started hi ω hst, hwc]
  rfl

private theorem finishInput_snap (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {i owner : Fin n} (hi : i ∉ C) {w : ℕ} (hnsc : (s.st.party i).shareCommitted w = false)
    (hwc : (s.st.party i).wireCmd w = some (.input owner))
    {shS shR : Bool} {gS gR : Fin 2 → Fin n → HComMulState → HComMulState} {hm' : PairMap n}
    (hhmEq : hm' = applyPairPeers i gS s.hm)
    (hsub : SubMono s { s with
      st := authGMWUpdShare s.st i w shS, hm := hm'
      mh := mhCommit s.mh i (mpGMWMultiSlot n κ w .share) shS })
    (hsh0 : i = pivot C hH → realShare0 κ c C (pivot C hH)
      { s with
        st := authGMWUpdShare s.st i w shS, hm := hm'
        mh := mhCommit s.mh i (mpGMWMultiSlot n κ w .share) shS } sF ω w = shR)
    (hshNe : i ≠ pivot C hH → shS = shR)
    (hgLift : ∀ e rl, edgeParty e rl = i →
      let s' := { s with
        st := authGMWUpdShare s.st i w shS, hm := hm'
        mh := mhCommit s.mh i (mpGMWMultiSlot n κ w .share) shS }
      (liftEdge κ c C (pivot C hH) s' sF ω e
          (hmStep rl (.commit (mpGMWPairSlot κ w .share) shS) (s.hm e)) =
        hmStep rl (.commit (mpGMWPairSlot κ w .share) shR)
          (mkRealHMEdge κ c C (pivot C hH) s sF ω e)) →
      liftEdge κ c C (pivot C hH) s' sF ω e (gS rl (edgeParty e (1 - rl)) (s.hm e)) =
        gR rl (edgeParty e (1 - rl)) (mkRealHMEdge κ c C (pivot C hH) s sF ω e)) :
    let r := mkRealSnap κ c C (pivot C hH) s sF ω
    let s' := { s with
      st := authGMWUpdShare s.st i w shS, hm := hm'
      mh := mhCommit s.mh i (mpGMWMultiSlot n κ w .share) shS }
    (⟨authGMWUpdShare r.st i w shR, mhCommit r.mh i (mpGMWMultiSlot n κ w .share) shR,
      applyPairPeers i gR r.hm⟩ : RealSnap n) = mkRealSnap κ c C (pivot C hH) s' sF ω := by
  let s' := { s with
    st := authGMWUpdShare s.st i w shS, hm := hm'
    mh := mhCommit s.mh i (mpGMWMultiSlot n κ w .share) shS }
  have hS := finishShare_pivotStable hI hsub rfl rfl rfl ω
  refine RealSnap.ext ?_ ?_ ?_
  · exact finishShare_mkRealSt hI ω hi ((mkRealParty κ c C (pivot C hH) s sF ω i).crossShare)
      (s' := s') hS rfl hsh0 hshNe
      (fun hi0 k => by
        subst hi0
        simp [realCross0, s', authGMWUpdShare, updParty_self, hwc, mkRealParty, pivot_notMem hH,
          hnsc])
      (fun hi0 u _ _ => by
        subst hi0
        simp [mkRealParty, pivot_notMem hH])
      (fun hi0 => by simp [mkRealParty, hi, hi0])
  · dsimp only [mkRealSnap, mkRealMH]
    rw [liftMH_commit _ _ _ _ _ _ _ _ _ _ shS shR
        (fun h0 _ _ => by
          simpa only [realMHBit0, decodeMultiSlot_encode (sl := .share) trivial] using hsh0 h0)
        (fun hne _ _ => hshNe hne),
      hS.liftMH_base hI]
    rfl
  · refine (hS.mkRealHM_applyPairPeers hI hhmEq fun e rl hri => hgLift e rl hri ?_).symm
    rw [liftEdge_commit_slot _ _ _ _ _ _ _ _ _ _ _ .share trivial (by simp) (by simp) shS shR
        (fun h0 => by
          simpa only [realPairBit0, decodePairSlot_encode (sl := .share) trivial] using
            hsh0 (hri ▸ h0))
        (fun hne => hshNe (hri ▸ hne)),
      hS.liftEdge_base hI e]

private theorem finishInput_owner (hI : Inv κ (cap κ) C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w : ℕ} (hg : (decide (w < cap κ) && !(s.st.party i).aborted && (s.st.party i).started w &&
      !(s.st.party i).shareCommitted w) = true) (hw : w < cap κ)
    (hst : (s.st.party i).started w = true) (hnsc : (s.st.party i).shareCommitted w = false)
    (hwc : (s.st.party i).wireCmd w = some (.input i)) :
    StepOK cap κ C hH (.inr (.inr (.outer (.finishInputShare i w)))) s sF := by
  have hcolIs : ∀ ω, (collectPeerMul (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω) i
      (mpGMWMulId κ w .input)).isSome = (collectPeerMul s.hm i (mpGMWMulId κ w .input)).isSome :=
    fun ω => foldOptXorPeers_isSome_congr i fun _ h =>
      extractMulShare_mkRealHM_isSome κ (cap κ) C (pivot C hH) s sF ω h _
  cases hcol : collectPeerMul s.hm i (mpGMWMulId κ w .input) with
  | none =>
    refine step_net_noop hI (rep := .ack) (fun ω => ?_)
      (by simp [simNet, simFinishInput, hi, hg, hwc, hcol, simRun_pure])
    rw [realFinishInput_eval hI ω hi hg hst hwc]
    simp only [↓reduceDIte, mkRealSnap,
      show collectPeerMul (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω) i _ = none by
        simpa [hcol] using hcolIs ω]
  | some maskXor =>
    obtain ⟨_, hdel, hmxS⟩ := collectPeerMul_spec hcol
    obtain ⟨hmono, hmul, hop, _⟩ := applyPairPeers_commit_props i s.hm
      (mpGMWPairSlot κ w .share) (fun _ => maskXor)
    obtain ⟨hsub, hInv', hbud⟩ := finishInput_inv hI hi hw hst hnsc hwc
      (hI.hm.applyPairPeers i _ fun _ rl _ hE => hE.commit rl _ _)
      hmono (fun _ _ => rfl) hmul (fun e rl _ => hop e rl) (fun e rl _ _ _ => by rw [hop e rl])
      (fun _ => hdel) (fun h => absurd rfl h) (fun _ _ => hmxS)
    let s' := { s with
      st := authGMWUpdShare s.st i w maskXor
      mh := mhCommit s.mh i (mpGMWMultiSlot n κ w .share) maskXor
      hm := applyPairPeers i
        (fun role _ => hmStep role (.commit (mpGMWPairSlot κ w .share) maskXor)) s.hm }
    refine step_net_det (s' := s') (sF' := sF) (rep := .ack) (fun ω => ?_)
      (by simp [simNet, simFinishInput, hi, hg, hwc, hcol, simRun_pure, s']) hInv' hbud
    obtain ⟨mxR, hmxR⟩ := Option.isSome_iff_exists.mp ((hcolIs ω).trans (by simp [hcol]))
    let shR := ((mkRealParty κ (cap κ) C (pivot C hH) s sF ω i).inputVal w).getD false ^^ mxR
    have hsh0 : i = pivot C hH → realShare0 κ (cap κ) C (pivot C hH) s' sF ω w = shR := by
      rintro rfl
      simp only [realShare0, s', authGMWUpdShare, updParty_self, hI.pwf0.not_ready_of_not_sc hnsc,
        Bool.false_eq_true, ↓reduceIte, Function.update_self, hwc, ↓reduceDIte, shR,
        (mkRealParty_flags κ (cap κ) _ s sF ω hi).inputVal, (collectPeerMul_spec hmxR).2.2]
      refine congrArg _ (xorPeers_congr fun j hj => ?_)
      rw [dite_eq_left hj.symm, dite_eq_left hj.symm, pairMulShare_mkRealHM_pivot]
      exact (finishShare_pivotStable hI hsub rfl rfl rfl ω).mulShare0_eq_of_deliv hI hj.symm
        (hdel j hj.symm)
    have hshNe : i ≠ pivot C hH → maskXor = shR := fun hi0 => by
      let f : Fin n → Bool := fun j =>
        if h : i ≠ j then pairMulShare s.hm i j h (mpGMWMulId κ w .input) else false
      let d := (sF.inputVal w i).getD false
      have hmxShift : mxR = (xorPeers i f ^^ d) := by
        rw [(collectPeerMul_spec hmxR).2.2, ← xorPeers_update_xor (Ne.symm hi0) f d]
        refine xorPeers_congr fun j hj => ?_
        rw [dite_eq_left hj.symm]
        rcases eq_or_ne j (pivot C hH) with rfl | hj0
        · obtain ⟨_, _, uv, huv, _⟩ := hI.hm.delivSound _ _ _ (hdel (pivot C hH) hi0)
          simp [pairMulShare_mkRealHM_peer_input ω hi hi0 huv, f, hi0, inShift, hwc, d]
        · simp [Function.update_of_ne hj0, f, hj.symm,
            pairMulShare_mkRealHM_of_ne_pivot κ (cap κ) C s sF ω hj.symm hi0 hj0]
      rw [hmxS, show shR = (d ^^ (xorPeers i f ^^ d)) by
        simp [shR, d, hmxShift, (mkRealParty_flags κ (cap κ) (pivot C hH) s sF ω hi).inputVal]]
      cases d <;> cases xorPeers i f <;> rfl
    rw [realFinishInput_eval hI ω hi hg hst hwc]
    simp only [↓reduceDIte, mkRealSnap, hmxR]
    exact congrArg (fun x => PMF.pure (AuthGMWNetR.ack, x))
      (finishInput_snap hI ω hi hnsc hwc rfl hsub hsh0 hshNe fun _ _ _ h => h)

private theorem finishInput_other_inv (hI : Inv κ c C hH s sF) {i owner : Fin n} (hi : i ∉ C)
    (hio : i ≠ owner) {w : ℕ} {rvS : Bool} (hw : w < c)
    (hst : (s.st.party i).started w = true) (hnsc : (s.st.party i).shareCommitted w = false)
    (hwc : (s.st.party i).wireCmd w = some (.input owner))
    (hdel : ((s.hm (findPair i owner hio)).mulSlots (mpGMWMulId κ w .input)).delivered
      (pairRoleOf i owner) = true)
    (hinS : ((s.hm (findPair i owner hio)).hcomAnd.hcom.bank (pairRoleOf i owner)).bits
      (mpGMWPairSlot κ w .inShare) = some rvS) :
    let hm1 := applyPairPeers i
      (fun role _ => hmStep role (.commit (mpGMWPairSlot κ w .share) rvS)) s.hm
    let hm2 := updPair i owner hio
      (fun role h => hmSetOpened h role (mpGMWPairLinIn κ w) false) hm1
    let s' := { s with
      st := authGMWUpdShare s.st i w rvS
      mh := mhCommit s.mh i (mpGMWMultiSlot n κ w .share) rvS
      hm := hm2 }
    SubMono s s' ∧ Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  let fS : Fin 2 → HComMulState → HComMulState :=
    fun rl => hmStep rl (.commit (mpGMWPairSlot κ w .share) rvS)
  let gS : Fin 2 → HComMulState → HComMulState :=
    fun rl h => hmSetOpened h rl (mpGMWPairLinIn κ w) false
  let hm1 := applyPairPeers i (fun rl _ => fS rl) s.hm
  let hm2 := updPair i owner hio gS hm1
  obtain ⟨hmono1, hmul1, hop1, _⟩ := applyPairPeers_commit_props i s.hm
    (mpGMWPairSlot κ w .share) (fun _ => rvS)
  have hhm1S : HMSound κ c C (pivot C hH) hm1 :=
    hI.hm.applyPairPeers i _ fun _ rl _ hE => hE.commit rl _ _
  have hhm2S : HMSound κ c C (pivot C hH) hm2 := by
    let e0 := findPair i owner hio
    let r0 := pairRoleOf i owner
    refine hhm1S.update e0 ((hmSound_iff_edge.mp hhm1S e0).setOpened r0 _ false fun _ => ?_)
    obtain ⟨hall, hxor⟩ := linIn_open_ok
      (hmCommit_fresh hI hi hw hnsc (edgeParty_findPair_self hio) (.inl rfl) rfl rfl _) hinS
    have h1e : hm1 e0 = hmStep r0 (.commit (mpGMWPairSlot κ w .share) rvS) (s.hm e0) :=
      applyPairPeers_of_edgeParty (edgeParty_findPair_self hio) _ s.hm
    rw [h1e]
    exact ⟨hall, hxor.symm⟩
  have hupd : ∀ {β : Type} (P : HComMulState → β), (∀ rl h, P (gS rl h) = P h) →
      ∀ e, P (hm2 e) = P (hm1 e) := fun P hP e => by
    by_cases he : e = findPair i owner hio
    · subst he
      simp [hm2, updPair, hP]
    · simp [hm2, updPair, he]
  have hopLin : ∀ e rl, edgeParty e rl ∉ C → ∀ u rr,
      ((hm2 e).hcomAnd.hcom.bank rl).opened (mpGMWPairLinOpen κ u rr) =
        ((s.hm e).hcomAnd.hcom.bank rl).opened (mpGMWPairLinOpen κ u rr) := fun e rl _ u rr =>
    (hupd (fun h => (h.hcomAnd.hcom.bank rl).opened (mpGMWPairLinOpen κ u rr)) (fun r h => by
      rcases eq_or_ne rl r with rfl | hr
      · simp only [gS, hmSetOpened, Function.update_self,
          Function.update_of_ne (mpGMWPairLinOpen_ne_linIn κ u w rr)]
      · rw [hmSetOpened_bank_of_ne _ hr]) e).trans (congrFun (hop1 e rl) _)
  exact finishInput_inv hI hi hw hst hnsc hwc hhm2S
    (fun e => (hmono1 e).trans
      (hmEdgeMono_updPair hio gS hm1 (fun rl hs => HMEdgeMono.setOpened hs rl _ _) e))
    (fun e rl => hupd (fun h => (h.hcomAnd.hcom.bank rl).bits)
      (fun r h => hmSetOpened_bits h r _ _ rl) e)
    (fun e => (hupd HComMulState.mulSlots (fun _ _ => rfl) e).trans (hmul1 e))
    (fun e rl hrC => by
      rw [← hop1 e rl]
      exact updPair_opened_of_ne hio (fun _ _ _ h => by rw [hmSetOpened_bank_of_ne _ h])
        (fun h => hi (h ▸ hrC)))
    hopLin (fun h => absurd h hio) (fun _ => hdel) (fun _ h => absurd h hio)

private theorem finishInput_other (hI : Inv κ (cap κ) C hH s sF) {i owner : Fin n} (hi : i ∉ C)
    (hio : i ≠ owner) {w : ℕ}
    (hg : (decide (w < cap κ) && !(s.st.party i).aborted && (s.st.party i).started w &&
      !(s.st.party i).shareCommitted w) = true) (hw : w < cap κ)
    (hst : (s.st.party i).started w = true) (hnsc : (s.st.party i).shareCommitted w = false)
    (hwc : (s.st.party i).wireCmd w = some (.input owner)) :
    StepOK cap κ C hH (.inr (.inr (.outer (.finishInputShare i w)))) s sF := by
  cases hrv : authGMWExtractMulShare
      (pairReply s.hm i owner hio (.queryMul (mpGMWMulId κ w .input))) with
  | none =>
    refine step_net_noop hI (rep := .ack) (fun ω => ?_)
      (by simp [simNet, simFinishInput, hi, hg, hwc, hio, hrv, simRun_pure])
    rw [realFinishInput_eval hI ω hi hg hst hwc]
    simp only [dite_eq_right hio, mkRealSnap,
      show authGMWExtractMulShare (pairReply (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω)
          i owner hio (.queryMul (mpGMWMulId κ w .input))) = none by
        simpa [hrv] using extractMulShare_mkRealHM_isSome κ (cap κ) C (pivot C hH) s sF ω hio
          (mpGMWMulId κ w .input)]
  | some rvS =>
    obtain ⟨_, hdel, uv0, huv0, hrvEq⟩ := (extractMulShare_eq_some_iff hio).mp hrv
    obtain ⟨_, uv, _, huv, hbits⟩ := hI.deliv_outBit
      (by rwa [edgeParty_findPair_self hio]) (mid := .input) trivial hdel
    obtain rfl := Option.some.inj (huv.symm.trans huv0)
    obtain ⟨hsub, hInv', hbud⟩ := finishInput_other_inv hI hi hio hw hst hnsc hwc hdel
      (by simpa only [mulIdOutSlot, hrvEq] using hbits (pairRoleOf i owner))
    let s' := { s with
      st := authGMWUpdShare s.st i w rvS, mh := mhCommit s.mh i (mpGMWMultiSlot n κ w .share) rvS
      hm := updPair i owner hio (fun rl h => hmSetOpened h rl (mpGMWPairLinIn κ w) false)
        (applyPairPeers i (fun rl _ => hmStep rl (.commit (mpGMWPairSlot κ w .share) rvS)) s.hm) }
    refine step_net_det (s' := s') (sF' := sF) (rep := .ack) (fun ω => ?_)
      (by simp [simNet, simFinishInput, hi, hg, hwc, hio, hrv, simRun_pure, s']) hInv' hbud
    have hrvR := extractMulShare_mkRealHM_of_some κ (cap κ) C (pivot C hH) s sF ω hio hrv
    let rvR := pairMulShare (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω) i owner hio
      (mpGMWMulId κ w .input)
    have hsh0 : i = pivot C hH → realShare0 κ (cap κ) C (pivot C hH) s' sF ω w = rvR := by
      rintro rfl
      simp only [realShare0, s', authGMWUpdShare, updParty_self, hI.pwf0.not_ready_of_not_sc hnsc,
        Bool.false_eq_true, ↓reduceIte, Function.update_self, hwc, dite_eq_right hio, rvR,
        pairMulShare_mkRealHM_pivot]
      exact (finishShare_pivotStable hI hsub rfl rfl rfl ω).mulShare0_eq_of_deliv hI hio hdel
    have hshNe : i ≠ pivot C hH → rvS = rvR := fun hi0 => by
      have hpmS := (pairMulShare_eq_of_shares hio huv).trans hrvEq
      rcases eq_or_ne owner (pivot C hH) with rfl | ho0
      · simp [rvR, pairMulShare_mkRealHM_peer_input ω hi hi0 huv, hpmS, inShift, hwc, Ne.symm hi0]
      · simp [rvR, pairMulShare_mkRealHM_of_ne_pivot κ (cap κ) C s sF ω hio hi0 ho0, hpmS]
    rw [realFinishInput_eval hI ω hi hg hst hwc]
    simp only [dite_eq_right hio, mkRealSnap, hrvR, updPair_applyPairPeers_eq hio]
    refine congrArg (fun x => PMF.pure (AuthGMWNetR.ack, x))
      (finishInput_snap hI ω hi hnsc hwc (updPair_applyPairPeers_eq hio _ _ s.hm) hsub hsh0
        hshNe fun e rl hri hlc => ?_)
    by_cases hpo : edgeParty e (1 - rl) = owner
    · rw [ite_eq_left hpo, ite_eq_left hpo, liftEdge_setOpened, hlc]
      obtain ⟨_, hfp, hrp⟩ := findPair_edgeParty hri
      obtain ⟨rfl, rfl⟩ : e = findPair i owner hio ∧ rl = pairRoleOf i owner :=
        ⟨by simpa [hpo] using hfp.symm, by simpa [hpo] using hrp.symm⟩
      have hbk := (mkRealHMEdge_meta κ (cap κ) C (pivot C hH) s sF ω
        (findPair i owner hio)).2.2.2.1 (pairRoleOf i owner)
      have hinR := mkRealHM_deliv_outBit hI ω hi hri (mid := .input) trivial hdel
        (fun _ _ => ⟨fun _ => by simp [inShift, hwc, Ne.symm hio], by simp⟩)
      obtain ⟨hallR, hxorR⟩ := linIn_open_ok
        (hmCommit_fresh hI hi hw hnsc hri (.inl rfl) hbk.1 (hbk.2.2.2.2.2 _) _)
        (by simpa only [mulIdOutSlot, edgeParty_findPair_other hio] using hinR)
      exact (hmOpenLin_eq hallR hxorR).symm
    · rw [ite_eq_right hpo, ite_eq_right hpo, hlc]

/-- Single-step simulation for `.finishInputShare i w`. -/
theorem step_finishInputShare (hI : Inv κ (cap κ) C hH s sF) (i : Fin n) (w : ℕ) :
    StepOK cap κ C hH (.inr (.inr (.outer (.finishInputShare i w)))) s sF := by
  refine step_finish_of_guard hI (.inl rfl) fun hi hg hw hst hnsc => ?_
  by_cases hin : ∃ owner, (s.st.party i).wireCmd w = some (.input owner)
  · obtain ⟨owner, hwc⟩ := hin
    rcases eq_or_ne i owner with rfl | hio
    · exact finishInput_owner hI hi hg hw hst hnsc hwc
    · exact finishInput_other hI hi hio hg hw hst hnsc hwc
  refine step_net_noop hI (rep := .ack) (fun ω => ?_) ?_
  · dsimp only [realNetStep, realFinishInput, mkRealSnap]
    rw [ite_eq_right hi, finish_guard_mkReal ω hi w, ite_eq_left hg,
      hI.ideal.mkRealParty_wireCmd_of_started hi ω hst]
    cases hwc : (s.st.party i).wireCmd w with
    | none => rfl
    | some op => cases op with
      | input o => exact (hin ⟨o, hwc⟩).elim
      | gate _ => rfl
  · dsimp only [simNet, simFinishInput]
    rw [ite_eq_right hi, ite_eq_left hg]
    split
    exacts [(hin ⟨_, ‹_›⟩).elim, by simp [simRun_pure]]

/-! ### `finishAndShare` -/

private abbrev finishAndCross (w : ℕ) (cr : Fin n → Bool) (p : AuthGMWPartyState n) :
    ℕ × Fin n → Bool :=
  fun k => if k.1 = w then cr k.2 else p.crossShare k

private abbrev finishAndState (κ w : ℕ) (i : Fin n) (cr : Fin n → Bool)
    (s : AuthGMWSimState n) : AuthGMWSimState n :=
  let p := s.st.party i
  let sh := p.locAnd w ^^ xorPeers i cr
  { s with
    st := s.st.updParty i (finishParty w sh (finishAndCross w cr p) p)
    mh := mhSetOpened (mhCommit (mhCommitCrossAll κ w i cr s.mh) i
      (mpGMWMultiSlot n κ w .share) sh) i (mpGMWLinAnd κ w i) false
    hm := applyPairPeers i (fun role j h => hmStep role (.commit (mpGMWPairSlot κ w .share) sh)
      (hmSetOpened (hmStep role (.commit (mpGMWPairSlot κ w .cross) (cr j)) h)
        role (mpGMWPairLinCross κ w) false)) s.hm }

private theorem finishAnd_edge_spec (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w : ℕ} (hw : w < c) (hnsc : (s.st.party i).shareCommitted w = false)
    (cr : Fin n → Bool) (sh : Bool) :
    let gC : Fin 2 → Fin n → HComMulState → HComMulState := fun rl j h =>
      hmStep rl (.commit (mpGMWPairSlot κ w .share) sh)
        (hmSetOpened (hmStep rl (.commit (mpGMWPairSlot κ w .cross) (cr j)) h)
          rl (mpGMWPairLinCross κ w) false)
    let hm2 := applyPairPeers i gC s.hm
    (∀ e, HMEdgeMono (s.hm e) (hm2 e)) ∧
    (∀ e, (hm2 e).mulSlots = (s.hm e).mulSlots) ∧
    (∀ e rl, edgeParty e rl ≠ i →
      ((hm2 e).hcomAnd.hcom.bank rl).bits = ((s.hm e).hcomAnd.hcom.bank rl).bits) ∧
    (∀ e rl, edgeParty e rl = i →
      ((hm2 e).hcomAnd.hcom.bank rl).bits (mpGMWPairSlot κ w .share) = some sh) ∧
    (∀ e rl, edgeParty e rl = i →
      ((hm2 e).hcomAnd.hcom.bank rl).bits (mpGMWPairSlot κ w .cross) =
        some (cr (edgeParty e (1 - rl)))) ∧
    (∀ e rl, edgeParty e rl = i → ∀ id, id ≠ mpGMWPairSlot κ w .share →
      id ≠ mpGMWPairSlot κ w .cross →
      ((hm2 e).hcomAnd.hcom.bank rl).bits id = ((s.hm e).hcomAnd.hcom.bank rl).bits id) ∧
    (∀ e rl, edgeParty e rl ∈ C →
      ((hm2 e).hcomAnd.hcom.bank rl).opened = ((s.hm e).hcomAnd.hcom.bank rl).opened) ∧
    (∀ e rl, edgeParty e rl ∉ C → ∀ u rr,
      ((hm2 e).hcomAnd.hcom.bank rl).opened (mpGMWPairLinOpen κ u rr) =
        ((s.hm e).hcomAnd.hcom.bank rl).opened (mpGMWPairLinOpen κ u rr)) := by
  intro gC hm2
  have hneSC : mpGMWPairSlot κ w .share ≠ mpGMWPairSlot κ w .cross :=
    mpGMWPairSlot_ne_of (s₁ := .share) (s₂ := .cross) trivial trivial (.inr (by simp))
  have h3Eq : ∀ {e rl} (hri : edgeParty e rl = i),
      gC rl (edgeParty e (1 - rl)) (s.hm e) =
        (hmSetOpened ((s.hm e).setBankBit rl (mpGMWPairSlot κ w .cross)
            (cr (edgeParty e (1 - rl)))) rl (mpGMWPairLinCross κ w) false).setBankBit
          rl (mpGMWPairSlot κ w .share) sh := fun {e rl} hri => by
    dsimp only [gC]
    rw [hmCommit_fresh hI hi hw hnsc hri (.inr rfl) rfl rfl,
      hmCommit_fresh hI hi hw hnsc hri (.inl rfl)
        (by rw [hmSetOpened_bank_cap, HComMulState.setBankBit_bank_cap])
        (by simp [hmSetOpened_bits, HComMulState.setBankBit, hneSC])]
  have hbankNe : ∀ e r', edgeParty e r' ≠ i →
      (hm2 e).hcomAnd.hcom.bank r' = (s.hm e).hcomAnd.hcom.bank r' := fun e r' hr' => by
    dsimp only [hm2]
    rcases applyPairPeers_cases i gC s.hm e with ⟨role, hrole, he⟩ | ⟨_, he⟩
    · have hne : r' ≠ role := fun h => hr' (h.symm ▸ hrole)
      rw [he, h3Eq hrole, HComMulState.setBankBit_bank_of_ne _ hne,
        hmSetOpened_bank_of_ne _ hne, HComMulState.setBankBit_bank_of_ne _ hne]
    · rw [he]
  refine ⟨hmEdgeMono_applyPairPeers i gC s.hm fun rl _ hs =>
      ((HMEdgeMono.commit hs rl _ _).trans (HMEdgeMono.setOpened _ rl _ _)).trans
        (HMEdgeMono.commit _ rl _ _),
    fun e => ?_, fun e rl hrl => congrArg HComState.bits (hbankNe e rl hrl),
    fun e rl hri => by
      simp [hm2, applyPairPeers_of_edgeParty hri, h3Eq hri, HComMulState.setBankBit, hmSetOpened],
    fun e rl hri => by
      simp [hm2, applyPairPeers_of_edgeParty hri, h3Eq hri, HComMulState.setBankBit, hmSetOpened,
        hneSC.symm],
    fun e rl hri id h1 h2 => by simp [hm2, applyPairPeers_of_edgeParty hri, h3Eq hri,
      HComMulState.setBankBit, hmSetOpened, h1, h2],
    fun e rl hrC => congrArg HComState.opened (hbankNe e rl fun h => hi (h ▸ hrC)),
    fun e rl _ u rr => ?_⟩
  · dsimp only [hm2]
    rcases applyPairPeers_cases i gC s.hm e with ⟨role, hrole, he⟩ | ⟨_, he⟩
    · rw [he, h3Eq hrole]
      rfl
    · rw [he]
  · by_cases hri : edgeParty e rl = i
    · dsimp only [hm2]
      rw [applyPairPeers_of_edgeParty hri, h3Eq hri]
      simp [HComMulState.setBankBit, hmSetOpened,
        Function.update_of_ne (mpGMWPairLinOpen_ne_linCross κ u w rr)]
    · rw [hbankNe e rl hri]

private theorem finishAnd_inv (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    {w w₁ w₂ : ℕ} (hw : w < c) (hst : (s.st.party i).started w = true)
    (hnsc : (s.st.party i).shareCommitted w = false)
    (hwc : (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂)))
    (cr : Fin n → Bool)
    (hdel : ∀ j (hne : i ≠ j),
      ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w .ab)).delivered (pairRoleOf i j) = true ∧
      ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w .ba)).delivered (pairRoleOf i j) = true)
    (hcrEq : ∀ j (hne : i ≠ j), cr j =
      (pairMulShare s.hm i j hne (mpGMWMulId κ w .ab) ^^
        pairMulShare s.hm i j hne (mpGMWMulId κ w .ba))) :
    let s' := finishAndState κ w i cr s
    SubMono s s' ∧ Inv κ c C hH s' sF ∧
      totalBudget κ c C (pivot C hH) (s', sF) ≤ totalBudget κ c C (pivot C hH) (s, sF) := by
  let p := s.st.party i
  let sh := p.locAnd w ^^ xorPeers i cr
  let s' := finishAndState κ w i cr s
  have hp := hI.pwf i hi
  obtain ⟨hmO, hmSh, hmCr, hmKeep, hopen⟩ :=
    finishAnd_mh_open_ok (mh := s.mh) hI hi hw hnsc cr sh rfl fun _ => rfl
  have hmhS : MHSound κ c (pivot C hH) s'.mh := by
    refine ((hI.mh.commitCrossAll w i cr).commit i _ sh).setOpened i _ false fun hi0 => ?_
    obtain ⟨hall, hxor⟩ := hopen (p.locAnd w) (hI.np.mhVal i hi hi0 w .locAnd trivial
      (by simp [hI.occ.mhOcc i hi w .locAnd trivial, honMHOcc, hst, hwc, isAndCmd])) rfl
    exact ⟨hall, hxor.symm⟩
  have hhmS : HMSound κ c C (pivot C hH) s'.hm := by
    dsimp only [s']
    refine hI.hm.applyPairPeers i _ fun e rl hri hE =>
      ((hE.commit rl _ _).setOpened rl _ false fun _ => ?_).commit rl _ _
    obtain ⟨hne, hfp, hrp⟩ := findPair_edgeParty hri
    obtain ⟨_, uv1, _, _, hb1⟩ :=
      hI.deliv_outBit (hri.symm ▸ hi) (mid := .ab) trivial (hfp ▸ hrp ▸ (hdel _ hne).1)
    obtain ⟨_, uv2, _, _, hb2⟩ :=
      hI.deliv_outBit (hri.symm ▸ hi) (mid := .ba) trivial (hfp ▸ hrp ▸ (hdel _ hne).2)
    have hcrJ : cr (edgeParty e (1 - rl)) = (roleShare rl uv1 ^^ roleShare rl uv2) := by
      rw [hcrEq _ hne, pairMulShare_eq_of_shares hne (by rwa [hfp]),
        pairMulShare_eq_of_shares hne (by rwa [hfp]), hrp]
    rw [hcrJ]
    obtain ⟨hall, hxor⟩ :=
      linCross_open_ok (hmCommit_fresh hI hi hw hnsc hri (.inr rfl) rfl rfl _) (hb1 rl) (hb2 rl)
    exact ⟨hall, hxor.symm⟩
  obtain ⟨heMono, heMul, heOthB, heSh, heCr, heKeep, heOpC, heOpLin⟩ :=
    finishAnd_edge_spec hI hi hw hnsc cr sh
  have hmhB : ∀ k id, (s'.mh.bank k).bits id =
      ((mhCommit (mhCommitCrossAll κ w i cr s.mh) i (mpGMWMultiSlot n κ w .share) sh).bank
        k).bits id := fun _ id => congrFun (mhSetOpened_bits _ _ _ _ _) id
  have hsub : SubMono s s' := SubMono.of_edge (fun k id b h => (hmhB k id).trans
    (mhCommit_bits_mono _ i _ sh (mhCommitCrossAll_bits_mono κ w i cr s.mh h))) heMono
  have hf := finishFrame_of_bits (κ := κ) (s := s) (s' := s') (i := i) (w := w) (sh := sh)
    (cr := finishAndCross w cr p) rfl rfl (fun _ hu _ => ite_eq_right hu) hsub
    (fun j hj => funext fun id => (hmhB j id).trans (congrArg (fun b => b.bits id) (hmO j hj)))
    heOthB heMul ((hmhB i _).trans hmSh)
    (fun _ j hij => ((hmhB i _).trans (hmCr j hij)).trans (congrArg some (ite_eq_left rfl).symm))
    (fun id h1 h2 => (hmhB i id).trans
      (hmKeep _ h1 fun j hij => h2 j hij (by simp [hwc, isAndCmd])))
    heSh (fun e rl hri _ => (heCr e rl hri).trans (by simp))
    (fun e rl hri id h1 h2 => heKeep e rl hri id h1 (h2 (by simp [hwc, isAndCmd])))
  exact finishShare_inv_of_frame hI hi hst hnsc hf hmhS hhmS rfl rfl
    (fun k hk => congrArg MultiHComBank.opened <|
      (mhSetOpened_bank_of_ne _ (ne_of_mem_of_not_mem hk hi) _ _).trans
        (hmO k (ne_of_mem_of_not_mem hk hi)))
    heOpC heOpLin (fun h2 => by simp [hwc] at h2) (fun _ h2 => by simp [hwc] at h2)
    (fun _ _ _ => hdel) (fun _ h2 => by simp [hwc] at h2) fun hi0 u₁ u₂ h2 => by
      simp only [hwc, Option.some.injEq, AuthGMWWireOp.gate.injEq, AuthGMWGateOp.and.injEq] at h2
      rcases h2 with ⟨rfl, rfl⟩
      have hnd : ∀ u' ∈ (AuthGMWWireOp.gate (.and w₁ w₂)).deps, u' ≠ w := fun u' hd h =>
        absurd (hp.startedDeps w _ hst hwc u' hd) (by simp [h, hp.not_ready_of_not_sc hnsc])
      refine congrArg₂ Bool.xor ?_ (xorPeers_congr fun j hj => ?_)
      · simp only [Function.update_of_ne (hnd w₁ (by simp [AuthGMWWireOp.deps])),
          Function.update_of_ne (hnd w₂ (by simp [AuthGMWWireOp.deps])), p,
          hI.np.locAndEq i hi hi0 w w₁ w₂ hst hwc]
      · rw [dite_eq_left hj.symm, hcrEq j hj.symm]
        dsimp only [sh, p] at heMul
        simp only [pairMulShare, heMul]

private theorem finishAnd_snap (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {i : Fin n} (hi : i ∉ C) {w w₁ w₂ : ℕ} (hw : w < c)
    (hst : (s.st.party i).started w = true) (hnsc : (s.st.party i).shareCommitted w = false)
    (hwc : (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂)))
    (crS crR : Fin n → Bool)
    (hdel : ∀ j (hne : i ≠ j),
      ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w .ab)).delivered (pairRoleOf i j) = true ∧
      ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w .ba)).delivered (pairRoleOf i j) = true)
    (hcrS : ∀ j, crS j = if h : i ≠ j then
      pairMulShare s.hm i j h (mpGMWMulId κ w .ab) ^^
        pairMulShare s.hm i j h (mpGMWMulId κ w .ba) else false)
    (hcrR : ∀ j, crR j = if h : i ≠ j then
      pairMulShare (mkRealHMEdge κ c C (pivot C hH) s sF ω) i j h (mpGMWMulId κ w .ab) ^^
        pairMulShare (mkRealHMEdge κ c C (pivot C hH) s sF ω) i j h (mpGMWMulId κ w .ba)
      else false)
    (hsub : SubMono s (finishAndState κ w i crS s)) :
    let r := mkRealSnap κ c C (pivot C hH) s sF ω
    let pR := r.st.party i
    let shR := pR.locAnd w ^^ xorPeers i crR
    let mh1R := mhCommitCrossAll κ w i crR r.mh
    let hm1R := applyPairPeers i (fun role j h =>
      hmStep role (.openLin (mpGMWPairLinCross κ w))
        (hmStep role (.commit (mpGMWPairSlot κ w .cross) (crR j)) h)) r.hm
    (⟨r.st.updParty i { pR with
        shareCommitted := Function.update pR.shareCommitted w true
        share := Function.update pR.share w shR
        crossShare := fun k : ℕ × Fin n => if k.1 = w then crR k.2 else pR.crossShare k },
      ((mhCommit mh1R i (mpGMWMultiSlot n κ w .share) shR).stepInput i
        (.openLin (mpGMWLinAnd κ w i))).2,
      applyPairPeers i (fun role _ => hmStep role (.commit (mpGMWPairSlot κ w .share) shR))
        hm1R⟩ : RealSnap n) =
      mkRealSnap κ c C (pivot C hH) (finishAndState κ w i crS s) sF ω := by
  let pR := mkRealParty κ c C (pivot C hH) s sF ω i
  let shS := (s.st.party i).locAnd w ^^ xorPeers i crS
  let shR := pR.locAnd w ^^ xorPeers i crR
  let s' := finishAndState κ w i crS s
  have hst' : s'.st.party i = _ := updParty_self s.st i _
  have hS : PivotStable _ _ _ _ s s' sF sF ω ω := finishShare_pivotStable hI hsub rfl rfl rfl ω
  have hcr0 : i = pivot C hH → ∀ j, realCross0 κ c C (pivot C hH) s' sF ω w j = crR j := by
    rintro rfl j
    simp only [hcrR j, realCross0, hst', ↓reduceIte, Function.update_self, hwc]
    split_ifs with h <;> try rfl
    simp [pairMulShare_mkRealHM_pivot, hS.mulShare0_eq_of_deliv hI h (hdel j h).1,
      hS.mulShare0_eq_of_deliv hI h (hdel j h).2]
  have hcrNe : i ≠ pivot C hH → crS = crR := fun hi0 => funext fun j => by
    simp only [hcrS j, hcrR j]
    split_ifs with h <;> try rfl
    rw [pairMulShare_mkRealHM_nonPivot_nonIn ω hi0 h (mid := .ab) trivial (by simp) (by simp),
      pairMulShare_mkRealHM_nonPivot_nonIn ω hi0 h (mid := .ba) trivial (by simp) (by simp)]
  have hsh0 : i = pivot C hH → realShare0 κ c C (pivot C hH) s' sF ω w = shR := by
    rintro rfl
    simp only [realShare0, hst', hI.pwf0.not_ready_of_not_sc hnsc, Bool.false_eq_true, ↓reduceIte,
      Function.update_self, hwc, shR, pR, mkRealParty, pivot_notMem hH, hS.locAnd0_eq hI hst]
    exact congrArg _ (xorPeers_congr fun j _ => hcr0 rfl j)
  have hshNe : i ≠ pivot C hH → shS = shR := fun hi0 => by
    simp [shS, shR, pR, mkRealParty, hi, hi0, hcrNe hi0]
  refine RealSnap.ext ?_ ?_ ?_
  · exact finishShare_mkRealSt hI ω hi (s' := s') (finishAndCross w crR pR) hS rfl hsh0 hshNe
      (fun hi0 k => (hcr0 hi0 k).trans (ite_eq_left rfl).symm)
      (fun hi0 u hu k => by simp [hi0, hu, pR, mkRealParty, pivot_notMem hH])
      (fun hi0 => funext fun ⟨u, k⟩ => by
        by_cases hu : u = w <;> simp [hu, pR, mkRealParty, hi, hi0, hcrNe hi0])
  · dsimp only [mkRealSnap, mkRealMH]
    rw [liftMH_setOpened, liftMH_commit _ _ _ _ _ _ _ _ _ _ shS shR
        (fun h0 _ _ => by
          simpa only [realMHBit0, decodeMultiSlot_encode (sl := .share) trivial] using hsh0 h0)
        (fun hne _ _ => hshNe hne),
      liftMH_commitCrossAll _ _ _ _ _ _ _ w i crS crR s.mh
        (fun h0 j _ _ _ => by
          simpa only [realMHBit0, decodeMultiSlot_encode (sl := .cross j) trivial] using hcr0 h0 j)
        (fun hne j _ _ _ => congrFun (hcrNe hne) j),
      hS.liftMH_base hI]
    obtain ⟨hall, hxor⟩ := (finishAnd_mh_open_ok hI hi hw hnsc
      (mh := mkRealMH κ c C (pivot C hH) s sF ω) crR shR
      (mkRealMH_meta κ c C (pivot C hH) s sF ω i).1 (mkRealMH_bits_isSome _ _ _ _ _ _ _ i)).2.2.2.2
      (pR.locAnd w) (mkRealMH_locAnd hI ω hi hst hwc) rfl
    exact mhOpenLin_eq hall hxor
  · simp only [mkRealSnap, applyPairPeers_comp]
    refine (hS.mkRealHM_applyPairPeers hI (by dsimp only [s']) fun e rl hri => ?_).symm
    rw [liftEdge_commit_slot _ _ _ _ _ _ _ _ _ _ _ .share trivial (by simp) (by simp) shS shR
        (fun h0 => by
          simp [realPairBit0, decodePairSlot_encode (sl := .share) trivial, hsh0 (hri ▸ h0)])
        (fun hne => hshNe (hri ▸ hne)),
      liftEdge_setOpened,
      liftEdge_commit_slot _ _ _ _ _ _ _ _ _ _ _ .cross trivial (by simp) (by simp)
        (crS (edgeParty e (1 - rl))) (crR (edgeParty e (1 - rl)))
        (fun h0 => by simp [realPairBit0, decodePairSlot_encode (sl := .cross) trivial,
          hcr0 (hri ▸ h0) (edgeParty e (1 - rl))])
        (fun hne => congrFun (hcrNe (hri ▸ hne)) (edgeParty e (1 - rl))),
      hS.liftEdge_base hI e]
    exact congrArg _ (mkRealHM_linCross_ok hI ω hi hw hnsc hri (hdel _ (findPair_edgeParty hri).1)
      (by rw [hcrR _, dite_eq_left (findPair_edgeParty hri).1])).symm

/-- Single-step simulation for `.finishAndShare i w`. -/
theorem step_finishAndShare (hI : Inv κ (cap κ) C hH s sF) (i : Fin n) (w : ℕ) :
    StepOK cap κ C hH (.inr (.inr (.outer (.finishAndShare i w)))) s sF := by
  refine step_finish_of_guard hI (.inr rfl) fun hi hg hw hst hnsc => ?_
  by_cases hand : ∃ w₁ w₂, (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂))
  swap
  · refine step_net_noop hI (rep := .ack) (fun ω => ?_) ?_
    · dsimp only [realNetStep, realFinishAnd, mkRealSnap]
      rw [ite_eq_right hi, finish_guard_mkReal ω hi w, ite_eq_left hg,
        hI.ideal.mkRealParty_wireCmd_of_started hi ω hst]
      cases hwc : (s.st.party i).wireCmd w with
      | none => rfl
      | some op => cases op with
        | input _ => rfl
        | gate g => cases g with
          | and w₁ w₂ => exact (hand ⟨w₁, w₂, hwc⟩).elim
          | _ => rfl
    · dsimp only [simNet, simFinishAnd]
      rw [ite_eq_right hi, ite_eq_left hg]
      split
      exacts [(hand ⟨_, _, ‹_›⟩).elim, by simp [simRun_pure]]
  obtain ⟨w₁, w₂, hwc⟩ := hand
  have hokEq : ∀ ω, (collectPeerCross (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω) i
      (mpGMWMulId κ w .ab) (mpGMWMulId κ w .ba)).1 =
      (collectPeerCross s.hm i (mpGMWMulId κ w .ab) (mpGMWMulId κ w .ba)).1 := fun ω => by
    apply Bool.eq_iff_iff.mpr
    rw [(collectPeerCross_spec _ i _ _).1, (collectPeerCross_spec s.hm i _ _).1]
    simp only [extractMulShare_mkRealHM_isSome]
  cases hc : (collectPeerCross s.hm i (mpGMWMulId κ w .ab) (mpGMWMulId κ w .ba)).1
  · refine step_net_noop hI (rep := .ack) (fun ω => ?_)
      (by simp [simNet, simFinishAnd, hi, hg, hwc, hc, simRun_pure])
    dsimp only [realNetStep, realFinishAnd, mkRealSnap]
    rw [ite_eq_right hi, finish_guard_mkReal ω hi w, ite_eq_left hg,
      hI.ideal.mkRealParty_wireCmd_of_started hi ω hst, hwc]
    dsimp only
    rw [hokEq ω, hc, ite_eq_right Bool.false_ne_true]
  obtain ⟨hdel, hcrS⟩ := collectPeerCross_mul_spec hc
  let crS := (collectPeerCross s.hm i (mpGMWMulId κ w .ab) (mpGMWMulId κ w .ba)).2
  obtain ⟨hsub, hInv', hbud⟩ := finishAnd_inv hI hi hw hst hnsc hwc crS hdel
    (fun j h => by simpa [h] using hcrS j)
  refine step_net_det (rep := .ack) (fun ω => ?_)
    (by simp [simNet, simFinishAnd, hi, hg, hwc, hc, simRun_pure, crS, finishAndState,
      applyPairPeers_comp]) hInv' hbud
  have hcR : (collectPeerCross (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω) i
      (mpGMWMulId κ w .ab) (mpGMWMulId κ w .ba)).1 = true := (hokEq ω).trans hc
  dsimp only [realNetStep, realFinishAnd, mkRealSnap]
  rw [ite_eq_right hi, finish_guard_mkReal ω hi w, ite_eq_left hg,
    hI.ideal.mkRealParty_wireCmd_of_started hi ω hst, hwc]
  dsimp only
  rw [ite_eq_left hcR]
  exact congrArg (fun x => PMF.pure (AuthGMWNetR.ack, x)) (finishAnd_snap hI ω hi hw hst hnsc hwc
    crS _ hdel hcrS (collectPeerCross_mul_spec hcR).2 hsub)

end WireFinish

private example (cap : ℕ → ℕ) (κ w : ℕ) :
    let C : Finset (Fin 2) := {1}
    let hH : (Finset.univ \ C).Nonempty := ⟨0, by decide⟩
    let s := initState 2 κ (cap κ) C
    let sF : AuthGMWState 2 := { cap := cap κ }
    StepOK cap κ C hH (.inr (.inr (.outer (.finishInputShare 0 w)))) s sF ∧
    StepOK cap κ C hH (.inr (.inr (.outer (.finishAndShare 0 w)))) s sF ∧
    StepOK cap κ (∅ : Finset (Fin 1)) ⟨0, by decide⟩
      (.inr (.inr (.outer (.finishInputShare 0 w)))) (initState 1 κ (cap κ) ∅) { cap := cap κ } ∧
    StepOK cap κ (∅ : Finset (Fin 1)) ⟨0, by decide⟩
      (.inr (.inr (.outer (.finishAndShare 0 w)))) (initState 1 κ (cap κ) ∅) { cap := cap κ } := by
  have h2 := Inv.init κ (cap κ) ({1} : Finset (Fin 2)) ⟨0, by decide⟩
  have h1 := Inv.init κ (cap κ) (∅ : Finset (Fin 1)) ⟨0, by decide⟩
  exact ⟨step_finishInputShare h2 0 w, step_finishAndShare h2 0 w,
    step_finishInputShare h1 0 w, step_finishAndShare h1 0 w⟩

end Cslib.Crypto.Protocols.UC.AuthGMWSim

end
