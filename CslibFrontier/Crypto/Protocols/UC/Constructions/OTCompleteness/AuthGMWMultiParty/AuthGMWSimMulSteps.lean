/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimInv
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimSubSteps

/-!
# Pairwise Multiplication Subroutine Step Discharges for `authGMWProtocol`

Discharges `StepOK` for the `fHComMul` multiplication backdoor queries (`computeMul`,
`commitMulOut`, `deliverMul`, `abortMul`, `queryMul`) and assembles `step_sub_pair` covering all
direct pairwise `fHComMul` subroutine queries (`.inr (.inr (.sub e.succ subQ))`), including the
three `computeMul` coupling cases (lazy `.pad 1` absorption on `{h₀, h}`, XOR-shifted `unifBool` on
other both-honest sessions, and deterministic `corruptMulShares` on corrupt-incident edges).

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.step_sub_pair`: pairwise `fHComMul` step discharge.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWSim

section SubPair

variable {n : ℕ} {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
  {hH : (Finset.univ \ C).Nonempty} {s : AuthGMWSimState n} {sF : AuthGMWState n}

/-- On any pivot-requested `MulSpec`, `realPairBit0` at the pivot's input slot equals
`realMulInputBit0`, and `realPeerPairBit` at an honest peer's input slot is the identity. -/
private theorem pivot_mulSpec_inputs {c : ℕ} (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {e : Fin (pairCount n)} {r0 : Fin 2} (hr0 : edgeParty e r0 = pivot C hH)
    {mId : ℕ} {sp : MulSpec} (hreq : ((s.hm e).mulSlots mId).req r0 = some sp) :
    let id0 := if r0 = 0 then sp.idA else sp.idB
    let idk := if r0 = 0 then sp.idB else sp.idA
    realPairBit0 κ c C (pivot C hH) s sF ω e r0 id0 =
      realMulInputBit0 κ c (pivot C hH) s sF ω id0 ∧
    ∀ b, realPeerPairBit κ c (pivot C hH) s sF ω (edgeParty e (1 - r0)) idk b = b := by
  obtain ⟨hib, henc⟩ := decodeMulId_spec κ mId
  rw [← henc, hI.occ.mulReq e r0 (hr0.symm ▸ pivot_notMem hH) _ _ hib, hr0] at hreq
  set w := (decodeMulId κ mId).1
  cases hm : (decodeMulId κ mId).2 with
  | input | pad _ =>
    rw [hm] at hreq
    dsimp only [honMulReq] at hreq
    split_ifs at hreq <;> cases hreq <;> (fin_cases r0 <;> exact ⟨rfl, fun _ => rfl⟩)
  | ab | ba =>
    rw [hm] at hreq
    dsimp only [honMulReq] at hreq
    split_ifs at hreq with hst
    rcases hwc : (s.st.party (pivot C hH)).wireCmd w with _ | (_ | (_ | _ | _ | ⟨w₁, w₂⟩)) <;>
      simp only [hwc, reduceCtorEq, Option.some.injEq] at hreq
    subst hreq
    have h1 := hI.pwf0.startedDeps w _ hst hwc w₁ (by simp [AuthGMWWireOp.deps])
    have h2 := hI.pwf0.startedDeps w _ hst hwc w₂ (by simp [AuthGMWWireOp.deps])
    fin_cases r0 <;>
      simp [mpGMWSpecAB, mpGMWSpecBA, realPairBit0, realMulInputBit0, realPeerPairBit,
        decodePairSlot_encode (sl := .share) trivial, realShare0, h1, h2]
  | sacAY t | sacYA t =>
    rw [hm] at hreq hib
    dsimp only [honMulReq] at hreq
    split_ifs at hreq with hss
    rcases hwc : (s.st.party (pivot C hH)).wireCmd w with _ | (_ | (_ | _ | _ | ⟨w₁, w₂⟩)) <;>
      simp only [hwc, reduceCtorEq, Option.some.injEq] at hreq
    subst hreq
    have hst := (hI.pwf0.sacStartedWF w t hss).1
    have h2 := hI.pwf0.startedDeps w _ hst hwc w₂ (by simp [AuthGMWWireOp.deps])
    fin_cases r0 <;>
      simp [mpGMWSpecSacAY, mpGMWSpecSacYA, realPairBit0, realMulInputBit0, realPeerPairBit,
        decodePairSlot_encode (sl := .share) trivial,
        decodePairSlot_encode (sl := .sacMask t) hib, realShare0, h2]

/-- `realPeerPairBit` on `mulIdOutSlot mid` matches role `1 - r0` of `realMulShares`. -/
private theorem realPeerPairBit_mulOut {c : ℕ} (s' : AuthGMWSimState n) (sF : AuthGMWState n)
    (ω : Coins n κ c) {e : Fin (pairCount n)} {r0 : Fin 2} (hkC : edgeParty e (1 - r0) ∉ C)
    {w : ℕ} {mid : AuthGMWMulId} (hm : mid.inBounds κ) (slot : MulSlot) (uv : Bool × Bool) :
    realPeerPairBit κ c (pivot C hH) s' sF ω (edgeParty e (1 - r0))
        (mpGMWPairSlot κ w (mulIdOutSlot mid)) (roleShare (1 - r0) uv) =
      roleShare (1 - r0)
        (realMulShares κ c C (pivot C hH) s' sF ω e r0 (mpGMWMulId κ w mid) slot uv) := by
  dsimp only [realPeerPairBit, realMulShares]
  rw [decodePairSlot_encode (mulIdOutSlot_inBounds hm), decodeMulId_encode hm]
  simp only [hkC, not_false_eq_true, ↓reduceIte]
  cases mid with
  | input => fin_cases r0 <;> simp [mulIdOutSlot, roleShare]
  | pad r =>
    by_cases hr1 : r = 1
    · subst hr1
      fin_cases r0 <;> simp [mulIdOutSlot, roleShare]
    · simp [mulIdOutSlot, hr1]
  | ab | ba | sacAY _ | sacYA _ => simp [mulIdOutSlot]

/-- Shared `SubMono`, `Inv`, and budget lemma for updating `mulSlots mId` without changing
`hcomAnd`, `req`, or `outCommitted`. -/
private theorem setMul_inv (hI : Inv κ (cap κ) C hH s sF) (e : Fin (pairCount n))
    {mId : ℕ} {sl' : MulSlot}
    (hreq : sl'.req = ((s.hm e).mulSlots mId).req)
    (hocEq0 : sl'.outCommitted = ((s.hm e).mulSlots mId).outCommitted)
    (hshMono : ∀ uv, ((s.hm e).mulSlots mId).shares = some uv → sl'.shares = some uv)
    (hdMono : ∀ r, ((s.hm e).mulSlots mId).delivered r = true → sl'.delivered r = true)
    (hshNew : ∀ uv, sl'.shares = some uv →
      ∃ sp a b, sl'.req 0 = some sp ∧ sl'.req 1 = some sp ∧
        ((s.hm e).hcomAnd.hcom.bank 0).bits sp.idA = some a ∧
        ((s.hm e).hcomAnd.hcom.bank 1).bits sp.idB = some b ∧
        ((edgeParty e 0 ≠ pivot C hH ∧ edgeParty e 1 ≠ pivot C hH) →
          (uv.1 ^^ uv.2) = (a && b)))
    (hdelNew : ∀ r, sl'.delivered r = true →
      ∃ sp uv, sl'.req 0 = some sp ∧ sl'.shares = some uv ∧
        ((s.hm e).hcomAnd.hcom.bank 0).bits sp.idU = some uv.1 ∧
        ((s.hm e).hcomAnd.hcom.bank 1).bits sp.idV = some uv.2) :
    let s' := { s with hm := Function.update s.hm e ((s.hm e).setMul mId sl') }
    SubMono s s' ∧ Inv κ (cap κ) C hH s' sF ∧
      totalBudget κ (cap κ) C (pivot C hH) (s', sF) ≤
        totalBudget κ (cap κ) C (pivot C hH) (s, sF) := by
  let hs' := (s.hm e).setMul mId sl'
  have hslot : ∀ m, hs'.mulSlots m = if m = mId then sl' else (s.hm e).mulSlots m :=
    fun m => Function.update_apply _ _ _ m
  have hreqEq : ∀ m, (hs'.mulSlots m).req = ((s.hm e).mulSlots m).req := fun m => by
    by_cases hm : m = mId <;> simp [hs', HComMulState.setMul, hm, hreq]
  have hocEq : ∀ m, (hs'.mulSlots m).outCommitted = ((s.hm e).mulSlots m).outCommitted :=
    fun m => by by_cases hm : m = mId <;> simp [hs', HComMulState.setMul, hm, hocEq0]
  have hshM : ∀ m uv, ((s.hm e).mulSlots m).shares = some uv →
      (hs'.mulSlots m).shares = some uv := fun m uv h => by
    rw [hslot]
    split_ifs with hm
    exacts [hshMono uv (hm ▸ h), h]
  have hsub := subMono_upd_hm (s := s) e (hs' := hs') (fun _ _ _ h => h)
    (fun m r _ h => by rwa [hreqEq m]) hshM
    (fun m r h => by
      rw [hslot]
      split_ifs with hm
      exacts [hdMono r (hm ▸ h), h])
  obtain ⟨hcor, hcap, hcd, hop, hsh, hocs, hoc, hdel⟩ := (hmSound_iff_edge.mp hI.hm) e
  have hE' : HMEdgeSound κ (cap κ) C (pivot C hH) e hs' :=
    ⟨hcor, hcap, hcd, hop,
     fun m uv' huv' => by
       rw [hslot] at huv' ⊢
       split_ifs at huv' ⊢ with hm
       exacts [hshNew uv' huv', hsh m uv' huv'],
     fun m r ho => by
       obtain ⟨uv0, huv0⟩ := Option.isSome_iff_exists.mp (hocs m r (hocEq m ▸ ho))
       simp [hshM m uv0 huv0],
     fun m r ho sp' uv' hq' huv' => by
       rw [hocEq m] at ho
       rw [hreqEq m] at hq'
       obtain ⟨uv0, huv0⟩ := Option.isSome_iff_exists.mp (hocs m r ho)
       obtain rfl := Option.some.inj (huv'.symm.trans (hshM m uv0 huv0))
       exact hoc m r ho sp' _ hq' huv0,
     fun m r hd => by
       rw [hslot] at hd ⊢
       split_ifs at hd ⊢ with hm
       exacts [hdelNew r hd, hdel m r hd]⟩
  obtain ⟨hInv', hbud⟩ := inv_of_upd_hm hI e hE' hsub
    (fun _ _ _ _ h => h) (fun _ _ => rfl)
    (fun r hr w sl hsl => by
      change (((s.hm e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl)).isSome = _
      rw [hI.occ.pairOcc e r hr w sl hsl]
      cases sl <;> simp [honPairOcc, hocEq])
    (fun _ _ _ _ _ _ _ _ => rfl)
    (fun r _ m => congrFun (hreqEq m) r)
    (fun _ _ => rfl)
  exact ⟨hsub, hInv', hbud⟩

/-- `Inv` and `SubMono` helper for setting `shares := some uv` on an uncomputed `mulSlots mId`. -/
private theorem computeMul_inv (hI : Inv κ (cap κ) C hH s sF) (e : Fin (pairCount n))
    {mId : ℕ} {sp : MulSpec} {a b : Bool} (uv : Bool × Bool)
    (hnone : ((s.hm e).mulSlots mId).shares = none)
    (hq0 : ((s.hm e).mulSlots mId).req 0 = some sp)
    (hq1 : ((s.hm e).mulSlots mId).req 1 = some sp)
    (ha : ((s.hm e).hcomAnd.hcom.bank 0).bits sp.idA = some a)
    (hb : ((s.hm e).hcomAnd.hcom.bank 1).bits sp.idB = some b)
    (hxor : (edgeParty e 0 ≠ pivot C hH ∧ edgeParty e 1 ≠ pivot C hH) → (uv.1 ^^ uv.2) = (a && b)) :
    let hs' := (s.hm e).setMul mId { (s.hm e).mulSlots mId with shares := some uv }
    let s' := { s with hm := Function.update s.hm e hs' }
    SubMono s s' ∧ Inv κ (cap κ) C hH s' sF ∧
      totalBudget κ (cap κ) C (pivot C hH) (s', sF) ≤
        totalBudget κ (cap κ) C (pivot C hH) (s, sF) :=
  setMul_inv hI e rfl rfl
    (fun _ h => by simp [hnone] at h)
    (fun _ h => h)
    (fun uv' h => by
      cases Option.some.inj h
      exact ⟨sp, a, b, hq0, hq1, ha, hb, hxor⟩)
    (fun r hd => by
      obtain ⟨_, _, _, huv0, _⟩ := hI.hm.delivSound e mId r hd
      simp [hnone] at huv0)

private theorem mkRealHMEdge_shares_eq_none {c : ℕ} (ω : Coins n κ c) (e : Fin (pairCount n))
    {mId : ℕ} (hnone : ((s.hm e).mulSlots mId).shares = none) :
    ((mkRealHMEdge κ c C (pivot C hH) s sF ω e).mulSlots mId).shares = none :=
  Option.not_isSome_iff_eq_none.mp <| by
    rw [((mkRealHMEdge_meta κ c C (pivot C hH) s sF ω e).2.2.2.2 mId).2.1, hnone]
    simp

/-- Shared no-op discharge for a multiplication backdoor query that both the simulated and the
reconstructed real edge acknowledge without a state change. -/
private theorem step_pair_mul_noop (hI : Inv κ (cap κ) C hH s sF) (e : Fin (pairCount n))
    (q : HComMulBackdoor) (hsim : simPairBackdoor κ C e q (s.hm e) = pure (.ack, s.hm e))
    (hreal : ∀ ω, (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e).stepBackdoor q =
      pure (.ack, mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e)) :
    StepOK cap κ C hH (.inr (.inr (.sub e.succ (.inr q)))) s sF :=
  step_pair_noop hI e _ (.inr .ack) (by simp [simPairRouted, hsim, ProbComp.eval_pure])
    (fun ω => by simp [realPairRouted, hreal ω, ProbComp.eval_pure])

private theorem realMulInputBit0_upd_hm {c : ℕ} (hm' : PairMap n) (ω : Coins n κ c) (id : ℕ) :
    realMulInputBit0 κ c (pivot C hH) { s with hm := hm' } sF ω id =
      realMulInputBit0 κ c (pivot C hH) s sF ω id := rfl

private theorem mkRealHMEdge_setShares' {c : ℕ} (hI : Inv κ c C hH s sF) (e : Fin (pairCount n))
    {mId : ℕ} {uvSim uvReal : Bool × Bool} {ω ω' : Coins n κ c}
    (hnone : ((s.hm e).mulSlots mId).shares = none)
    (hS : PivotStable κ c C (pivot C hH) s
      { s with
        hm := Function.update s.hm e
          ((s.hm e).setMul mId { (s.hm e).mulSlots mId with shares := some uvSim }) } sF sF ω ω')
    (hval : ∀ r0, pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) = some r0 →
      realMulShares κ c C (pivot C hH)
        { s with
          hm := Function.update s.hm e
            ((s.hm e).setMul mId { (s.hm e).mulSlots mId with shares := some uvSim }) }
        sF ω' e r0 mId { (s.hm e).mulSlots mId with shares := some uvSim } uvSim = uvReal)
    (hvalNone : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) = none →
      uvSim = uvReal) :
    let hs' := (s.hm e).setMul mId { (s.hm e).mulSlots mId with shares := some uvSim }
    let rhs := mkRealHMEdge κ c C (pivot C hH) s sF ω e
    mkRealHMEdge κ c C (pivot C hH) { s with hm := Function.update s.hm e hs' } sF ω' e =
      rhs.setMul mId { rhs.mulSlots mId with shares := some uvReal } := by
  cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) with
  | none => simp [mkRealHMEdge, liftEdge, hpi, hvalNone hpi]
  | some r0 =>
    refine hS.mkRealHMEdge_of_bank_mul hI hpi
      (by simp [HComMulState.setMul, mkRealHMEdge, liftEdge, hpi])
      (by simp [HComMulState.setMul, mkRealHMEdge, liftEdge, hpi])
      (fun r => by
        obtain ⟨_, _, _, hbm, _⟩ := mkRealHMEdge_meta κ c C (pivot C hH) s sF ω e
        obtain ⟨a, b, c', d, f, _⟩ := hbm r
        simp [HComMulState.setMul, a, b, c', d, f])
      (fun id => by
        simp only [Function.update_self, HComMulState.setMul]
        exact hS.map_pairBit0_eq hI hpi id)
      (fun id => by
        simp only [Function.update_self, HComMulState.setMul]
        exact hS.map_peerPairBit_eq hI hpi id)
      (fun m => by
        by_cases hm : m = mId <;>
          simp [HComMulState.setMul, hm, mkRealHMEdge, liftEdge, hpi])
      (fun m hse => by
        by_cases hm : m = mId
        · subst hm
          simp [HComMulState.setMul, hnone] at hse
        · simp [HComMulState.setMul, Function.update_of_ne hm])
      (fun m hne => by
        have hm : m = mId := by
          by_contra h
          exact hne (by simp [HComMulState.setMul, Function.update_of_ne h])
        subst hm
        have hv := hval r0 hpi
        simp only [HComMulState.setMul] at hv
        simp [HComMulState.setMul, hv])

/-- Real-world input bits of a mutually requested `computeMul` session. -/
private theorem computeMul_real_inputs (hI : Inv κ (cap κ) C hH s sF) (e : Fin (pairCount n))
    {mId : ℕ} {sp : MulSpec} {a b : Bool}
    (hq0 : ((s.hm e).mulSlots mId).req 0 = some sp)
    (hq1 : ((s.hm e).mulSlots mId).req 1 = some sp)
    (ha : ((s.hm e).hcomAnd.hcom.bank 0).bits sp.idA = some a)
    (hb : ((s.hm e).hcomAnd.hcom.bank 1).bits sp.idB = some b) (ω : Coins n κ (cap κ)) :
    let rhs := mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e
    ∃ aR bR, (rhs.hcomAnd.hcom.bank 0).bits sp.idA = some aR ∧
      (rhs.hcomAnd.hcom.bank 1).bits sp.idB = some bR ∧
      (∀ r0, pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) = some r0 →
        (if r0 = 0 then aR else bR) =
          realMulInputBit0 κ (cap κ) (pivot C hH) s sF ω (if r0 = 0 then sp.idA else sp.idB) ∧
        (if r0 = 0 then bR else aR) = (if r0 = 0 then b else a)) ∧
      (pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) = none → aR = a ∧ bR = b) := by
  dsimp only [mkRealHMEdge, liftEdge]
  cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) with
  | none => exact ⟨a, b, ha, hb, (fun _ h => by cases h), fun _ => ⟨rfl, rfl⟩⟩
  | some r0 =>
    have hr0 : edgeParty e r0 = pivot C hH := pairEmb_of_pairIndex_eq_some hpi
    have hreq : ((s.hm e).mulSlots mId).req r0 = some sp := by fin_cases r0 <;> assumption
    obtain ⟨hin0, hink⟩ := pivot_mulSpec_inputs hI ω hr0 hreq
    fin_cases r0
    · refine ⟨realMulInputBit0 κ (cap κ) (pivot C hH) s sF ω sp.idA, b,
        by simpa [ha] using hin0, ?_, fun r h => ?_, fun h => by cases h⟩
      · have hink' : realPeerPairBit κ (cap κ) (pivot C hH) s sF ω (pair1 e) sp.idB b = b := hink b
        by_cases hkC : pair1 e ∈ C <;> simp [hkC, hb, hink']
      · cases h
        exact ⟨rfl, rfl⟩
    · refine ⟨a, realMulInputBit0 κ (cap κ) (pivot C hH) s sF ω sp.idB, ?_,
        by simpa [hb] using hin0, fun r h => ?_, fun h => by cases h⟩
      · have hink' : realPeerPairBit κ (cap κ) (pivot C hH) s sF ω (pair0 e) sp.idA a = a := hink a
        by_cases hkC : pair0 e ∈ C <;> simp [hkC, ha, hink']
      · cases h
        exact ⟨rfl, rfl⟩

/-- Evaluation law for `realPairRouted` on an active both-honest `computeMul` query. -/
private theorem realPairRouted_computeMul_honest (_ : Inv κ (cap κ) C hH s sF)
    (e : Fin (pairCount n)) {mId : ℕ} (cs : Bool) {sp : MulSpec}
    (hlt : mId < (s.hm e).cap) (hnone : ((s.hm e).mulSlots mId).shares = none)
    (hcan : (s.hm e).canComputeMul ((s.hm e).mulSlots mId) = true)
    (hq0 : ((s.hm e).mulSlots mId).req 0 = some sp)
    (hq1 : ((s.hm e).mulSlots mId).req 1 = some sp)
    (hcorE : (s.hm e).corrupt = ∅) (ω : Coins n κ (cap κ)) {aR bR : Bool}
    (haR : ((mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e).hcomAnd.hcom.bank 0).bits sp.idA =
      some aR)
    (hbR : ((mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e).hcomAnd.hcom.bank 1).bits sp.idB =
      some bR) :
    let rhs := mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e
    (realPairRouted C e (.inr (.computeMul mId cs)) rhs).eval = unifBool.eval.map fun u =>
      (.inr .ack,
        rhs.setMul mId { rhs.mulSlots mId with shares := some (u, u ^^ (aR && bR)) }) := by
  obtain ⟨hcorR, hcapR, _, _, hmulR⟩ := mkRealHMEdge_meta κ (cap κ) C (pivot C hH) s sF ω e
  have hnoneR := mkRealHMEdge_shares_eq_none (hH := hH) (sF := sF) ω e hnone
  have hcanR : (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e).canComputeMul
      ((mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e).mulSlots mId) = true := by
    simpa only [HComMulState.canComputeMul, hcorR, (hmulR mId).2.2.2.2] using hcan
  simp only [realPairRouted, HComMulState.stepBackdoor, hcapR, hlt, hnoneR, Option.isNone_none,
    (hmulR mId).1, hcanR, Bool.and_self, hq0, hq1, haR, hbR, hcorR, hcorE,
    ↓reduceIte, bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

/-- Active `computeMul` branch (both-honest `.pad 1` lazy absorption on `{h₀, h}`). -/
private theorem step_computeMul_pad1 (hI : Inv κ (cap κ) C hH s sF) (e : Fin (pairCount n))
    {mId : ℕ} (cs : Bool) {sp : MulSpec} {a b : Bool}
    (hlt : mId < (s.hm e).cap) (hnone : ((s.hm e).mulSlots mId).shares = none)
    (hcan : (s.hm e).canComputeMul ((s.hm e).mulSlots mId) = true)
    (hq0 : ((s.hm e).mulSlots mId).req 0 = some sp)
    (hq1 : ((s.hm e).mulSlots mId).req 1 = some sp)
    (ha : ((s.hm e).hcomAnd.hcom.bank 0).bits sp.idA = some a)
    (hb : ((s.hm e).hcomAnd.hcom.bank 1).bits sp.idB = some b)
    (hcorE : (s.hm e).corrupt = ∅)
    (hpiv : isPivot C (pair0 e) = true) (hpad1 : isPad1MulId κ mId = true) :
    StepOK cap κ C hH (.inr (.inr (.sub e.succ (.inr (.computeMul mId cs))))) s sF := by
  let h₀ := pivot C hH
  have hp0 : pair0 e = h₀ := (isPivot_eq_true_iff hH _).mp hpiv
  have hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) h₀ = some 0 :=
    hp0 ▸ pairIndex_p0 (pair0 e) (pair1 e) (pair0_ne_pair1 e)
  have hp1H : pair1 e ∉ C := ((edgeCorrupt_eq_empty_iff C e).mp (hI.hm.corrupt e ▸ hcorE)).2
  have hd2 : (decodeMulId κ mId).2 = .pad 1 := (isPad1MulId_eq_true_iff κ mId).mp hpad1
  set w := (decodeMulId κ mId).1
  have henc : mpGMWMulId κ w (.pad 1) = mId := by simpa [w, hd2] using (decodeMulId_spec κ mId).2
  have hq := hq0
  rw [← henc, hI.occ.mulReq e 0 (by simpa [hp0] using pivot_notMem hH) w (.pad 1) trivial] at hq
  simp only [edgeParty_zero, edgeParty_one, hp0, honMulReq, one_ne_zero, ↓reduceIte,
    sub_zero] at hq
  split_ifs at hq with hos1
  cases hq
  have hw : w < cap κ := hI.pwf0.startedLt w (hI.pwf0.shareComStarted w
    (hI.pwf0.readyShareCom w (hI.pwf0.openStartedWF w _ hos1)))
  have hne01 : h₀ ≠ pair1 e := hp0 ▸ pair0_ne_pair1 e
  have hfp01 : findPair h₀ (pair1 e) hne01 = e := by simpa [hp0] using findPair_pair0_pair1 e
  have hnotSent : (s.st.party h₀).openSent (w, pair1 e) = false := Bool.eq_false_iff.mpr fun h => by
    have hd := hI.occ.openSentDeliv h₀ (pivot_notMem hH) w (pair1 e) hne01 h
    rw [hfp01, (pairRoleOf_pivot_honest hH hp1H hne01.symm).2, henc] at hd
    obtain ⟨_, _, _, huv, _⟩ := hI.hm.delivSound _ _ _ hd
    simp [hnone] at huv
  let hs' := (s.hm e).setMul mId { (s.hm e).mulSlots mId with shares := some (false, false) }
  let s' := { s with hm := Function.update s.hm e hs' }
  obtain ⟨hsub, hInv', hbud⟩ := computeMul_inv hI e (false, false) hnone hq0 hq1 ha hb
    (fun h => absurd (by simpa using hp0) h.1)
  let key : CoinKey n κ (cap κ) := .openPad ⟨w, hw⟩ (pair1 e)
  refine step_absorb (s' := s') (rep := (.inr (.inr ⟨e.succ, .inr .ack⟩) : AuthGMWRealR n))
    key (fun ω => ?_) ?_ hInv' hbud
  · refine (closeEval_real_subNet_pair cap κ C e (.inr (.computeMul mId cs)) _).trans ?_
    obtain ⟨aR, bR, haR, hbR, hsome, _⟩ := computeMul_real_inputs hI e hq0 hq1 ha hb ω
    have ha0 : aR = false := by simpa [mpGMWSpecPad, realMulInputBit0] using (hsome 0 hpi).1
    dsimp only [mkRealSnap]
    rw [realPairRouted_computeMul_honest hI e cs hlt hnone hcan hq0 hq1 hcorE ω haR hbR,
      PMF.map_comp]
    refine congrArg (PMF.map · unifBool.eval) (funext fun u => ?_)
    have hS : PivotStable κ (cap κ) C h₀ s s' sF sF ω (Function.update ω key u) :=
      { PivotStable.of_same_pivot hI hsub rfl rfl rfl rfl (fun _ _ h => h)
          (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) ω with
        sacMaskEq := fun w' t' _ => by simp [realSacMask0, realReadyShare0, s', key]
        padEq := fun w' h' _ _ _ => by
          dsimp only [realPad0, s']
          split_ifs with hos' hw' <;> first | rfl |
            simp [Function.update_of_ne (show CoinKey.openPad (n := n) (κ := κ) ⟨w', hw'⟩ h' ≠ key
              from fun hk => by simp_all [key, CoinKey.openPad.injEq])]
        sacCoinEq := fun w' t' _ => by simp [realSacCoin0, s', key]
        syncMaskMatch := fun sk _ hloc => by simp [realSyncMask0, s', hloc, key] }
    have hedge := mkRealHMEdge_setShares' hI e (uvSim := (false, false)) (uvReal := (u, u)) hnone hS
      (fun r0 hpi' => by
        cases Option.some.inj (hpi'.symm.trans hpi)
        dsimp only [h₀, w] at hnotSent
        simp [realMulShares, hd2, hp1H, realPad0, hnotSent, hw, key, w])
      (fun h => nomatch h.symm.trans hpi)
    simp only [ha0, Bool.false_and, Bool.xor_false]
    exact Prod.ext rfl (congrArg (packReal cap κ C) (mkRealSnap_upd_hm hI e hS hedge))
  · refine (closeEval_ideal_subNet_pair cap κ C e _ s sF).trans ?_
    simp [simPairRouted, simPairBackdoor, hlt, hnone, hcan, hq0, hq1, ha, hb, hcorE, hpiv, hpad1,
      ProbComp.eval_pure, PMF.pure_map, s', hs']
    rfl

/-- Active `computeMul` branch for both-honest non-`(pivot, pad 1)` sessions. -/
private theorem step_computeMul_honest (hI : Inv κ (cap κ) C hH s sF) (e : Fin (pairCount n))
    {mId : ℕ} (cs : Bool) {sp : MulSpec} {a b : Bool}
    (hlt : mId < (s.hm e).cap) (hnone : ((s.hm e).mulSlots mId).shares = none)
    (hcan : (s.hm e).canComputeMul ((s.hm e).mulSlots mId) = true)
    (hq0 : ((s.hm e).mulSlots mId).req 0 = some sp)
    (hq1 : ((s.hm e).mulSlots mId).req 1 = some sp)
    (ha : ((s.hm e).hcomAnd.hcom.bank 0).bits sp.idA = some a)
    (hb : ((s.hm e).hcomAnd.hcom.bank 1).bits sp.idB = some b)
    (hcorE : (s.hm e).corrupt = ∅)
    (hnp : (isPivot C (pair0 e) && isPad1MulId κ mId) = false) :
    StepOK cap κ C hH (.inr (.inr (.sub e.succ (.inr (.computeMul mId cs))))) s sF := by
  let mkS : Bool → AuthGMWSimState n := fun v =>
    { s with
      hm := Function.update s.hm e
        ((s.hm e).setMul mId { (s.hm e).mulSlots mId with shares := some (v ^^ (a && b), v) }) }
  have hinv := fun v => computeMul_inv hI e (v ^^ (a && b), v) hnone hq0 hq1 ha hb
    (fun _ => by cases v <;> cases (a && b) <;> rfl)
  let shift : Coins n κ (cap κ) → Bool := fun ω =>
    match pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) with
    | none => a && b
    | some _ =>
      if (decodeMulId κ mId).2 = .input then inShift s sF (decodeMulId κ mId).1 (pair1 e)
      else realMulInputBit0 κ (cap κ) (pivot C hH) s sF ω sp.idA && b
  refine step_unif_xor (rep := fun _ => (Sum.inr (Sum.inr ⟨e.succ, .inr .ack⟩) : AuthGMWRealR n))
    (s' := mkS) shift (fun ω => ?_) ?_ (fun v => (hinv v).2.1) (fun v => (hinv v).2.2)
  · refine (closeEval_real_subNet_pair cap κ C e (.inr (.computeMul mId cs)) _).trans ?_
    obtain ⟨aR, bR, haR, hbR, hsome, hnoneP⟩ := computeMul_real_inputs hI e hq0 hq1 ha hb ω
    dsimp only [mkRealSnap]
    rw [realPairRouted_computeMul_honest hI e cs hlt hnone hcan hq0 hq1 hcorE ω haR hbR,
      PMF.map_comp]
    refine congrArg (PMF.map · unifBool.eval) (funext fun u => ?_)
    let v := u ^^ shift ω
    have hS := PivotStable.of_same_pivot hI (hinv v).1 rfl rfl rfl rfl (fun _ _ h => h)
      (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) ω
    have hedge := mkRealHMEdge_setShares' hI e
      (uvSim := (v ^^ (a && b), v)) (uvReal := (u, u ^^ (aR && bR))) hnone hS
      (fun r0 hpi => by
        have hr0 : edgeParty e r0 = pivot C hH := pairEmb_of_pairIndex_eq_some hpi
        obtain ⟨hp0H, hp1H⟩ := (edgeCorrupt_eq_empty_iff C e).mp (hI.hm.corrupt e ▸ hcorE)
        obtain rfl : r0 = 0 := pivot_role_eq_zero hH hr0 (by fin_cases r0 <;> simpa)
        obtain ⟨haE, hbE⟩ := hsome 0 hpi
        simp only [↓reduceIte] at haE hbE
        simp only [realMulShares, v, shift, hpi, sub_zero, edgeParty_one, hp1H, not_false_eq_true,
          ↓reduceIte, roleShare, one_ne_zero, hq0, Function.update_self, HComMulState.setMul, hb,
          Option.getD_some, mkRolePair]
        cases hd : (decodeMulId κ mId).2 with
        | input =>
          have ha0 : aR = false := by
            have hq := hq0
            rw [← (decodeMulId_spec κ mId).2, hd,
              hI.occ.mulReq e 0 (by simpa using hp0H) _ .input trivial] at hq
            dsimp only [honMulReq] at hq
            split_ifs at hq
            cases hq
            simpa [mpGMWSpecIn, realMulInputBit0] using haE
          simp [ha0, inShift]
        | pad r =>
          have hr1 : r ≠ 1 := fun h => by
            simp [(isPivot_eq_true_iff hH _).mpr (by simpa using hr0),
              (isPad1MulId_eq_true_iff κ mId).mpr (hd ▸ h ▸ rfl)] at hnp
          simp [hr1, realMulInputBit0_upd_hm, ← haE, ← hbE]
        | ab | ba | sacAY _ | sacYA _ =>
          simp [realMulInputBit0_upd_hm, ← haE, ← hbE])
      (fun hpi => by
        obtain ⟨rfl, rfl⟩ := hnoneP hpi
        simp [v, shift, hpi])
    exact Prod.ext rfl (congrArg (packReal cap κ C) (mkRealSnap_upd_hm hI e hS hedge))
  · refine (closeEval_ideal_subNet_pair cap κ C e _ s sF).trans ?_
    simp [simPairRouted, simPairBackdoor, hlt, hnone, hcan, hq0, hq1, ha, hb, hcorE, hnp,
      PMF.map, Function.comp_def, mkS]
    rfl

/-- Active `computeMul` branch for corrupt-incident pairwise sessions. -/
private theorem step_computeMul_corrupt (hI : Inv κ (cap κ) C hH s sF) (e : Fin (pairCount n))
    {mId : ℕ} (cs : Bool) {sp : MulSpec} {a b : Bool}
    (hlt : mId < (s.hm e).cap) (hnone : ((s.hm e).mulSlots mId).shares = none)
    (hcan : (s.hm e).canComputeMul ((s.hm e).mulSlots mId) = true)
    (hq0 : ((s.hm e).mulSlots mId).req 0 = some sp)
    (hq1 : ((s.hm e).mulSlots mId).req 1 = some sp)
    (ha : ((s.hm e).hcomAnd.hcom.bank 0).bits sp.idA = some a)
    (hb : ((s.hm e).hcomAnd.hcom.bank 1).bits sp.idB = some b)
    (hcorE : (s.hm e).corrupt ≠ ∅) :
    StepOK cap κ C hH (.inr (.inr (.sub e.succ (.inr (.computeMul mId cs))))) s sF := by
  let uv := (s.hm e).corruptMulShares a b cs
  let hs' := (s.hm e).setMul mId { (s.hm e).mulSlots mId with shares := some uv }
  obtain ⟨hsub, hInv', hbud⟩ := computeMul_inv hI e uv hnone hq0 hq1 ha hb (fun _ => by
    dsimp only [uv, HComMulState.corruptMulShares]
    split_ifs <;> cases cs <;> cases (a && b) <;> rfl)
  refine step_pair_det hI e _ (.inr .ack) hs'
    (by simp only [simPairRouted, simPairBackdoor, hlt, hnone, Option.isNone_none, hcan,
      Bool.and_self, hq0, hq1, ha, hb, hcorE, ↓reduceIte, pure_bind, hs', uv])
    (fun ω => ?_) hsub hInv' hbud
  obtain ⟨hcorR, hcapR, _, _, hmulR⟩ := mkRealHMEdge_meta κ (cap κ) C (pivot C hH) s sF ω e
  obtain ⟨aR, bR, haR, hbR, hsome, hnoneP⟩ := computeMul_real_inputs hI e hq0 hq1 ha hb ω
  have hnoneR := mkRealHMEdge_shares_eq_none (hH := hH) (sF := sF) ω e hnone
  have hS := PivotStable.of_same_pivot hI hsub rfl rfl rfl rfl (fun _ _ h => h)
    (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) ω
  have hedge := mkRealHMEdge_setShares' hI e (uvSim := uv)
    (uvReal := (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e).corruptMulShares aR bR cs) hnone hS
    (fun r0 hpi => by
      have hr0 : edgeParty e r0 = pivot C hH := pairEmb_of_pairIndex_eq_some hpi
      have hr0H : r0 ∉ (s.hm e).corrupt := by
        rw [hI.hm.corrupt e, mem_edgeCorrupt, hr0]
        exact pivot_notMem hH
      have hkC : edgeParty e (1 - r0) ∈ C := by
        by_contra h
        apply hcorE
        rw [hI.hm.corrupt e, edgeCorrupt_eq_empty_iff]
        fin_cases r0
        · exact ⟨(edgeParty_zero e ▸ hr0).symm ▸ pivot_notMem hH, by simpa using h⟩
        · exact ⟨by simpa using h, (edgeParty_one e ▸ hr0).symm ▸ pivot_notMem hH⟩
      have hkCor : 1 - r0 ∈ (s.hm e).corrupt := by
        rwa [hI.hm.corrupt e, mem_edgeCorrupt]
      obtain ⟨h0E, hkE⟩ := hsome r0 hpi
      dsimp only [realMulShares, HComMulState.corruptMulShares, uv]
      rw [hcorR]
      fin_cases r0
      · have hkC' : pair1 e ∈ C := hkC
        have hr0H' : (0 : Fin 2) ∉ (s.hm e).corrupt := hr0H
        have h0' : aR = realMulInputBit0 κ (cap κ) (pivot C hH) s sF ω sp.idA := h0E
        have hk' : bR = b := hkE
        simp [hkC', hr0H', hq0, hb, HComMulState.setMul, roleShare, mkRolePair,
          realMulInputBit0_upd_hm, ← h0', ← hk']
      · have hkC' : pair0 e ∈ C := hkC
        have hkCor' : (0 : Fin 2) ∈ (s.hm e).corrupt := hkCor
        have h0' : bR = realMulInputBit0 κ (cap κ) (pivot C hH) s sF ω sp.idB := h0E
        have hk' : aR = a := hkE
        simp [hkC', hkCor', hq1, ha, HComMulState.setMul, roleShare, mkRolePair,
          realMulInputBit0_upd_hm, ← h0', ← hk', Bool.and_comm])
    (fun hpi => by
      obtain ⟨rfl, rfl⟩ := hnoneP hpi
      simp [uv, HComMulState.corruptMulShares, hcorR])
  dsimp only [hs'] at *
  have hcanR : (mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e).canComputeMul
      ((mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e).mulSlots mId) = true := by
    simpa only [HComMulState.canComputeMul, hcorR, (hmulR mId).2.2.2.2] using hcan
  rw [hedge]
  simp only [realPairRouted, HComMulState.stepBackdoor, hcapR, hlt, hnoneR, Option.isNone_none,
    (hmulR mId).1, hcanR, Bool.and_self, hq0, hq1, haR, hbR, hcorR, hcorE,
    ↓reduceIte, pure_bind, ProbComp.eval_pure]

/-- An inactive `computeMul` query (out of range, already computed, aborted, or without matching
requests and input bits) is acknowledged without a state change by both edge handlers. -/
private theorem computeMul_inactive {e : Fin (pairCount n)} (hs : HComMulState) (mId : ℕ)
    (cs : Bool)
    (h : ∀ sp a b, mId < hs.cap → (hs.mulSlots mId).shares = none →
      hs.canComputeMul (hs.mulSlots mId) = true →
      (hs.mulSlots mId).req 0 = some sp → (hs.mulSlots mId).req 1 = some sp →
      (hs.hcomAnd.hcom.bank 0).bits sp.idA = some a →
      (hs.hcomAnd.hcom.bank 1).bits sp.idB ≠ some b) :
    hs.stepBackdoor (.computeMul mId cs) = pure (.ack, hs) ∧
      simPairBackdoor κ C e (.computeMul mId cs) hs = pure (.ack, hs) := by
  dsimp only [HComMulState.stepBackdoor, simPairBackdoor]
  by_cases hlt : mId < hs.cap
  · cases hsh : (hs.mulSlots mId).shares with
    | some _ => simp [hlt]
    | none =>
      by_cases hcan : hs.canComputeMul (hs.mulSlots mId) = true
      · cases hq0 : (hs.mulSlots mId).req 0 with
        | none => simp [hlt, hcan]
        | some sp =>
          cases hq1 : (hs.mulSlots mId).req 1 with
          | none => simp [hlt, hcan]
          | some sp1 =>
            by_cases hsp : sp = sp1
            · subst hsp
              cases ha : (hs.hcomAnd.hcom.bank 0).bits sp.idA with
              | none => simp [hlt, hcan, ha]
              | some a =>
                cases hb : (hs.hcomAnd.hcom.bank 1).bits sp.idB with
                | none => simp [hlt, hcan, ha, hb]
                | some b => exact absurd hb (h sp a b hlt hsh hcan hq0 hq1 ha)
            · simp [hlt, hcan, hsp]
      · simp [hlt, hcan]
  · simp [hlt]

/-- `computeMul` step on pairwise session `e`. -/
private theorem step_sub_pair_computeMul (hI : Inv κ (cap κ) C hH s sF) (e : Fin (pairCount n))
    (mId : ℕ) (cs : Bool) :
    StepOK cap κ C hH (.inr (.inr (.sub e.succ (.inr (.computeMul mId cs))))) s sF := by
  by_cases hact : ∃ sp a b, mId < (s.hm e).cap ∧ ((s.hm e).mulSlots mId).shares = none ∧
      (s.hm e).canComputeMul ((s.hm e).mulSlots mId) = true ∧
      ((s.hm e).mulSlots mId).req 0 = some sp ∧ ((s.hm e).mulSlots mId).req 1 = some sp ∧
      ((s.hm e).hcomAnd.hcom.bank 0).bits sp.idA = some a ∧
      ((s.hm e).hcomAnd.hcom.bank 1).bits sp.idB = some b
  · obtain ⟨sp, a, b, hlt, hsh, hcan, hq0, hq1, ha, hb⟩ := hact
    by_cases hcorE : (s.hm e).corrupt = ∅
    · cases hpad : isPivot C (pair0 e) && isPad1MulId κ mId
      · exact step_computeMul_honest hI e cs hlt hsh hcan hq0 hq1 ha hb hcorE hpad
      · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hpad
        exact step_computeMul_pad1 hI e cs hlt hsh hcan hq0 hq1 ha hb hcorE h1 h2
    · exact step_computeMul_corrupt hI e cs hlt hsh hcan hq0 hq1 ha hb hcorE
  · refine step_pair_mul_noop hI e _ (computeMul_inactive _ mId cs
      fun sp a b hlt hsh hcan hq0 hq1 ha hb => hact ⟨sp, a, b, hlt, hsh, hcan, hq0, hq1, ha, hb⟩).2
      fun ω => ?_
    obtain ⟨hcor, hcap, _, hbm, hmul⟩ := mkRealHMEdge_meta κ (cap κ) C (pivot C hH) s sF ω e
    refine (computeMul_inactive (κ := κ) (C := C) (e := e) _ mId cs
      fun sp _ _ hlt hsh hcan hq0 hq1 ha hb => ?_).1
    obtain ⟨a, ha'⟩ := Option.isSome_iff_exists.mp
      (((hbm 0).2.2.2.2.2 sp.idA).symm.trans (Option.isSome_iff_exists.mpr ⟨_, ha⟩))
    obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp
      (((hbm 1).2.2.2.2.2 sp.idB).symm.trans (Option.isSome_iff_exists.mpr ⟨_, hb⟩))
    exact hact ⟨sp, a, b, hcap ▸ hlt, Option.not_isSome_iff_eq_none.mp (by
      simp [← (hmul mId).2.1, hsh]),
      by simpa only [HComMulState.canComputeMul, hcor, (hmul mId).2.2.2.2] using hcan,
      (hmul mId).1 ▸ hq0, (hmul mId).1 ▸ hq1, ha', hb'⟩

/-- Honest output-slot characterization for any computed multiplication session `mId`. -/
private theorem hon_mul_idOut {c : ℕ} (hI : Inv κ c C hH s sF) {e : Fin (pairCount n)}
    {mId : ℕ} {sp : MulSpec} {uv : Bool × Bool} {r : Fin 2}
    (hr : edgeParty e r ∉ C)
    (hq0 : ((s.hm e).mulSlots mId).req 0 = some sp)
    (huv : ((s.hm e).mulSlots mId).shares = some uv) :
    (if r = 0 then sp.idU else sp.idV) =
      mpGMWPairSlot κ (decodeMulId κ mId).1 (mulIdOutSlot (decodeMulId κ mId).2) := by
  obtain ⟨sp', _, _, h0, h1, _, _, _⟩ := hI.hm.sharesSound e mId uv huv
  have hspeq : sp' = sp := Option.some.inj (h0.symm.trans hq0)
  subst hspeq
  have hqr : ((s.hm e).mulSlots mId).req r = some sp' := by fin_cases r <;> assumption
  obtain ⟨hib, henc⟩ := decodeMulId_spec κ mId
  rw [← henc, hI.occ.mulReq e r hr _ _ hib] at hqr
  obtain ⟨hU, hV⟩ := honMulReq_outSlot hqr
  split_ifs <;> assumption

/-- The active `commitMulOut` update leaves every other bank bit unchanged. -/
private theorem setMul_setBankBit_bits_of_ne (hs : HComMulState) (mId : ℕ) (sl : MulSlot)
    {role r : Fin 2} {id id' : ℕ} (b : Bool) (h : ¬(r = role ∧ id' = id)) :
    (((hs.setMul mId sl).setBankBit role id b).hcomAnd.hcom.bank r).bits id' =
      (hs.hcomAnd.hcom.bank r).bits id' := by
  by_cases hr : r = role
  · subst hr
    simp [HComMulState.setBankBit, HComMulState.setMul, Function.update_of_ne (h ⟨rfl, ·⟩)]
  · simp [HComMulState.setBankBit, HComMulState.setMul, hr]

/-- `SubMono`, `Inv`, and budget preservation for the active `commitMulOut` branch. -/
private theorem commitMulOut_inv (hI : Inv κ (cap κ) C hH s sF) (e : Fin (pairCount n))
    {mId : ℕ} (role : Fin 2) {sp : MulSpec} {u v : Bool}
    (hq0 : ((s.hm e).mulSlots mId).req 0 = some sp)
    (huv : ((s.hm e).mulSlots mId).shares = some (u, v))
    (hnone : ((s.hm e).hcomAnd.hcom.bank role).bits (if role = 0 then sp.idU else sp.idV) = none) :
    let idOut := if role = 0 then sp.idU else sp.idV
    let hs' := ((s.hm e).setMul mId { (s.hm e).mulSlots mId with
      outCommitted := Function.update ((s.hm e).mulSlots mId).outCommitted role true }
      ).setBankBit role idOut (if role = 0 then u else v)
    let s' := { s with hm := Function.update s.hm e hs' }
    SubMono s s' ∧ Inv κ (cap κ) C hH s' sF ∧
      totalBudget κ (cap κ) C (pivot C hH) (s', sF) ≤
        totalBudget κ (cap κ) C (pivot C hH) (s, sF) := by
  intro idOut hs' s'
  have hmulEq : ∀ m, (hs'.mulSlots m).req = ((s.hm e).mulSlots m).req ∧
      (hs'.mulSlots m).shares = ((s.hm e).mulSlots m).shares ∧
      (hs'.mulSlots m).delivered = ((s.hm e).mulSlots m).delivered := fun m => by
    by_cases hm : m = mId <;> simp [hs', HComMulState.setBankBit, HComMulState.setMul, hm]
  have hopEq r : (hs'.hcomAnd.hcom.bank r).opened = ((s.hm e).hcomAnd.hcom.bank r).opened := by
    by_cases hr : r = role <;> simp [hs', HComMulState.setBankBit, HComMulState.setMul, hr]
  have hocNe : ∀ m r, ¬(m = mId ∧ r = role) →
      (hs'.mulSlots m).outCommitted r = ((s.hm e).mulSlots m).outCommitted r := fun m r h => by
    by_cases hm : m = mId <;> by_cases hr : r = role <;> simp_all [hs', HComMulState.setBankBit,
      HComMulState.setMul]
  have hsub := subMono_upd_hm (s := s) e (hs' := hs') (fun _ _ _ hv =>
    HComMulState.setBankBit_bits_mono hnone hv) (fun m _ _ h => by rwa [(hmulEq m).1])
    (fun m _ h => by rwa [(hmulEq m).2.1]) (fun m _ h => by rwa [(hmulEq m).2.2])
  obtain ⟨hcor, hcap, hcd, hop, hsh, hocs, hoc, hdel⟩ :=
    ((hmSound_iff_edge.mp hI.hm) e).setBankBit (role := role) (id := idOut) _ hnone
  dsimp only [HComMulState.setBankBit] at hsh hocs hoc hdel
  obtain ⟨hib, henc⟩ := decodeMulId_spec κ mId
  have hbkNe : ∀ {r}, r ≠ role → (hs'.hcomAnd.hcom.bank r).bits =
      ((s.hm e).hcomAnd.hcom.bank r).bits :=
    fun hrr => funext fun _ => setMul_setBankBit_bits_of_ne _ _ _ _ fun h => hrr h.1
  exact ⟨hsub, inv_of_upd_hm hI e (hs' := hs')
    ⟨hcor, hcap, hcd, hop, fun m uv' h => (hmulEq m).1.symm ▸ hsh m uv' ((hmulEq m).2.1 ▸ h),
     fun m r ho => (hmulEq m).2.1 ▸ if hhit : m = mId ∧ r = role then
       hhit.1 ▸ Option.isSome_iff_exists.mpr ⟨_, huv⟩ else hocs m r (hocNe m r hhit ▸ ho),
     fun m r ho sp' uv' hq' huv' => if hhit : m = mId ∧ r = role then by
       simp [hhit.2, hs', HComMulState.setBankBit, idOut, roleShare,
         Option.some.inj (((hmulEq m).1 ▸ hq').symm.trans (hhit.1 ▸ hq0)),
         Option.some.inj (((hmulEq m).2.1 ▸ huv').symm.trans (hhit.1 ▸ huv))]
     else hoc m r (hocNe m r hhit ▸ ho) sp' uv' ((hmulEq m).1 ▸ hq') ((hmulEq m).2.1 ▸ huv'),
     fun m r hd => (hmulEq m).1.symm ▸ (hmulEq m).2.1.symm ▸ hdel m r ((hmulEq m).2.2 ▸ hd)⟩
    hsub (fun r _ _ _ h => by rwa [hopEq r])
    (fun r hr => if hrr : r = role then by simp [hrr, hs', HComMulState.setBankBit, idOut,
      HComMulState.setMul, hon_mul_idOut hI (hrr ▸ hr) hq0 huv] else congrFun (hbkNe hrr) _)
    (fun r hr w sl hsl => if hrr : r = role then by
      subst r
      have hid : idOut = _ := hon_mul_idOut hI hr hq0 huv
      by_cases hslot : mpGMWPairSlot κ w sl = idOut
      · obtain ⟨hw, hslEq⟩ := mpGMWPairSlot_inj hsl (mulIdOutSlot_inBounds hib) (hslot.trans hid)
        simp [honPairOcc_mulOut, hslEq, hw, henc, hs', HComMulState.setBankBit,
          HComMulState.setMul, hid]
      · simp only [hs', HComMulState.setBankBit, HComMulState.setMul, Function.update_self,
          Function.update_of_ne hslot, hI.occ.pairOcc e role hr w sl hsl]
        cases sl with
        | inShare | mulAB | mulBA | pad _ | sacMulAY _ | sacMulYA _ =>
          dsimp only [honPairOcc]
          rw [Function.update_of_ne]
          intro heq
          obtain ⟨hw, hm⟩ := mpGMWMulId_inj (by first | exact trivial | exact hsl) hib
            (heq.trans henc.symm)
          exact hslot (hid.trans (congrArg₂ (mpGMWPairSlot κ) hw.symm
            (congrArg mulIdOutSlot hm.symm))).symm
        | _ => rfl
    else by
      rw [hbkNe hrr, hI.occ.pairOcc e r hr w sl hsl]
      cases sl <;> simp [honPairOcc, hocNe _ r fun h => hrr h.2])
    (fun r hr _ w sl hsl _ hb => setMul_setBankBit_bits_of_ne _ _ _ _ fun ⟨hrr, heq⟩ => by
      simp [honPairDirectVal_mulOut, (mpGMWPairSlot_inj hsl (mulIdOutSlot_inBounds hib)
        (heq.trans (hon_mul_idOut hI (hrr ▸ hr) hq0 huv))).2] at hb)
    (fun r _ m => congrFun (hmulEq m).1 r) (fun r _ => hopEq r)⟩

/-- Reconstructed pivot-incident edge after the active `commitMulOut` update. -/
private theorem commitMulOut_edge (hI : Inv κ (cap κ) C hH s sF) (e : Fin (pairCount n))
    {mId : ℕ} (role : Fin 2) {r0 : Fin 2} {sp : MulSpec} {u v : Bool} (ω : Coins n κ (cap κ))
    (hq0 : ((s.hm e).mulSlots mId).req 0 = some sp)
    (huv : ((s.hm e).mulSlots mId).shares = some (u, v))
    (hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) = some r0)
    (hS : PivotStable κ (cap κ) C (pivot C hH) s
      { s with
        hm := Function.update s.hm e
          (((s.hm e).setMul mId { (s.hm e).mulSlots mId with
              outCommitted :=
                Function.update ((s.hm e).mulSlots mId).outCommitted role true }).setBankBit
            role (if role = 0 then sp.idU else sp.idV) (if role = 0 then u else v)) } sF sF ω ω) :
    let idOut := if role = 0 then sp.idU else sp.idV
    let hs' := ((s.hm e).setMul mId { (s.hm e).mulSlots mId with
      outCommitted := Function.update ((s.hm e).mulSlots mId).outCommitted role true }
      ).setBankBit role idOut (if role = 0 then u else v)
    let rhs := mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e
    let uvR := realMulShares κ (cap κ) C (pivot C hH) s sF ω e r0 mId
      ((s.hm e).mulSlots mId) (u, v)
    mkRealHMEdge κ (cap κ) C (pivot C hH) { s with hm := Function.update s.hm e hs' } sF ω e =
      (rhs.setMul mId { rhs.mulSlots mId with
        outCommitted := Function.update (rhs.mulSlots mId).outCommitted role true }
        ).setBankBit role idOut (roleShare role uvR) := by
  intro idOut hs' rhs uvR
  let s' := { s with hm := Function.update s.hm e hs' }
  have hr0 : edgeParty e r0 = pivot C hH := pairEmb_of_pairIndex_eq_some hpi
  obtain ⟨hib, henc⟩ := decodeMulId_spec κ mId
  obtain ⟨_, _, _, hbmR, _⟩ := mkRealHMEdge_meta κ (cap κ) C (pivot C hH) s sF ω e
  dsimp only [rhs, uvR]
  refine hS.mkRealHMEdge_of_bank_mul hI hpi
    (by simp [HComMulState.setBankBit, HComMulState.setMul, mkRealHMEdge, liftEdge, hpi])
    (by simp [HComMulState.setBankBit, HComMulState.setMul, mkRealHMEdge, liftEdge, hpi])
    (fun r => by
      obtain ⟨a, b, c', d, f, _⟩ := hbmR r
      by_cases hr : r = role
      · subst hr
        simp [HComMulState.setBankBit, HComMulState.setMul, a, b, c', d, f]
      · simp [HComMulState.setBankBit, HComMulState.setMul, hr, a, b, c', d, f])
    (fun id' => by
      simp only [Function.update_self]
      by_cases hhit : r0 = role ∧ id' = idOut
      · obtain ⟨rfl, rfl⟩ := hhit
        have hid := hon_mul_idOut hI (hr0.symm ▸ pivot_notMem hH) hq0 huv
        have he0 := hS.edgeMulShare0_eq hI hr0 (Option.isSome_iff_exists.mpr ⟨_, huv⟩)
        simp only [HComMulState.setBankBit, HComMulState.setMul, hid] at he0
        simp only [Function.update_self, HComMulState.setBankBit, HComMulState.setMul,
          idOut, Option.map_some, Option.some.injEq]
        rw [hid, realPairBit0_mulOut _ _ _ _ _ _ _ _ _ _ hib, henc, he0]
        simp [realEdgeMulShare0, huv]
      · rw [setMul_setBankBit_bits_of_ne _ _ _ _ hhit, setMul_setBankBit_bits_of_ne _ _ _ _ hhit]
        exact hS.map_pairBit0_eq hI hpi id')
    (fun id' => by
      simp only [Function.update_self]
      by_cases hhit : 1 - r0 = role ∧ id' = idOut
      · obtain ⟨rfl, rfl⟩ := hhit
        by_cases hkC : edgeParty e (1 - r0) ∈ C
        · simp [hkC, HComMulState.setBankBit, HComMulState.setMul, idOut, realMulShares,
            roleShare_mkRolePair_other]
          rfl
        · have hid := hon_mul_idOut hI hkC hq0 huv
          have hpm := (realPeerPairBit_mulOut s' sF ω hkC hib ((s'.hm e).mulSlots mId)
            (u, v)).trans (by rw [henc, hS.mulShares_eq hI hr0 huv])
          simpa [s', hs', idOut, HComMulState.setBankBit, HComMulState.setMul, roleShare,
            hkC, hid] using hpm
      · rw [setMul_setBankBit_bits_of_ne _ _ _ _ hhit, setMul_setBankBit_bits_of_ne _ _ _ _ hhit]
        exact hS.map_peerPairBit_eq hI hpi id')
    (fun m => by
      by_cases hm : m = mId <;>
        simp [HComMulState.setBankBit, HComMulState.setMul, hm, mkRealHMEdge, liftEdge, hpi])
    (fun m _ => by
      by_cases hm : m = mId <;> simp [HComMulState.setBankBit, HComMulState.setMul, hm])
    (fun m hne => absurd (by
      by_cases hm : m = mId <;> simp [HComMulState.setBankBit, HComMulState.setMul, hm]) hne)

/-- An inactive `commitMulOut` query is acknowledged without a state change. -/
private theorem commitMulOut_inactive (hs : HComMulState) (mId : ℕ) (role : Fin 2)
    (h : ∀ sp u v, mId < hs.cap → (!(hs.mulSlots mId).aborted role) = true →
      (hs.mulSlots mId).req 0 = some sp → (hs.mulSlots mId).shares = some (u, v) →
      (hs.hcomAnd.hcom.bank role).bits (if role = 0 then sp.idU else sp.idV) ≠ none) :
    hs.stepBackdoor (.commitMulOut mId role) = pure (.ack, hs) := by
  dsimp only [HComMulState.stepBackdoor]
  by_cases hlt : mId < hs.cap
  · simp only [hlt, ↓reduceIte]
    by_cases hnab : (!(hs.mulSlots mId).aborted role) = true
    · simp only [hnab, ↓reduceIte]
      cases hq0 : (hs.mulSlots mId).req 0 with
      | none => rfl
      | some sp =>
        cases huv : (hs.mulSlots mId).shares with
        | none => rfl
        | some uv =>
          obtain ⟨u, v⟩ := uv
          exact ite_eq_right (h sp u v hlt hnab hq0 huv)
    · simp [hnab]
  · simp [hlt]

/-- `commitMulOut` step on pairwise session `e`. -/
private theorem step_sub_pair_commitMulOut (hI : Inv κ (cap κ) C hH s sF) (e : Fin (pairCount n))
    (mId : ℕ) (role : Fin 2) :
    StepOK cap κ C hH (.inr (.inr (.sub e.succ (.inr (.commitMulOut mId role))))) s sF := by
  by_cases hact : ∃ sp u v, mId < (s.hm e).cap ∧
      (!((s.hm e).mulSlots mId).aborted role) = true ∧
      ((s.hm e).mulSlots mId).req 0 = some sp ∧ ((s.hm e).mulSlots mId).shares = some (u, v) ∧
      ((s.hm e).hcomAnd.hcom.bank role).bits (if role = 0 then sp.idU else sp.idV) = none
  · obtain ⟨sp, u, v, hlt, hnab, hq0, huv, hnone⟩ := hact
    let hs' := ((s.hm e).setMul mId { (s.hm e).mulSlots mId with
      outCommitted := Function.update ((s.hm e).mulSlots mId).outCommitted role true }
      ).setBankBit role (if role = 0 then sp.idU else sp.idV) (if role = 0 then u else v)
    obtain ⟨hsub, hInv', hbud⟩ := commitMulOut_inv hI e role hq0 huv hnone
    refine step_pair_det hI e _ (.inr .ack) hs'
      (by simp only [simPairRouted, simPairBackdoor, HComMulState.stepBackdoor, hlt, hnab, hq0,
        huv, hnone, ↓reduceIte, pure_bind, hs'])
      (fun ω => ?_) hsub hInv' hbud
    obtain ⟨_, hcapR, _, hbmR, hmulR⟩ := mkRealHMEdge_meta κ (cap κ) C (pivot C hH) s sF ω e
    have hnoneR : ((mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e).hcomAnd.hcom.bank
        role).bits (if role = 0 then sp.idU else sp.idV) = none :=
      Option.not_isSome_iff_eq_none.mp (by simp [(hbmR role).2.2.2.2.2, hnone])
    have hS := PivotStable.of_same_pivot hI hsub rfl rfl rfl rfl (fun _ _ h => h)
      (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) ω
    cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) with
    | none =>
      simp only [realPairRouted, HComMulState.stepBackdoor, mkRealHMEdge, liftEdge, hpi, hlt, hnab,
        hq0, huv, hnone, ↓reduceIte, pure_bind, ProbComp.eval_pure, Function.update_self, hs']
    | some r0 =>
      let uvR := realMulShares κ (cap κ) C (pivot C hH) s sF ω e r0 mId
        ((s.hm e).mulSlots mId) (u, v)
      have huvR : ((mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e).mulSlots mId).shares =
          some (uvR.1, uvR.2) := by simp [mkRealHMEdge, liftEdge, hpi, huv, uvR]
      rw [commitMulOut_edge hI e role ω hq0 huv hpi hS]
      simp only [realPairRouted, HComMulState.stepBackdoor, hcapR, hlt, (hmulR mId).2.2.2.2,
        hnab, (hmulR mId).1, hq0, huvR, hnoneR, ↓reduceIte, pure_bind, ProbComp.eval_pure,
        roleShare, uvR]
  · refine step_pair_mul_noop hI e _ (commitMulOut_inactive _ mId role
      fun sp u v hlt hnab hq0 huv hn => hact ⟨sp, u, v, hlt, hnab, hq0, huv, hn⟩) fun ω => ?_
    obtain ⟨_, hcap, _, hbm, hmul⟩ := mkRealHMEdge_meta κ (cap κ) C (pivot C hH) s sF ω e
    refine commitMulOut_inactive _ mId role fun sp _ _ hlt hnab hq0 huvR hn => ?_
    obtain ⟨⟨u, v⟩, huv⟩ := Option.isSome_iff_exists.mp ((hmul mId).2.1.symm.trans (by simp [huvR]))
    exact hact ⟨sp, u, v, hcap ▸ hlt, (hmul mId).2.2.2.2 ▸ hnab, (hmul mId).1 ▸ hq0, huv,
      Option.not_isSome_iff_eq_none.mp (by simp [← (hbm role).2.2.2.2.2, hn])⟩

/-- The `deliverMul` output-commitment guard agrees between the reconstructed real edge and the
simulated edge. -/
private theorem deliverMul_guard_iff (hI : Inv κ (cap κ) C hH s sF) (e : Fin (pairCount n))
    {mId : ℕ} (ω : Coins n κ (cap κ)) {sp : MulSpec} {u v uR vR : Bool}
    (hq0 : ((s.hm e).mulSlots mId).req 0 = some sp)
    (huv : ((s.hm e).mulSlots mId).shares = some (u, v))
    (huvR : ((mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e).mulSlots mId).shares =
      some (uR, vR)) :
    let rhs := mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e
    (((0 : Fin 2) ∈ rhs.corrupt ∨ (rhs.mulSlots mId).outCommitted 0 = true) ∧
      ((1 : Fin 2) ∈ rhs.corrupt ∨ (rhs.mulSlots mId).outCommitted 1 = true) ∧
      (rhs.hcomAnd.hcom.bank 0).bits sp.idU = some uR ∧
      (rhs.hcomAnd.hcom.bank 1).bits sp.idV = some vR) ↔
    (((0 : Fin 2) ∈ (s.hm e).corrupt ∨ ((s.hm e).mulSlots mId).outCommitted 0 = true) ∧
      ((1 : Fin 2) ∈ (s.hm e).corrupt ∨ ((s.hm e).mulSlots mId).outCommitted 1 = true) ∧
      ((s.hm e).hcomAnd.hcom.bank 0).bits sp.idU = some u ∧
      ((s.hm e).hcomAnd.hcom.bank 1).bits sp.idV = some v) := by
  obtain ⟨hcor, _, _, _, hmul⟩ := mkRealHMEdge_meta κ (cap κ) C (pivot C hH) s sF ω e
  have hside : ∀ r : Fin 2,
      (r ∈ (s.hm e).corrupt ∨ ((s.hm e).mulSlots mId).outCommitted r = true) →
      (((mkRealHMEdge κ (cap κ) C (pivot C hH) s sF ω e).hcomAnd.hcom.bank r).bits
          (if r = 0 then sp.idU else sp.idV) = some (roleShare r (uR, vR)) ↔
        ((s.hm e).hcomAnd.hcom.bank r).bits
          (if r = 0 then sp.idU else sp.idV) = some (roleShare r (u, v))) := fun r hor => by
    cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) (pivot C hH) with
    | none =>
      have : (u, v) = (uR, vR) := by simpa [mkRealHMEdge, liftEdge, hpi, huv] using huvR
      simp [mkRealHMEdge, liftEdge, hpi, this]
    | some r0 =>
      have hr0 : edgeParty e r0 = pivot C hH := pairEmb_of_pairIndex_eq_some hpi
      have huvEq : realMulShares κ (cap κ) C (pivot C hH) s sF ω e r0 mId
          ((s.hm e).mulSlots mId) (u, v) = (uR, vR) := by
        simpa [mkRealHMEdge, liftEdge, hpi, huv] using huvR
      by_cases hrC : edgeParty e r ∈ C
      · have hne : r ≠ r0 := fun h => pivot_notMem hH (hr0 ▸ h ▸ hrC)
        have hro : 1 - r0 = r := by
          fin_cases r <;> fin_cases r0 <;> first | rfl | exact absurd rfl hne
        have hshEq : roleShare r (uR, vR) = roleShare r (u, v) := by
          rw [← huvEq, ← hro]
          simp only [realMulShares, show edgeParty e (1 - r0) ∈ C from hro.symm ▸ hrC,
            not_true_eq_false, ↓reduceIte, roleShare_mkRolePair_other]
        simp [mkRealHMEdge, liftEdge, hpi, hne, hro, hrC, hshEq]
      · have hoc : ((s.hm e).mulSlots mId).outCommitted r = true :=
          hor.resolve_left (by rwa [hI.hm.corrupt e, mem_edgeCorrupt])
        have hbS := hI.hm.outComSound e mId r hoc sp (u, v) hq0 huv
        obtain ⟨hib, henc⟩ := decodeMulId_spec κ mId
        have hid := hon_mul_idOut hI hrC hq0 huv
        rw [hbS, iff_true_right rfl]
        by_cases hrr : r = r0
        · subst hrr
          simp only [mkRealHMEdge, liftEdge, hpi, ↓reduceIte, hbS, Option.map_some,
            Option.some.injEq]
          rw [hid, realPairBit0_mulOut _ _ _ _ _ _ _ _ _ _ hib, henc]
          simp [realEdgeMulShare0, huv, huvEq]
        · have hro : r = 1 - r0 := by
            fin_cases r <;> fin_cases r0 <;> first | rfl | exact absurd rfl hrr
          subst hro
          simp only [mkRealHMEdge, liftEdge, hpi, hrr, hrC, ↓reduceIte, hbS, Option.map_some,
            Option.some.injEq]
          rw [hid, realPeerPairBit_mulOut s sF ω hrC hib ((s.hm e).mulSlots mId) (u, v),
            henc, huvEq]
  dsimp only
  rw [hcor, (hmul mId).2.2.1]
  constructor <;> rintro ⟨h0, h1, hu, hv⟩
  · exact ⟨h0, h1, (hside 0 h0).mp hu, (hside 1 h1).mp hv⟩
  · exact ⟨h0, h1, (hside 0 h0).mpr hu, (hside 1 h1).mpr hv⟩

/-- An inactive `deliverMul` query is acknowledged without a state change. -/
private theorem deliverMul_inactive (hs : HComMulState) (mId : ℕ) (role : Fin 2)
    (h : ∀ sp u v, mId < hs.cap →
      (!(hs.mulSlots mId).aborted role && !(hs.mulSlots mId).delivered role) = true →
      (hs.mulSlots mId).req 0 = some sp → (hs.mulSlots mId).shares = some (u, v) →
      ¬ (((0 : Fin 2) ∈ hs.corrupt ∨ (hs.mulSlots mId).outCommitted 0 = true) ∧
        ((1 : Fin 2) ∈ hs.corrupt ∨ (hs.mulSlots mId).outCommitted 1 = true) ∧
        (hs.hcomAnd.hcom.bank 0).bits sp.idU = some u ∧
        (hs.hcomAnd.hcom.bank 1).bits sp.idV = some v)) :
    hs.stepBackdoor (.deliverMul mId role) = pure (.ack, hs) := by
  dsimp only [HComMulState.stepBackdoor]
  by_cases hg : mId < hs.cap ∧
      (!(hs.mulSlots mId).aborted role && !(hs.mulSlots mId).delivered role) = true
  · simp only [hg.1, hg.2, ↓reduceIte]
    cases hq0 : (hs.mulSlots mId).req 0 with
    | none => rfl
    | some sp =>
      cases huv : (hs.mulSlots mId).shares with
      | none => rfl
      | some uv =>
        obtain ⟨u, v⟩ := uv
        exact ite_eq_right (h sp u v hg.1 hg.2 hq0 huv)
  · split_ifs with hlt had
    · exact absurd ⟨hlt, had⟩ hg
    all_goals rfl

/-- `deliverMul` step on pairwise session `e`. -/
private theorem step_sub_pair_deliverMul (hI : Inv κ (cap κ) C hH s sF) (e : Fin (pairCount n))
    (mId : ℕ) (role : Fin 2) :
    StepOK cap κ C hH (.inr (.inr (.sub e.succ (.inr (.deliverMul mId role))))) s sF := by
  by_cases hact : ∃ sp u v, mId < (s.hm e).cap ∧
      (!((s.hm e).mulSlots mId).aborted role && !((s.hm e).mulSlots mId).delivered role) = true ∧
      ((s.hm e).mulSlots mId).req 0 = some sp ∧ ((s.hm e).mulSlots mId).shares = some (u, v) ∧
      (((0 : Fin 2) ∈ (s.hm e).corrupt ∨ ((s.hm e).mulSlots mId).outCommitted 0 = true) ∧
        ((1 : Fin 2) ∈ (s.hm e).corrupt ∨ ((s.hm e).mulSlots mId).outCommitted 1 = true) ∧
        ((s.hm e).hcomAnd.hcom.bank 0).bits sp.idU = some u ∧
        ((s.hm e).hcomAnd.hcom.bank 1).bits sp.idV = some v)
  · obtain ⟨sp, u, v, hlt, had, hq0, huv, hgd⟩ := hact
    let f : MulSlot → MulSlot := fun sl =>
      { sl with delivered := Function.update sl.delivered role true }
    let hs' := (s.hm e).setMul mId (f ((s.hm e).mulSlots mId))
    obtain ⟨hsub, hInv', hbud⟩ := setMul_inv hI e (mId := mId)
      (sl' := f ((s.hm e).mulSlots mId)) rfl rfl (fun _ h => h)
      (fun r h => by by_cases hr : r = role <;> simp [f, hr, h])
      (fun uv' h => hI.hm.sharesSound e mId uv' h)
      (fun r hd => by
        by_cases hr : r = role
        · exact ⟨sp, (u, v), hq0, huv, hgd.2.2.1, hgd.2.2.2⟩
        · exact hI.hm.delivSound e mId r (by simpa [f, hr] using hd))
    refine step_pair_det hI e _ (.inr .ack) hs'
      (by simp only [simPairRouted, simPairBackdoor, HComMulState.stepBackdoor, hlt, had,
        hq0, huv, ite_eq_left hgd, ↓reduceIte, pure_bind, hs', f])
      (fun ω => ?_) hsub hInv' hbud
    obtain ⟨_, hcapR, _, _, hmulR⟩ := mkRealHMEdge_meta κ (cap κ) C (pivot C hH) s sF ω e
    obtain ⟨⟨uR, vR⟩, huvR⟩ := Option.isSome_iff_exists.mp
      ((hmulR mId).2.1.trans (by simp [huv]))
    have hgdR := (deliverMul_guard_iff hI e ω hq0 huv huvR).mpr hgd
    have hS := PivotStable.of_same_pivot hI hsub rfl rfl rfl rfl (fun _ _ h => h)
      (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) ω
    rw [hS.mkRealHMEdge_setMul_meta hI (f := f) (fun _ => rfl)
      (fun _ _ a b c' d => by simp [f, a, b, c', d]) (Function.update_self e hs' s.hm)]
    simp only [realPairRouted, HComMulState.stepBackdoor, hcapR, hlt, (hmulR mId).1,
      (hmulR mId).2.2.2.1, (hmulR mId).2.2.2.2, had, hq0, huvR, ite_eq_left hgdR,
      ↓reduceIte, pure_bind, ProbComp.eval_pure, f]
  · refine step_pair_mul_noop hI e _ (deliverMul_inactive _ mId role
      fun sp u v hlt had hq0 huv hgd => hact ⟨sp, u, v, hlt, had, hq0, huv, hgd⟩) fun ω => ?_
    obtain ⟨_, hcap, _, _, hmul⟩ := mkRealHMEdge_meta κ (cap κ) C (pivot C hH) s sF ω e
    refine deliverMul_inactive _ mId role fun sp uR vR hlt had hq0 huvR hgd => ?_
    obtain ⟨⟨u, v⟩, huv⟩ := Option.isSome_iff_exists.mp ((hmul mId).2.1.symm.trans (by simp [huvR]))
    rw [(hmul mId).1] at hq0
    rw [(hmul mId).2.2.2.1, (hmul mId).2.2.2.2] at had
    exact hact ⟨sp, u, v, hcap ▸ hlt, had, hq0, huv,
      (deliverMul_guard_iff hI e ω hq0 huv huvR).mp hgd⟩

/-- `abortMul` step on pairwise session `e`. -/
private theorem step_sub_pair_abortMul (hI : Inv κ (cap κ) C hH s sF) (e : Fin (pairCount n))
    (mId : ℕ) (role : Fin 2) :
    StepOK cap κ C hH (.inr (.inr (.sub e.succ (.inr (.abortMul mId role))))) s sF := by
  by_cases hact : mId < (s.hm e).cap ∧ (((s.hm e).mulSlots mId).req role).isSome = true ∧
      (!((s.hm e).mulSlots mId).delivered role) = true
  · obtain ⟨hlt, hreq, hnd⟩ := hact
    let f : MulSlot → MulSlot := fun sl =>
      { sl with aborted := Function.update sl.aborted role true }
    let hs' := (s.hm e).setMul mId (f ((s.hm e).mulSlots mId))
    obtain ⟨hsub, hInv', hbud⟩ := setMul_inv hI e (mId := mId)
      (sl' := f ((s.hm e).mulSlots mId)) rfl rfl (fun _ h => h) (fun _ h => h)
      (fun uv' h => hI.hm.sharesSound e mId uv' h)
      (fun r hd => hI.hm.delivSound e mId r hd)
    refine step_pair_det hI e _ (.inr .ack) hs'
      (by simp only [simPairRouted, simPairBackdoor, HComMulState.stepBackdoor,
        HComMulState.abortMulSlot, hlt, hreq, hnd, Bool.and_self, ↓reduceIte, pure_bind, hs', f])
      (fun ω => ?_) hsub hInv' hbud
    obtain ⟨_, hcapR, _, _, hmulR⟩ := mkRealHMEdge_meta κ (cap κ) C (pivot C hH) s sF ω e
    have hS := PivotStable.of_same_pivot hI hsub rfl rfl rfl rfl (fun _ _ h => h)
      (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) ω
    rw [hS.mkRealHMEdge_setMul_meta hI (f := f) (fun _ => rfl)
      (fun _ _ a b c' d => by simp [f, a, b, c', d]) (Function.update_self e hs' s.hm)]
    simp only [realPairRouted, HComMulState.stepBackdoor, HComMulState.abortMulSlot, hcapR, hlt,
      (hmulR mId).1, (hmulR mId).2.2.2.1, hreq, hnd, Bool.and_self, ↓reduceIte, pure_bind,
      ProbComp.eval_pure, f]
  · have hnoop : ∀ hs : HComMulState, hs.cap = (s.hm e).cap →
        (hs.mulSlots mId).req = ((s.hm e).mulSlots mId).req →
        (hs.mulSlots mId).delivered = ((s.hm e).mulSlots mId).delivered →
        hs.stepBackdoor (.abortMul mId role) = pure (.ack, hs) := fun hs hcap hr hd => by
      rw [← hcap, ← hr, ← hd] at hact
      dsimp only [HComMulState.stepBackdoor, HComMulState.abortMulSlot]
      split_ifs with hlt hnd
      · simp only [Bool.and_eq_true] at hnd
        exact absurd ⟨hlt, hnd.1, hnd.2⟩ hact
      all_goals rfl
    refine step_pair_mul_noop hI e _ (hnoop _ rfl rfl rfl) fun ω => ?_
    obtain ⟨_, hcap, _, _, hmul⟩ := mkRealHMEdge_meta κ (cap κ) C (pivot C hH) s sF ω e
    exact hnoop _ hcap (hmul mId).1 (hmul mId).2.2.2.1

/-- Discharge `StepOK` for a direct pairwise `fHComMul` subroutine query `e.succ`. -/
theorem step_sub_pair (hI : Inv κ (cap κ) C hH s sF) (e : Fin (pairCount n))
    (subQ : RoutedNetQ n HComMulInput HComMulBackdoor) :
    StepOK cap κ C hH (.inr (.inr (.sub e.succ subQ))) s sF := by
  rcases subQ with ⟨i, x⟩ | bq
  · exact step_sub_pair_corrupt hI e i x
  · cases bq with
    | hcomAnd q => exact step_sub_pair_hcomAnd hI e q
    | queryMul mId =>
      let out : HComMulBackR :=
        if mId < (s.hm e).cap then
          let sl := (s.hm e).mulSlots mId
          .mulStatus sl.req sl.shares.isSome sl.delivered sl.aborted
        else .mulStatus (fun _ => none) false (fun _ => false) (fun _ => false)
      refine step_pair_noop hI e _ (.inr out)
        (by
          dsimp only [simPairRouted, simPairBackdoor, HComMulState.stepBackdoor, out]
          split_ifs <;> simp [ProbComp.eval_pure])
        (fun ω => by
          obtain ⟨_, hcap, _, _, hmul⟩ := mkRealHMEdge_meta κ (cap κ) C (pivot C hH) s sF ω e
          obtain ⟨a, b, _, d, f⟩ := hmul mId
          dsimp only [realPairRouted, HComMulState.stepBackdoor, out]
          rw [hcap]
          split_ifs <;> simp [a, b, d, f, ProbComp.eval_pure])
    | computeMul mId cs => exact step_sub_pair_computeMul hI e mId cs
    | commitMulOut mId r => exact step_sub_pair_commitMulOut hI e mId r
    | deliverMul mId r => exact step_sub_pair_deliverMul hI e mId r
    | abortMul mId r => exact step_sub_pair_abortMul hI e mId r

end SubPair

private example {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {hH : (Finset.univ \ C).Nonempty} {s : AuthGMWSimState 2} {sF : AuthGMWState 2}
    (hI : Inv κ (cap κ) C hH s sF) (e : Fin (pairCount 2)) (mId : ℕ) :
    StepOK cap κ C hH (.inr (.inr (.sub e.succ (.inl (0, .queryMul mId))))) s sF :=
  step_sub_pair hI e (.inl (0, .queryMul mId))

end Cslib.Crypto.Protocols.UC.AuthGMWSim

end
