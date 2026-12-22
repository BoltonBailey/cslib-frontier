/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWHonestFrame
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWHonestSync

/-!
# Honest Three-Party AND-Gate Phase for `authGMWProtocol 3 cap`

Proves that `envHonestAnd κ` evaluates wire `2 = .gate (.and 0 1)` from ready additive sharings
`x` (wire `0`) and `y` (wire `1`), producing an additive sharing `z` with
`xor3 z = (xor3 x && xor3 y)` and establishing `SacInv x y z 0 0` ahead of the `κ + 1` sacrifice
rounds.

## Main results

* `Cslib.Crypto.Protocols.UC.runs_envHonestAnd`: honest AND-gate phase on wire `2 = and 0 1`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

section AndPhase

variable {cap : ℕ → ℕ} {κ : ℕ}

/-- A `MulSlot` whose non-`req` fields are all initial. -/
private def AndMulIdle (sl : MulSlot) : Prop :=
  sl.shares = none ∧ sl.outCommitted = (fun _ => false) ∧
    sl.delivered = (fun _ => false) ∧ sl.aborted = (fun _ => false)

/-- `fMultiHCom` slot roles on wire `2` written during `envHonestAndStart`. -/
private def IsAndMHSlot (sl : AuthGMWMultiSlot 3) : Prop :=
  sl = .share ∨ sl = .locAnd ∨ ∃ p, sl = .cross p

/-- Pairwise slot roles on wire `2` written during `envHonestAndStart`. -/
private def IsAndPairSlot (sl : AuthGMWPairSlot) : Prop :=
  sl = .share ∨ sl = .locAnd ∨ sl = .mulAB ∨ sl = .mulBA ∨ sl = .cross

/-- Background facts preserved throughout `envHonestAndStart`. -/
private structure AndBase (x y : Fin 3 → Bool) (st : AuthGMWHybridState 3)
    (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  base : HonestBase st sub
  w0 : WireShared 0 (.input 0) x st sub
  w1 : WireShared 1 (.input 1) y st sub
  rdy01 : ∀ i, (st.party i).ready 0 = true ∧ (st.party i).ready 1 = true
  notRdy2 : ∀ i, (st.party i).ready 2 = false
  openFresh : OpenFresh st sub
  sacFresh : SacFresh 0 st sub
  syncFresh : SyncFresh 2 (fun _ => True) st sub

private theorem AndBase.of_fresh {x y : Fin 3 → Bool} {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} (hb : HonestBase st sub)
    (hw0 : WireShared 0 (.input 0) x st sub) (hw1 : WireShared 1 (.input 1) y st sub)
    (hr0 : ∀ i, (st.party i).ready 0 = true) (hr1 : ∀ i, (st.party i).ready 1 = true)
    (hf : WireFresh 2 st sub) : AndBase x y st sub :=
  ⟨hb, hw0, hw1, fun i => ⟨hr0 i, hr1 i⟩, hf.ready,
    ⟨hf.openVote, hf.openStarted, hf.openSent, hf.opened,
      fun e r rr => hf.pBits e r (.pad rr) trivial, fun e rr => hf.pMul e (.pad rr) trivial⟩,
    ⟨fun i t _ => hf.sacStarted i t, fun i t _ => hf.sacProdCommitted i t,
      fun i t _ => hf.sacCoinCommitted i t, fun i t _ => hf.sacCoinOpened i t,
      fun i t _ => hf.sacDOpened i t, fun i t _ => hf.sacVOpened i t,
      fun i t _ => hf.sacVerified i t,
      fun i s v t r _ => hf.syncMask i ⟨s, v, .sacMask t, 2, r⟩ rfl,
      fun i s v t r _ => hf.syncVer i ⟨s, v, .sacMask t, 2, r⟩ rfl,
      fun s v t r _ => hf.pubCh ⟨s, v, .sacMask t, 2, r⟩ rfl,
      fun s v t r _ => hf.pubResp ⟨s, v, .sacMask t, 2, r⟩ rfl,
      fun i _ _ ht => ⟨hf.mhBits i _ ht, hf.mhBits i _ ht, hf.mhBits i _ ht⟩,
      fun i _ _ _ _ ht hr => hf.mhBits i _ ⟨ht, hr⟩,
      fun e r _ _ ht => ⟨hf.pBits e r _ ht, hf.pBits e r _ ht, hf.pBits e r _ ht⟩,
      fun e r _ _ _ ht hr => hf.pBits e r _ ⟨ht, hr⟩,
      fun e _ _ ht => ⟨hf.pMul e _ ht, hf.pMul e _ ht⟩⟩,
    hf.syncFresh _⟩

private theorem AndBase.updParty {x y : Fin 3 → Bool} {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} (h : AndBase x y st sub) (i : Fin 3)
    {p : AuthGMWPartyState 3} (hp : PartyOnlyWire 2 (st.party i) p)
    (hr2 : p.ready 2 = (st.party i).ready 2) : AndBase x y (st.updParty i p) sub := by
  have hfr := WireFrame.updParty (sub := sub) i hp
  have hall : ∀ j, PartyOnlyWire 2 (st.party j) ((st.updParty i p).party j) := fun j => by
    by_cases hj : j = i
    · subst hj
      simpa [AuthGMWHybridState.updParty] using hp
    · simpa [AuthGMWHybridState.updParty, hj] using PartyOnlyWire.refl 2 (st.party j)
  refine ⟨hfr.base h.base, hfr.shared 0 _ x (by decide) h.w0, hfr.shared 1 _ y (by decide) h.w1,
    fun j => ⟨(hfr.ready j 0 (by decide)).trans (h.rdy01 j).1,
      (hfr.ready j 1 (by decide)).trans (h.rdy01 j).2⟩,
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, hr2, h.notRdy2],
    ⟨fun j r => (congrFun (hall j).2.2.2.2.1 _).trans (h.openFresh.openVote j r),
      fun j r => (congrFun (hall j).2.2.2.2.2.1 _).trans (h.openFresh.openStarted j r),
      fun j r => (congrFun (hall j).2.2.2.2.2.2.1 _).trans (h.openFresh.openSent j r),
      fun j => (congrFun (hall j).2.2.2.1 _).trans (h.openFresh.opened j),
      h.openFresh.pBits, h.openFresh.pMul⟩,
    { h.sacFresh with
      sacStarted := fun j t ht => (congrFun (hall j).2.2.2.2.2.2.2.1 _).trans
        (h.sacFresh.sacStarted j t ht)
      sacProdCommitted := fun j t ht => (congrFun (hall j).2.2.2.2.2.2.2.2.1 _).trans
        (h.sacFresh.sacProdCommitted j t ht)
      sacCoinCommitted := fun j t ht => (congrFun (hall j).2.2.2.2.2.2.2.2.2.1 _).trans
        (h.sacFresh.sacCoinCommitted j t ht)
      sacCoinOpened := fun j t ht => (congrFun (hall j).2.2.2.2.2.2.2.2.2.2.1 _).trans
        (h.sacFresh.sacCoinOpened j t ht)
      sacDOpened := fun j t ht => (congrFun (hall j).2.2.2.2.2.2.2.2.2.2.2.1 _).trans
        (h.sacFresh.sacDOpened j t ht)
      sacVOpened := fun j t ht => (congrFun (hall j).2.2.2.2.2.2.2.2.2.2.2.2.1 _).trans
        (h.sacFresh.sacVOpened j t ht)
      sacVerified := fun j t ht => (congrFun (hall j).2.2.2.2.2.2.2.2.2.2.2.2.2.1 _).trans
        (h.sacFresh.sacVerified j t ht)
      syncMask := fun j s v t r ht => (congrFun (hall j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _).trans
        (h.sacFresh.syncMask j s v t r ht)
      syncVer := fun j s v t r ht => (congrFun (hall j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _).trans
        (h.sacFresh.syncVer j s v t r ht) },
    h.syncFresh.of_eq (fun j => (hall j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun j => (hall j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) rfl
      (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)⟩

private theorem AndBase.of_sub {x y : Fin 3 → Bool} {st : AuthGMWHybridState 3}
    {sub sub' : AuthGMWSubState 3 cap κ ∅} (h : AndBase x y st sub)
    (hwf : AuthGMWSubWF cap κ ∅ sub')
    (hzero : ∀ e r, ((pairSt sub' e).hcomAnd.hcom.bank r).bits mpGMWPairZero =
      ((pairSt sub e).hcomAnd.hcom.bank r).bits mpGMWPairZero)
    (hmh : ∀ i w sl, sl.inBounds κ → (w ≠ 2 ∨ ¬ IsAndMHSlot sl) →
      ((mhSt sub').bank i).bits (mpGMWMultiSlot 3 κ w sl) =
        ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ w sl))
    (hpb : ∀ e r w sl, sl.inBounds κ → (w ≠ 2 ∨ ¬ IsAndPairSlot sl) →
      ((pairSt sub' e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl) =
        ((pairSt sub e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl))
    (hpm : ∀ e m, m.inBounds κ → m ≠ .ab → m ≠ .ba →
      (pairSt sub' e).mulSlots (mpGMWMulId κ 2 m) = (pairSt sub e).mulSlots (mpGMWMulId κ 2 m)) :
    AndBase x y st sub' := by
  have hws : ∀ {w op s}, w ≠ 2 → WireShared w op s st sub → WireShared w op s st sub' :=
    fun hw hs => { hs with
      mhShare := fun i => (hmh i _ .share trivial (.inl hw)).trans (hs.mhShare i)
      pShare := fun i j hij => (hpb _ _ _ .share trivial (.inl hw)).trans (hs.pShare i j hij) }
  refine ⟨⟨hwf, h.base.aborted, h.base.zeroCommitted,
      fun e r => (hzero e r).trans (h.base.zeroSlot e r)⟩,
    hws (by decide) h.w0, hws (by decide) h.w1, h.rdy01, h.notRdy2,
    { h.openFresh with
      pBits := fun e r rr => (hpb e r 2 (.pad rr) trivial
        (.inr (by simp [IsAndPairSlot]))).trans (h.openFresh.pBits e r rr)
      pMul := fun e rr => (hpm e (.pad rr) trivial (by rintro ⟨⟩) (by rintro ⟨⟩)).trans
        (h.openFresh.pMul e rr) },
    { h.sacFresh with
      mhBits := fun i t ht htk =>
        ⟨(hmh i 2 (.sacMask t) htk (.inr (by simp [IsAndMHSlot]))).trans
            (h.sacFresh.mhBits i t ht htk).1,
          (hmh i 2 (.sacProd t) htk (.inr (by simp [IsAndMHSlot]))).trans
            (h.sacFresh.mhBits i t ht htk).2.1,
          (hmh i 2 (.sacCoin t) htk (.inr (by simp [IsAndMHSlot]))).trans
            (h.sacFresh.mhBits i t ht htk).2.2⟩
      mhMask := fun i v t r ht htk hr =>
        (hmh i 2 (.mask v (.sacMask t) r) ⟨htk, hr⟩ (.inr (by simp [IsAndMHSlot]))).trans
          (h.sacFresh.mhMask i v t r ht htk hr)
      pBits := fun e r t ht htk =>
        ⟨(hpb e r 2 (.sacMask t) htk (.inr (by simp [IsAndPairSlot]))).trans
            (h.sacFresh.pBits e r t ht htk).1,
          (hpb e r 2 (.sacMulAY t) htk (.inr (by simp [IsAndPairSlot]))).trans
            (h.sacFresh.pBits e r t ht htk).2.1,
          (hpb e r 2 (.sacMulYA t) htk (.inr (by simp [IsAndPairSlot]))).trans
            (h.sacFresh.pBits e r t ht htk).2.2⟩
      pMask := fun e r t r' ht htk hr =>
        (hpb e r 2 (.mask (.sacMask t) r') ⟨htk, hr⟩ (.inr (by simp [IsAndPairSlot]))).trans
          (h.sacFresh.pMask e r t r' ht htk hr)
      pMul := fun e t ht htk =>
        ⟨(hpm e (.sacAY t) htk (by rintro ⟨⟩) (by rintro ⟨⟩)).trans (h.sacFresh.pMul e t ht htk).1,
          (hpm e (.sacYA t) htk (by rintro ⟨⟩) (by rintro ⟨⟩)).trans
            (h.sacFresh.pMul e t ht htk).2⟩ },
    h.syncFresh.of_eq (fun _ => rfl) (fun _ => rfl) rfl
      (fun i v k r hk hr => hmh i 2 (.mask v k r) ⟨hk, hr⟩ (.inr (by simp [IsAndMHSlot])))
      (fun e role k r hk hr => hpb e role 2 (.mask k r) ⟨hk, hr⟩ (.inr (by simp [IsAndPairSlot])))⟩

/-! ### `gate 2 (.and 0 1)` and `startWire` -/

private structure AndGateAcc (x y : Fin 3 → Bool) (S : Finset (Fin 3))
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  ab : AndBase x y st sub
  cmd : ∀ i, (st.party i).wireCmd 2 = if i ∈ S then some (.gate (.and 0 1)) else none
  flags : ∀ i, (st.party i).started 2 = false ∧ (st.party i).shareCommitted 2 = false

private theorem step_gateAnd {x y : Fin 3 → Bool} (hcap : 3 ≤ cap κ) {S : Finset (Fin 3)}
    (i : Fin 3) (hi : i ∉ S) {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : AndGateAcc x y S st sub)
    {k : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ st', AndGateAcc x y (insert i S) st' sub → AuthGMWRunsUnit cap κ ∅ st' sub k P) :
    AuthGMWRunsUnit cap κ ∅ st sub (authGMWEnvP i (.gate 2 (.and 0 1)) >>= fun _ => k) P := by
  have hnone : (st.party i).wireCmd 2 = none := by simpa [hi] using h.cmd i
  let p' := { st.party i with
    wireCmd := Function.update (st.party i).wireCmd 2 (some (.gate (.and 0 1))) }
  have hstep : Machine.closeEval (((AuthGMWR3 cap κ ∅).handle
      (.inl (i, .gate 2 (.and 0 1)))).run (authGMWMkSt st sub)) =
      PMF.pure (none, authGMWMkSt (st.updParty i p') sub) := by
    refine (closeEval_authGMWEnvP_honest (Finset.notMem_empty i) _ st sub).trans ?_
    have h0 : 0 < cap κ := by omega
    have h1 : 1 < cap κ := by omega
    have h2 : 2 < cap κ := by omega
    simp [AuthGMWPartyState.onInput, AuthGMWGateOp.inBounds, h0, h1, h2, hnone, p']
  refine AuthGMWRunsUnit.step_pure hstep (hk _ ?_)
  exact ⟨h.ab.updParty i (by simp +contextual [PartyOnlyWire, p']) rfl,
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, p', h.cmd],
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, p', h.flags]⟩

/-- Pairwise update performed by `closeEval_startWire_and` on one incident edge of wire `2`. -/
private def hmStartAnd (κ : ℕ) (loc : Bool) (hm : HComMulState) (r : Fin 2) : HComMulState :=
  let hm1 := hmUpdBank hm r fun bk =>
    { bk with bits := Function.update bk.bits (mpGMWPairSlot κ 2 .locAnd) (some loc) }
  let pend : AndSlotState := .pending (mpGMWPairSlot κ 0 .share) (mpGMWPairSlot κ 1 .share)
  let hm2 : HComMulState :=
    { hm1 with hcomAnd := hm1.hcomAnd.setAnd r (mpGMWPairSlot κ 2 .locAnd) pend }
  let hm3 := hm2.setMul (mpGMWMulId κ 2 .ab)
    { hm2.mulSlots (mpGMWMulId κ 2 .ab) with
      req := Function.update (hm2.mulSlots (mpGMWMulId κ 2 .ab)).req r
        (some (mpGMWSpecAB κ 2 0 1)) }
  hm3.setMul (mpGMWMulId κ 2 .ba)
    { hm3.mulSlots (mpGMWMulId κ 2 .ba) with
      req := Function.update (hm3.mulSlots (mpGMWMulId κ 2 .ba)).req r
        (some (mpGMWSpecBA κ 2 0 1)) }

private def gLocAnd (κ : ℕ) (loc : Bool) (bk : HComState) : HComState :=
  { bk with bits := Function.update bk.bits (mpGMWPairSlot κ 2 .locAnd) (some loc) }

private theorem hmStartAnd_bank (κ : ℕ) (loc : Bool) (hm : HComMulState) (r r' : Fin 2) :
    (hmStartAnd κ loc hm r).hcomAnd.hcom.bank r' =
      (hmUpdBank hm r (gLocAnd κ loc)).hcomAnd.hcom.bank r' := rfl

private theorem hmStartAnd_mul (κ : ℕ) (loc : Bool) (hm : HComMulState) (r : Fin 2) :
    (hmStartAnd κ loc hm r).mulSlots (mpGMWMulId κ 2 .ab) =
      { hm.mulSlots (mpGMWMulId κ 2 .ab) with
        req := Function.update (hm.mulSlots (mpGMWMulId κ 2 .ab)).req r
          (some (mpGMWSpecAB κ 2 0 1)) } ∧
    (hmStartAnd κ loc hm r).mulSlots (mpGMWMulId κ 2 .ba) =
      { hm.mulSlots (mpGMWMulId κ 2 .ba) with
        req := Function.update (hm.mulSlots (mpGMWMulId κ 2 .ba)).req r
          (some (mpGMWSpecBA κ 2 0 1)) } ∧
    (∀ m, m ≠ mpGMWMulId κ 2 .ab → m ≠ mpGMWMulId κ 2 .ba →
      (hmStartAnd κ loc hm r).mulSlots m = hm.mulSlots m) := by
  have hne : mpGMWMulId κ 2 .ab ≠ mpGMWMulId κ 2 .ba :=
    mpGMWMulId_ne_of trivial trivial (.inr (by rintro ⟨⟩))
  refine ⟨?_, ?_, fun m h1 h2 => ?_⟩
  · simp [hmStartAnd, HComMulState.setMul, HComAndState.setAnd, hmUpdBank, hne]
  · simp [hmStartAnd, HComMulState.setMul, HComAndState.setAnd, hmUpdBank, hne.symm]
  · simp [hmStartAnd, HComMulState.setMul, HComAndState.setAnd, hmUpdBank, h1, h2]

private structure AndStartAcc (x y : Fin 3 → Bool) (S : Finset (Fin 3))
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  ab : AndBase x y st sub
  cmd : ∀ i, (st.party i).wireCmd 2 = some (.gate (.and 0 1)) ∧
    (st.party i).shareCommitted 2 = false
  started : ∀ i, (st.party i).started 2 = decide (i ∈ S)
  loc : ∀ i ∈ S, (st.party i).locAnd 2 = (x i && y i)
  mhLoc : ∀ i, ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 .locAnd) =
    if i ∈ S then some (x i && y i) else none
  mhRest : ∀ i, ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 .share) = none ∧
    ∀ p, ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 (.cross p)) = none
  pLoc : ∀ i j, i ≠ j → ((pairSt sub (edge3 i j)).hcomAnd.hcom.bank (pairRoleOf i j)).bits
    (mpGMWPairSlot κ 2 .locAnd) = if i ∈ S then some (x i && y i) else none
  pRest : ∀ e r, ((pairSt sub e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 .share) = none ∧
    ((pairSt sub e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 .cross) = none ∧
    ((pairSt sub e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 .mulAB) = none ∧
    ((pairSt sub e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 .mulBA) = none
  pAnd : ∀ i j, i ≠ j → (pairSt sub (edge3 i j)).hcomAnd.andSlots (pairRoleOf i j)
    (mpGMWPairSlot κ 2 .locAnd) =
    if i ∈ S then .pending (mpGMWPairSlot κ 0 .share) (mpGMWPairSlot κ 1 .share) else .idle
  pReqAB : ∀ i j, i ≠ j → ((pairSt sub (edge3 i j)).mulSlots (mpGMWMulId κ 2 .ab)).req
    (pairRoleOf i j) = if i ∈ S then some (mpGMWSpecAB κ 2 0 1) else none
  pReqBA : ∀ i j, i ≠ j → ((pairSt sub (edge3 i j)).mulSlots (mpGMWMulId κ 2 .ba)).req
    (pairRoleOf i j) = if i ∈ S then some (mpGMWSpecBA κ 2 0 1) else none
  pMeta : ∀ e, AndMulIdle ((pairSt sub e).mulSlots (mpGMWMulId κ 2 .ab)) ∧
    AndMulIdle ((pairSt sub e).mulSlots (mpGMWMulId κ 2 .ba))

private theorem updPeers_startAnd_bits_ne (sub : AuthGMWSubState 3 cap κ ∅) (i : Fin 3)
    (loc : Bool) (e : Fin (pairCount 3)) (r' : Fin 2) {id : ℕ}
    (hne : id ≠ mpGMWPairSlot κ 2 .locAnd) :
    ((pairSt (updPeers sub i fun _ hm r => hmStartAnd κ loc hm r) e).hcomAnd.hcom.bank r').bits
      id = ((pairSt sub e).hcomAnd.hcom.bank r').bits id := by
  let f := fun (_ : Fin 3) (hm : HComMulState) (r : Fin 2) => hmStartAnd κ loc hm r
  change ((pairSt (updPeers sub i f) e).hcomAnd.hcom.bank r').bits id = _
  rcases pairSt_updPeers_cases sub i f e with ⟨j, _, _, hv⟩ | hv
  · rw [hv, hmStartAnd_bank]
    by_cases hr : r' = pairRoleOf i j
    · subst hr
      rw [hmUpdBank_self]
      exact Function.update_of_ne hne _ _
    · rw [hmUpdBank_ne _ hr]
  · rw [hv]

private theorem updPeers_startAnd_req (sub : AuthGMWSubState 3 cap κ ∅) (mh : MultiHComState 3)
    (i : Fin 3) (loc : Bool) {S : Finset (Fin 3)} {mId : ℕ} {sp : MulSpec}
    (hmul : ∀ hm r, (hmStartAnd κ loc hm r).mulSlots mId =
      { hm.mulSlots mId with req := Function.update (hm.mulSlots mId).req r (some sp) })
    {j k : Fin 3} (hjk : j ≠ k)
    (hprev : ((pairSt sub (edge3 j k)).mulSlots mId).req (pairRoleOf j k) =
      if j ∈ S then some sp else none) :
    ((pairSt (updPeers (Function.update sub 0 mh) i fun _ hm r => hmStartAnd κ loc hm r)
      (edge3 j k)).mulSlots mId).req (pairRoleOf j k) =
      if j ∈ insert i S then some sp else none := by
  let sub0 := Function.update sub 0 mh
  let f := fun (_ : Fin 3) (hm : HComMulState) (r : Fin 2) => hmStartAnd κ loc hm r
  change ((pairSt (updPeers sub0 i f) (edge3 j k)).mulSlots mId).req (pairRoleOf j k) = _
  by_cases hj : j = i
  · subst hj
    rw [pairSt_updPeers_self sub0 hjk f, hmul]
    simp
  · rw [pairSt_updPeers_proj_other (fun hm r => (hm.mulSlots mId).req r) sub0 hj hjk f
      (fun _ hm r r' hr => by
        rw [hmul hm r]
        exact Function.update_of_ne hr _ _), pairSt_update_zero, hprev]
    simp [hj]

private theorem updPeers_startAnd_meta (sub : AuthGMWSubState 3 cap κ ∅) (mh : MultiHComState 3)
    (i : Fin 3) (loc : Bool) (e : Fin (pairCount 3))
    (hprev : AndMulIdle ((pairSt sub e).mulSlots (mpGMWMulId κ 2 .ab)) ∧
      AndMulIdle ((pairSt sub e).mulSlots (mpGMWMulId κ 2 .ba))) :
    let sub' := updPeers (Function.update sub 0 mh) i fun _ hm r => hmStartAnd κ loc hm r
    AndMulIdle ((pairSt sub' e).mulSlots (mpGMWMulId κ 2 .ab)) ∧
      AndMulIdle ((pairSt sub' e).mulSlots (mpGMWMulId κ 2 .ba)) := by
  let sub0 := Function.update sub 0 mh
  let f := fun (_ : Fin 3) (hm : HComMulState) (r : Fin 2) => hmStartAnd κ loc hm r
  change AndMulIdle ((pairSt (updPeers sub0 i f) e).mulSlots _) ∧
    AndMulIdle ((pairSt (updPeers sub0 i f) e).mulSlots _)
  rcases pairSt_updPeers_cases sub0 i f e with ⟨_, _, _, hv⟩ | hv
  · rw [hv, pairSt_update_zero, (hmStartAnd_mul κ loc _ _).1, (hmStartAnd_mul κ loc _ _).2.1]
    exact hprev
  · rw [hv, pairSt_update_zero]
    exact hprev

private theorem andStart_base {x y : Fin 3 → Bool} {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} (hab : AndBase x y st sub) (i : Fin 3) (loc : Bool) :
    let st' := st.updParty i { st.party i with
      started := Function.update (st.party i).started 2 true
      locAnd := Function.update (st.party i).locAnd 2 loc }
    let sub0 := Function.update sub 0 (mhUpdBank (mhSt sub) i fun bk =>
      { bk with bits := Function.update bk.bits (mpGMWMultiSlot 3 κ 2 .locAnd) (some loc) })
    AndBase x y st' (updPeers sub0 i fun _ hm r => hmStartAnd κ loc hm r) := by
  intro st' sub0
  let f := fun (_ : Fin 3) (hm : HComMulState) (r : Fin 2) => hmStartAnd κ loc hm r
  have hwf0 : AuthGMWSubWF cap κ ∅ sub0 :=
    hab.base.wf.mhUpd i _ (fun _ => rfl) (fun _ => rfl)
  have hwf' : AuthGMWSubWF cap κ ∅ (updPeers sub0 i f) :=
    hwf0.updPeers i f
      (fun _ hm r r' => hmUpdBank_cap hm r r' (gLocAnd κ loc) fun _ => rfl)
      (fun _ hm r r' => hmUpdBank_aborted hm r r' (gLocAnd κ loc) fun _ => rfl)
      (fun _ _ _ => rfl)
  have hab0 : AndBase x y st' sub :=
    hab.updParty i (by simp +contextual [PartyOnlyWire]) rfl
  refine hab0.of_sub hwf'
    (fun e r' => by
      simpa only [sub0, pairSt_update_zero] using
        updPeers_startAnd_bits_ne sub0 i loc e r' (mpGMWPairSlot_ne_zero κ 2 .locAnd).symm)
    (fun j w sl hsl hne => by
      rw [mhSt_updPeers, mhSt_update_zero]
      exact mhUpdBank_bits_ne (mhSt sub) i j loc (mpGMWMultiSlot_ne_of hsl trivial
        (hne.imp id fun hn he => hn (.inr (.inl he)))))
    (fun e r' w sl hsl hne => by
      simpa only [sub0, pairSt_update_zero] using
        updPeers_startAnd_bits_ne sub0 i loc e r' (mpGMWPairSlot_ne_of hsl trivial
          (hne.imp id fun hn he => hn (.inr (.inl he)))))
    (fun e m hm h1 h2 => by
      rcases pairSt_updPeers_cases sub0 i f e with ⟨_, _, _, hv⟩ | hv
      · rw [hv, pairSt_update_zero]
        exact (hmStartAnd_mul κ loc _ _).2.2 _
          (mpGMWMulId_ne_of hm trivial (.inr h1)) (mpGMWMulId_ne_of hm trivial (.inr h2))
      · rw [hv, pairSt_update_zero])

private theorem andStartAcc_sub {x y : Fin 3 → Bool} {S : Finset (Fin 3)}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : AndStartAcc x y S st sub) (i : Fin 3) (hi : i ∉ S) :
    let loc := x i && y i
    let st' := st.updParty i { st.party i with
      started := Function.update (st.party i).started 2 true
      locAnd := Function.update (st.party i).locAnd 2 loc }
    let sub0 := Function.update sub 0 (mhUpdBank (mhSt sub) i fun bk =>
      { bk with bits := Function.update bk.bits (mpGMWMultiSlot 3 κ 2 .locAnd) (some loc) })
    let sub' := updPeers sub0 i fun _ hm r => hmStartAnd κ loc hm r
    AndStartAcc x y (insert i S) st' sub' := by
  intro loc st' sub0 sub'
  let f := fun (_ : Fin 3) (hm : HComMulState) (r : Fin 2) => hmStartAnd κ loc hm r
  have hmb : ∀ j (sl : AuthGMWMultiSlot 3), sl.inBounds κ → sl ≠ .locAnd →
      ((mhSt sub').bank j).bits (mpGMWMultiSlot 3 κ 2 sl) =
        ((mhSt sub).bank j).bits (mpGMWMultiSlot 3 κ 2 sl) := fun j _ hsl hne => by
    change ((mhSt (updPeers sub0 i f)).bank j).bits _ = _
    rw [mhSt_updPeers, mhSt_update_zero]
    exact mhUpdBank_bits_ne (mhSt sub) i j loc (mpGMWMultiSlot_ne_of hsl trivial (.inr hne))
  have hpb : ∀ e r' (sl : AuthGMWPairSlot), sl.inBounds κ → sl ≠ .locAnd →
      ((pairSt sub' e).hcomAnd.hcom.bank r').bits (mpGMWPairSlot κ 2 sl) =
        ((pairSt sub e).hcomAnd.hcom.bank r').bits (mpGMWPairSlot κ 2 sl) :=
    fun e r' _ hsl hne => by
    simpa only [sub0, pairSt_update_zero] using
      updPeers_startAnd_bits_ne sub0 i loc e r' (mpGMWPairSlot_ne_of hsl trivial (.inr hne))
  refine ⟨andStart_base h.ab i loc,
    fun j => by by_cases hj : j = i <;> simp [st', AuthGMWHybridState.updParty, hj, h.cmd],
    fun j => by by_cases hj : j = i <;> simp [st', AuthGMWHybridState.updParty, hj, h.started],
    fun j hj => by
      rcases Finset.mem_insert.mp hj with rfl | hm
      · simp [st', AuthGMWHybridState.updParty, loc]
      · simp [st', AuthGMWHybridState.updParty, show j ≠ i from fun e => hi (e ▸ hm), h.loc j hm],
    fun j => ?_,
    fun j => ⟨(hmb j .share trivial (by rintro ⟨⟩)).trans (h.mhRest j).1,
      fun p => (hmb j (.cross p) trivial (by rintro ⟨⟩)).trans ((h.mhRest j).2 p)⟩,
    fun j k hjk => ?_,
    fun e r => ⟨(hpb e r .share trivial (by rintro ⟨⟩)).trans (h.pRest e r).1,
      (hpb e r .cross trivial (by rintro ⟨⟩)).trans (h.pRest e r).2.1,
      (hpb e r .mulAB trivial (by rintro ⟨⟩)).trans (h.pRest e r).2.2.1,
      (hpb e r .mulBA trivial (by rintro ⟨⟩)).trans (h.pRest e r).2.2.2⟩,
    fun j k hjk => ?_,
    fun j k hjk => updPeers_startAnd_req sub _ i loc
      (fun hm r => (hmStartAnd_mul κ loc hm r).1) hjk (h.pReqAB j k hjk),
    fun j k hjk => updPeers_startAnd_req sub _ i loc
      (fun hm r => (hmStartAnd_mul κ loc hm r).2.1) hjk (h.pReqBA j k hjk),
    fun e => updPeers_startAnd_meta sub _ i loc e (h.pMeta e)⟩
  · change ((mhSt (updPeers sub0 i f)).bank j).bits _ = _
    rw [mhSt_updPeers, mhSt_update_zero]
    by_cases hj : j = i
    · subst hj
      simp [mhUpdBank_self, loc]
    · simp [mhUpdBank_ne _ hj, hj, h.mhLoc j]
  · change ((pairSt (updPeers sub0 i f) (edge3 j k)).hcomAnd.hcom.bank _).bits _ = _
    by_cases hj : j = i
    · subst hj
      rw [pairSt_updPeers_self sub0 hjk f]
      simp [f, hmStartAnd, HComMulState.setMul, HComAndState.setAnd, hmUpdBank_self, loc]
    · rw [pairSt_updPeers_proj_other (fun hm r => hm.hcomAnd.hcom.bank r) sub0 hj hjk f
        (fun _ hm _ _ hr => hmUpdBank_ne hm hr (gLocAnd κ loc)), pairSt_update_zero,
        h.pLoc j k hjk]
      simp [hj]
  · change (pairSt (updPeers sub0 i f) (edge3 j k)).hcomAnd.andSlots _ _ = _
    by_cases hj : j = i
    · subst hj
      rw [pairSt_updPeers_self sub0 hjk f]
      simp [f, hmStartAnd, HComMulState.setMul, HComAndState.setAnd]
    · rw [pairSt_updPeers_proj_other (fun hm r => hm.hcomAnd.andSlots r) sub0 hj hjk f
        (fun _ hm r r' hr => by simp [f, hmStartAnd, HComMulState.setMul, HComAndState.setAnd,
          hmUpdBank, hr]), pairSt_update_zero, h.pAnd j k hjk]
      simp [hj]

private theorem step_startAnd {x y : Fin 3 → Bool} (hcap : 3 ≤ cap κ) {S : Finset (Fin 3)}
    (i : Fin 3) (hi : i ∉ S) {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : AndStartAcc x y S st sub)
    {k : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ st' sub', AndStartAcc x y (insert i S) st' sub' →
      AuthGMWRunsUnit cap κ ∅ st' sub' k P) :
    AuthGMWRunsUnit cap κ ∅ st sub
      (authGMWEnvN (.startWire i 2 (.gate (.and 0 1))) >>= fun _ => k) P := by
  have hpeer : ∀ j (hne : i ≠ j),
      ((sub (findPair i j hne).succ).hcomAnd.hcom.bank (pairRoleOf i j)).bits
        (mpGMWPairSlot κ 0 .share) = some ((st.party i).share 0) ∧
      ((sub (findPair i j hne).succ).hcomAnd.hcom.bank (pairRoleOf i j)).bits
        (mpGMWPairSlot κ 1 .share) = some ((st.party i).share 1) ∧
      ((sub (findPair i j hne).succ).hcomAnd.hcom.bank (pairRoleOf i j)).bits
        (mpGMWPairSlot κ 2 .locAnd) = none ∧
      (sub (findPair i j hne).succ).hcomAnd.andSlots (pairRoleOf i j)
        (mpGMWPairSlot κ 2 .locAnd) = .idle ∧
      ((sub (findPair i j hne).succ).mulSlots (mpGMWMulId κ 2 .ab)).req (pairRoleOf i j) = none ∧
      ((sub (findPair i j hne).succ).mulSlots (mpGMWMulId κ 2 .ba)).req (pairRoleOf i j) = none :=
    fun j hne => by
      simp only [sub_succ_hcomAnd, sub_succ_mulSlots, findPair_eq_edge3,
        h.ab.w0.pShare i j hne, h.ab.w0.share i, h.ab.w1.pShare i j hne, h.ab.w1.share i,
        h.pLoc i j hne, h.pAnd i j hne, h.pReqAB i j hne, h.pReqBA i j hne, hi, ↓reduceIte,
        and_self]
  refine AuthGMWRunsUnit.step_pure (closeEval_startWire_and i 2 0 1 h.ab.base.wf
    (Finset.notMem_empty i) (by omega) (by omega) (by omega) (by decide) (by decide)
    (h.ab.base.aborted i) (by simp [h.started i, hi]) (h.ab.rdy01 i).1 (h.ab.rdy01 i).2
    (h.cmd i).1 (by simpa [hi] using h.mhLoc i)
    (hpeer _ (ne_peerA3 i)) (hpeer _ (ne_peerB3 i))) ?_
  have hloc : ((st.party i).share 0 && (st.party i).share 1) = (x i && y i) := by
    rw [h.ab.w0.share i, h.ab.w1.share i]
  simp only [hloc]
  have heq := updPeers_upd0 sub (mhUpdBank (mhSt sub) i fun bk =>
    { bk with bits := Function.update bk.bits (mpGMWMultiSlot 3 κ 2 .locAnd) (some (x i && y i)) })
    i (fun _ hm r => hmStartAnd κ (x i && y i) hm r)
  have hpost := andStartAcc_sub h i hi
  dsimp only at hpost
  rw [← heq] at hpost
  exact hk _ _ hpost

/-! ### `finishAndShare` -/

/-- Pairwise update performed by `closeEval_finishAndShare` on one incident edge of wire `2`. -/
private def hmFinAnd (κ : ℕ) (cj sh : Bool) (hm : HComMulState) (r : Fin 2) : HComMulState :=
  hmUpdBank hm r fun bk =>
    { bk with
      bits := Function.update (Function.update bk.bits (mpGMWPairSlot κ 2 .cross) (some cj))
        (mpGMWPairSlot κ 2 .share) (some sh)
      opened := Function.update bk.opened (mpGMWPairLinCross κ 2) (some false) }

private structure AndFinAcc (x y z : Fin 3 → Bool) (u1 v1 u2 v2 : Fin (pairCount 3) → Bool)
    (S : Finset (Fin 3)) (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) :
    Prop where
  ab : AndBase x y st sub
  cmd : ∀ i, (st.party i).wireCmd 2 = some (.gate (.and 0 1)) ∧ (st.party i).started 2 = true ∧
    (st.party i).locAnd 2 = (x i && y i)
  sc : ∀ i, (st.party i).shareCommitted 2 = decide (i ∈ S)
  sh : ∀ i ∈ S, (st.party i).share 2 = z i
  cs : ∀ i j, i ≠ j → i ∈ S → (st.party i).crossShare (2, j) = crossOf u1 v1 u2 v2 i j
  mhLoc : ∀ i, ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 .locAnd) = some (x i && y i)
  mhSh : ∀ i, ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 .share) =
    if i ∈ S then some (z i) else none
  mhCr : ∀ i j, i ≠ j → ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 (.cross j)) =
    if i ∈ S then some (crossOf u1 v1 u2 v2 i j) else none
  linOp : ∀ i ∈ S, ((mhSt sub).bank i).opened (mpGMWLinAnd κ 2 i) = some false
  pLoc : ∀ i j, i ≠ j → ((pairSt sub (edge3 i j)).hcomAnd.hcom.bank (pairRoleOf i j)).bits
    (mpGMWPairSlot κ 2 .locAnd) = some (x i && y i)
  pSh : ∀ i j, i ≠ j → ((pairSt sub (edge3 i j)).hcomAnd.hcom.bank (pairRoleOf i j)).bits
    (mpGMWPairSlot κ 2 .share) = if i ∈ S then some (z i) else none
  pCr : ∀ i j, i ≠ j → ((pairSt sub (edge3 i j)).hcomAnd.hcom.bank (pairRoleOf i j)).bits
    (mpGMWPairSlot κ 2 .cross) = if i ∈ S then some (crossOf u1 v1 u2 v2 i j) else none
  crossOp : ∀ i j, i ≠ j → i ∈ S →
    ((pairSt sub (edge3 i j)).hcomAnd.hcom.bank (pairRoleOf i j)).opened
      (mpGMWPairLinCross κ 2) = some false
  andPend : ∀ e r, (pairSt sub e).hcomAnd.andSlots r (mpGMWPairSlot κ 2 .locAnd) =
    .pending (mpGMWPairSlot κ 0 .share) (mpGMWPairSlot κ 1 .share)
  muls : ∀ e, ((pairSt sub e).mulSlots (mpGMWMulId κ 2 .ab)).delivered = (fun _ => true) ∧
    ((pairSt sub e).mulSlots (mpGMWMulId κ 2 .ab)).shares = some (u1 e, v1 e) ∧
    ((pairSt sub e).mulSlots (mpGMWMulId κ 2 .ba)).delivered = (fun _ => true) ∧
    ((pairSt sub e).mulSlots (mpGMWMulId κ 2 .ba)).shares = some (u2 e, v2 e) ∧
    (∀ r, ((pairSt sub e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 .mulAB) =
        some (if r = 0 then u1 e else v1 e) ∧
      ((pairSt sub e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 .mulBA) =
        some (if r = 0 then u2 e else v2 e))

private def mhFinAnd (κ : ℕ) (i : Fin 3) (ci : Fin 3 → Bool) (zi : Bool)
    (mh : MultiHComState 3) : MultiHComState 3 :=
  mhUpdBank mh i fun bk =>
    { bk with
      bits := Function.update (Function.update (Function.update bk.bits
        (mpGMWMultiSlot 3 κ 2 (.cross (peerA3 i))) (some (ci (peerA3 i))))
        (mpGMWMultiSlot 3 κ 2 (.cross (peerB3 i))) (some (ci (peerB3 i))))
        (mpGMWMultiSlot 3 κ 2 .share) (some zi)
      opened := Function.update bk.opened (mpGMWLinAnd κ 2 i) (some false) }

private theorem mhFinAnd_bits_ne (mh : MultiHComState 3) (i j : Fin 3) (ci : Fin 3 → Bool)
    (zi : Bool) {id : ℕ} (h1 : id ≠ mpGMWMultiSlot 3 κ 2 .share)
    (h2 : id ≠ mpGMWMultiSlot 3 κ 2 (.cross (peerA3 i)))
    (h3 : id ≠ mpGMWMultiSlot 3 κ 2 (.cross (peerB3 i))) :
    ((mhFinAnd κ i ci zi mh).bank j).bits id = (mh.bank j).bits id := by
  by_cases hj : j = i
  · subst hj
    simp [mhFinAnd, mhUpdBank_self, h1, h2, h3]
  · simp [mhFinAnd, mhUpdBank_ne _ hj]

private theorem updPeers_finAnd_bits_ne (sub : AuthGMWSubState 3 cap κ ∅) (i : Fin 3)
    (ci : Fin 3 → Bool) (zi : Bool) (e : Fin (pairCount 3)) (r' : Fin 2) {id : ℕ}
    (h1 : id ≠ mpGMWPairSlot κ 2 .share) (h2 : id ≠ mpGMWPairSlot κ 2 .cross) :
    ((pairSt (updPeers sub i fun j hm r => hmFinAnd κ (ci j) zi hm r) e).hcomAnd.hcom.bank r').bits
      id = ((pairSt sub e).hcomAnd.hcom.bank r').bits id := by
  let f := fun (j : Fin 3) (hm : HComMulState) (r : Fin 2) => hmFinAnd κ (ci j) zi hm r
  change ((pairSt (updPeers sub i f) e).hcomAnd.hcom.bank r').bits id = _
  rcases pairSt_updPeers_cases sub i f e with ⟨j, _, _, hv⟩ | hv
  · rw [hv]
    by_cases hr : r' = pairRoleOf i j
    · subst hr
      simp [f, hmFinAnd, hmUpdBank_self, h1, h2]
    · simp [f, hmFinAnd, hmUpdBank_ne _ hr]
  · rw [hv]

private theorem updPeers_finAnd_mulSlots (sub : AuthGMWSubState 3 cap κ ∅) (i : Fin 3)
    (ci : Fin 3 → Bool) (zi : Bool) (e : Fin (pairCount 3)) :
    (pairSt (updPeers sub i fun j hm r => hmFinAnd κ (ci j) zi hm r) e).mulSlots =
      (pairSt sub e).mulSlots := by
  let f := fun (j : Fin 3) (hm : HComMulState) (r : Fin 2) => hmFinAnd κ (ci j) zi hm r
  change (pairSt (updPeers sub i f) e).mulSlots = _
  rcases pairSt_updPeers_cases sub i f e with ⟨_, _, _, hv⟩ | hv <;> rw [hv]
  rfl

private theorem andFin_base {x y : Fin 3 → Bool} {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} (hab : AndBase x y st sub) (i : Fin 3)
    (ci : Fin 3 → Bool) (zi : Bool) (cross : Fin 3 → Bool) :
    let st' := st.updParty i { st.party i with
      shareCommitted := Function.update (st.party i).shareCommitted 2 true
      share := Function.update (st.party i).share 2 zi
      crossShare := fun k => if k.1 = 2 then cross k.2 else (st.party i).crossShare k }
    let sub0 := Function.update sub 0 (mhFinAnd κ i ci zi (mhSt sub))
    AndBase x y st' (updPeers sub0 i fun j hm r => hmFinAnd κ (ci j) zi hm r) := by
  intro st' sub0
  let f := fun (j : Fin 3) (hm : HComMulState) (r : Fin 2) => hmFinAnd κ (ci j) zi hm r
  have hwf0 : AuthGMWSubWF cap κ ∅ sub0 :=
    hab.base.wf.mhUpd i _ (fun _ => rfl) (fun _ => rfl)
  have hwf' : AuthGMWSubWF cap κ ∅ (updPeers sub0 i f) :=
    hwf0.updPeers i f
      (fun _ hm r r' => hmUpdBank_cap hm r r' _ fun _ => rfl)
      (fun _ hm r r' => hmUpdBank_aborted hm r r' _ fun _ => rfl) (fun _ _ _ => rfl)
  have hab0 : AndBase x y st' sub :=
    hab.updParty i (by simp +contextual [PartyOnlyWire]) rfl
  refine hab0.of_sub hwf'
    (fun e r' => by
      simpa only [sub0, pairSt_update_zero] using updPeers_finAnd_bits_ne sub0 i ci zi e r'
        (mpGMWPairSlot_ne_zero κ 2 _).symm (mpGMWPairSlot_ne_zero κ 2 _).symm)
    (fun j w sl hsl hne => by
      rw [mhSt_updPeers, mhSt_update_zero]
      exact mhFinAnd_bits_ne (mhSt sub) i j ci zi
        (mpGMWMultiSlot_ne_of hsl trivial (hne.imp id fun hn he => hn (.inl he)))
        (mpGMWMultiSlot_ne_of hsl trivial (hne.imp id fun hn he => hn (.inr (.inr ⟨_, he⟩))))
        (mpGMWMultiSlot_ne_of hsl trivial (hne.imp id fun hn he => hn (.inr (.inr ⟨_, he⟩)))))
    (fun e r' w sl hsl hne => by
      simpa only [sub0, pairSt_update_zero] using updPeers_finAnd_bits_ne sub0 i ci zi e r'
        (mpGMWPairSlot_ne_of hsl trivial (hne.imp id fun hn he => hn (.inl he)))
        (mpGMWPairSlot_ne_of hsl trivial
          (hne.imp id fun hn he => hn (.inr (.inr (.inr (.inr he)))))))
    (fun e _ _ _ _ => by
      have hm := updPeers_finAnd_mulSlots sub0 i ci zi e
      rw [pairSt_update_zero] at hm
      exact congrFun hm _)

private theorem andFin_pair_bank (sub : AuthGMWSubState 3 cap κ ∅) (mh : MultiHComState 3)
    (i : Fin 3) (ci : Fin 3 → Bool) (zi : Bool) {j k : Fin 3} (hjk : j ≠ k) :
    let sub' := updPeers (Function.update sub 0 mh) i fun p hm r => hmFinAnd κ (ci p) zi hm r
    let bk := (pairSt sub' (edge3 j k)).hcomAnd.hcom.bank (pairRoleOf j k)
    let bk0 := (pairSt sub (edge3 j k)).hcomAnd.hcom.bank (pairRoleOf j k)
    bk.bits (mpGMWPairSlot κ 2 .share) =
      (if j = i then some zi else bk0.bits (mpGMWPairSlot κ 2 .share)) ∧
    bk.bits (mpGMWPairSlot κ 2 .cross) =
      (if j = i then some (ci k) else bk0.bits (mpGMWPairSlot κ 2 .cross)) ∧
    bk.opened (mpGMWPairLinCross κ 2) =
      (if j = i then some false else bk0.opened (mpGMWPairLinCross κ 2)) := by
  let sub0 := Function.update sub 0 mh
  let f := fun (p : Fin 3) (hm : HComMulState) (r : Fin 2) => hmFinAnd κ (ci p) zi hm r
  by_cases hj : j = i
  · subst hj
    dsimp only
    rw [pairSt_updPeers_self sub0 hjk f]
    simp [f, hmFinAnd, hmUpdBank_self]
  · have ho := pairSt_updPeers_proj_other (fun hm r => hm.hcomAnd.hcom.bank r) sub0 hj hjk f
      (fun _ hm _ _ hr => hmUpdBank_ne hm hr _)
    dsimp only
    rw [ho, pairSt_update_zero]
    simp [hj]

private theorem andFin_mh_bank (mh : MultiHComState 3) (i j : Fin 3) (ci : Fin 3 → Bool)
    (zi : Bool) :
    ((mhFinAnd κ i ci zi mh).bank j).bits (mpGMWMultiSlot 3 κ 2 .locAnd) =
      (mh.bank j).bits (mpGMWMultiSlot 3 κ 2 .locAnd) ∧
    ((mhFinAnd κ i ci zi mh).bank j).bits (mpGMWMultiSlot 3 κ 2 .share) =
      (if j = i then some zi else (mh.bank j).bits (mpGMWMultiSlot 3 κ 2 .share)) ∧
    (∀ k, j ≠ k → ((mhFinAnd κ i ci zi mh).bank j).bits (mpGMWMultiSlot 3 κ 2 (.cross k)) =
      if j = i then some (ci k) else (mh.bank j).bits (mpGMWMultiSlot 3 κ 2 (.cross k))) ∧
    ((mhFinAnd κ i ci zi mh).bank j).opened (mpGMWLinAnd κ 2 j) =
      if j = i then some false else (mh.bank j).opened (mpGMWLinAnd κ 2 j) := by
  refine ⟨mhFinAnd_bits_ne mh i j ci zi
      (mpGMWMultiSlot_ne_of (s₁ := .locAnd) (s₂ := .share) trivial trivial (.inr (by rintro ⟨⟩)))
      (mpGMWMultiSlot_ne_of (s₁ := .locAnd) (s₂ := .cross (peerA3 i))
        trivial trivial (.inr (by rintro ⟨⟩)))
      (mpGMWMultiSlot_ne_of (s₁ := .locAnd) (s₂ := .cross (peerB3 i))
        trivial trivial (.inr (by rintro ⟨⟩))), ?_, fun k hjk => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      simp [mhFinAnd, mhUpdBank_self]
    · simp [mhFinAnd, mhUpdBank_ne _ hj, hj]
  · by_cases hj : j = i
    · subst hj
      rcases eq_peerA3_or_peerB3 hjk with rfl | rfl <;>
        simp [mhFinAnd, mhUpdBank_self, peerA3_ne_peerB3]
    · simp [mhFinAnd, mhUpdBank_ne _ hj, hj]
  · by_cases hj : j = i
    · subst hj
      simp [mhFinAnd, mhUpdBank_self]
    · simp [mhFinAnd, mhUpdBank_ne _ hj, hj]

private theorem andFinAcc_sub {x y z : Fin 3 → Bool} {u1 v1 u2 v2 : Fin (pairCount 3) → Bool}
    {S : Finset (Fin 3)} {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : AndFinAcc x y z u1 v1 u2 v2 S st sub) (i : Fin 3) (hi : i ∉ S) :
    let c := crossOf u1 v1 u2 v2
    let cross := Function.update (Function.update (fun _ : Fin 3 => false) (peerA3 i)
      (c i (peerA3 i))) (peerB3 i) (c i (peerB3 i))
    let st' := st.updParty i { st.party i with
      shareCommitted := Function.update (st.party i).shareCommitted 2 true
      share := Function.update (st.party i).share 2 (z i)
      crossShare := fun k => if k.1 = 2 then cross k.2 else (st.party i).crossShare k }
    let sub0 := Function.update sub 0 (mhUpdBank (mhSt sub) i fun bk =>
      { bk with
        bits := Function.update (Function.update (Function.update bk.bits
          (mpGMWMultiSlot 3 κ 2 (.cross (peerA3 i))) (some (c i (peerA3 i))))
          (mpGMWMultiSlot 3 κ 2 (.cross (peerB3 i))) (some (c i (peerB3 i))))
          (mpGMWMultiSlot 3 κ 2 .share) (some (z i))
        opened := Function.update bk.opened (mpGMWLinAnd κ 2 i) (some false) })
    let sub' := updPeers sub0 i fun j hm r => hmFinAnd κ (c i j) (z i) hm r
    AndFinAcc x y z u1 v1 u2 v2 (insert i S) st' sub' := by
  intro c cross st' sub0 sub'
  let f := fun (j : Fin 3) (hm : HComMulState) (r : Fin 2) => hmFinAnd κ (c i j) (z i) hm r
  have hpb : ∀ e r' (sl : AuthGMWPairSlot), sl.inBounds κ → sl ≠ .share → sl ≠ .cross →
      ((pairSt sub' e).hcomAnd.hcom.bank r').bits (mpGMWPairSlot κ 2 sl) =
        ((pairSt sub e).hcomAnd.hcom.bank r').bits (mpGMWPairSlot κ 2 sl) :=
    fun e r' _ hsl h1 h2 => by
      simpa only [sub0, pairSt_update_zero] using updPeers_finAnd_bits_ne sub0 i (c i) (z i) e r'
        (mpGMWPairSlot_ne_of hsl trivial (.inr h1)) (mpGMWPairSlot_ne_of hsl trivial (.inr h2))
  have hmul : ∀ e, (pairSt sub' e).mulSlots = (pairSt sub e).mulSlots := fun e => by
    simpa only [sub0, pairSt_update_zero] using updPeers_finAnd_mulSlots sub0 i (c i) (z i) e
  have hmh : mhSt sub' = mhFinAnd κ i (c i) (z i) (mhSt sub) :=
    (mhSt_updPeers sub0 i f).trans (by simp only [sub0, mhSt_update_zero, mhFinAnd])
  have hmb := fun j => andFin_mh_bank (κ := κ) (mhSt sub) i j (c i) (z i)
  have hbk := fun {j k : Fin 3} (hjk : j ≠ k) =>
    andFin_pair_bank sub (mhFinAnd κ i (c i) (z i) (mhSt sub)) i (c i) (z i) hjk
  refine ⟨andFin_base h.ab i (c i) (z i) cross,
    fun j => by by_cases hj : j = i <;> simp [st', AuthGMWHybridState.updParty, hj, h.cmd],
    fun j => by by_cases hj : j = i <;> simp [st', AuthGMWHybridState.updParty, hj, h.sc],
    fun j hj => by
      rcases Finset.mem_insert.mp hj with rfl | hm
      · simp [st', AuthGMWHybridState.updParty]
      · simp [st', AuthGMWHybridState.updParty, show j ≠ i from fun e => hi (e ▸ hm), h.sh j hm],
    fun j k hjk hj => by
      rcases Finset.mem_insert.mp hj with rfl | hm
      · rcases eq_peerA3_or_peerB3 hjk with rfl | rfl <;>
          simp [st', AuthGMWHybridState.updParty, cross, peerA3_ne_peerB3, c]
      · simp [st', AuthGMWHybridState.updParty, show j ≠ i from fun e => hi (e ▸ hm),
          h.cs j k hjk hm],
    fun j => by rw [hmh, (hmb j).1, h.mhLoc j],
    fun j => by
      rw [hmh, (hmb j).2.1, h.mhSh j]
      by_cases hj : j = i <;> simp [hj],
    fun j k hjk => by
      rw [hmh, (hmb j).2.2.1 k hjk, h.mhCr j k hjk]
      by_cases hj : j = i <;> simp [hj, c],
    fun j hj => by
      rw [hmh, (hmb j).2.2.2]
      rcases Finset.mem_insert.mp hj with rfl | hm
      · simp
      · simp [show j ≠ i from fun e => hi (e ▸ hm), h.linOp j hm],
    fun j k hjk => (hpb _ _ .locAnd trivial (by rintro ⟨⟩) (by rintro ⟨⟩)).trans (h.pLoc j k hjk),
    fun j k hjk => ((hbk hjk).1).trans (by
      rw [h.pSh j k hjk]
      by_cases hj : j = i <;> simp [hj]),
    fun j k hjk => ((hbk hjk).2.1).trans (by
      rw [h.pCr j k hjk]
      by_cases hj : j = i <;> simp [hj, c]),
    fun j k hjk hj => ((hbk hjk).2.2).trans (by
      rcases Finset.mem_insert.mp hj with rfl | hm
      · simp
      · simp [show j ≠ i from fun e => hi (e ▸ hm), h.crossOp j k hjk hm]),
    fun e r => by
      change (pairSt (updPeers sub0 i f) e).hcomAnd.andSlots r _ = _
      rcases pairSt_updPeers_cases sub0 i f e with ⟨_, _, _, hv⟩ | hv <;>
        rw [hv, pairSt_update_zero] <;> exact h.andPend e r,
    fun e => ⟨hmul e ▸ (h.muls e).1, hmul e ▸ (h.muls e).2.1, hmul e ▸ (h.muls e).2.2.1,
      hmul e ▸ (h.muls e).2.2.2.1, fun r =>
        ⟨(hpb e r .mulAB trivial (by rintro ⟨⟩) (by rintro ⟨⟩)).trans ((h.muls e).2.2.2.2 r).1,
          (hpb e r .mulBA trivial (by rintro ⟨⟩) (by rintro ⟨⟩)).trans ((h.muls e).2.2.2.2 r).2⟩⟩⟩

private theorem step_finishAnd {x y z : Fin 3 → Bool} {u1 v1 u2 v2 : Fin (pairCount 3) → Bool}
    (hw2 : 2 < cap κ)
    (hz : ∀ i, z i = ((x i && y i) ^^
      (crossOf u1 v1 u2 v2 i (peerA3 i) ^^ crossOf u1 v1 u2 v2 i (peerB3 i))))
    {S : Finset (Fin 3)} (i : Fin 3) (hi : i ∉ S)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : AndFinAcc x y z u1 v1 u2 v2 S st sub)
    {k : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ st' sub', AndFinAcc x y z u1 v1 u2 v2 (insert i S) st' sub' →
      AuthGMWRunsUnit cap κ ∅ st' sub' k P) :
    AuthGMWRunsUnit cap κ ∅ st sub (authGMWEnvN (.finishAndShare i 2) >>= fun _ => k) P := by
  let eA := edge3 i (peerA3 i)
  let eB := edge3 i (peerB3 i)
  have hpeer : ∀ j (hne : i ≠ j),
      let e := findPair i j hne
      let r := pairRoleOf i j
      ((sub e.succ).mulSlots (mpGMWMulId κ 2 .ab)).delivered r = true ∧
      ((sub e.succ).mulSlots (mpGMWMulId κ 2 .ab)).shares =
        some (u1 (edge3 i j), v1 (edge3 i j)) ∧
      ((sub e.succ).mulSlots (mpGMWMulId κ 2 .ba)).delivered r = true ∧
      ((sub e.succ).mulSlots (mpGMWMulId κ 2 .ba)).shares =
        some (u2 (edge3 i j), v2 (edge3 i j)) ∧
      ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 .cross) = none ∧
      ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 .share) = none ∧
      ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 .mulAB) =
        some (if r = 0 then u1 (edge3 i j) else v1 (edge3 i j)) ∧
      ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 .mulBA) =
        some (if r = 0 then u2 (edge3 i j) else v2 (edge3 i j)) := fun j hne => by
    have hm := h.muls (edge3 i j)
    dsimp only
    simp only [sub_succ_mulSlots, sub_succ_hcomAnd, findPair_eq_edge3, hm.1, hm.2.1, hm.2.2.1,
      hm.2.2.2.1, (hm.2.2.2.2 (pairRoleOf i j)).1, (hm.2.2.2.2 (pairRoleOf i j)).2,
      h.pCr i j hne, h.pSh i j hne, hi, ↓reduceIte, and_self]
  refine AuthGMWRunsUnit.step_pure (closeEval_finishAndShare i 2 0 1
    (u1 eA) (v1 eA) (u2 eA) (v2 eA) (u1 eB) (v1 eB) (u2 eB) (v2 eB)
    h.ab.base.wf (Finset.notMem_empty i) hw2 (h.ab.base.aborted i) (h.cmd i).2.1
    (by simp [h.sc i, hi]) (h.cmd i).1 (by
      rw [(h.cmd i).2.2]
      exact h.mhLoc i)
    (by simpa [hi] using h.mhCr i (peerA3 i) (ne_peerA3 i))
    (by simpa [hi] using h.mhCr i (peerB3 i) (ne_peerB3 i))
    (by simpa [hi] using h.mhSh i) (hpeer _ (ne_peerA3 i)) (hpeer _ (ne_peerB3 i))) ?_
  let c := crossOf u1 v1 u2 v2
  have hsh : ((st.party i).locAnd 2 ^^ (c i (peerA3 i) ^^ c i (peerB3 i))) = z i := by
    rw [(h.cmd i).2.2, hz i]
  have heq := updPeers_upd0 sub (mhUpdBank (mhSt sub) i fun bk =>
    { bk with
      bits := Function.update (Function.update (Function.update bk.bits
        (mpGMWMultiSlot 3 κ 2 (.cross (peerA3 i))) (some (c i (peerA3 i))))
        (mpGMWMultiSlot 3 κ 2 (.cross (peerB3 i))) (some (c i (peerB3 i))))
        (mpGMWMultiSlot 3 κ 2 .share) (some (z i))
      opened := Function.update bk.opened (mpGMWLinAnd κ 2 i) (some false) })
    i (fun j hm r => hmFinAnd κ (c i j) (z i) hm r)
  have hpost := andFinAcc_sub h i hi
  dsimp only at hpost
  dsimp only [c] at heq
  rw [← heq, ← hsh] at hpost
  exact hk _ _ hpost

/-! ### `envHonestAndStart`, syncs, and `envHonestAndDeliver` -/

private structure AndStartPost (x y z : Fin 3 → Bool) (c : Fin 3 → Fin 3 → Bool)
    (K : AuthGMWSyncKind → Prop) (st : AuthGMWHybridState 3)
    (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  base : HonestBase st sub
  w0 : WireShared 0 (.input 0) x st sub
  w1 : WireShared 1 (.input 1) y st sub
  w2 : WireShared 2 (.gate (.and 0 1)) z st sub
  notRdy2 : ∀ i, (st.party i).ready 2 = false
  openFresh : OpenFresh st sub
  sacFresh : SacFresh 0 st sub
  loc : ∀ i, (st.party i).locAnd 2 = (x i && y i) ∧
    ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 .locAnd) = some (x i && y i)
  pLoc : ∀ i j, i ≠ j → ((pairSt sub (edge3 i j)).hcomAnd.hcom.bank (pairRoleOf i j)).bits
    (mpGMWPairSlot κ 2 .locAnd) = some (x i && y i)
  cross : ∀ i j, i ≠ j → (st.party i).crossShare (2, j) = c i j ∧
    ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 (.cross j)) = some (c i j) ∧
    ((pairSt sub (edge3 i j)).hcomAnd.hcom.bank (pairRoleOf i j)).bits
      (mpGMWPairSlot κ 2 .cross) = some (c i j)
  andPend : ∀ e r, (pairSt sub e).hcomAnd.andSlots r (mpGMWPairSlot κ 2 .locAnd) =
    .pending (mpGMWPairSlot κ 0 .share) (mpGMWPairSlot κ 1 .share)
  crossOp : ∀ e r, ((pairSt sub e).hcomAnd.hcom.bank r).opened (mpGMWPairLinCross κ 2) = some false
  linOp : ∀ j, ((mhSt sub).bank j).opened (mpGMWLinAnd κ 2 j) = some false
  syncFresh : SyncFresh 2 K st sub

private theorem AndStartPost.of_sync {x y z : Fin 3 → Bool} {c : Fin 3 → Fin 3 → Bool}
    {K : AuthGMWSyncKind → Prop} {k : AuthGMWSyncKind}
    {st st' : AuthGMWHybridState 3} {sub sub' : AuthGMWSubState 3 cap κ ∅}
    (h : AndStartPost x y z c K st sub) (hk : ∀ t, AuthGMWSyncKind.sacMask t ≠ k)
    (he : SyncEffect k 2 st st' sub sub') :
    AndStartPost x y z c (fun k' => K k' ∧ k' ≠ k) st' sub' := by
  obtain ⟨_, _, _, hparty⟩ := he.party
  refine ⟨he.wireFrame.base h.base, he.wireShared h.w0, he.wireShared h.w1, he.wireShared h.w2,
    fun i => by simpa only [hparty i] using h.notRdy2 i,
    he.openFresh h.openFresh, he.sacFresh (fun t _ => hk t) h.sacFresh,
    fun i => ⟨by simpa only [hparty i] using (h.loc i).1,
      (he.mhBits i 2 .locAnd trivial (.inr fun _ _ => by rintro ⟨⟩)).trans (h.loc i).2⟩,
    fun i j hij => (he.pBits _ _ 2 .locAnd trivial (.inr fun _ => by rintro ⟨⟩)).trans
      (h.pLoc i j hij),
    fun i j hij => ⟨by simpa only [hparty i] using (h.cross i j hij).1,
      (he.mhBits i 2 (.cross j) trivial (.inr fun _ _ => by rintro ⟨⟩)).trans (h.cross i j hij).2.1,
      (he.pBits _ _ 2 .cross trivial (.inr fun _ => by rintro ⟨⟩)).trans (h.cross i j hij).2.2⟩,
    fun e r => (congrFun (congrFun (he.pAnd e) r) _).trans (h.andPend e r),
    fun e r => he.pOpened e r _ false (fun r' ch _ => mpGMWPairLinCross_ne_pairCheck κ 2 r' k ch)
      (h.crossOp e r),
    fun j => he.mhOpened j _ false (fun v' r ch _ =>
      mpGMWLinAnd_ne_of_length (mpGMWSyncCheckIds_length_ne_four κ 2 r v' k ch)) (h.linOp j),
    h.syncFresh.of_sync he⟩

private theorem andStartAcc_req (sub : AuthGMWSubState 3 cap κ ∅) (mId : ℕ) (sp : MulSpec)
    (hreq : ∀ i j, i ≠ j → ((pairSt sub (edge3 i j)).mulSlots mId).req (pairRoleOf i j) =
      if i ∈ ({2, 1, 0} : Finset (Fin 3)) then some sp else none)
    (hmeta : ∀ e, AndMulIdle ((pairSt sub e).mulSlots mId)) (e : Fin (pairCount 3)) :
    (pairSt sub e).mulSlots mId = { req := fun _ => some sp } := by
  have hr := forall_edge_role_of_peers
    (P := fun e' r => ((pairSt sub e').mulSlots mId).req r = some sp)
    (fun i j hij => by simpa [fin3_mem_210 i] using hreq i j hij) e
  exact mulSlot_eq_req_both (hr 0) (hr 1) (hmeta e).1 (hmeta e).2.1
    (hmeta e).2.2.1 (hmeta e).2.2.2

private theorem andFinAcc_of_crossMul {x y : Fin 3 → Bool} (z : Fin 3 → Bool)
    {u1 v1 u2 v2 : Fin (pairCount 3) → Bool} {stS : AuthGMWHybridState 3}
    {subS subM : AuthGMWSubState 3 cap κ ∅} (hs3 : AndStartAcc x y {2, 1, 0} stS subS)
    (hcm : CrossMulPost (mpGMWMulId κ 2 .ab) (mpGMWMulId κ 2 .ba)
      (mpGMWPairSlot κ 2 .mulAB) (mpGMWPairSlot κ 2 .mulBA) x y u1 v1 u2 v2 subS subM) :
    AndFinAcc x y z u1 v1 u2 v2 ∅ stS subM := by
  have habM : AndBase x y stS subM :=
    hs3.ab.of_sub hcm.wf
      (fun e r => hcm.bitsOther e r _ (mpGMWPairSlot_ne_zero κ 2 _).symm
        (mpGMWPairSlot_ne_zero κ 2 _).symm)
      (fun _ _ _ _ _ => by rw [hcm.mh])
      (fun e r w sl hsl hne => hcm.bitsOther e r _
        (mpGMWPairSlot_ne_of hsl trivial (hne.imp id fun hn he => hn (.inr (.inr (.inl he)))))
        (mpGMWPairSlot_ne_of hsl trivial
          (hne.imp id fun hn he => hn (.inr (.inr (.inr (.inl he)))))))
      (fun e m hm h1 h2 => hcm.mulOther e _
        (mpGMWMulId_ne_of hm trivial (.inr h1)) (mpGMWMulId_ne_of hm trivial (.inr h2)))
  have hbo : ∀ e r (sl : AuthGMWPairSlot), sl.inBounds κ → sl ≠ .mulAB → sl ≠ .mulBA →
      ((pairSt subM e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 sl) =
        ((pairSt subS e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 sl) :=
    fun e r sl hsl h1 h2 => hcm.bitsOther e r _
      (mpGMWPairSlot_ne_of hsl trivial (.inr h1)) (mpGMWPairSlot_ne_of hsl trivial (.inr h2))
  exact ⟨habM, fun i => ⟨(hs3.cmd i).1, by simp [hs3.started i, fin3_mem_210 i],
      hs3.loc i (fin3_mem_210 i)⟩,
    fun i => by simp [(hs3.cmd i).2], fun _ hm => absurd hm (Finset.notMem_empty _),
    fun _ _ _ hm => absurd hm (Finset.notMem_empty _),
    fun i => by simpa [hcm.mh, fin3_mem_210 i] using hs3.mhLoc i,
    fun i => by simp [hcm.mh, (hs3.mhRest i).1],
    fun i j _ => by simp [hcm.mh, (hs3.mhRest i).2 j],
    fun _ hm => absurd hm (Finset.notMem_empty _),
    fun i j hij => (hbo _ _ .locAnd trivial (by rintro ⟨⟩) (by rintro ⟨⟩)).trans
      (by simpa [fin3_mem_210 i] using hs3.pLoc i j hij),
    fun i j _ => by
      simpa using (hbo _ _ .share trivial (by rintro ⟨⟩) (by rintro ⟨⟩)).trans (hs3.pRest _ _).1,
    fun i j _ => by
      simpa using (hbo _ _ .cross trivial (by rintro ⟨⟩) (by rintro ⟨⟩)).trans
        (hs3.pRest _ _).2.1,
    fun _ _ _ hm => absurd hm (Finset.notMem_empty _),
    fun e r => (congrFun (congrFun (hcm.andEq e) r) _).trans
      (forall_edge_role_of_peers
        (P := fun e' r' => (pairSt subS e').hcomAnd.andSlots r' (mpGMWPairSlot κ 2 .locAnd) =
          .pending (mpGMWPairSlot κ 0 .share) (mpGMWPairSlot κ 1 .share))
        (fun i j hij => by simpa [fin3_mem_210 i] using hs3.pAnd i j hij) e r),
    fun e => ⟨(hcm.mul1 e).1, (hcm.mul1 e).2, (hcm.mul2 e).1, (hcm.mul2 e).2,
      fun r => ⟨hcm.out1 e r, hcm.out2 e r⟩⟩⟩

private theorem andStartPost_of_fin {x y z : Fin 3 → Bool}
    {u1 v1 u2 v2 : Fin (pairCount 3) → Bool} {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} (hf3 : AndFinAcc x y z u1 v1 u2 v2 {2, 1, 0} st sub) :
    AndStartPost x y z (crossOf u1 v1 u2 v2) (fun _ => True) st sub :=
  ⟨hf3.ab.base, hf3.ab.w0, hf3.ab.w1,
    ⟨fun i => (hf3.cmd i).1, fun i => (hf3.cmd i).2.1,
      fun i => by simp [hf3.sc i, fin3_mem_210 i], fun i => hf3.sh i (fin3_mem_210 i),
      fun i => by simpa [fin3_mem_210 i] using hf3.mhSh i,
      fun i j hij => by simpa [fin3_mem_210 i] using hf3.pSh i j hij⟩,
    hf3.ab.notRdy2, hf3.ab.openFresh, hf3.ab.sacFresh,
    fun i => ⟨(hf3.cmd i).2.2, hf3.mhLoc i⟩, hf3.pLoc,
    fun i j hij => ⟨hf3.cs i j hij (fin3_mem_210 i),
      by simpa [fin3_mem_210 i] using hf3.mhCr i j hij,
      by simpa [fin3_mem_210 i] using hf3.pCr i j hij⟩,
    hf3.andPend,
    forall_edge_role_of_peers fun i j hij => hf3.crossOp i j hij (fin3_mem_210 i),
    fun j => hf3.linOp j (fin3_mem_210 j), hf3.ab.syncFresh⟩

private theorem runs_envHonestAndStart {x y : Fin 3 → Bool} (hcap : 3 ≤ cap κ)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hb : HonestBase st sub) (hw0 : WireShared 0 (.input 0) x st sub)
    (hw1 : WireShared 1 (.input 1) y st sub)
    (hr0 : ∀ i, (st.party i).ready 0 = true) (hr1 : ∀ i, (st.party i).ready 1 = true)
    (hf : WireFresh 2 st sub) :
    AuthGMWRunsUnit cap κ ∅ st sub (envHonestAndStart κ) fun st' sub' =>
      ∃ z c, xor3 z = (xor3 x && xor3 y) ∧ AndStartPost x y z c (fun _ => True) st' sub' := by
  have hw2 : 2 < cap κ := by omega
  unfold envHonestAndStart
  have hg0 : AndGateAcc x y ∅ st sub :=
    ⟨AndBase.of_fresh hb hw0 hw1 hr0 hr1 hf, fun i => by simp [hf.wireCmd i],
      fun i => ⟨hf.started i, hf.shareCommitted i⟩⟩
  refine step_gateAnd hcap 0 (by decide) hg0 fun _ hg1 => ?_
  refine step_gateAnd hcap 1 (by decide) hg1 fun _ hg2 => ?_
  refine step_gateAnd hcap 2 (by decide) hg2 fun stG hg3 => ?_
  have hs0 : AndStartAcc x y ∅ stG sub :=
    ⟨hg3.ab, fun i => ⟨by simpa [fin3_mem_210 i] using hg3.cmd i, (hg3.flags i).2⟩,
      fun i => by simp [(hg3.flags i).1], fun _ hm => absurd hm (Finset.notMem_empty _),
      fun i => by simp [hf.mhBits i .locAnd trivial],
      fun i => ⟨hf.mhBits i .share trivial, fun p => hf.mhBits i (.cross p) trivial⟩,
      fun i j _ => by simp [hf.pBits _ _ .locAnd trivial],
      fun e r => ⟨hf.pBits e r .share trivial, hf.pBits e r .cross trivial,
        hf.pBits e r .mulAB trivial, hf.pBits e r .mulBA trivial⟩,
      fun i j _ => by simp [hf.pAnd _ _ .locAnd trivial],
      fun i j _ => by simp [hf.pMul _ .ab trivial],
      fun i j _ => by simp [hf.pMul _ .ba trivial],
      fun e => by simp [AndMulIdle, hf.pMul e .ab trivial, hf.pMul e .ba trivial]⟩
  refine step_startAnd hcap 0 (by decide) hs0 fun _ _ hs1 => ?_
  refine step_startAnd hcap 1 (by decide) hs1 fun _ _ hs2 => ?_
  refine step_startAnd hcap 2 (by decide) hs2 fun stS subS hs3 => ?_
  have hreqAB := andStartAcc_req subS _ _ hs3.pReqAB (fun e => (hs3.pMeta e).1)
  have hreqBA := andStartAcc_req subS _ _ hs3.pReqBA (fun e => (hs3.pMeta e).2)
  refine runs_crossMul6_bind x y hs3.ab.base.wf
    (mpGMWMulId_lt (mid := .ab) hw2 trivial) (mpGMWMulId_lt (mid := .ba) hw2 trivial)
    (mpGMWMulId_ne_of (m₁ := .ba) (m₂ := .ab) trivial trivial (.inr (by rintro ⟨⟩)))
    (mpGMWPairSlot_ne_of (s₁ := .mulBA) (s₂ := .mulAB) trivial trivial (.inr (by rintro ⟨⟩)))
    (mpGMWPairSlot_ne_of (w₁ := 0) (w₂ := 2) (s₁ := .share) (s₂ := .mulAB)
      trivial trivial (.inl (by decide)))
    (mpGMWPairSlot_ne_of (w₁ := 1) (w₂ := 2) (s₁ := .share) (s₂ := .mulAB)
      trivial trivial (.inl (by decide)))
    hs3.ab.w0.pShare hs3.ab.w1.pShare (fun e r => (hs3.pRest e r).2.2) hreqAB hreqBA
    fun _ u1 v1 u2 v2 hcm => ?_
  let c := crossOf u1 v1 u2 v2
  let z := fun i => (x i && y i) ^^ (c i (peerA3 i) ^^ c i (peerB3 i))
  refine step_finishAnd hw2 (fun _ => rfl) 0 (by decide) (andFinAcc_of_crossMul z hs3 hcm)
    fun _ _ hf1 => ?_
  refine step_finishAnd hw2 (fun _ => rfl) 1 (by decide) hf1 fun _ _ hf2 => ?_
  refine step_finishAnd hw2 (fun _ => rfl) 2 (by decide) hf2 fun _ _ hf3 => ?_
  exact AuthGMWRunsUnit.pure ⟨z, c, hcm.xor3_prod, andStartPost_of_fin hf3⟩

private theorem runs_envHonestAndDeliver {x y z : Fin 3 → Bool} {c : Fin 3 → Fin 3 → Bool}
    {K : AuthGMWSyncKind → Prop} {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : AndStartPost x y z c K st sub)
    (hsync : ∀ i j r, i ≠ j → r < κ + 1 →
      (st.party i).syncVerified ⟨j, i, .share, 2, r⟩ = true ∧
      (st.party i).syncVerified ⟨j, i, .locAnd, 2, r⟩ = true ∧
      (st.party i).syncVerified ⟨j, i, .cross, 2, r⟩ = true) :
    AuthGMWRunsUnit cap κ ∅ st sub (envHonestAndDeliver κ) fun st' sub' =>
      SacInv x y z 0 0 st' sub' := by
  unfold envHonestAndDeliver
  let fA := hmDelivAndBoth (mpGMWPairSlot κ 2 .locAnd) (mpGMWPairSlot κ 0 .share)
    (mpGMWPairSlot κ 1 .share)
  let fO := hmDelivOpenBoth (mpGMWPairLinCross κ 2)
  refine AuthGMWRunsUnit.bind (runs_envHonestDelivAnd6 _ _ _ h.base.wf h.andPend) ?_
  rintro st' _ ⟨hst, rfl⟩
  subst st'
  change AuthGMWRunsUnit cap κ ∅ st (updAll3 sub fA) _ _
  have hwf1 := h.base.wf.updAll3 fA (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
  refine AuthGMWRunsUnit.bind (runs_envHonestDelivPairOpen6 _ hwf1 fun e r => by
    rw [pairSt_updAll3]
    simp [fA, hmDelivAndBoth, h.crossOp e r]) ?_
  rintro st' _ ⟨hst, rfl⟩
  subst st'
  change AuthGMWRunsUnit cap κ ∅ st (updAll3 (updAll3 sub fA) fO) _ _
  have hwf2 := hwf1.updAll3 fO (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
  refine (runs_envHonestDelivOpen6 (fun s => mpGMWLinAnd κ 2 s) hwf2 fun s => by
    rw [mhSt_updAll3, mhSt_updAll3]
    simp [h.linOp s]).mono ?_
  rintro st' _ ⟨hst, rfl⟩
  subst st'
  let sub3 := Function.update (updAll3 (updAll3 sub fA) fO) 0
    (mhDelivOpenAll (fun s => mpGMWLinAnd κ 2 s) (mhSt (updAll3 (updAll3 sub fA) fO)))
  change SacInv x y z 0 0 st sub3
  have hmb : ∀ i, ((mhSt sub3).bank i).bits = ((mhSt sub).bank i).bits := fun i => by
    simp [sub3, mhDelivOpenAll, mhSt_updAll3]
  have hpb : ∀ e r, ((pairSt sub3 e).hcomAnd.hcom.bank r).bits =
      ((pairSt sub e).hcomAnd.hcom.bank r).bits := fun e r => by
    simp [sub3, pairSt_updAll3, fO, fA, hmDelivOpenBoth, hmDelivAndBoth]
  have hpm : ∀ e, (pairSt sub3 e).mulSlots = (pairSt sub e).mulSlots := fun e => by
    simp [sub3, pairSt_updAll3, fO, fA, hmDelivOpenBoth, hmDelivAndBoth]
  have hws : ∀ {w op s}, WireShared w op s st sub → WireShared w op s st sub3 := fun hw =>
    { hw with
      mhShare := fun i => (congrFun (hmb i) _).trans (hw.mhShare i)
      pShare := fun i j hij => (congrFun (hpb _ _) _).trans (hw.pShare i j hij) }
  refine ⟨⟨hwf2.mhDelivOpenAll _, h.base.aborted, h.base.zeroCommitted,
      fun e r => (congrFun (hpb e r) _).trans (h.base.zeroSlot e r)⟩,
    hws h.w0, hws h.w1, hws h.w2, h.notRdy2,
    ⟨hsync,
      fun e r => by simp [sub3, pairSt_updAll3, fO, fA, hmDelivOpenBoth, hmDelivAndBoth],
      fun e r => by
        simp [sub3, pairSt_updAll3, fO, fA, hmDelivOpenBoth, hmDelivAndBoth, h.crossOp e r],
      fun e r => by simp [sub3, pairSt_updAll3, fO, hmDelivOpenBoth],
      fun j => by simp [sub3, mhDelivOpenAll, mhSt_updAll3, h.linOp j],
      fun i j hij => by simp [sub3, mhDelivOpenAll, hij]⟩,
    { h.openFresh with
      pBits := fun e r rr => (congrFun (hpb e r) _).trans (h.openFresh.pBits e r rr)
      pMul := fun e rr => (congrFun (hpm e) _).trans (h.openFresh.pMul e rr) },
    fun _ _ ht => absurd ht (Nat.not_lt_zero _),
    { h.sacFresh with
      mhBits := fun i t ht htk => by simpa only [hmb i] using h.sacFresh.mhBits i t ht htk
      mhMask := fun i v t r ht htk hr => (congrFun (hmb i) _).trans (h.sacFresh.mhMask i v t r ht
        htk hr)
      pBits := fun e r t ht htk => by simpa only [hpb e r] using h.sacFresh.pBits e r t ht htk
      pMask := fun e r t r' ht htk hr => (congrFun (hpb e r) _).trans
        (h.sacFresh.pMask e r t r' ht htk hr)
      pMul := fun e t ht htk => by simpa only [hpm e] using h.sacFresh.pMul e t ht htk }⟩

/-- Full honest AND-gate phase on wire `2 = and 0 1` (prior to the `κ + 1` sacrifice rounds). -/
theorem runs_envHonestAnd {x y : Fin 3 → Bool} (hcap : 3 ≤ cap κ)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hb : HonestBase st sub) (hw0 : WireShared 0 (.input 0) x st sub)
    (hw1 : WireShared 1 (.input 1) y st sub)
    (hr0 : ∀ i, (st.party i).ready 0 = true) (hr1 : ∀ i, (st.party i).ready 1 = true)
    (hf : WireFresh 2 st sub) :
    AuthGMWRunsUnit cap κ ∅ st sub (envHonestAnd κ) fun st' sub' =>
      ∃ z : Fin 3 → Bool, xor3 z = (xor3 x && xor3 y) ∧ SacInv x y z 0 0 st' sub' := by
  have hw2 : 2 < cap κ := by omega
  unfold envHonestAnd
  refine AuthGMWRunsUnit.bind (runs_envHonestAndStart hcap hb hw0 hw1 hr0 hr1 hf) ?_
  rintro _ _ ⟨z, c, hz, h0⟩
  refine AuthGMWRunsUnit.bind (runs_envHonestSync6 .share 2 (fun s _ => z s) h0.base.wf hw2 trivial
    h0.w2.shareCommitted (fun s _ _ => h0.w2.share s)
    (fun s v r _ _ => h0.syncFresh.syncMask s ⟨s, v, .share, 2, r⟩ rfl trivial)
    (fun s v r _ _ => h0.syncFresh.pubCh ⟨s, v, .share, 2, r⟩ rfl trivial)
    (fun s v r _ _ => h0.syncFresh.pubResp ⟨s, v, .share, 2, r⟩ rfl trivial)
    (fun s v r _ _ => h0.syncFresh.syncVer v ⟨s, v, .share, 2, r⟩ rfl trivial)
    (fun s _ _ => h0.w2.mhShare s) h0.w2.pShare
    (fun s v r _ hr => h0.syncFresh.mhMask s v .share r trivial trivial hr)
    (fun s v r _ hr => h0.syncFresh.pMask _ _ .share r trivial trivial hr)) fun _ _ he1 => ?_
  have h1 := h0.of_sync (fun _ => by rintro ⟨⟩) he1
  have hK1 : True ∧ AuthGMWSyncKind.locAnd ≠ .share := ⟨trivial, by rintro ⟨⟩⟩
  refine AuthGMWRunsUnit.bind (runs_envHonestSync6 .locAnd 2 (fun s _ => x s && y s)
    h1.base.wf hw2 trivial
    (fun s => by simp [authGMWSyncSlotReady, h1.w2.wireCmd s, h1.w2.started s])
    (fun s _ _ => (h1.loc s).1)
    (fun s v r _ _ => h1.syncFresh.syncMask s ⟨s, v, .locAnd, 2, r⟩ rfl hK1)
    (fun s v r _ _ => h1.syncFresh.pubCh ⟨s, v, .locAnd, 2, r⟩ rfl hK1)
    (fun s v r _ _ => h1.syncFresh.pubResp ⟨s, v, .locAnd, 2, r⟩ rfl hK1)
    (fun s v r _ _ => h1.syncFresh.syncVer v ⟨s, v, .locAnd, 2, r⟩ rfl hK1)
    (fun s _ _ => (h1.loc s).2) h1.pLoc
    (fun s v r _ hr => h1.syncFresh.mhMask s v .locAnd r hK1 trivial hr)
    (fun s v r _ hr => h1.syncFresh.pMask _ _ .locAnd r hK1 trivial hr)) fun _ _ he2 => ?_
  have h2 := h1.of_sync (fun _ => by rintro ⟨⟩) he2
  have hK2 : (True ∧ AuthGMWSyncKind.cross ≠ .share) ∧ AuthGMWSyncKind.cross ≠ .locAnd :=
    ⟨⟨trivial, by rintro ⟨⟩⟩, by rintro ⟨⟩⟩
  refine AuthGMWRunsUnit.bind (runs_envHonestSync6 .cross 2 c h2.base.wf hw2 trivial
    (fun s => by simp [authGMWSyncSlotReady, h2.w2.wireCmd s, h2.w2.shareCommitted s])
    (fun s v hsv => (h2.cross s v hsv).1)
    (fun s v r _ _ => h2.syncFresh.syncMask s ⟨s, v, .cross, 2, r⟩ rfl hK2)
    (fun s v r _ _ => h2.syncFresh.pubCh ⟨s, v, .cross, 2, r⟩ rfl hK2)
    (fun s v r _ _ => h2.syncFresh.pubResp ⟨s, v, .cross, 2, r⟩ rfl hK2)
    (fun s v r _ _ => h2.syncFresh.syncVer v ⟨s, v, .cross, 2, r⟩ rfl hK2)
    (fun s v hsv => (h2.cross s v hsv).2.1) (fun s v hsv => (h2.cross s v hsv).2.2)
    (fun s v r _ hr => h2.syncFresh.mhMask s v .cross r hK2 trivial hr)
    (fun s v r _ hr => h2.syncFresh.pMask _ _ .cross r hK2 trivial hr)) fun _ _ he3 => ?_
  have h3 := h2.of_sync (fun _ => by rintro ⟨⟩) he3
  refine (runs_envHonestAndDeliver h3 fun i j r hij hr =>
    ⟨(he3.verOther i _ (.inl (by rintro ⟨⟩))).trans
        ((he2.verOther i _ (.inl (by rintro ⟨⟩))).trans (he1.verified j i r hij.symm hr)),
      (he3.verOther i _ (.inl (by rintro ⟨⟩))).trans (he2.verified j i r hij.symm hr),
      he3.verified j i r hij.symm hr⟩).mono fun _ _ hinv => ⟨z, hz, hinv⟩

end AndPhase

end Cslib.Crypto.Protocols.UC

end
