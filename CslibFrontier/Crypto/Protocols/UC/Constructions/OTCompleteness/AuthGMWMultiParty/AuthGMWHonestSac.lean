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
# Honest Three-Party Sacrifice-Round Completeness for `authGMWProtocol 3 cap`

Proves that every honest sacrifice round `envHonestSacRound κ t` (`t < κ + 1`) on AND wire
`2 = and 0 1` passes for all three parties and every sampled mask and challenge coin, advancing
`SacInv x y z t t` to `SacInv x y z (t + 1) (t + 1)` whenever `xor3 z = (xor3 x && xor3 y)`.

## Main results

* `Cslib.Crypto.Protocols.UC.runs_envHonestSacAll`: all `κ + 1` honest sacrifice rounds.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

section Sac

variable {cap : ℕ → ℕ} {κ : ℕ}

/-! ### `sacStart` and `envHonestSacPrep` -/

/-- A `MulSlot` whose non-`req` fields are all initial. -/
private def MulIdleMeta (sl : MulSlot) : Prop :=
  sl.shares = none ∧ sl.outCommitted = (fun _ => false) ∧
    sl.delivered = (fun _ => false) ∧ sl.aborted = (fun _ => false)

/-- Pairwise session update performed by `closeEval_sacStart` on one incident edge. -/
private def hmSacStart (κ t : ℕ) (a : Bool) (hm : HComMulState) (r : Fin 2) : HComMulState :=
  let hm1 := hmUpdBank hm r fun bk =>
    { bk with bits := Function.update bk.bits (mpGMWPairSlot κ 2 (.sacMask t)) (some a) }
  let hm2 := hm1.setMul (mpGMWMulId κ 2 (.sacAY t))
    { hm1.mulSlots (mpGMWMulId κ 2 (.sacAY t)) with
      req := Function.update (hm1.mulSlots (mpGMWMulId κ 2 (.sacAY t))).req r
        (some (mpGMWSpecSacAY κ 2 1 t)) }
  hm2.setMul (mpGMWMulId κ 2 (.sacYA t))
    { hm2.mulSlots (mpGMWMulId κ 2 (.sacYA t)) with
      req := Function.update (hm2.mulSlots (mpGMWMulId κ 2 (.sacYA t))).req r
        (some (mpGMWSpecSacYA κ 2 1 t)) }

private def gSacMask (κ t : ℕ) (a : Bool) (bk : HComState) : HComState :=
  { bk with bits := Function.update bk.bits (mpGMWPairSlot κ 2 (.sacMask t)) (some a) }

private theorem hmSacStart_bank (κ t : ℕ) (a : Bool) (hm : HComMulState) (r r' : Fin 2) :
    (hmSacStart κ t a hm r).hcomAnd.hcom.bank r' =
      (hmUpdBank hm r (gSacMask κ t a)).hcomAnd.hcom.bank r' := rfl

private theorem hmSacStart_mulSlots {t : ℕ} (ht : t < κ + 1) (a : Bool) (hm : HComMulState)
    (r : Fin 2) :
    (hmSacStart κ t a hm r).mulSlots (mpGMWMulId κ 2 (.sacAY t)) =
      { hm.mulSlots (mpGMWMulId κ 2 (.sacAY t)) with
        req := Function.update (hm.mulSlots (mpGMWMulId κ 2 (.sacAY t))).req r
          (some (mpGMWSpecSacAY κ 2 1 t)) } ∧
    (hmSacStart κ t a hm r).mulSlots (mpGMWMulId κ 2 (.sacYA t)) =
      { hm.mulSlots (mpGMWMulId κ 2 (.sacYA t)) with
        req := Function.update (hm.mulSlots (mpGMWMulId κ 2 (.sacYA t))).req r
          (some (mpGMWSpecSacYA κ 2 1 t)) } ∧
    (∀ m, m ≠ mpGMWMulId κ 2 (.sacAY t) → m ≠ mpGMWMulId κ 2 (.sacYA t) →
      (hmSacStart κ t a hm r).mulSlots m = hm.mulSlots m) := by
  have hne : mpGMWMulId κ 2 (.sacAY t) ≠ mpGMWMulId κ 2 (.sacYA t) :=
    mpGMWMulId_ne_of ht ht (.inr (by rintro ⟨⟩))
  refine ⟨?_, ?_, fun m h1 h2 => ?_⟩
  · simp [hmSacStart, HComMulState.setMul, hmUpdBank, hne]
  · simp [hmSacStart, HComMulState.setMul, hmUpdBank, hne.symm]
  · simp [hmSacStart, HComMulState.setMul, hmUpdBank, h1, h2]

private theorem sacInv_updPeers_sacStart {x y z : Fin 3 → Bool} {t : ℕ} (ht : t < κ + 1)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacInv x y z t (t + 1) st sub) (i : Fin 3) (a : Bool) :
    SacInv x y z t (t + 1) st (updPeers sub i fun _ hm r => hmSacStart κ t a hm r) := by
  let f := fun (_ : Fin 3) (hm : HComMulState) (r : Fin 2) => hmSacStart κ t a hm r
  have hwf : AuthGMWSubWF cap κ ∅ (updPeers sub i f) :=
    h.base.wf.updPeers i f
      (fun _ hm r r' => hmUpdBank_cap hm r r' (gSacMask κ t a) fun _ => rfl)
      (fun _ hm r r' => hmUpdBank_aborted hm r r' (gSacMask κ t a) fun _ => rfl)
      (fun _ _ _ => rfl)
  refine h.of_pair hwf (mhSt_updPeers sub i f) (fun e r' => ?_) (fun e r' w sl hsl hne => ?_)
    (fun e m hm h1 h2 => ?_) (fun e => ?_) (fun e r' => ?_) (fun e r' => ?_)
  · rcases pairSt_updPeers_cases sub i f e with ⟨j, _, _, hv⟩ | hv
    · rw [hv, hmSacStart_bank]
      by_cases hr : r' = pairRoleOf i j
      · subst hr
        rw [hmUpdBank_self]
        exact Function.update_of_ne (mpGMWPairSlot_ne_zero κ 2 _).symm _ _
      · rw [hmUpdBank_ne _ hr]
    · rw [hv]
  · rcases pairSt_updPeers_cases sub i f e with ⟨j, _, _, hv⟩ | hv
    · rw [hv, hmSacStart_bank]
      by_cases hr : r' = pairRoleOf i j
      · subst hr
        rw [hmUpdBank_self]
        exact Function.update_of_ne
          (mpGMWPairSlot_ne_of (s₂ := .sacMask t) hsl ht (hne.imp id And.left)) _ _
      · rw [hmUpdBank_ne _ hr]
    · rw [hv]
  · rcases pairSt_updPeers_cases sub i f e with ⟨j, _, _, hv⟩ | hv
    · rw [hv]
      exact (hmSacStart_mulSlots ht a _ _).2.2 _
        (mpGMWMulId_ne_of hm ht (.inr h1)) (mpGMWMulId_ne_of hm ht (.inr h2))
    · rw [hv]
  · rcases pairSt_updPeers_cases sub i f e with ⟨_, _, _, hv⟩ | hv <;> rw [hv]
    rfl
  · rcases pairSt_updPeers_cases sub i f e with ⟨j, _, _, hv⟩ | hv
    · rw [hv, hmSacStart_bank]
      by_cases hr : r' = pairRoleOf i j
      · subst hr
        rw [hmUpdBank_self]
        rfl
      · rw [hmUpdBank_ne _ hr]
    · rw [hv]
  · rcases pairSt_updPeers_cases sub i f e with ⟨j, _, _, hv⟩ | hv
    · rw [hv, hmSacStart_bank]
      by_cases hr : r' = pairRoleOf i j
      · subst hr
        rw [hmUpdBank_self]
        rfl
      · rw [hmUpdBank_ne _ hr]
    · rw [hv]

/-- Accumulating invariant for `sacStart 0, 1, 2` in round `t`. -/
private structure SacStartAcc (x y z : Fin 3 → Bool) (t : ℕ) (S : Finset (Fin 3))
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  inv : SacInv x y z t (t + 1) st sub
  started : ∀ i, (st.party i).sacStarted (2, t) = decide (i ∈ S)
  rest : ∀ i, (st.party i).sacProdCommitted (2, t) = false ∧
    (st.party i).sacCoinCommitted (2, t) = false ∧ (st.party i).sacCoinOpened (2, t) = false ∧
    (st.party i).sacDOpened (2, t) = false ∧ (st.party i).sacVOpened (2, t) = false ∧
    (st.party i).sacVerified (2, t) = false
  mhMask : ∀ i, ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) =
    if i ∈ S then some ((st.party i).sacMask (2, t)) else none
  mhRest : ∀ i, ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacProd t)) = none ∧
    ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) = none
  pMask : ∀ i j, i ≠ j →
    ((pairSt sub (edge3 i j)).hcomAnd.hcom.bank (pairRoleOf i j)).bits
      (mpGMWPairSlot κ 2 (.sacMask t)) =
      if i ∈ S then some ((st.party i).sacMask (2, t)) else none
  pOut : ∀ e r,
    ((pairSt sub e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 (.sacMulAY t)) = none ∧
    ((pairSt sub e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 (.sacMulYA t)) = none
  pReqAY : ∀ i j, i ≠ j →
    ((pairSt sub (edge3 i j)).mulSlots (mpGMWMulId κ 2 (.sacAY t))).req (pairRoleOf i j) =
      if i ∈ S then some (mpGMWSpecSacAY κ 2 1 t) else none
  pReqYA : ∀ i j, i ≠ j →
    ((pairSt sub (edge3 i j)).mulSlots (mpGMWMulId κ 2 (.sacYA t))).req (pairRoleOf i j) =
      if i ∈ S then some (mpGMWSpecSacYA κ 2 1 t) else none
  pMeta : ∀ e, MulIdleMeta ((pairSt sub e).mulSlots (mpGMWMulId κ 2 (.sacAY t))) ∧
    MulIdleMeta ((pairSt sub e).mulSlots (mpGMWMulId κ 2 (.sacYA t)))
  sync : SyncFresh 2 (· = .sacMask t) st sub

private theorem updPeers_sacStart_bits_ne (sub : AuthGMWSubState 3 cap κ ∅) (t : ℕ) (i : Fin 3)
    (a : Bool) (e : Fin (pairCount 3)) (r' : Fin 2) {id : ℕ}
    (hne : id ≠ mpGMWPairSlot κ 2 (.sacMask t)) :
    ((pairSt (updPeers sub i fun _ hm r => hmSacStart κ t a hm r) e).hcomAnd.hcom.bank r').bits id =
      ((pairSt sub e).hcomAnd.hcom.bank r').bits id := by
  let f := fun (_ : Fin 3) (hm : HComMulState) (r : Fin 2) => hmSacStart κ t a hm r
  rcases pairSt_updPeers_cases sub i f e with ⟨j, _, _, hv⟩ | hv
  · change ((pairSt (updPeers sub i f) e).hcomAnd.hcom.bank r').bits id = _
    rw [hv, hmSacStart_bank]
    by_cases hr : r' = pairRoleOf i j
    · subst hr
      rw [hmUpdBank_self]
      exact Function.update_of_ne hne _ _
    · rw [hmUpdBank_ne _ hr]
  · change ((pairSt (updPeers sub i f) e).hcomAnd.hcom.bank r').bits id = _
    rw [hv]

private theorem updPeers_sacStart_req (sub : AuthGMWSubState 3 cap κ ∅) (mh : MultiHComState 3)
    (t : ℕ) (i : Fin 3) (a : Bool) {S : Finset (Fin 3)} {mId : ℕ} {sp : MulSpec}
    (hmul : ∀ hm r, (hmSacStart κ t a hm r).mulSlots mId =
      { hm.mulSlots mId with req := Function.update (hm.mulSlots mId).req r (some sp) })
    {j k : Fin 3} (hjk : j ≠ k)
    (hprev : ((pairSt sub (edge3 j k)).mulSlots mId).req (pairRoleOf j k) =
      if j ∈ S then some sp else none) :
    ((pairSt (updPeers (Function.update sub 0 mh) i fun _ hm r => hmSacStart κ t a hm r)
      (edge3 j k)).mulSlots mId).req (pairRoleOf j k) =
      if j ∈ insert i S then some sp else none := by
  let sub0 := Function.update sub 0 mh
  let f := fun (_ : Fin 3) (hm : HComMulState) (r : Fin 2) => hmSacStart κ t a hm r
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

private theorem updPeers_sacStart_meta (sub : AuthGMWSubState 3 cap κ ∅) (mh : MultiHComState 3)
    {t : ℕ} (ht : t < κ + 1) (i : Fin 3) (a : Bool) (e : Fin (pairCount 3))
    (hprev : MulIdleMeta ((pairSt sub e).mulSlots (mpGMWMulId κ 2 (.sacAY t))) ∧
      MulIdleMeta ((pairSt sub e).mulSlots (mpGMWMulId κ 2 (.sacYA t)))) :
    let sub' := updPeers (Function.update sub 0 mh) i fun _ hm r => hmSacStart κ t a hm r
    MulIdleMeta ((pairSt sub' e).mulSlots (mpGMWMulId κ 2 (.sacAY t))) ∧
      MulIdleMeta ((pairSt sub' e).mulSlots (mpGMWMulId κ 2 (.sacYA t))) := by
  let sub0 := Function.update sub 0 mh
  let f := fun (_ : Fin 3) (hm : HComMulState) (r : Fin 2) => hmSacStart κ t a hm r
  change MulIdleMeta ((pairSt (updPeers sub0 i f) e).mulSlots _) ∧
    MulIdleMeta ((pairSt (updPeers sub0 i f) e).mulSlots _)
  rcases pairSt_updPeers_cases sub0 i f e with ⟨_, _, _, hv⟩ | hv
  · rw [hv, pairSt_update_zero, (hmSacStart_mulSlots ht a _ _).1,
      (hmSacStart_mulSlots ht a _ _).2.1]
    exact hprev
  · rw [hv, pairSt_update_zero]
    exact hprev

private theorem sacStartAcc_pair_step {x y z : Fin 3 → Bool} {t : ℕ} (ht : t < κ + 1)
    {S : Finset (Fin 3)} {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacStartAcc x y z t S st sub) (i : Fin 3) (a : Bool) :
    let st' := st.updParty i { st.party i with
      sacStarted := Function.update (st.party i).sacStarted (2, t) true
      sacMask := Function.update (st.party i).sacMask (2, t) a }
    let sub0 := Function.update sub 0 (mhUpdBank (mhSt sub) i fun bk =>
      { bk with bits := Function.update bk.bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) (some a) })
    let sub' := updPeers sub0 i fun _ hm r => hmSacStart κ t a hm r
    SacStartAcc x y z t (insert i S) st' sub' := by
  intro st' sub0 sub'
  let f := fun (_ : Fin 3) (hm : HComMulState) (r : Fin 2) => hmSacStart κ t a hm r
  have hp : PartyOnlySac t (st.party i) { st.party i with
      sacStarted := Function.update (st.party i).sacStarted (2, t) true
      sacMask := Function.update (st.party i).sacMask (2, t) a } := by
    simp +contextual [PartyOnlySac]
  have hinv' : SacInv x y z t (t + 1) st' sub' :=
    sacInv_updPeers_sacStart ht ((h.inv.updParty i hp).of_mhBit ht i (.sacMask t) a (.inl rfl)) i a
  have hpb : ∀ e r' id, id ≠ mpGMWPairSlot κ 2 (.sacMask t) →
      ((pairSt sub' e).hcomAnd.hcom.bank r').bits id =
        ((pairSt sub e).hcomAnd.hcom.bank r').bits id := fun e r' _ hne => by
    simpa only [sub0, pairSt_update_zero] using updPeers_sacStart_bits_ne sub0 t i a e r' hne
  have hmb : ∀ j id, id ≠ mpGMWMultiSlot 3 κ 2 (.sacMask t) →
      ((mhSt sub').bank j).bits id = ((mhSt sub).bank j).bits id := fun j _ hne => by
    change ((mhSt (updPeers sub0 i f)).bank j).bits _ = _
    rw [mhSt_updPeers, mhSt_update_zero]
    exact mhUpdBank_bits_ne (mhSt sub) i j a hne
  refine ⟨hinv',
    fun j => by by_cases hj : j = i <;> simp [st', AuthGMWHybridState.updParty, hj, h.started],
    fun j => by by_cases hj : j = i <;> simp [st', AuthGMWHybridState.updParty, hj, h.rest],
    fun j => ?_,
    fun j => ⟨(hmb j _ (mpGMWMultiSlot_ne_of (s₁ := .sacProd t) (s₂ := .sacMask t)
          ht ht (.inr (by rintro ⟨⟩)))).trans (h.mhRest j).1,
      (hmb j _ (mpGMWMultiSlot_ne_of (s₁ := .sacCoin t) (s₂ := .sacMask t)
          ht ht (.inr (by rintro ⟨⟩)))).trans (h.mhRest j).2⟩,
    fun j k hjk => ?_,
    fun e r => ⟨(hpb e r _ (mpGMWPairSlot_ne_of (s₁ := .sacMulAY t) (s₂ := .sacMask t)
          ht ht (.inr (by rintro ⟨⟩)))).trans (h.pOut e r).1,
      (hpb e r _ (mpGMWPairSlot_ne_of (s₁ := .sacMulYA t) (s₂ := .sacMask t)
          ht ht (.inr (by rintro ⟨⟩)))).trans (h.pOut e r).2⟩,
    fun j k hjk => updPeers_sacStart_req sub _ t i a
      (fun hm r => (hmSacStart_mulSlots ht a hm r).1) hjk (h.pReqAY j k hjk),
    fun j k hjk => updPeers_sacStart_req sub _ t i a
      (fun hm r => (hmSacStart_mulSlots ht a hm r).2.1) hjk (h.pReqYA j k hjk),
    fun e => updPeers_sacStart_meta sub _ ht i a e (h.pMeta e),
    h.sync.of_eq
      (fun j => by by_cases hj : j = i <;> simp [st', AuthGMWHybridState.updParty, hj])
      (fun j => by by_cases hj : j = i <;> simp [st', AuthGMWHybridState.updParty, hj]) rfl
      (fun j v k r hk hr => hmb j _ (mpGMWMultiSlot_ne_of ⟨hk, hr⟩ ht (.inr (by rintro ⟨⟩))))
      (fun e role k r hk hr =>
        hpb e role _ (mpGMWPairSlot_ne_of ⟨hk, hr⟩ ht (.inr (by rintro ⟨⟩))))⟩
  · change ((mhSt (updPeers sub0 i f)).bank j).bits _ = _
    rw [mhSt_updPeers, mhSt_update_zero]
    by_cases hj : j = i
    · subst hj
      simp [st', AuthGMWHybridState.updParty, mhUpdBank_self]
    · simp [st', AuthGMWHybridState.updParty, hj, mhUpdBank_ne _ hj, h.mhMask j]
  · change ((pairSt (updPeers sub0 i f) (edge3 j k)).hcomAnd.hcom.bank _).bits _ = _
    by_cases hj : j = i
    · subst hj
      rw [pairSt_updPeers_self sub0 hjk f, hmSacStart_bank, hmUpdBank_self]
      simp [st', AuthGMWHybridState.updParty, gSacMask]
    · rw [pairSt_updPeers_proj_other (fun hm r => hm.hcomAnd.hcom.bank r) sub0 hj hjk f
        (fun _ hm _ _ hr => hmUpdBank_ne hm hr (gSacMask κ t a)), pairSt_update_zero,
        h.pMask j k hjk]
      simp [st', AuthGMWHybridState.updParty, hj]

private theorem step_sacStart {x y z : Fin 3 → Bool} {t : ℕ} (hw2 : 2 < cap κ) (hw1 : 1 < cap κ)
    (ht : t < κ + 1) {S : Finset (Fin 3)} (i : Fin 3) (hi : i ∉ S)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacStartAcc x y z t S st sub)
    {k : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ st' sub', SacStartAcc x y z t (insert i S) st' sub' →
      AuthGMWRunsUnit cap κ ∅ st' sub' k P) :
    AuthGMWRunsUnit cap κ ∅ st sub (authGMWEnvN (.sacStart i 2 t) >>= fun _ => k) P := by
  have hpeer : ∀ j (hne : i ≠ j),
      ((sub (findPair i j hne).succ).hcomAnd.hcom.bank (pairRoleOf i j)).bits
        (mpGMWPairSlot κ 2 (.sacMask t)) = none ∧
      ((sub (findPair i j hne).succ).mulSlots (mpGMWMulId κ 2 (.sacAY t))).req
        (pairRoleOf i j) = none ∧
      ((sub (findPair i j hne).succ).mulSlots (mpGMWMulId κ 2 (.sacYA t))).req
        (pairRoleOf i j) = none := fun j hne => by
    simp only [sub_succ_hcomAnd, sub_succ_mulSlots, findPair_eq_edge3, h.pMask i j hne,
      h.pReqAY i j hne, h.pReqYA i j hne, hi, ↓reduceIte, and_self]
  refine AuthGMWRunsUnit.step_unifBool (closeEval_sacStart i 2 0 1 t h.inv.base.wf
    (Finset.notMem_empty i) hw2 hw1 ht (h.inv.base.aborted i) (h.inv.w2.started i)
    (by simp [h.started i, hi]) (h.inv.w2.wireCmd i)
    (by simpa [hi] using h.mhMask i) (hpeer _ (ne_peerA3 i)) (hpeer _ (ne_peerB3 i))) fun a => ?_
  have heq := updPeers_upd0 sub (mhUpdBank (mhSt sub) i fun bk =>
    { bk with bits := Function.update bk.bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) (some a) })
    i (fun _ hm r => hmSacStart κ t a hm r)
  have hpost := sacStartAcc_pair_step ht h i a
  dsimp only at hpost
  rw [← heq] at hpost
  exact hk _ _ hpost

private theorem sacStartAcc_init {x y z : Fin 3 → Bool} {t : ℕ} (ht : t < κ + 1)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacInv x y z t t st sub) : SacStartAcc x y z t ∅ st sub := by
  have sf := h.sacFresh
  have hle : t ≤ t := le_refl t
  refine ⟨h.weaken_fresh, fun i => by simp [sf.sacStarted i t hle],
    fun i => ⟨sf.sacProdCommitted i t hle, sf.sacCoinCommitted i t hle, sf.sacCoinOpened i t hle,
      sf.sacDOpened i t hle, sf.sacVOpened i t hle, sf.sacVerified i t hle⟩,
    fun i => by simp [(sf.mhBits i t hle ht).1],
    fun i => (sf.mhBits i t hle ht).2,
    fun i j _ => by simp [(sf.pBits _ _ t hle ht).1],
    fun e r => (sf.pBits e r t hle ht).2,
    fun i j _ => by simp [(sf.pMul _ t hle ht).1],
    fun i j _ => by simp [(sf.pMul _ t hle ht).2],
    fun e => by simp [MulIdleMeta, (sf.pMul e t hle ht).1, (sf.pMul e t hle ht).2],
    ⟨fun i sk hw hk => by
        cases sk
        dsimp only at hw hk
        subst hw hk
        exact sf.syncMask i _ _ t _ hle,
      fun i sk hw hk => by
        cases sk
        dsimp only at hw hk
        subst hw hk
        exact sf.syncVer i _ _ t _ hle,
      fun sk hw hk => by
        cases sk
        dsimp only at hw hk
        subst hw hk
        exact sf.pubCh _ _ t _ hle,
      fun sk hw hk => by
        cases sk
        dsimp only at hw hk
        subst hw hk
        exact sf.pubResp _ _ t _ hle,
      fun i v k r hk _ hr => hk ▸ sf.mhMask i v t r hle ht hr,
      fun e role k r hk _ hr => hk ▸ sf.pMask e role t r hle ht hr⟩⟩

/-- Accumulating invariant for `sacFinishProd 0, 1, 2` in round `t`. -/
private structure SacProdAcc (x y z am : Fin 3 → Bool) (t : ℕ)
    (u1 v1 u2 v2 : Fin (pairCount 3) → Bool) (S : Finset (Fin 3))
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  inv : SacInv x y z t (t + 1) st sub
  mask : ∀ i, (st.party i).sacStarted (2, t) = true ∧ (st.party i).sacMask (2, t) = am i
  prodC : ∀ i, (st.party i).sacProdCommitted (2, t) = decide (i ∈ S)
  prodV : ∀ i ∈ S, (st.party i).sacProd (2, t) = ((am i && y i) ^^
    (crossOf u1 v1 u2 v2 i (peerA3 i) ^^ crossOf u1 v1 u2 v2 i (peerB3 i)))
  rest : ∀ i, (st.party i).sacCoinCommitted (2, t) = false ∧
    (st.party i).sacCoinOpened (2, t) = false ∧ (st.party i).sacDOpened (2, t) = false ∧
    (st.party i).sacVOpened (2, t) = false ∧ (st.party i).sacVerified (2, t) = false
  syncSac : ∀ s v r, s ≠ v → r < κ + 1 → (st.party v).syncVerified ⟨s, v, .sacMask t, 2, r⟩ = true
  mhMask : ∀ i, ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) = some (am i)
  mhProd : ∀ i, ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacProd t)) =
    if i ∈ S then some ((st.party i).sacProd (2, t)) else none
  mhCoin : ∀ i, ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) = none
  mul1 : ∀ e, ((pairSt sub e).mulSlots (mpGMWMulId κ 2 (.sacAY t))).delivered = (fun _ => true) ∧
    ((pairSt sub e).mulSlots (mpGMWMulId κ 2 (.sacAY t))).shares = some (u1 e, v1 e)
  mul2 : ∀ e, ((pairSt sub e).mulSlots (mpGMWMulId κ 2 (.sacYA t))).delivered = (fun _ => true) ∧
    ((pairSt sub e).mulSlots (mpGMWMulId κ 2 (.sacYA t))).shares = some (u2 e, v2 e)

private theorem step_sacFinishProd {x y z am : Fin 3 → Bool} {t : ℕ}
    {u1 v1 u2 v2 : Fin (pairCount 3) → Bool} (hw2 : 2 < cap κ) (ht : t < κ + 1)
    {S : Finset (Fin 3)} (i : Fin 3) (hi : i ∉ S)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacProdAcc x y z am t u1 v1 u2 v2 S st sub)
    {k : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ st' sub', SacProdAcc x y z am t u1 v1 u2 v2 (insert i S) st' sub' →
      AuthGMWRunsUnit cap κ ∅ st' sub' k P) :
    AuthGMWRunsUnit cap κ ∅ st sub (authGMWEnvN (.sacFinishProd i 2 t) >>= fun _ => k) P := by
  let eA := edge3 i (peerA3 i)
  let eB := edge3 i (peerB3 i)
  have hpeer : ∀ j (hne : i ≠ j),
      ((sub (findPair i j hne).succ).mulSlots (mpGMWMulId κ 2 (.sacAY t))).delivered
        (pairRoleOf i j) = true ∧
      ((sub (findPair i j hne).succ).mulSlots (mpGMWMulId κ 2 (.sacAY t))).shares =
        some (u1 (edge3 i j), v1 (edge3 i j)) ∧
      ((sub (findPair i j hne).succ).mulSlots (mpGMWMulId κ 2 (.sacYA t))).delivered
        (pairRoleOf i j) = true ∧
      ((sub (findPair i j hne).succ).mulSlots (mpGMWMulId κ 2 (.sacYA t))).shares =
        some (u2 (edge3 i j), v2 (edge3 i j)) := fun j hne => by
    simp only [sub_succ_mulSlots, findPair_eq_edge3, (h.mul1 (edge3 i j)).1,
      (h.mul1 (edge3 i j)).2, (h.mul2 (edge3 i j)).1, (h.mul2 (edge3 i j)).2, and_self]
  refine AuthGMWRunsUnit.step_pure (closeEval_sacFinishProd i 2 0 1 t
    (u1 eA) (v1 eA) (u2 eA) (v2 eA) (u1 eB) (v1 eB) (u2 eB) (v2 eB)
    h.inv.base.wf (Finset.notMem_empty i) hw2 ht (h.inv.base.aborted i) (h.mask i).1
    (by simp [h.prodC i, hi]) (h.inv.w2.wireCmd i) (by simpa [hi] using h.mhProd i)
    (hpeer _ (ne_peerA3 i)) (hpeer _ (ne_peerB3 i))) (hk _ _ ?_)
  change SacProdAcc x y z am t u1 v1 u2 v2 (insert i S) _
    (Function.update sub 0 (mhUpdBank (mhSt sub) i _))
  have hp : ∀ v, PartyOnlySac t (st.party i) { st.party i with
      sacProdCommitted := Function.update (st.party i).sacProdCommitted (2, t) true
      sacProd := Function.update (st.party i).sacProd (2, t) v } :=
    fun _ => by simp +contextual [PartyOnlySac]
  refine ⟨(h.inv.updParty i (hp _)).of_mhBit ht i (.sacProd t) _ (.inr (.inl rfl)),
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, h.mask],
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, h.prodC],
    fun j hj => ?_,
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, h.rest],
    fun s v r hsv hr => by
      by_cases hv : v = i
      · subst hv
        simpa [AuthGMWHybridState.updParty] using h.syncSac s v r hsv hr
      · simp [AuthGMWHybridState.updParty, hv, h.syncSac s v r hsv hr],
    fun j => ?_, fun j => ?_, fun j => ?_,
    fun e => by simpa only [pairSt_update_zero] using h.mul1 e,
    fun e => by simpa only [pairSt_update_zero] using h.mul2 e⟩
  · rcases Finset.mem_insert.mp hj with rfl | hm
    · simp [AuthGMWHybridState.updParty, (h.mask j).2, h.inv.w1.share j, crossOf, eA, eB]
    · have hne : j ≠ i := fun he => hi (he ▸ hm)
      simp [AuthGMWHybridState.updParty, hne, h.prodV j hm]
  · rw [mhSt_update_zero]
    exact (mhUpdBank_bits_ne (mhSt sub) i j _
      (mpGMWMultiSlot_ne_of (s₁ := .sacMask t) (s₂ := .sacProd t)
      ht ht (.inr (by rintro ⟨⟩)))).trans (h.mhMask j)
  · rw [mhSt_update_zero]
    by_cases hj : j = i
    · subst hj
      simp [AuthGMWHybridState.updParty, mhUpdBank_self]
    · simp [AuthGMWHybridState.updParty, hj, mhUpdBank_ne _ hj, h.mhProd j]
  · rw [mhSt_update_zero]
    exact (mhUpdBank_bits_ne (mhSt sub) i j _
      (mpGMWMultiSlot_ne_of (s₁ := .sacCoin t) (s₂ := .sacProd t)
      ht ht (.inr (by rintro ⟨⟩)))).trans (h.mhCoin j)

/-- Shared core invariant for the coin, `d`, `v`, and verify sub-phases of round `t`. -/
private structure SacCore (x y z am cp : Fin 3 → Bool) (t : ℕ)
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  inv : SacInv x y z t (t + 1) st sub
  mask : ∀ i, (st.party i).sacMask (2, t) = am i
  prod : ∀ i, (st.party i).sacProd (2, t) = cp i
  mhMask : ∀ i, ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) = some (am i)
  mhProd : ∀ i, ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacProd t)) = some (cp i)

private theorem SacCore.updParty {x y z am cp : Fin 3 → Bool} {t : ℕ}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacCore x y z am cp t st sub) (i : Fin 3) {p : AuthGMWPartyState 3}
    (hp : PartyOnlySac t (st.party i) p) (hm : p.sacMask (2, t) = am i)
    (hpr : p.sacProd (2, t) = cp i) : SacCore x y z am cp t (st.updParty i p) sub :=
  ⟨h.inv.updParty i hp,
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, hm, h.mask],
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, hpr, h.prod],
    h.mhMask, h.mhProd⟩

private theorem SacCore.of_mhOpen {x y z am cp : Fin 3 → Bool} {t : ℕ}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacCore x y z am cp t st sub) (i : Fin 3) {ids : List ℕ} (hlen : ids.length ≠ 4)
    (v : Bool) :
    SacCore x y z am cp t st (Function.update sub 0 (mhUpdBank (mhSt sub) i fun bk =>
      { bk with opened := Function.update bk.opened ids (some v) })) :=
  ⟨h.inv.of_mhOpen i hlen v, h.mask, h.prod,
    fun j => by
      rw [mhSt_update_zero]
      by_cases hj : j = i
      · subst hj
        rw [mhUpdBank_self]
        exact h.mhMask j
      · rw [mhUpdBank_ne _ hj]
        exact h.mhMask j,
    fun j => by
      rw [mhSt_update_zero]
      by_cases hj : j = i
      · subst hj
        rw [mhUpdBank_self]
        exact h.mhProd j
      · rw [mhUpdBank_ne _ hj]
        exact h.mhProd j⟩

private theorem SacCore.of_mhDelivCom {x y z am cp : Fin 3 → Bool} {t : ℕ}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacCore x y z am cp t st sub) (slot : ℕ) :
    SacCore x y z am cp t st (Function.update sub 0 (mhDelivComAll slot (mhSt sub))) :=
  ⟨h.inv.of_mhDelivComAll slot, h.mask, h.prod,
    fun j => by simpa [mhDelivComAll] using h.mhMask j,
    fun j => by simpa [mhDelivComAll] using h.mhProd j⟩

private theorem SacCore.of_mhDelivOpen {x y z am cp : Fin 3 → Bool} {t : ℕ}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacCore x y z am cp t st sub) (ids : Fin 3 → List ℕ) :
    SacCore x y z am cp t st (Function.update sub 0 (mhDelivOpenAll ids (mhSt sub))) :=
  ⟨h.inv.of_mhDelivOpenAll ids, h.mask, h.prod,
    fun j => by simpa [mhDelivOpenAll] using h.mhMask j,
    fun j => by simpa [mhDelivOpenAll] using h.mhProd j⟩

/-- Postcondition of `envHonestSacPrep κ t`. -/
private structure SacPrepPost (x y z am cp : Fin 3 → Bool) (t : ℕ)
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  core : SacCore x y z am cp t st sub
  prodC : ∀ i, (st.party i).sacProdCommitted (2, t) = true
  rest : ∀ i, (st.party i).sacCoinCommitted (2, t) = false ∧
    (st.party i).sacCoinOpened (2, t) = false ∧ (st.party i).sacDOpened (2, t) = false ∧
    (st.party i).sacVOpened (2, t) = false ∧ (st.party i).sacVerified (2, t) = false
  syncSac : ∀ s v r, s ≠ v → r < κ + 1 → (st.party v).syncVerified ⟨s, v, .sacMask t, 2, r⟩ = true
  mhCoin : ∀ i, ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) = none
  deliv : ∀ s r, r ≠ s →
    ((mhSt sub).bank s).comDelivered (mpGMWMultiSlot 3 κ 2 .share, r) = true ∧
    ((mhSt sub).bank s).comDelivered (mpGMWMultiSlot 3 κ 2 (.sacMask t), r) = true ∧
    ((mhSt sub).bank s).comDelivered (mpGMWMultiSlot 3 κ 2 (.sacProd t), r) = true

private theorem runs_sacPrep_deliv {x y z am cp : Fin 3 → Bool} {t : ℕ}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hc : SacCore x y z am cp t st sub)
    (hprodC : ∀ i, (st.party i).sacProdCommitted (2, t) = true)
    (hrest : ∀ i, (st.party i).sacCoinCommitted (2, t) = false ∧
      (st.party i).sacCoinOpened (2, t) = false ∧ (st.party i).sacDOpened (2, t) = false ∧
      (st.party i).sacVOpened (2, t) = false ∧ (st.party i).sacVerified (2, t) = false)
    (hsync : ∀ s v r, s ≠ v → r < κ + 1 → (st.party v).syncVerified ⟨s, v, .sacMask t, 2, r⟩ = true)
    (hcoin : ∀ i, ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) = none) :
    AuthGMWRunsUnit cap κ ∅ st sub (do
      let _ ← envHonestDelivCom6 (mpGMWMultiSlot 3 κ 2 .share)
      let _ ← envHonestDelivCom6 (mpGMWMultiSlot 3 κ 2 (.sacMask t))
      envHonestDelivCom6 (mpGMWMultiSlot 3 κ 2 (.sacProd t)))
      fun st' sub' => SacPrepPost x y z am cp t st' sub' := by
  refine AuthGMWRunsUnit.bind (runs_envHonestDelivCom6 _ hc.inv.base.wf
    fun s => by simp [hc.inv.w2.mhShare s]) ?_
  rintro _ _ ⟨rfl, rfl⟩
  have hc1 := hc.of_mhDelivCom (mpGMWMultiSlot 3 κ 2 .share)
  refine AuthGMWRunsUnit.bind (runs_envHonestDelivCom6 _ hc1.inv.base.wf
    fun s => by simp only [hc1.mhMask s, Option.isSome_some]) ?_
  rintro _ _ ⟨rfl, rfl⟩
  have hc2 := hc1.of_mhDelivCom (mpGMWMultiSlot 3 κ 2 (.sacMask t))
  refine (runs_envHonestDelivCom6 _ hc2.inv.base.wf
    fun s => by simp only [hc2.mhProd s, Option.isSome_some]).mono ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨hc2.of_mhDelivCom _, hprodC, hrest, hsync,
    fun i => by simpa [mhDelivComAll] using hcoin i, fun s r hrs => ?_⟩
  simp [mhDelivComAll, hrs]

private theorem runs_sacPrep_afterSync {x y z am : Fin 3 → Bool} {t : ℕ}
    (hw2 : 2 < cap κ) (ht : t < κ + 1)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hinv : SacInv x y z t (t + 1) st sub)
    (hmask : ∀ i, (st.party i).sacStarted (2, t) = true ∧ (st.party i).sacMask (2, t) = am i)
    (hrest : ∀ i, (st.party i).sacProdCommitted (2, t) = false ∧
      (st.party i).sacCoinCommitted (2, t) = false ∧ (st.party i).sacCoinOpened (2, t) = false ∧
      (st.party i).sacDOpened (2, t) = false ∧ (st.party i).sacVOpened (2, t) = false ∧
      (st.party i).sacVerified (2, t) = false)
    (hsync : ∀ s v r, s ≠ v → r < κ + 1 → (st.party v).syncVerified ⟨s, v, .sacMask t, 2, r⟩ = true)
    (hmM : ∀ i, ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) = some (am i))
    (hmR : ∀ i, ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacProd t)) = none ∧
      ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) = none)
    (hpM : ∀ i j, i ≠ j → ((pairSt sub (edge3 i j)).hcomAnd.hcom.bank (pairRoleOf i j)).bits
      (mpGMWPairSlot κ 2 (.sacMask t)) = some (am i))
    (hpO : ∀ e r, ((pairSt sub e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 (.sacMulAY t)) =
        none ∧
      ((pairSt sub e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 (.sacMulYA t)) = none)
    (hreq1 : ∀ e, (pairSt sub e).mulSlots (mpGMWMulId κ 2 (.sacAY t)) =
      { req := fun _ => some (mpGMWSpecSacAY κ 2 1 t) })
    (hreq2 : ∀ e, (pairSt sub e).mulSlots (mpGMWMulId κ 2 (.sacYA t)) =
      { req := fun _ => some (mpGMWSpecSacYA κ 2 1 t) }) :
    AuthGMWRunsUnit cap κ ∅ st sub (do
      let _ ← authGMWEnvRunMul authGMWE01 (mpGMWMulId κ 2 (.sacAY t))
      let _ ← authGMWEnvRunMul authGMWE01 (mpGMWMulId κ 2 (.sacYA t))
      let _ ← authGMWEnvRunMul authGMWE02 (mpGMWMulId κ 2 (.sacAY t))
      let _ ← authGMWEnvRunMul authGMWE02 (mpGMWMulId κ 2 (.sacYA t))
      let _ ← authGMWEnvRunMul authGMWE12 (mpGMWMulId κ 2 (.sacAY t))
      let _ ← authGMWEnvRunMul authGMWE12 (mpGMWMulId κ 2 (.sacYA t))
      let _ ← authGMWEnvN (.sacFinishProd 0 2 t)
      let _ ← authGMWEnvN (.sacFinishProd 1 2 t)
      let _ ← authGMWEnvN (.sacFinishProd 2 2 t)
      let _ ← envHonestDelivCom6 (mpGMWMultiSlot 3 κ 2 .share)
      let _ ← envHonestDelivCom6 (mpGMWMultiSlot 3 κ 2 (.sacMask t))
      envHonestDelivCom6 (mpGMWMultiSlot 3 κ 2 (.sacProd t)))
      fun st' sub' => ∃ cp, xor3 cp = (xor3 am && xor3 y) ∧ SacPrepPost x y z am cp t st' sub' := by
  refine runs_crossMul6_bind am y hinv.base.wf
    (mpGMWMulId_lt (mid := .sacAY t) hw2 ht) (mpGMWMulId_lt (mid := .sacYA t) hw2 ht)
    (mpGMWMulId_ne_of (m₁ := .sacYA t) (m₂ := .sacAY t) ht ht (.inr (by rintro ⟨⟩)))
    (mpGMWPairSlot_ne_of (s₁ := .sacMulYA t) (s₂ := .sacMulAY t) ht ht (.inr (by rintro ⟨⟩)))
    (mpGMWPairSlot_ne_of (s₁ := .sacMask t) (s₂ := .sacMulAY t) ht ht (.inr (by rintro ⟨⟩)))
    (mpGMWPairSlot_ne_of (w₁ := 1) (w₂ := 2) (s₁ := .share) (s₂ := .sacMulAY t)
      trivial ht (.inl (by decide)))
    hpM hinv.w1.pShare hpO hreq1 hreq2 fun sub1 u1 v1 u2 v2 hcm => ?_
  have hinv1 : SacInv x y z t (t + 1) st sub1 :=
    hinv.of_pair hcm.wf hcm.mh
      (fun e r => hcm.bitsOther e r _ (mpGMWPairSlot_ne_zero κ 2 _).symm
        (mpGMWPairSlot_ne_zero κ 2 _).symm)
      (fun e r w sl hsl hne => hcm.bitsOther e r _
        (mpGMWPairSlot_ne_of hsl ht (hne.imp id fun h => h.2.1))
        (mpGMWPairSlot_ne_of hsl ht (hne.imp id fun h => h.2.2)))
      (fun e m hm h1 h2 => hcm.mulOther e _
        (mpGMWMulId_ne_of hm ht (.inr h1)) (mpGMWMulId_ne_of hm ht (.inr h2)))
      hcm.andEq hcm.openedEq hcm.openDelEq
  have hp0 : SacProdAcc x y z am t u1 v1 u2 v2 ∅ st sub1 :=
    ⟨hinv1, hmask, fun i => by simp [(hrest i).1], fun _ h => absurd h (Finset.notMem_empty _),
      fun i => (hrest i).2, hsync, fun i => hcm.mh ▸ hmM i,
      fun i => by simp [hcm.mh, (hmR i).1], fun i => hcm.mh ▸ (hmR i).2, hcm.mul1, hcm.mul2⟩
  refine step_sacFinishProd hw2 ht 0 (by decide) hp0 fun _ _ hp1 => ?_
  refine step_sacFinishProd hw2 ht 1 (by decide) hp1 fun _ _ hp2 => ?_
  refine step_sacFinishProd hw2 ht 2 (by decide) hp2 fun st3 sub3 hp3 => ?_
  let cp := fun i => (am i && y i) ^^
    (crossOf u1 v1 u2 v2 i (peerA3 i) ^^ crossOf u1 v1 u2 v2 i (peerB3 i))
  have hcore : SacCore x y z am cp t st3 sub3 :=
    ⟨hp3.inv, fun i => (hp3.mask i).2, fun i => hp3.prodV i (fin3_mem_210 i), hp3.mhMask,
      fun i => by simpa [fin3_mem_210 i, hp3.prodV i (fin3_mem_210 i), cp] using hp3.mhProd i⟩
  exact (runs_sacPrep_deliv hcore (fun i => by simp [hp3.prodC i, fin3_mem_210 i])
    hp3.rest hp3.syncSac hp3.mhCoin).mono fun _ _ hpost => ⟨cp, hcm.xor3_prod, hpost⟩

private theorem runs_envHonestSacPrep {x y z : Fin 3 → Bool} {t : ℕ}
    (hw2 : 2 < cap κ) (hw1 : 1 < cap κ) (ht : t < κ + 1)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacInv x y z t t st sub) :
    AuthGMWRunsUnit cap κ ∅ st sub (envHonestSacPrep κ t) fun st' sub' =>
      ∃ am cp, xor3 cp = (xor3 am && xor3 y) ∧ SacPrepPost x y z am cp t st' sub' := by
  unfold envHonestSacPrep
  refine step_sacStart hw2 hw1 ht 0 (by decide) (sacStartAcc_init ht h) fun _ _ h1 => ?_
  refine step_sacStart hw2 hw1 ht 1 (by decide) h1 fun _ _ h2 => ?_
  refine step_sacStart hw2 hw1 ht 2 (by decide) h2 fun st3 sub3 h3 => ?_
  let am := fun i => (st3.party i).sacMask (2, t)
  have hst3 : ∀ i, (st3.party i).sacStarted (2, t) = true :=
    fun i => by simp [h3.started i, fin3_mem_210 i]
  have hmM3 : ∀ i, ((mhSt sub3).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) = some (am i) :=
    fun i => by simpa [fin3_mem_210 i, am] using h3.mhMask i
  have hpM3 : ∀ i j, i ≠ j → ((pairSt sub3 (edge3 i j)).hcomAnd.hcom.bank (pairRoleOf i j)).bits
      (mpGMWPairSlot κ 2 (.sacMask t)) = some (am i) :=
    fun i j hij => by simpa [fin3_mem_210 i, am] using h3.pMask i j hij
  refine AuthGMWRunsUnit.bind (runs_envHonestSync6 (.sacMask t) 2 (fun s _ => am s)
    h3.inv.base.wf hw2 ht
    (fun s => by simp [authGMWSyncSlotReady, h3.inv.w2.wireCmd s, hst3 s])
    (fun s _ _ => rfl)
    (fun s v r _ _ => h3.sync.syncMask s ⟨s, v, .sacMask t, 2, r⟩ rfl rfl)
    (fun s v r _ _ => h3.sync.pubCh ⟨s, v, .sacMask t, 2, r⟩ rfl rfl)
    (fun s v r _ _ => h3.sync.pubResp ⟨s, v, .sacMask t, 2, r⟩ rfl rfl)
    (fun s v r _ _ => h3.sync.syncVer v ⟨s, v, .sacMask t, 2, r⟩ rfl rfl)
    (fun s _ _ => hmM3 s) hpM3
    (fun s v r _ hr => h3.sync.mhMask s v (.sacMask t) r rfl ht hr)
    (fun s v r _ hr => h3.sync.pMask _ _ (.sacMask t) r rfl ht hr)) fun st4 sub4 he => ?_
  obtain ⟨_, _, _, hparty⟩ := he.party
  have hreqAY : ∀ e, (pairSt sub4 e).mulSlots (mpGMWMulId κ 2 (.sacAY t)) =
      { req := fun _ => some (mpGMWSpecSacAY κ 2 1 t) } := fun e => by
    rw [he.pMul e]
    have hr := forall_edge_role_of_peers (P := fun e' r =>
      ((pairSt sub3 e').mulSlots (mpGMWMulId κ 2 (.sacAY t))).req r =
        some (mpGMWSpecSacAY κ 2 1 t))
      (fun i j hij => by simpa [fin3_mem_210 i] using h3.pReqAY i j hij) e
    exact mulSlot_eq_req_both (hr 0) (hr 1) (h3.pMeta e).1.1 (h3.pMeta e).1.2.1
      (h3.pMeta e).1.2.2.1 (h3.pMeta e).1.2.2.2
  have hreqYA : ∀ e, (pairSt sub4 e).mulSlots (mpGMWMulId κ 2 (.sacYA t)) =
      { req := fun _ => some (mpGMWSpecSacYA κ 2 1 t) } := fun e => by
    rw [he.pMul e]
    have hr := forall_edge_role_of_peers (P := fun e' r =>
      ((pairSt sub3 e').mulSlots (mpGMWMulId κ 2 (.sacYA t))).req r =
        some (mpGMWSpecSacYA κ 2 1 t))
      (fun i j hij => by simpa [fin3_mem_210 i] using h3.pReqYA i j hij) e
    exact mulSlot_eq_req_both (hr 0) (hr 1) (h3.pMeta e).2.1 (h3.pMeta e).2.2.1
      (h3.pMeta e).2.2.2.1 (h3.pMeta e).2.2.2.2
  refine (runs_sacPrep_afterSync (am := am) hw2 ht (h3.inv.of_sync he)
    (fun i => by simp [hparty i, hst3 i, am])
    (fun i => by simpa only [hparty i] using h3.rest i) he.verified
    (fun i => (he.mhBits i 2 (.sacMask t) ht (.inr fun _ _ => by rintro ⟨⟩)).trans (hmM3 i))
    (fun i => ⟨(he.mhBits i 2 (.sacProd t) ht (.inr fun _ _ => by rintro ⟨⟩)).trans (h3.mhRest i).1,
      (he.mhBits i 2 (.sacCoin t) ht (.inr fun _ _ => by rintro ⟨⟩)).trans (h3.mhRest i).2⟩)
    (fun i j hij => (he.pBits _ _ 2 (.sacMask t) ht (.inr fun _ => by rintro ⟨⟩)).trans
      (hpM3 i j hij))
    (fun e r =>
      ⟨(he.pBits e r 2 (.sacMulAY t) ht (.inr fun _ => by rintro ⟨⟩)).trans (h3.pOut e r).1,
        (he.pBits e r 2 (.sacMulYA t) ht (.inr fun _ => by rintro ⟨⟩)).trans (h3.pOut e r).2⟩)
    hreqAY hreqYA).mono fun _ _ ⟨cp, hcp, hpost⟩ => ⟨am, cp, hcp, hpost⟩

/-! ### `envHonestSacCoin` -/

/-- Accumulating invariant for `sacCommitCoin 0, 1, 2`. -/
private structure SacCoinAcc (x y z am cp : Fin 3 → Bool) (t : ℕ) (S : Finset (Fin 3))
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  core : SacCore x y z am cp t st sub
  prodC : ∀ i, (st.party i).sacProdCommitted (2, t) = true
  coinC : ∀ i, (st.party i).sacCoinCommitted (2, t) = decide (i ∈ S)
  rest : ∀ i, (st.party i).sacCoinOpened (2, t) = false ∧ (st.party i).sacDOpened (2, t) = false ∧
    (st.party i).sacVOpened (2, t) = false ∧ (st.party i).sacVerified (2, t) = false
  syncSac : ∀ s v r, s ≠ v → r < κ + 1 → (st.party v).syncVerified ⟨s, v, .sacMask t, 2, r⟩ = true
  mhCoin : ∀ i, ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) =
    if i ∈ S then some ((st.party i).sacCoinBit (2, t)) else none
  deliv : ∀ s r, r ≠ s →
    ((mhSt sub).bank s).comDelivered (mpGMWMultiSlot 3 κ 2 .share, r) = true ∧
    ((mhSt sub).bank s).comDelivered (mpGMWMultiSlot 3 κ 2 (.sacMask t), r) = true ∧
    ((mhSt sub).bank s).comDelivered (mpGMWMultiSlot 3 κ 2 (.sacProd t), r) = true

private theorem step_sacCommitCoin {x y z am cp : Fin 3 → Bool} {t : ℕ}
    (hw2 : 2 < cap κ) (ht : t < κ + 1) {S : Finset (Fin 3)} (i : Fin 3) (hi : i ∉ S)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacCoinAcc x y z am cp t S st sub)
    {k : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ st' sub', SacCoinAcc x y z am cp t (insert i S) st' sub' →
      AuthGMWRunsUnit cap κ ∅ st' sub' k P) :
    AuthGMWRunsUnit cap κ ∅ st sub (authGMWEnvN (.sacCommitCoin i 2 t) >>= fun _ => k) P := by
  have hs : ∀ j, j ≠ i → authGMWAllSyncVerified κ (st.party i) j i (.sacMask t) 2 = true :=
    fun j hji => by
      rw [authGMWAllSyncVerified, List.all_eq_true]
      exact fun r hr => h.syncSac j i r hji (List.mem_range.mp hr)
  refine AuthGMWRunsUnit.step_unifBool (closeEval_sacCommitCoin i 2 0 1 t h.core.inv.base.wf
    (Finset.notMem_empty i) hw2 ht (h.core.inv.base.aborted i) (h.core.inv.w2.shareCommitted i)
    (h.prodC i) (by simp [h.coinC i, hi]) (h.core.inv.w2.wireCmd i)
    (hs _ (ne_peerA3 i).symm) (hs _ (ne_peerB3 i).symm)
    (h.deliv _ i (ne_peerA3 i)) (h.deliv _ i (ne_peerB3 i))
    (by simpa [hi] using h.mhCoin i)) fun eb => hk _ _ ?_
  change SacCoinAcc x y z am cp t (insert i S) _
    (Function.update sub 0 (mhUpdBank (mhSt sub) i _))
  have hp : PartyOnlySac t (st.party i) { st.party i with
      sacCoinCommitted := Function.update (st.party i).sacCoinCommitted (2, t) true
      sacCoinBit := Function.update (st.party i).sacCoinBit (2, t) eb } := by
    simp +contextual [PartyOnlySac]
  have hc1 := h.core.updParty i hp (h.core.mask i) (h.core.prod i)
  have hmb : ∀ j id, id ≠ mpGMWMultiSlot 3 κ 2 (.sacCoin t) →
      ((mhSt (Function.update sub 0 (mhUpdBank (mhSt sub) i fun bk =>
        { bk with
          bits := Function.update bk.bits (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) (some eb) }
      ))).bank j).bits id = ((mhSt sub).bank j).bits id := fun j id hne => by
    rw [mhSt_update_zero]
    by_cases hj : j = i
    · subst hj
      rw [mhUpdBank_self]
      exact Function.update_of_ne hne _ _
    · rw [mhUpdBank_ne _ hj]
  refine ⟨⟨hc1.inv.of_mhBit ht i (.sacCoin t) eb (.inr (.inr rfl)), hc1.mask, hc1.prod,
      fun j => (hmb j _ (mpGMWMultiSlot_ne_of (s₁ := .sacMask t) (s₂ := .sacCoin t)
        ht ht (.inr (by rintro ⟨⟩)))).trans (h.core.mhMask j),
      fun j => (hmb j _ (mpGMWMultiSlot_ne_of (s₁ := .sacProd t) (s₂ := .sacCoin t)
        ht ht (.inr (by rintro ⟨⟩)))).trans (h.core.mhProd j)⟩,
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, h.prodC],
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, h.coinC],
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, h.rest],
    fun s v r hsv hr => by
      by_cases hv : v = i
      · subst hv
        simpa [AuthGMWHybridState.updParty] using h.syncSac s v r hsv hr
      · simp [AuthGMWHybridState.updParty, hv, h.syncSac s v r hsv hr],
    fun j => ?_, fun s r hrs => ?_⟩
  · rw [mhSt_update_zero]
    by_cases hj : j = i
    · subst hj
      simp [AuthGMWHybridState.updParty, mhUpdBank_self]
    · simp [AuthGMWHybridState.updParty, hj, mhUpdBank_ne _ hj, h.mhCoin j]
  · rw [mhSt_update_zero]
    by_cases hs' : s = i
    · subst hs'
      rw [mhUpdBank_self]
      exact h.deliv s r hrs
    · rw [mhUpdBank_ne _ hs']
      exact h.deliv s r hrs

/-- Accumulating invariant for `sacOpenCoin 0, 1, 2`. -/
private structure SacOpenCoinAcc (x y z am cp ec : Fin 3 → Bool) (t : ℕ) (S : Finset (Fin 3))
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  core : SacCore x y z am cp t st sub
  coin : ∀ i, (st.party i).sacCoinCommitted (2, t) = true ∧ (st.party i).sacCoinBit (2, t) = ec i
  coinO : ∀ i, (st.party i).sacCoinOpened (2, t) = decide (i ∈ S)
  rest : ∀ i, (st.party i).sacDOpened (2, t) = false ∧
    (st.party i).sacVOpened (2, t) = false ∧ (st.party i).sacVerified (2, t) = false
  mhCoin : ∀ i, ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) = some (ec i)
  comDel : ∀ s r, r ≠ s →
    ((mhSt sub).bank s).comDelivered (mpGMWMultiSlot 3 κ 2 (.sacCoin t), r) = true
  opened : ∀ i ∈ S, ((mhSt sub).bank i).opened (mpGMWSacCoinIds 3 κ 2 t) = some (ec i)

private theorem step_sacOpenCoin {x y z am cp ec : Fin 3 → Bool} {t : ℕ}
    (hw2 : 2 < cap κ) (ht : t < κ + 1) {S : Finset (Fin 3)} (i : Fin 3) (hi : i ∉ S)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacOpenCoinAcc x y z am cp ec t S st sub)
    {k : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ st' sub', SacOpenCoinAcc x y z am cp ec t (insert i S) st' sub' →
      AuthGMWRunsUnit cap κ ∅ st' sub' k P) :
    AuthGMWRunsUnit cap κ ∅ st sub (authGMWEnvN (.sacOpenCoin i 2 t) >>= fun _ => k) P := by
  refine AuthGMWRunsUnit.step_pure (closeEval_sacOpenCoin i 2 t (ec i) (Finset.notMem_empty i)
    hw2 ht (h.core.inv.base.aborted i) (h.coin i).1 (by simp [h.coinO i, hi])
    (h.comDel _ i (ne_peerA3 i)) (h.comDel _ i (ne_peerB3 i)) (h.mhCoin i)) (hk _ _ ?_)
  change SacOpenCoinAcc x y z am cp ec t (insert i S) _
    (Function.update sub 0 (mhUpdBank (mhSt sub) i _))
  have hp : PartyOnlySac t (st.party i) { st.party i with
      sacCoinOpened := Function.update (st.party i).sacCoinOpened (2, t) true } := by
    simp +contextual [PartyOnlySac]
  refine ⟨(h.core.updParty i hp (h.core.mask i) (h.core.prod i)).of_mhOpen i
      (mpGMWSacCoinIds_length_ne_four κ 2 t) (ec i),
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, h.coin],
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, h.coinO],
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, h.rest],
    fun j => by
      rw [mhSt_update_zero]
      by_cases hj : j = i
      · subst hj
        rw [mhUpdBank_self]
        exact h.mhCoin j
      · rw [mhUpdBank_ne _ hj]
        exact h.mhCoin j,
    fun s r hrs => by
      rw [mhSt_update_zero]
      by_cases hs : s = i
      · subst hs
        rw [mhUpdBank_self]
        exact h.comDel s r hrs
      · rw [mhUpdBank_ne _ hs]
        exact h.comDel s r hrs,
    fun j hj => ?_⟩
  rw [mhSt_update_zero]
  rcases Finset.mem_insert.mp hj with rfl | hm
  · simp [mhUpdBank_self]
  · rw [mhUpdBank_ne _ (show j ≠ i from fun he => hi (he ▸ hm))]
    exact h.opened j hm

/-- Postcondition of `envHonestSacCoin κ t`. -/
private structure SacCoinPost (x y z am cp ec : Fin 3 → Bool) (t : ℕ)
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  core : SacCore x y z am cp t st sub
  coin : ∀ i, (st.party i).sacCoinOpened (2, t) = true ∧ (st.party i).sacCoinBit (2, t) = ec i
  rest : ∀ i, (st.party i).sacDOpened (2, t) = false ∧
    (st.party i).sacVOpened (2, t) = false ∧ (st.party i).sacVerified (2, t) = false
  opened : ∀ i, ((mhSt sub).bank i).opened (mpGMWSacCoinIds 3 κ 2 t) = some (ec i)
  openDel : ∀ s r, r ≠ s →
    ((mhSt sub).bank s).openDelivered (mpGMWSacCoinIds 3 κ 2 t, r) = true

private theorem runs_envHonestSacCoin {x y z am cp : Fin 3 → Bool} {t : ℕ}
    (hw2 : 2 < cap κ) (ht : t < κ + 1)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacPrepPost x y z am cp t st sub) :
    AuthGMWRunsUnit cap κ ∅ st sub (envHonestSacCoin κ t) fun st' sub' =>
      ∃ ec, SacCoinPost x y z am cp ec t st' sub' := by
  unfold envHonestSacCoin
  have h0 : SacCoinAcc x y z am cp t ∅ st sub :=
    ⟨h.core, h.prodC, fun i => by simp [(h.rest i).1], fun i => (h.rest i).2, h.syncSac,
      fun i => by simp [h.mhCoin i], h.deliv⟩
  refine step_sacCommitCoin hw2 ht 0 (by decide) h0 fun _ _ h1 => ?_
  refine step_sacCommitCoin hw2 ht 1 (by decide) h1 fun _ _ h2 => ?_
  refine step_sacCommitCoin hw2 ht 2 (by decide) h2 fun st3 sub3 h3 => ?_
  let ec := fun i => (st3.party i).sacCoinBit (2, t)
  have hmC : ∀ i, ((mhSt sub3).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) = some (ec i) :=
    fun i => by simpa [fin3_mem_210 i, ec] using h3.mhCoin i
  refine AuthGMWRunsUnit.bind (runs_envHonestDelivCom6 _ h3.core.inv.base.wf
    fun s => by simp [hmC s]) ?_
  rintro st' _ ⟨hst, rfl⟩
  subst st'
  have ho0 : SacOpenCoinAcc x y z am cp ec t ∅ st3
      (Function.update sub3 0 (mhDelivComAll (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) (mhSt sub3))) :=
    ⟨h3.core.of_mhDelivCom _, fun i => ⟨by simp [h3.coinC i, fin3_mem_210 i], rfl⟩,
      fun i => by simp [(h3.rest i).1], fun i => (h3.rest i).2,
      fun i => by simpa [mhDelivComAll] using hmC i,
      fun s r hrs => by simp [mhDelivComAll, hrs],
      fun _ hm => absurd hm (Finset.notMem_empty _)⟩
  refine step_sacOpenCoin hw2 ht 0 (by decide) ho0 fun _ _ ho1 => ?_
  refine step_sacOpenCoin hw2 ht 1 (by decide) ho1 fun _ _ ho2 => ?_
  refine step_sacOpenCoin hw2 ht 2 (by decide) ho2 fun _ _ ho3 => ?_
  refine (runs_envHonestDelivOpen6 (fun _ => mpGMWSacCoinIds 3 κ 2 t) ho3.core.inv.base.wf
    fun s => by simp [ho3.opened s (fin3_mem_210 s)]).mono ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact ⟨ec, ho3.core.of_mhDelivOpen _,
    fun i => ⟨by simp [ho3.coinO i, fin3_mem_210 i], (ho3.coin i).2⟩, ho3.rest,
    fun i => by simpa [mhDelivOpenAll] using ho3.opened i (fin3_mem_210 i),
    fun s r hrs => by simp [mhDelivOpenAll, hrs]⟩

/-! ### `envHonestSacCheck` and full sacrifice loop -/

/-- Accumulating invariant for `sacOpenD 0, 1, 2`. -/
private structure SacOpenDAcc (x y z am cp ec : Fin 3 → Bool) (t : ℕ) (S : Finset (Fin 3))
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  core : SacCore x y z am cp t st sub
  coin : ∀ i, (st.party i).sacCoinOpened (2, t) = true ∧ (st.party i).sacCoinBit (2, t) = ec i
  dO : ∀ i, (st.party i).sacDOpened (2, t) = decide (i ∈ S)
  coinVal : ∀ i ∈ S, (st.party i).sacCoinVal (2, t) = xor3 ec
  rest : ∀ i, (st.party i).sacVOpened (2, t) = false ∧ (st.party i).sacVerified (2, t) = false
  coinOp : ∀ i, ((mhSt sub).bank i).opened (mpGMWSacCoinIds 3 κ 2 t) = some (ec i)
  coinDel : ∀ s r, r ≠ s →
    ((mhSt sub).bank s).openDelivered (mpGMWSacCoinIds 3 κ 2 t, r) = true
  dOp : ∀ i ∈ S, ((mhSt sub).bank i).opened (mpGMWSacDIds 3 κ 2 0 t (xor3 ec)) =
    some (am i ^^ (xor3 ec && x i))

private theorem step_sacOpenD {x y z am cp ec : Fin 3 → Bool} {t : ℕ}
    (hw2 : 2 < cap κ) (ht : t < κ + 1) {S : Finset (Fin 3)} (i : Fin 3) (hi : i ∉ S)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacOpenDAcc x y z am cp ec t S st sub)
    {k : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ st' sub', SacOpenDAcc x y z am cp ec t (insert i S) st' sub' →
      AuthGMWRunsUnit cap κ ∅ st' sub' k P) :
    AuthGMWRunsUnit cap κ ∅ st sub (authGMWEnvN (.sacOpenD i 2 t) >>= fun _ => k) P := by
  have heEq : ((st.party i).sacCoinBit (2, t) ^^ (ec (peerA3 i) ^^ ec (peerB3 i))) = xor3 ec := by
    rw [(h.coin i).2, xor_self_peers3]
  refine AuthGMWRunsUnit.step_pure (closeEval_sacOpenD i 2 0 1 t (ec (peerA3 i)) (ec (peerB3 i))
    (am i) (x i) (Finset.notMem_empty i) hw2 ht (h.core.inv.base.aborted i) (h.coin i).1
    (by simp [h.dO i, hi]) (h.core.inv.w2.wireCmd i)
    (h.coinDel _ i (ne_peerA3 i)) (h.coinOp _) (h.coinDel _ i (ne_peerB3 i)) (h.coinOp _)
    (h.core.mhMask i) (h.core.inv.w0.mhShare i)) (hk _ _ ?_)
  change SacOpenDAcc x y z am cp ec t (insert i S) _
    (Function.update sub 0 (mhUpdBank (mhSt sub) i _))
  have hp : ∀ v, PartyOnlySac t (st.party i) { st.party i with
      sacDOpened := Function.update (st.party i).sacDOpened (2, t) true
      sacCoinVal := Function.update (st.party i).sacCoinVal (2, t) v } :=
    fun _ => by simp +contextual [PartyOnlySac]
  refine ⟨(h.core.updParty i (hp _) (h.core.mask i) (h.core.prod i)).of_mhOpen i
      (mpGMWSacDIds_length_ne_four κ 2 0 t _) _,
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, h.coin],
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, h.dO],
    fun j hj => ?_,
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, h.rest],
    fun j => ?_, fun s r hrs => ?_, fun j hj => ?_⟩
  · rcases Finset.mem_insert.mp hj with rfl | hm
    · simp [AuthGMWHybridState.updParty, heEq]
    · simp [AuthGMWHybridState.updParty, show j ≠ i from fun he => hi (he ▸ hm), h.coinVal j hm]
  · rw [mhSt_update_zero]
    by_cases hj : j = i
    · subst hj
      rw [mhUpdBank_self]
      exact (Function.update_of_ne (mpGMWSacCoinIds_ne_sacDIds ht _) _ _).trans (h.coinOp j)
    · rw [mhUpdBank_ne _ hj]
      exact h.coinOp j
  · rw [mhSt_update_zero]
    by_cases hs : s = i
    · subst hs
      rw [mhUpdBank_self]
      exact h.coinDel s r hrs
    · rw [mhUpdBank_ne _ hs]
      exact h.coinDel s r hrs
  · rw [mhSt_update_zero]
    rcases Finset.mem_insert.mp hj with rfl | hm
    · simp [mhUpdBank_self, heEq]
    · rw [mhUpdBank_ne _ (show j ≠ i from fun he => hi (he ▸ hm))]
      exact h.dOp j hm

/-- Accumulating invariant for `sacOpenV 0, 1, 2`. -/
private structure SacOpenVAcc (x y z am cp : Fin 3 → Bool) (e : Bool) (t : ℕ) (S : Finset (Fin 3))
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  core : SacCore x y z am cp t st sub
  dState : ∀ i, (st.party i).sacDOpened (2, t) = true ∧ (st.party i).sacCoinVal (2, t) = e
  vO : ∀ i, (st.party i).sacVOpened (2, t) = decide (i ∈ S)
  dVal : ∀ i ∈ S, (st.party i).sacDVal (2, t) = xor3 (fun j => am j ^^ (e && x j))
  notVer : ∀ i, (st.party i).sacVerified (2, t) = false
  dOp : ∀ i, ((mhSt sub).bank i).opened (mpGMWSacDIds 3 κ 2 0 t e) = some (am i ^^ (e && x i))
  dDel : ∀ s r, r ≠ s → ((mhSt sub).bank s).openDelivered (mpGMWSacDIds 3 κ 2 0 t e, r) = true
  vOp : ∀ i ∈ S,
    let d := xor3 (fun j => am j ^^ (e && x j))
    ((mhSt sub).bank i).opened (mpGMWSacVIds 3 κ 2 1 t e d) =
      some (cp i ^^ (e && z i) ^^ (d && y i))

private theorem step_sacOpenV {x y z am cp : Fin 3 → Bool} {e : Bool} {t : ℕ}
    (hw2 : 2 < cap κ) (ht : t < κ + 1) {S : Finset (Fin 3)} (i : Fin 3) (hi : i ∉ S)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacOpenVAcc x y z am cp e t S st sub)
    {k : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ st' sub', SacOpenVAcc x y z am cp e t (insert i S) st' sub' →
      AuthGMWRunsUnit cap κ ∅ st' sub' k P) :
    AuthGMWRunsUnit cap κ ∅ st sub (authGMWEnvN (.sacOpenV i 2 t) >>= fun _ => k) P := by
  let dv := fun j => am j ^^ (e && x j)
  have heq : (st.party i).sacCoinVal (2, t) = e := (h.dState i).2
  have hdEq : ((st.party i).sacMask (2, t) ^^ ((st.party i).sacCoinVal (2, t) &&
      (st.party i).share 0) ^^ (dv (peerA3 i) ^^ dv (peerB3 i))) = xor3 dv := by
    rw [h.core.mask i, heq, h.core.inv.w0.share i]
    exact xor_self_peers3 i dv
  refine AuthGMWRunsUnit.step_pure (closeEval_sacOpenV i 2 0 1 t (dv (peerA3 i)) (dv (peerB3 i))
    (cp i) (z i) (y i) (Finset.notMem_empty i) hw2 ht (h.core.inv.base.aborted i) (h.dState i).1
    (by simp [h.vO i, hi]) (h.core.inv.w2.wireCmd i)
    (by simpa only [sub_zero_bank, heq] using h.dDel _ i (ne_peerA3 i))
    (by simpa only [sub_zero_bank, heq, dv] using h.dOp (peerA3 i))
    (by simpa only [sub_zero_bank, heq] using h.dDel _ i (ne_peerB3 i))
    (by simpa only [sub_zero_bank, heq, dv] using h.dOp (peerB3 i))
    (h.core.mhProd i) (h.core.inv.w2.mhShare i) (h.core.inv.w1.mhShare i)) (hk _ _ ?_)
  change SacOpenVAcc x y z am cp e t (insert i S) _
    (Function.update sub 0 (mhUpdBank (mhSt sub) i _))
  have hp : ∀ v, PartyOnlySac t (st.party i) { st.party i with
      sacVOpened := Function.update (st.party i).sacVOpened (2, t) true
      sacDVal := Function.update (st.party i).sacDVal (2, t) v } :=
    fun _ => by simp +contextual [PartyOnlySac]
  refine ⟨(h.core.updParty i (hp _) (h.core.mask i) (h.core.prod i)).of_mhOpen i
      (mpGMWSacVIds_length_ne_four κ 2 1 t _ _) _,
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, h.dState],
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, h.vO],
    fun j hj => ?_,
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, h.notVer],
    fun j => ?_, fun s r hrs => ?_, fun j hj => ?_⟩
  · rcases Finset.mem_insert.mp hj with rfl | hm
    · simp only [AuthGMWHybridState.updParty, Function.update_self]
      exact hdEq
    · simp [AuthGMWHybridState.updParty, show j ≠ i from fun he => hi (he ▸ hm), h.dVal j hm]
  · rw [mhSt_update_zero]
    by_cases hj : j = i
    · subst hj
      rw [mhUpdBank_self]
      dsimp only
      rw [heq]
      exact (Function.update_of_ne (mpGMWSacDIds_ne_sacVIds ht e _) _ _).trans (h.dOp j)
    · rw [mhUpdBank_ne _ hj]
      exact h.dOp j
  · rw [mhSt_update_zero]
    by_cases hs : s = i
    · subst hs
      rw [mhUpdBank_self]
      exact h.dDel s r hrs
    · rw [mhUpdBank_ne _ hs]
      exact h.dDel s r hrs
  · rw [mhSt_update_zero]
    rcases Finset.mem_insert.mp hj with rfl | hm
    · rw [mhUpdBank_self]
      dsimp only
      rw [hdEq, heq]
      dsimp only [dv]
      rw [Function.update_self]
    · rw [mhUpdBank_ne _ (show j ≠ i from fun he => hi (he ▸ hm))]
      exact h.vOp j hm

/-- Accumulating invariant for `sacVerify 0, 1, 2`. -/
private structure SacVerAcc (x y z cp : Fin 3 → Bool) (e d : Bool) (t : ℕ) (S : Finset (Fin 3))
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  inv : SacInv x y z t (t + 1) st sub
  vState : ∀ i, (st.party i).sacVOpened (2, t) = true ∧ (st.party i).sacProd (2, t) = cp i ∧
    (st.party i).sacCoinVal (2, t) = e ∧ (st.party i).sacDVal (2, t) = d
  ver : ∀ i, (st.party i).sacVerified (2, t) = decide (i ∈ S)
  vOp : ∀ i, ((mhSt sub).bank i).opened (mpGMWSacVIds 3 κ 2 1 t e d) =
    some (cp i ^^ (e && z i) ^^ (d && y i))
  vDel : ∀ s r, r ≠ s → ((mhSt sub).bank s).openDelivered (mpGMWSacVIds 3 κ 2 1 t e d, r) = true

private theorem step_sacVerify {x y z cp : Fin 3 → Bool} {e d : Bool} {t : ℕ}
    (hw2 : 2 < cap κ) (ht : t < κ + 1)
    (hzero : xor3 (fun j => cp j ^^ (e && z j) ^^ (d && y j)) = false)
    {S : Finset (Fin 3)} (i : Fin 3) (hi : i ∉ S)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacVerAcc x y z cp e d t S st sub)
    {k : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ st' sub', SacVerAcc x y z cp e d t (insert i S) st' sub' →
      AuthGMWRunsUnit cap κ ∅ st' sub' k P) :
    AuthGMWRunsUnit cap κ ∅ st sub (authGMWEnvN (.sacVerify i 2 t) >>= fun _ => k) P := by
  let vv := fun j => cp j ^^ (e && z j) ^^ (d && y j)
  obtain ⟨hvo, hcp, heq, hdq⟩ := h.vState i
  have hz : (((st.party i).sacProd (2, t) ^^ ((st.party i).sacCoinVal (2, t) &&
      (st.party i).share 2) ^^ ((st.party i).sacDVal (2, t) && (st.party i).share 1)) ^^
      (vv (peerA3 i) ^^ vv (peerB3 i))) = false := by
    rw [hcp, heq, hdq, h.inv.w2.share i, h.inv.w1.share i]
    exact (xor_self_peers3 i vv).trans hzero
  refine AuthGMWRunsUnit.step_pure (closeEval_sacVerify_pass i 2 0 1 t (vv (peerA3 i))
    (vv (peerB3 i)) (Finset.notMem_empty i) hw2 ht (h.inv.base.aborted i) hvo
    (by simp [h.ver i, hi]) (h.inv.w2.wireCmd i)
    (by simpa only [sub_zero_bank, heq, hdq] using h.vDel _ i (ne_peerA3 i))
    (by simpa only [sub_zero_bank, heq, hdq, vv] using h.vOp (peerA3 i))
    (by simpa only [sub_zero_bank, heq, hdq] using h.vDel _ i (ne_peerB3 i))
    (by simpa only [sub_zero_bank, heq, hdq, vv] using h.vOp (peerB3 i)) hz) (hk _ _ ?_)
  have hp : PartyOnlySac t (st.party i) { st.party i with
      sacVerified := Function.update (st.party i).sacVerified (2, t) true } := by
    simp +contextual [PartyOnlySac]
  exact ⟨h.inv.updParty i hp,
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, h.vState],
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, h.ver],
    h.vOp, h.vDel⟩

private theorem runs_envHonestSacCheck {x y z am cp ec : Fin 3 → Bool} {t : ℕ}
    (hw2 : 2 < cap κ) (ht : t < κ + 1)
    (hz : xor3 z = (xor3 x && xor3 y)) (hc : xor3 cp = (xor3 am && xor3 y))
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacCoinPost x y z am cp ec t st sub) :
    AuthGMWRunsUnit cap κ ∅ st sub (envHonestSacCheck κ t) fun st' sub' =>
      SacInv x y z (t + 1) (t + 1) st' sub' := by
  unfold envHonestSacCheck
  refine runs_envHonestPublicXor_bind _ ec h.opened ?_
  let e := xor3 ec
  let dv := fun j => am j ^^ (e && x j)
  let d := xor3 dv
  have hd0 : SacOpenDAcc x y z am cp ec t ∅ st sub :=
    ⟨h.core, h.coin, fun i => by simp [(h.rest i).1], fun _ hm => absurd hm (Finset.notMem_empty _),
      fun i => (h.rest i).2, h.opened, h.openDel, fun _ hm => absurd hm (Finset.notMem_empty _)⟩
  refine step_sacOpenD hw2 ht 0 (by decide) hd0 fun _ _ hd1 => ?_
  refine step_sacOpenD hw2 ht 1 (by decide) hd1 fun _ _ hd2 => ?_
  refine step_sacOpenD hw2 ht 2 (by decide) hd2 fun stD subD hd3 => ?_
  refine AuthGMWRunsUnit.bind (runs_envHonestDelivOpen6 (fun _ => mpGMWSacDIds 3 κ 2 0 t e)
    hd3.core.inv.base.wf fun s => by simp [e, hd3.dOp s (fin3_mem_210 s)]) ?_
  rintro st' _ ⟨hst, rfl⟩
  subst st'
  let subD' := Function.update subD 0
    (mhDelivOpenAll (fun _ => mpGMWSacDIds 3 κ 2 0 t e) (mhSt subD))
  have hdOp' : ∀ s, ((mhSt subD').bank s).opened
      (mpGMWSacDIds 3 κ 2 0 t e) = some (dv s) :=
    fun s => by simpa [subD', mhDelivOpenAll, dv, e] using hd3.dOp s (fin3_mem_210 s)
  refine runs_envHonestPublicXor_bind _ dv hdOp' ?_
  have hv0 : SacOpenVAcc x y z am cp e t ∅ stD subD' :=
    ⟨hd3.core.of_mhDelivOpen _,
      fun i => ⟨by simp [hd3.dO i, fin3_mem_210 i], hd3.coinVal i (fin3_mem_210 i)⟩,
      fun i => by simp [(hd3.rest i).1], fun _ hm => absurd hm (Finset.notMem_empty _),
      fun i => (hd3.rest i).2, hdOp', fun s r hrs => by simp [subD', mhDelivOpenAll, hrs],
      fun _ hm => absurd hm (Finset.notMem_empty _)⟩
  refine step_sacOpenV hw2 ht 0 (by decide) hv0 fun _ _ hv1 => ?_
  refine step_sacOpenV hw2 ht 1 (by decide) hv1 fun _ _ hv2 => ?_
  refine step_sacOpenV hw2 ht 2 (by decide) hv2 fun stV subV hv3 => ?_
  refine AuthGMWRunsUnit.bind (runs_envHonestDelivOpen6 (fun _ => mpGMWSacVIds 3 κ 2 1 t e d)
    hv3.core.inv.base.wf fun s => by simp [d, dv, hv3.vOp s (fin3_mem_210 s)]) ?_
  rintro st' _ ⟨hst, rfl⟩
  subst st'
  let subV' := Function.update subV 0
    (mhDelivOpenAll (fun _ => mpGMWSacVIds 3 κ 2 1 t e d) (mhSt subV))
  have hzero : xor3 (fun j => cp j ^^ (e && z j) ^^ (d && y j)) = false :=
    xor3_sacrifice_zero x y z am cp e hz hc
  have hr0 : SacVerAcc x y z cp e d t ∅ stV subV' :=
    ⟨(hv3.core.of_mhDelivOpen _).inv,
      fun i => ⟨by simp [hv3.vO i, fin3_mem_210 i], hv3.core.prod i, (hv3.dState i).2,
        hv3.dVal i (fin3_mem_210 i)⟩,
      fun i => by simp [hv3.notVer i],
      fun i => by simpa [subV', mhDelivOpenAll, d, dv] using hv3.vOp i (fin3_mem_210 i),
      fun s r hrs => by simp [subV', mhDelivOpenAll, hrs]⟩
  refine step_sacVerify hw2 ht hzero 0 (by decide) hr0 fun _ _ hr1 => ?_
  refine step_sacVerify hw2 ht hzero 1 (by decide) hr1 fun _ _ hr2 => ?_
  refine step_sacVerify hw2 ht hzero 2 (by decide) hr2 fun _ _ hr3 => ?_
  exact AuthGMWRunsUnit.pure (hr3.inv.step_done fun i => by simp [hr3.ver i, fin3_mem_210 i])

private theorem runs_envHonestSacRound {x y z : Fin 3 → Bool} {t : ℕ}
    (hcap : 3 ≤ cap κ) (ht : t < κ + 1) (hz : xor3 z = (xor3 x && xor3 y))
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacInv x y z t t st sub) :
    AuthGMWRunsUnit cap κ ∅ st sub (envHonestSacRound κ t) fun st' sub' =>
      SacInv x y z (t + 1) (t + 1) st' sub' := by
  have hw2 : 2 < cap κ := by omega
  have hw1 : 1 < cap κ := by omega
  unfold envHonestSacRound
  refine AuthGMWRunsUnit.bind (runs_envHonestSacPrep hw2 hw1 ht h) ?_
  rintro _ _ ⟨am, cp, hcp, hprep⟩
  refine AuthGMWRunsUnit.bind (runs_envHonestSacCoin hw2 ht hprep) ?_
  rintro _ _ ⟨ec, hcoin⟩
  exact runs_envHonestSacCheck hw2 ht hz hcp hcoin

/-- All `κ + 1` honest sacrifice rounds on AND wire `2 = and 0 1` pass, advancing
`SacInv x y z 0 0` to `SacInv x y z (κ + 1) (κ + 1)`. -/
theorem runs_envHonestSacAll {x y z : Fin 3 → Bool} (hcap : 3 ≤ cap κ)
    (hz : xor3 z = (xor3 x && xor3 y))
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacInv x y z 0 0 st sub) :
    AuthGMWRunsUnit cap κ ∅ st sub
      ((List.range (κ + 1)).foldlM (fun _ t => envHonestSacRound κ t) ())
      fun st' sub' => SacInv x y z (κ + 1) (κ + 1) st' sub' :=
  AuthGMWRunsUnit.foldlM_range_lt (κ + 1) (envHonestSacRound κ)
    (fun t st' sub' => SacInv x y z t t st' sub')
    (fun _ ht _ _ hi => runs_envHonestSacRound hcap ht hz hi)
    (κ + 1) (le_refl _) st sub h

end Sac

end Cslib.Crypto.Protocols.UC

end
