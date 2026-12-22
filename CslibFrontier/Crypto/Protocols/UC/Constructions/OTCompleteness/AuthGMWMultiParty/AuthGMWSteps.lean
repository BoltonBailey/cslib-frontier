/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWExec

/-!
# Three-Party Honest Activation Step Lemmas for `authGMWProtocol 3 cap`

Provides `C`-parametric `Machine.closeEval` transition lemmas for every honest-party network
activation of `authGMWProtocol 3 cap` (`initZero`, `startWire`, `finishInputShare`,
`finishAndShare`, `sacStart`, `sacFinishProd`, `sacCommitCoin`, `sacOpenCoin`, `sacOpenD`,
`sacOpenV`, `sacVerify`, `startOpen`, `sendOpen`, `finalizeOpen`), together with `fMultiHCom` and
pairwise `fHComMul` single-step helper lemmas, shared by both the `C = {1, 2}` collusion-catching
regression proof (`AuthGMWCollusion.lean`) and the `C = ∅` end-to-end completeness proof
(`AuthGMWHonest.lean`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.peerA3`, `peerB3`: the two distinct peers of any `i : Fin 3` in
  ascending order, collapsing `List.finRange 3` loops uniformly across all three parties.

## Main results

* `Cslib.Crypto.Protocols.UC.closeEval_initZero`, `closeEval_startWire_input_owner`,
  `closeEval_startWire_input_peer`, `closeEval_finishInputShare_owner`,
  `closeEval_finishInputShare_peer`, `closeEval_startWire_and`, `closeEval_finishAndShare`:
  wire-evaluation step laws.
* `Cslib.Crypto.Protocols.UC.closeEval_sacStart`, `closeEval_sacFinishProd`,
  `closeEval_sacCommitCoin`, `closeEval_sacOpenCoin`, `closeEval_sacOpenD`,
  `closeEval_sacOpenV`, `closeEval_sacVerify_pass`, `closeEval_sacVerify_fail`:
  sacrificing multiplication-check step laws.
* `Cslib.Crypto.Protocols.UC.closeEval_startOpen_recv`, `closeEval_startOpen_peer`,
  `closeEval_sendOpen`, `closeEval_finalizeOpen`: output-opening step laws.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

/-! ### Three-party peer helpers and `List.finRange 3` reduction -/

/-- First (smaller) peer of `i : Fin 3`. -/
@[expose] def peerA3 : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 0

/-- Second (larger) peer of `i : Fin 3`. -/
@[expose] def peerB3 : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 2
  | 2 => 1

/-- `peerA3 0 = 1`. -/
@[simp] theorem peerA3_zero : peerA3 0 = 1 := by decide
/-- `peerA3 1 = 0`. -/
@[simp] theorem peerA3_one : peerA3 1 = 0 := by decide
/-- `peerA3 2 = 0`. -/
@[simp] theorem peerA3_two : peerA3 2 = 0 := by decide
/-- `peerB3 0 = 2`. -/
@[simp] theorem peerB3_zero : peerB3 0 = 2 := by decide
/-- `peerB3 1 = 2`. -/
@[simp] theorem peerB3_one : peerB3 1 = 2 := by decide
/-- `peerB3 2 = 1`. -/
@[simp] theorem peerB3_two : peerB3 2 = 1 := by decide

/-- `i ≠ peerA3 i` for every `i : Fin 3`. -/
theorem ne_peerA3 (i : Fin 3) : i ≠ peerA3 i := by fin_cases i <;> decide

/-- `i ≠ peerB3 i` for every `i : Fin 3`. -/
theorem ne_peerB3 (i : Fin 3) : i ≠ peerB3 i := by fin_cases i <;> decide

/-- The two edges incident to `i : Fin 3` are distinct. -/
private theorem findPair_peerA3_ne_peerB3 (i : Fin 3) :
    findPair i (peerA3 i) (ne_peerA3 i) ≠ findPair i (peerB3 i) (ne_peerB3 i) := by
  fin_cases i <;> decide

/-- `xorPeers i f` on `Fin 3` is `f (peerA3 i) ^^ f (peerB3 i)`. -/
theorem xorPeers_fin3 (i : Fin 3) (f : Fin 3 → Bool) :
    xorPeers i f = (f (peerA3 i) ^^ f (peerB3 i)) := by
  fin_cases i <;> simp [xorPeers, peerA3, peerB3, List.finRange_succ, List.finRange_zero]

/-- `List.finRange 3` evaluates to `[0, 1, 2]`. -/
theorem finRange_three : List.finRange 3 = [0, 1, 2] := by decide

/-- Folding a peer-guarded monadic step over `List.finRange 3` runs `peerA3 i` then `peerB3 i`. -/
theorem foldlM_finRange3_peers {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (i : Fin 3) (step : α → (j : Fin 3) → i ≠ j → m α) (init : α) :
    (List.finRange 3).foldlM (fun acc j => if h : i ≠ j then step acc j h else pure acc) init =
      (step init (peerA3 i) (ne_peerA3 i) >>= fun a => step a (peerB3 i) (ne_peerB3 i)) := by
  rw [finRange_three]
  fin_cases i <;>
    simp [peerA3, peerB3, List.foldlM_cons, List.foldlM_nil, pure_bind, bind_pure]

/-- Folding a boolean-guarded peer step over `List.finRange 3` runs `peerA3 i` then `peerB3 i`. -/
private theorem foldlM_finRange3_peers_ne {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (i : Fin 3) (step : α → Fin 3 → m α) (init : α) :
    (List.finRange 3).foldlM (fun acc j => if i ≠ j then step acc j else pure acc) init =
      (step init (peerA3 i) >>= fun a => step a (peerB3 i)) := by
  rw [finRange_three]
  fin_cases i <;>
    simp [peerA3, peerB3, List.foldlM_cons, List.foldlM_nil, pure_bind, bind_pure]

/-- `authGMWForPeers i body` on `Fin 3` runs `body (peerA3 i)` then `body (peerB3 i)`. -/
private theorem authGMWForPeers_fin3 (i : Fin 3)
    (body : (j : Fin 3) → i ≠ j → ProbOracleComp (AuthGMWSubSpec 3) Unit) :
    authGMWForPeers i body = (body (peerA3 i) (ne_peerA3 i) >>= fun _ =>
      body (peerB3 i) (ne_peerB3 i)) := by
  unfold authGMWForPeers
  exact foldlM_finRange3_peers i (fun _ j h => body j h) ()

/-- `authGMWQueryPairAllPeers i x` on `Fin 3` queries `peerA3 i` then `peerB3 i`. -/
private theorem authGMWQueryPairAllPeers_fin3 (i : Fin 3) (x : HComMulInput) :
    authGMWQueryPairAllPeers i x = (do
      let _ ← authGMWQueryPair i (peerA3 i) (ne_peerA3 i) x
      let _ ← authGMWQueryPair i (peerB3 i) (ne_peerB3 i) x
      pure ()) := by
  unfold authGMWQueryPairAllPeers
  rw [authGMWForPeers_fin3]
  simp only [bind_assoc, pure_bind]

/-! ### Reusable `fMultiHCom` and `fHComMul` step lemmas -/

/-- Convenience projection of `(sub e.succ).cap = authGMWPairCap cap κ`. -/
theorem AuthGMWSubWF.pairStateCap {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {sub : AuthGMWSubState 3 cap κ C} (hwf : AuthGMWSubWF cap κ C sub)
    (e : Fin (pairCount 3)) : (sub e.succ).cap = authGMWPairCap cap κ :=
  hwf.pairCap e 0

/-- Backdoor `queryOpen` on an opened combination in `MultiHComState`. -/
theorem mh_backdoor_queryOpen (mh : MultiHComState 3) (s : Fin 3) (ids : List ℕ) (val : Bool)
    (hop : (mh.bank s).opened ids = some val) :
    mh.stepBackdoor (.queryOpen s ids) = (some (.openedLin s ids val), mh) := by
  simp [MultiHComState.stepBackdoor, hop]

/-- Requesting a fresh in-bounds multiplication in `HComMulState`. -/
theorem hm_stepInput_reqMul (hm : HComMulState) (role : Fin 2) (mId : ℕ) (sp : MulSpec)
    (hlt : mId < hm.cap) (hsp : sp.inBounds hm.cap = true)
    (hnone : (hm.mulSlots mId).req role = none) :
    hm.stepInput role (.reqMul mId sp) =
      (none, hm.setMul mId
        { hm.mulSlots mId with req := Function.update (hm.mulSlots mId).req role (some sp) }) := by
  simp [HComMulState.stepInput, hlt, hsp, hnone]

/-- Proving a fresh local AND in `HComMulState`. -/
theorem hm_stepInput_proveAnd (hm : HComMulState) (role : Fin 2) (idA idB idD : ℕ)
    (a b : Bool) (hidle : hm.hcomAnd.andSlots role idD = .idle)
    (ha : (hm.hcomAnd.hcom.bank role).bits idA = some a)
    (hb : (hm.hcomAnd.hcom.bank role).bits idB = some b)
    (hd : (hm.hcomAnd.hcom.bank role).bits idD = some (a && b)) :
    hm.stepInput role (.proveAnd idA idB idD) =
      (none, { hm with hcomAnd := hm.hcomAnd.setAnd role idD (.pending idA idB) }) := by
  simp [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HComAndState.andHolds, bitsAndHolds, hidle, ha, hb, hd]

/-- Delivering a pending local AND proof in `HComMulState`. -/
theorem hm_stepBackdoor_deliverAnd (hm : HComMulState) (role : Fin 2) (idA idB idD : ℕ)
    (hnab : (hm.hcomAnd.hcom.bank role).aborted = false)
    (hp : hm.hcomAnd.andSlots role idD = .pending idA idB) :
    hm.stepBackdoor (.hcomAnd (.deliverAnd role idD)) =
      pure (.hcomAnd none,
        { hm with hcomAnd := hm.hcomAnd.setAnd role idD (.verified idA idB) }) := by
  simp [HComMulState.stepBackdoor, HComAndState.stepBackdoor, hnab, hp]

/-- Querying a delivered multiplication share in `HComMulState`. -/
private theorem hm_stepInput_queryMul (hm : HComMulState) (role : Fin 2) (mId : ℕ) (u v : Bool)
    (hlt : mId < hm.cap) (hdel : (hm.mulSlots mId).delivered role = true)
    (hsh : (hm.mulSlots mId).shares = some (u, v)) :
    hm.stepInput role (.queryMul mId) = (some (.mulShare mId (if role = 0 then u else v)), hm) := by
  simp [HComMulState.stepInput, hlt, hdel, hsh]

/-- Querying a verified local AND proof in `HComMulState`. -/
theorem hm_stepInput_queryAnd (hm : HComMulState) (vRole sRole : Fin 2) (idA idB idD : ℕ)
    (h1 : 1 - vRole = sRole) (hA : idA < hm.cap) (hB : idB < hm.cap) (hD : idD < hm.cap)
    (hver : hm.hcomAnd.andSlots sRole idD = .verified idA idB) :
    hm.stepInput vRole (.queryAnd idA idB idD) =
      (some (.andVerified sRole idA idB idD), hm) := by
  simp [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput, hA, hB, hD, h1,
    hver, HComAndOutput.toMul]

/-- Helper for collecting both peer `fMultiHCom` openings via `authGMWCollectPeerMultiOpen`. -/
private theorem runSub_collectPeerMultiOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (i : Fin 3) (ids : List ℕ) (vA vB : Bool) {sub : AuthGMWSubState 3 cap κ C} (hi : i ∉ C)
    (hdelA : ((sub 0).bank (peerA3 i)).openDelivered (ids, i) = true)
    (hopA : ((sub 0).bank (peerA3 i)).opened ids = some vA)
    (hdelB : ((sub 0).bank (peerB3 i)).openDelivered (ids, i) = true)
    (hopB : ((sub 0).bank (peerB3 i)).opened ids = some vB) :
    (AuthGMWRSub3 cap κ C).runFrom (liftHetMultiParty (authGMWCollectPeerMultiOpen i ids))
      (authGMWMkSub sub) = pure (some (vA ^^ vB), authGMWMkSub sub) := by
  unfold authGMWCollectPeerMultiOpen
  rw [foldlM_finRange3_peers_ne i]
  rw [authGMWRunSub_bind, authGMWRunSub_qMH_bind hi,
    mh_queryOpen (sub 0) i (peerA3 i) ids vA (ne_peerA3 i) hdelA hopA]
  dsimp only [authGMWExtractMultiOpened]
  rw [Function.update_eq_self, authGMWRunSub_pure, pure_bind]
  rw [authGMWRunSub_qMH_bind hi,
    mh_queryOpen (sub 0) i (peerB3 i) ids vB (ne_peerB3 i) hdelB hopB]
  dsimp only [authGMWExtractMultiOpened]
  rw [Function.update_eq_self]
  simp only [decide_true, Bool.and_self, ↓reduceIte, Bool.false_xor]
  exact authGMWRunSub_pure _ sub

/-! ### Wire-evaluation honest activation step laws -/

/-- `initZero i` commits `false` at `mpGMWPairZero` on both edges incident to honest party `i`. -/
theorem closeEval_initZero {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)} (i : Fin 3)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hi : i ∉ C)
    (hzc : (st.party i).zeroCommitted = false)
    (hA : ((sub (findPair i (peerA3 i) (ne_peerA3 i)).succ).hcomAnd.hcom.bank
      (pairRoleOf i (peerA3 i))).bits mpGMWPairZero = none)
    (hB : ((sub (findPair i (peerB3 i) (ne_peerB3 i)).succ).hcomAnd.hcom.bank
      (pairRoleOf i (peerB3 i))).bits mpGMWPairZero = none) :
    let eA := findPair i (peerA3 i) (ne_peerA3 i)
    let eB := findPair i (peerB3 i) (ne_peerB3 i)
    let rA := pairRoleOf i (peerA3 i)
    let rB := pairRoleOf i (peerB3 i)
    Machine.closeEval (((AuthGMWR3 cap κ C).handle (.inr (.inr (.outer (.initZero i))))).run
      (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt
        (st.updParty i { st.party i with zeroCommitted := true })
        (Function.update (Function.update sub eA.succ (hmUpdBank (sub eA.succ) rA fun bk =>
            { bk with bits := Function.update bk.bits mpGMWPairZero (some false) }))
          eB.succ (hmUpdBank (sub eB.succ) rB fun bk =>
            { bk with bits := Function.update bk.bits mpGMWPairZero (some false) }))) := by
  intro eA eB rA rB
  have hlt : mpGMWPairZero < authGMWPairCap cap κ := by
    unfold mpGMWPairZero authGMWPairCap; omega
  refine closeEval_authGMWNet_pure ?_
  dsimp only [authGMWNetHandle]
  rw [ite_eq_right hi, hzc, Bool.not_false, ite_eq_left rfl]
  rw [authGMWRunSub_bind, authGMWQueryPairAllPeers_fin3, authGMWRunSub_qPair_bind (ne_peerA3 i) hi,
    hm_stepInput_commit (sub eA.succ) rA mpGMWPairZero false (hwf.pairCap eA rA ▸ hlt) hA]
  dsimp only
  rw [authGMWRunSub_qPair_bind (ne_peerB3 i) hi,
    authGMWUpdSubPair_ne _ (findPair_peerA3_ne_peerB3 i).symm,
    hm_stepInput_commit (sub eB.succ) rB mpGMWPairZero false (hwf.pairCap eB rB ▸ hlt) hB]
  dsimp only
  rw [authGMWRunSub_pure, pure_bind]
  exact authGMWRunSub_pure _ _

/-- `startWire i w (.input i)` requests the input-sharing `0×0` multiplication on both edges. -/
theorem closeEval_startWire_input_owner {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (i : Fin 3) (w : ℕ) {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hi : i ∉ C) (hw : w < cap κ)
    (hnab : (st.party i).aborted = false) (hns : (st.party i).started w = false)
    (hcmd : (st.party i).wireCmd w = some (.input i)) (hzc : (st.party i).zeroCommitted = true)
    (hA : ((sub (findPair i (peerA3 i) (ne_peerA3 i)).succ).mulSlots
      (mpGMWMulId κ w .input)).req (pairRoleOf i (peerA3 i)) = none)
    (hB : ((sub (findPair i (peerB3 i) (ne_peerB3 i)).succ).mulSlots
      (mpGMWMulId κ w .input)).req (pairRoleOf i (peerB3 i)) = none) :
    let eA := findPair i (peerA3 i) (ne_peerA3 i)
    let eB := findPair i (peerB3 i) (ne_peerB3 i)
    let rA := pairRoleOf i (peerA3 i)
    let rB := pairRoleOf i (peerB3 i)
    let mId := mpGMWMulId κ w .input
    let sp := mpGMWSpecIn κ w
    Machine.closeEval (((AuthGMWR3 cap κ C).handle
      (.inr (.inr (.outer (.startWire i w (.input i)))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt
        (st.updParty i { st.party i with started := Function.update (st.party i).started w true })
        (Function.update (Function.update sub eA.succ
          ((sub eA.succ).setMul mId { (sub eA.succ).mulSlots mId with
            req := Function.update ((sub eA.succ).mulSlots mId).req rA (some sp) }))
          eB.succ ((sub eB.succ).setMul mId { (sub eB.succ).mulSlots mId with
            req := Function.update ((sub eB.succ).mulSlots mId).req rB (some sp) }))) := by
  intro eA eB rA rB mId sp
  have hmLt : mId < authGMWPairCap cap κ := mpGMWMulId_lt hw trivial
  have hsp : sp.inBounds (authGMWPairCap cap κ) = true := mpGMWSpecIn_inBounds hw
  refine closeEval_authGMWNet_pure ?_
  dsimp only [authGMWNetHandle, authGMWHandleStartWire]
  rw [ite_eq_right hi]
  have hgd : (decide (w < cap κ) && !(st.party i).aborted && !(st.party i).started w &&
      (AuthGMWWireOp.input i).deps.all (st.party i).ready &&
      decide ((st.party i).wireCmd w = some (.input i))) = true := by
    simp [hw, hnab, hns, AuthGMWWireOp.deps, hcmd]
  rw [ite_eq_left hgd, hzc, ite_eq_left rfl, dite_eq_left rfl]
  rw [authGMWRunSub_bind, authGMWQueryPairAllPeers_fin3, authGMWRunSub_qPair_bind (ne_peerA3 i) hi,
    hm_stepInput_reqMul (sub eA.succ) rA mId sp ((hwf.pairStateCap eA).symm ▸ hmLt)
      ((hwf.pairStateCap eA).symm ▸ hsp) hA]
  dsimp only
  rw [authGMWRunSub_qPair_bind (ne_peerB3 i) hi,
    authGMWUpdSubPair_ne _ (findPair_peerA3_ne_peerB3 i).symm,
    hm_stepInput_reqMul (sub eB.succ) rB mId sp ((hwf.pairStateCap eB).symm ▸ hmLt)
      ((hwf.pairStateCap eB).symm ▸ hsp) hB]
  dsimp only; rw [authGMWRunSub_pure, pure_bind]
  exact authGMWRunSub_pure _ _

/-- `startWire i w (.input owner)` for honest non-owner `i ≠ owner`. -/
theorem closeEval_startWire_input_peer {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (i owner : Fin 3) (hio : i ≠ owner) (w : ℕ)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hi : i ∉ C) (hw : w < cap κ)
    (hnab : (st.party i).aborted = false) (hns : (st.party i).started w = false)
    (hcmd : (st.party i).wireCmd w = some (.input owner)) (hzc : (st.party i).zeroCommitted = true)
    (hreq : ((sub (findPair i owner hio).succ).mulSlots
      (mpGMWMulId κ w .input)).req (pairRoleOf i owner) = none) :
    let e := findPair i owner hio
    let r := pairRoleOf i owner
    let mId := mpGMWMulId κ w .input
    let sp := mpGMWSpecIn κ w
    Machine.closeEval (((AuthGMWR3 cap κ C).handle
      (.inr (.inr (.outer (.startWire i w (.input owner)))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt
        (st.updParty i { st.party i with started := Function.update (st.party i).started w true })
        (Function.update sub e.succ ((sub e.succ).setMul mId
          { (sub e.succ).mulSlots mId with
            req := Function.update ((sub e.succ).mulSlots mId).req r (some sp) }))) := by
  intro e r mId sp
  have hmLt : mId < authGMWPairCap cap κ := mpGMWMulId_lt hw trivial
  have hsp : sp.inBounds (authGMWPairCap cap κ) = true := mpGMWSpecIn_inBounds hw
  refine closeEval_authGMWNet_pure ?_
  dsimp only [authGMWNetHandle, authGMWHandleStartWire]
  rw [ite_eq_right hi]
  have hgd : (decide (w < cap κ) && !(st.party i).aborted && !(st.party i).started w &&
      (AuthGMWWireOp.input owner).deps.all (st.party i).ready &&
      decide ((st.party i).wireCmd w = some (.input owner))) = true := by
    simp [hw, hnab, hns, AuthGMWWireOp.deps, hcmd]
  rw [ite_eq_left hgd, hzc, ite_eq_left rfl, dite_eq_right hio]
  rw [authGMWRunSub_qPair_bind hio hi,
    hm_stepInput_reqMul (sub e.succ) r mId sp ((hwf.pairStateCap e).symm ▸ hmLt)
      ((hwf.pairStateCap e).symm ▸ hsp) hreq]
  dsimp only
  exact authGMWRunSub_pure _ _

/-- `finishInputShare i w` for the honest input owner `i`. -/
theorem closeEval_finishInputShare_owner {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (i : Fin 3) (w : ℕ) (vA uA vB uB : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hi : i ∉ C) (hw : w < cap κ)
    (hnab : (st.party i).aborted = false) (hst : (st.party i).started w = true)
    (hnc : (st.party i).shareCommitted w = false)
    (hcmd : (st.party i).wireCmd w = some (.input i))
    (hdelA : ((sub (findPair i (peerA3 i) (ne_peerA3 i)).succ).mulSlots
      (mpGMWMulId κ w .input)).delivered (pairRoleOf i (peerA3 i)) = true)
    (hshA : ((sub (findPair i (peerA3 i) (ne_peerA3 i)).succ).mulSlots
      (mpGMWMulId κ w .input)).shares = some (uA, vA))
    (hdelB : ((sub (findPair i (peerB3 i) (ne_peerB3 i)).succ).mulSlots
      (mpGMWMulId κ w .input)).delivered (pairRoleOf i (peerB3 i)) = true)
    (hshB : ((sub (findPair i (peerB3 i) (ne_peerB3 i)).succ).mulSlots
      (mpGMWMulId κ w .input)).shares = some (uB, vB))
    (hmNone : ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ w .share) = none)
    (hpA : ((sub (findPair i (peerA3 i) (ne_peerA3 i)).succ).hcomAnd.hcom.bank
      (pairRoleOf i (peerA3 i))).bits (mpGMWPairSlot κ w .share) = none)
    (hpB : ((sub (findPair i (peerB3 i) (ne_peerB3 i)).succ).hcomAnd.hcom.bank
      (pairRoleOf i (peerB3 i))).bits (mpGMWPairSlot κ w .share) = none) :
    let eA := findPair i (peerA3 i) (ne_peerA3 i)
    let eB := findPair i (peerB3 i) (ne_peerB3 i)
    let rA := pairRoleOf i (peerA3 i)
    let rB := pairRoleOf i (peerB3 i)
    let sh := ((st.party i).inputVal w).getD false ^^
      ((if rA = 0 then uA else vA) ^^ (if rB = 0 then uB else vB))
    Machine.closeEval (((AuthGMWR3 cap κ C).handle
      (.inr (.inr (.outer (.finishInputShare i w))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt (authGMWUpdShare st i w sh)
        (Function.update (Function.update (Function.update sub 0
          (mhUpdBank (sub 0) i fun bk =>
            { bk with bits := Function.update bk.bits (mpGMWMultiSlot 3 κ w .share) (some sh) }))
          eA.succ (hmUpdBank (sub eA.succ) rA fun bk =>
            { bk with bits := Function.update bk.bits (mpGMWPairSlot κ w .share) (some sh) }))
          eB.succ (hmUpdBank (sub eB.succ) rB fun bk =>
            { bk with bits :=
                Function.update bk.bits (mpGMWPairSlot κ w .share) (some sh) }))) := by
  intro eA eB rA rB sh
  have hmLt : mpGMWMulId κ w .input < authGMWPairCap cap κ := mpGMWMulId_lt hw trivial
  refine closeEval_authGMWNet_pure ?_
  dsimp only [authGMWNetHandle, authGMWHandleFinishInput]
  rw [ite_eq_right hi]
  have hgd : (decide (w < cap κ) && !(st.party i).aborted && (st.party i).started w &&
      !(st.party i).shareCommitted w) = true := by simp [hw, hnab, hst, hnc]
  rw [ite_eq_left hgd, hcmd]; dsimp only; rw [dite_eq_left rfl]
  rw [authGMWRunSub_bind, foldlM_finRange3_peers i]
  rw [authGMWRunSub_bind, authGMWRunSub_qPair_bind (ne_peerA3 i) hi,
    hm_stepInput_queryMul (sub eA.succ) rA _ uA vA ((hwf.pairStateCap eA).symm ▸ hmLt) hdelA hshA]
  dsimp only [authGMWExtractMulShare]
  rw [Function.update_eq_self, authGMWRunSub_pure, pure_bind]
  rw [authGMWRunSub_qPair_bind (ne_peerB3 i) hi,
    hm_stepInput_queryMul (sub eB.succ) rB _ uB vB ((hwf.pairStateCap eB).symm ▸ hmLt) hdelB hshB]
  dsimp only [authGMWExtractMulShare]
  rw [Function.update_eq_self]
  simp only [Bool.false_xor]
  rw [authGMWRunSub_pure, pure_bind]
  rw [authGMWRunSub_qMH_bind hi,
    mh_stepInput_commit (sub 0) i _ sh (hwf.mhCap i ▸ mpGMWMultiSlot_lt hw trivial) hmNone]
  dsimp only
  rw [authGMWRunSub_bind, authGMWQueryPairAllPeers_fin3, authGMWRunSub_qPair_bind (ne_peerA3 i) hi,
    authGMWUpdSub0_succ,
    hm_stepInput_commit (sub eA.succ) rA _ sh (hwf.pairCap eA rA ▸ mpGMWPairSlot_lt hw trivial) hpA]
  dsimp only
  rw [authGMWRunSub_qPair_bind (ne_peerB3 i) hi,
    authGMWUpdSubPair_ne _ (findPair_peerA3_ne_peerB3 i).symm, authGMWUpdSub0_succ,
    hm_stepInput_commit (sub eB.succ) rB _ sh
      (hwf.pairCap eB rB ▸ mpGMWPairSlot_lt hw trivial) hpB]
  dsimp only; rw [authGMWRunSub_pure, pure_bind]
  exact authGMWRunSub_pure _ _

/-- `finishInputShare i w` for honest non-owner `i ≠ owner`. -/
theorem closeEval_finishInputShare_peer {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (i owner : Fin 3) (hio : i ≠ owner) (w : ℕ) (u v : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hi : i ∉ C) (hw : w < cap κ)
    (hnab : (st.party i).aborted = false) (hst : (st.party i).started w = true)
    (hnc : (st.party i).shareCommitted w = false)
    (hcmd : (st.party i).wireCmd w = some (.input owner))
    (hdel : ((sub (findPair i owner hio).succ).mulSlots
      (mpGMWMulId κ w .input)).delivered (pairRoleOf i owner) = true)
    (hsh : ((sub (findPair i owner hio).succ).mulSlots
      (mpGMWMulId κ w .input)).shares = some (u, v))
    (hmNone : ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ w .share) = none)
    (hpA : ((sub (findPair i (peerA3 i) (ne_peerA3 i)).succ).hcomAnd.hcom.bank
      (pairRoleOf i (peerA3 i))).bits (mpGMWPairSlot κ w .share) = none)
    (hpB : ((sub (findPair i (peerB3 i) (ne_peerB3 i)).succ).hcomAnd.hcom.bank
      (pairRoleOf i (peerB3 i))).bits (mpGMWPairSlot κ w .share) = none)
    (hpad : ((sub (findPair i owner hio).succ).hcomAnd.hcom.bank (pairRoleOf i owner)).bits
      (mpGMWPairSlot κ w .inShare) = some (if pairRoleOf i owner = 0 then u else v)) :
    let eO := findPair i owner hio
    let rO := pairRoleOf i owner
    let eA := findPair i (peerA3 i) (ne_peerA3 i)
    let eB := findPair i (peerB3 i) (ne_peerB3 i)
    let rA := pairRoleOf i (peerA3 i)
    let rB := pairRoleOf i (peerB3 i)
    let sh := if rO = 0 then u else v
    let sub1 := Function.update (Function.update (Function.update sub 0
      (mhUpdBank (sub 0) i fun bk =>
        { bk with bits := Function.update bk.bits (mpGMWMultiSlot 3 κ w .share) (some sh) }))
      eA.succ (hmUpdBank (sub eA.succ) rA fun bk =>
        { bk with bits := Function.update bk.bits (mpGMWPairSlot κ w .share) (some sh) }))
      eB.succ (hmUpdBank (sub eB.succ) rB fun bk =>
        { bk with bits := Function.update bk.bits (mpGMWPairSlot κ w .share) (some sh) })
    Machine.closeEval (((AuthGMWR3 cap κ C).handle
      (.inr (.inr (.outer (.finishInputShare i w))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt (authGMWUpdShare st i w sh)
        (Function.update sub1 eO.succ (hmUpdBank (sub1 eO.succ) rO fun bk =>
          { bk with opened := Function.update bk.opened (mpGMWPairLinIn κ w) (some false) }))) := by
  intro eO rO eA eB rA rB sh sub1
  have hmLt : mpGMWMulId κ w .input < authGMWPairCap cap κ := mpGMWMulId_lt hw trivial
  have hneSlot : mpGMWPairSlot κ w .inShare ≠ mpGMWPairSlot κ w .share := fun h => by
    cases (mpGMWPairSlot_inj (s₁ := .inShare) (s₂ := .share) trivial trivial h).2
  have hshSub1 : ((sub1 eO.succ).hcomAnd.hcom.bank rO).bits (mpGMWPairSlot κ w .share) = some sh ∧
      ((sub1 eO.succ).hcomAnd.hcom.bank rO).bits (mpGMWPairSlot κ w .inShare) = some sh := by
    have hcase : owner = peerA3 i ∨ owner = peerB3 i := by
      fin_cases i <;> fin_cases owner <;> first | exact absurd rfl hio | decide
    rcases hcase with rfl | rfl
    · refine ⟨?_, ?_⟩
      · simp [sub1, eO, eA, eB, rO, rA, authGMWUpdSubPair_ne _ (findPair_peerA3_ne_peerB3 i),
          authGMWUpdSubPair_self, hmUpdBank]
      · simp [sub1, eO, eA, eB, rO, rA, authGMWUpdSubPair_ne _ (findPair_peerA3_ne_peerB3 i),
          authGMWUpdSubPair_self, hmUpdBank, hneSlot, hpad, sh]
    · refine ⟨?_, ?_⟩
      · simp [sub1, eO, eB, rO, rB, authGMWUpdSubPair_self, hmUpdBank]
      · simp [sub1, eO, eB, rO, rB, authGMWUpdSubPair_self, hmUpdBank, hneSlot, hpad, sh]
  refine closeEval_authGMWNet_pure ?_
  dsimp only [authGMWNetHandle, authGMWHandleFinishInput]
  rw [ite_eq_right hi]
  have hgd : (decide (w < cap κ) && !(st.party i).aborted && (st.party i).started w &&
      !(st.party i).shareCommitted w) = true := by simp [hw, hnab, hst, hnc]
  rw [ite_eq_left hgd, hcmd]; dsimp only; rw [dite_eq_right hio]
  rw [authGMWRunSub_qPair_bind hio hi,
    hm_stepInput_queryMul (sub eO.succ) rO _ u v ((hwf.pairStateCap eO).symm ▸ hmLt) hdel hsh]
  dsimp only [authGMWExtractMulShare]; rw [Function.update_eq_self]
  rw [authGMWRunSub_qMH_bind hi,
    mh_stepInput_commit (sub 0) i _ sh (hwf.mhCap i ▸ mpGMWMultiSlot_lt hw trivial) hmNone]
  dsimp only
  rw [authGMWRunSub_bind, authGMWQueryPairAllPeers_fin3, authGMWRunSub_qPair_bind (ne_peerA3 i) hi,
    authGMWUpdSub0_succ,
    hm_stepInput_commit (sub eA.succ) rA _ sh (hwf.pairCap eA rA ▸ mpGMWPairSlot_lt hw trivial) hpA]
  dsimp only
  rw [authGMWRunSub_qPair_bind (ne_peerB3 i) hi,
    authGMWUpdSubPair_ne _ (findPair_peerA3_ne_peerB3 i).symm, authGMWUpdSub0_succ,
    hm_stepInput_commit (sub eB.succ) rB _ sh
      (hwf.pairCap eB rB ▸ mpGMWPairSlot_lt hw trivial) hpB]
  dsimp only; rw [authGMWRunSub_pure, pure_bind]
  rw [authGMWRunSub_qPair_bind hio hi,
    hm_stepInput_openLin_eq (sub1 eO.succ) rO (mpGMWPairLinIn κ w)
    false (by simp [mpGMWPairLinIn, HComState.allCommitted, hshSub1.1, hshSub1.2])
    (by simp [mpGMWPairLinIn, xorBits, hshSub1.1, hshSub1.2])]
  dsimp only
  exact authGMWRunSub_pure _ _

/-- Single-peer helper for `startWire i w (.gate (.and w₁ w₂))`. -/
private theorem runSub_startWire_and_peer {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (i j : Fin 3) (h : i ≠ j) (w w₁ w₂ : ℕ) (x y : Bool)
    {sub : AuthGMWSubState 3 cap κ C} (hwf : AuthGMWSubWF cap κ C sub)
    (hi : i ∉ C) (hw : w < cap κ) (hw₁ : w₁ < cap κ) (hw₂ : w₂ < cap κ)
    (hne1 : w₁ ≠ w) (hne2 : w₂ ≠ w)
    (hx : ((sub (findPair i j h).succ).hcomAnd.hcom.bank (pairRoleOf i j)).bits
      (mpGMWPairSlot κ w₁ .share) = some x)
    (hy : ((sub (findPair i j h).succ).hcomAnd.hcom.bank (pairRoleOf i j)).bits
      (mpGMWPairSlot κ w₂ .share) = some y)
    (hloc : ((sub (findPair i j h).succ).hcomAnd.hcom.bank (pairRoleOf i j)).bits
      (mpGMWPairSlot κ w .locAnd) = none)
    (hidle : (sub (findPair i j h).succ).hcomAnd.andSlots (pairRoleOf i j)
      (mpGMWPairSlot κ w .locAnd) = .idle)
    (hab : ((sub (findPair i j h).succ).mulSlots (mpGMWMulId κ w .ab)).req (pairRoleOf i j) = none)
    (hba : ((sub (findPair i j h).succ).mulSlots (mpGMWMulId κ w .ba)).req (pairRoleOf i j) =
      none) :
    let e := findPair i j h
    let r := pairRoleOf i j
    let hm1 := hmUpdBank (sub e.succ) r fun bk =>
      { bk with bits := Function.update bk.bits (mpGMWPairSlot κ w .locAnd) (some (x && y)) }
    let pend : AndSlotState := .pending (mpGMWPairSlot κ w₁ .share) (mpGMWPairSlot κ w₂ .share)
    let hm2 : HComMulState :=
      { hm1 with hcomAnd := hm1.hcomAnd.setAnd r (mpGMWPairSlot κ w .locAnd) pend }
    let hm3 := hm2.setMul (mpGMWMulId κ w .ab)
      { hm2.mulSlots (mpGMWMulId κ w .ab) with
        req := Function.update (hm2.mulSlots (mpGMWMulId κ w .ab)).req r
          (some (mpGMWSpecAB κ w w₁ w₂)) }
    let hm4 := hm3.setMul (mpGMWMulId κ w .ba)
      { hm3.mulSlots (mpGMWMulId κ w .ba) with
        req := Function.update (hm3.mulSlots (mpGMWMulId κ w .ba)).req r
          (some (mpGMWSpecBA κ w w₁ w₂)) }
    (AuthGMWRSub3 cap κ C).runFrom (liftHetMultiParty (do
      let _ ← authGMWQueryPair i j h (.commit (mpGMWPairSlot κ w .locAnd) (x && y))
      let _ ← authGMWQueryPair i j h (.proveAnd (mpGMWPairSlot κ w₁ .share)
        (mpGMWPairSlot κ w₂ .share) (mpGMWPairSlot κ w .locAnd))
      let _ ← authGMWQueryPair i j h (.reqMul (mpGMWMulId κ w .ab) (mpGMWSpecAB κ w w₁ w₂))
      let _ ← authGMWQueryPair i j h (.reqMul (mpGMWMulId κ w .ba) (mpGMWSpecBA κ w w₁ w₂))
      pure ())) (authGMWMkSub sub) = pure ((), authGMWMkSub (Function.update sub e.succ hm4)) := by
  intro e r hm1 pend hm2 hm3 hm4
  have hne1' : mpGMWPairSlot κ w₁ .share ≠ mpGMWPairSlot κ w .locAnd := fun heq =>
    hne1 (mpGMWPairSlot_inj (s₁ := .share) (s₂ := .locAnd) trivial trivial heq).1
  have hne2' : mpGMWPairSlot κ w₂ .share ≠ mpGMWPairSlot κ w .locAnd := fun heq =>
    hne2 (mpGMWPairSlot_inj (s₁ := .share) (s₂ := .locAnd) trivial trivial heq).1
  have hmNe : mpGMWMulId κ w .ba ≠ mpGMWMulId κ w .ab := fun heq => by
    cases (mpGMWMulId_inj (m₁ := .ba) (m₂ := .ab) trivial trivial heq).2
  rw [authGMWRunSub_qPair_bind h hi,
    hm_stepInput_commit (sub e.succ) r _ (x && y)
      (hwf.pairCap e r ▸ mpGMWPairSlot_lt hw trivial) hloc]
  dsimp only
  rw [authGMWRunSub_qPair_bind h hi, authGMWUpdSubPair_self,
    hm_stepInput_proveAnd hm1 r _ _ _ x y hidle (by simp [hm1, hmUpdBank, e, r, hne1', hx])
      (by simp [hm1, hmUpdBank, e, r, hne2', hy]) (by simp [hm1, hmUpdBank])]
  dsimp only
  have hcap2 : hm2.cap = authGMWPairCap cap κ := by
    by_cases hr0 : (0 : Fin 2) = r <;> simp [hm2, hm1, hmUpdBank, HComMulState.cap,
      HComAndState.setAnd, hr0, hwf.pairCap]
  rw [authGMWRunSub_qPair_bind h hi, authGMWUpdSubPair_self]
  dsimp only
  rw [authGMWUpdSubPair_idem,
    hm_stepInput_reqMul hm2 r _ _ (hcap2.symm ▸ mpGMWMulId_lt hw trivial)
      (hcap2.symm ▸ mpGMWSpecAB_inBounds hw hw₁ hw₂) hab]
  dsimp only
  have hcap3 : hm3.cap = authGMWPairCap cap κ := hcap2
  rw [authGMWRunSub_qPair_bind h hi, authGMWUpdSubPair_self]
  dsimp only
  rw [authGMWUpdSubPair_idem,
    hm_stepInput_reqMul hm3 r _ _ (hcap3.symm ▸ mpGMWMulId_lt hw trivial)
      (hcap3.symm ▸ mpGMWSpecBA_inBounds hw hw₁ hw₂)
      (by simp [hm3, hm2, hm1, hmUpdBank, HComMulState.setMul, HComAndState.setAnd,
        e, r, hmNe, hba])]
  dsimp only
  rw [authGMWUpdSubPair_idem]
  exact authGMWRunSub_pure () _

/-- `startWire i w (.gate (.and w₁ w₂))` for honest party `i`. -/
theorem closeEval_startWire_and {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (i : Fin 3) (w w₁ w₂ : ℕ) {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hi : i ∉ C)
    (hw : w < cap κ) (hw₁ : w₁ < cap κ) (hw₂ : w₂ < cap κ) (hne1 : w₁ ≠ w) (hne2 : w₂ ≠ w)
    (hnab : (st.party i).aborted = false) (hns : (st.party i).started w = false)
    (hr1 : (st.party i).ready w₁ = true) (hr2 : (st.party i).ready w₂ = true)
    (hcmd : (st.party i).wireCmd w = some (.gate (.and w₁ w₂)))
    (hmLoc : ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ w .locAnd) = none)
    (hA : ((sub (findPair i (peerA3 i) (ne_peerA3 i)).succ).hcomAnd.hcom.bank
        (pairRoleOf i (peerA3 i))).bits (mpGMWPairSlot κ w₁ .share) = some ((st.party i).share w₁) ∧
      ((sub (findPair i (peerA3 i) (ne_peerA3 i)).succ).hcomAnd.hcom.bank
        (pairRoleOf i (peerA3 i))).bits (mpGMWPairSlot κ w₂ .share) = some ((st.party i).share w₂) ∧
      ((sub (findPair i (peerA3 i) (ne_peerA3 i)).succ).hcomAnd.hcom.bank
        (pairRoleOf i (peerA3 i))).bits (mpGMWPairSlot κ w .locAnd) = none ∧
      (sub (findPair i (peerA3 i) (ne_peerA3 i)).succ).hcomAnd.andSlots (pairRoleOf i (peerA3 i))
        (mpGMWPairSlot κ w .locAnd) = .idle ∧
      ((sub (findPair i (peerA3 i) (ne_peerA3 i)).succ).mulSlots (mpGMWMulId κ w .ab)).req
        (pairRoleOf i (peerA3 i)) = none ∧
      ((sub (findPair i (peerA3 i) (ne_peerA3 i)).succ).mulSlots (mpGMWMulId κ w .ba)).req
        (pairRoleOf i (peerA3 i)) = none)
    (hB : ((sub (findPair i (peerB3 i) (ne_peerB3 i)).succ).hcomAnd.hcom.bank
        (pairRoleOf i (peerB3 i))).bits (mpGMWPairSlot κ w₁ .share) = some ((st.party i).share w₁) ∧
      ((sub (findPair i (peerB3 i) (ne_peerB3 i)).succ).hcomAnd.hcom.bank
        (pairRoleOf i (peerB3 i))).bits (mpGMWPairSlot κ w₂ .share) = some ((st.party i).share w₂) ∧
      ((sub (findPair i (peerB3 i) (ne_peerB3 i)).succ).hcomAnd.hcom.bank
        (pairRoleOf i (peerB3 i))).bits (mpGMWPairSlot κ w .locAnd) = none ∧
      (sub (findPair i (peerB3 i) (ne_peerB3 i)).succ).hcomAnd.andSlots (pairRoleOf i (peerB3 i))
        (mpGMWPairSlot κ w .locAnd) = .idle ∧
      ((sub (findPair i (peerB3 i) (ne_peerB3 i)).succ).mulSlots (mpGMWMulId κ w .ab)).req
        (pairRoleOf i (peerB3 i)) = none ∧
      ((sub (findPair i (peerB3 i) (ne_peerB3 i)).succ).mulSlots (mpGMWMulId κ w .ba)).req
        (pairRoleOf i (peerB3 i)) = none) :
    let loc := (st.party i).share w₁ && (st.party i).share w₂
    let eA := findPair i (peerA3 i) (ne_peerA3 i)
    let eB := findPair i (peerB3 i) (ne_peerB3 i)
    let rA := pairRoleOf i (peerA3 i)
    let rB := pairRoleOf i (peerB3 i)
    let updHM (hm : HComMulState) (r : Fin 2) : HComMulState :=
      let hm1 := hmUpdBank hm r fun bk =>
        { bk with bits := Function.update bk.bits (mpGMWPairSlot κ w .locAnd) (some loc) }
      let pend : AndSlotState := .pending (mpGMWPairSlot κ w₁ .share) (mpGMWPairSlot κ w₂ .share)
      let hm2 : HComMulState :=
        { hm1 with hcomAnd := hm1.hcomAnd.setAnd r (mpGMWPairSlot κ w .locAnd) pend }
      let hm3 := hm2.setMul (mpGMWMulId κ w .ab)
        { hm2.mulSlots (mpGMWMulId κ w .ab) with
          req := Function.update (hm2.mulSlots (mpGMWMulId κ w .ab)).req r
            (some (mpGMWSpecAB κ w w₁ w₂)) }
      hm3.setMul (mpGMWMulId κ w .ba)
        { hm3.mulSlots (mpGMWMulId κ w .ba) with
          req := Function.update (hm3.mulSlots (mpGMWMulId κ w .ba)).req r
            (some (mpGMWSpecBA κ w w₁ w₂)) }
    Machine.closeEval (((AuthGMWR3 cap κ C).handle
      (.inr (.inr (.outer (.startWire i w (.gate (.and w₁ w₂))))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt
        (st.updParty i { st.party i with
          started := Function.update (st.party i).started w true
          locAnd := Function.update (st.party i).locAnd w loc })
        (Function.update (Function.update (Function.update sub 0
          (mhUpdBank (sub 0) i fun bk =>
            { bk with bits := Function.update bk.bits (mpGMWMultiSlot 3 κ w .locAnd) (some loc) }))
          eA.succ (updHM (sub eA.succ) rA)) eB.succ (updHM (sub eB.succ) rB))) := by
  intro loc eA eB rA rB updHM
  refine closeEval_authGMWNet_pure ?_
  dsimp only [authGMWNetHandle, authGMWHandleStartWire]
  rw [ite_eq_right hi]
  have hgd : (decide (w < cap κ) && !(st.party i).aborted && !(st.party i).started w &&
      (AuthGMWWireOp.gate (n := 3) (.and w₁ w₂)).deps.all (st.party i).ready &&
      decide ((st.party i).wireCmd w = some (.gate (.and w₁ w₂)))) = true := by
    simp [hw, hnab, hns, AuthGMWWireOp.deps, hr1, hr2, hcmd]
  rw [ite_eq_left hgd, authGMWRunSub_qMH_bind hi,
    mh_stepInput_commit (sub 0) i _ loc (hwf.mhCap i ▸ mpGMWMultiSlot_lt hw trivial) hmLoc]
  dsimp only
  have hsubA : ∀ m, Function.update sub 0 m eA.succ = sub eA.succ := fun m =>
    authGMWUpdSub0_succ _ m _
  have hwf1 : AuthGMWSubWF cap κ C (Function.update sub 0 (mhUpdBank (sub 0) i fun bk =>
      { bk with bits := Function.update bk.bits (mpGMWMultiSlot 3 κ w .locAnd) (some loc) })) :=
    hwf.mhUpd i _ (fun _ => rfl) (fun _ => rfl)
  rw [authGMWRunSub_bind, authGMWForPeers_fin3, authGMWRunSub_bind]
  rw [runSub_startWire_and_peer i (peerA3 i) (ne_peerA3 i) w w₁ w₂ _ _ hwf1 hi hw hw₁ hw₂ hne1 hne2
    ((hsubA _).symm ▸ hA.1) ((hsubA _).symm ▸ hA.2.1) ((hsubA _).symm ▸ hA.2.2.1)
    ((hsubA _).symm ▸ hA.2.2.2.1) ((hsubA _).symm ▸ hA.2.2.2.2.1) ((hsubA _).symm ▸ hA.2.2.2.2.2)]
  rw [pure_bind, authGMWUpdSub0_succ]
  have hwf2 : AuthGMWSubWF cap κ C (Function.update (Function.update sub 0
      (mhUpdBank (sub 0) i fun bk =>
        { bk with bits := Function.update bk.bits (mpGMWMultiSlot 3 κ w .locAnd) (some loc) }))
      eA.succ (updHM (sub eA.succ) rA)) :=
    hwf1.pairUpd eA _
      (fun r => by by_cases h : r = rA <;> simp [updHM, hmUpdBank, HComMulState.setMul,
        HComAndState.setAnd, h, authGMWUpdSub0_succ])
      (fun r => by by_cases h : r = rA <;> simp [updHM, hmUpdBank, HComMulState.setMul,
        HComAndState.setAnd, h, authGMWUpdSub0_succ])
      (by simp [updHM, hmUpdBank, HComMulState.setMul, HComAndState.setAnd, authGMWUpdSub0_succ])
  have hneAB := (findPair_peerA3_ne_peerB3 i).symm
  have hsubB : ∀ m hm, Function.update (Function.update sub 0 m) eA.succ hm eB.succ =
      sub eB.succ := fun m hm => (authGMWUpdSubPair_ne _ hneAB hm).trans (authGMWUpdSub0_succ _ m _)
  rw [runSub_startWire_and_peer i (peerB3 i) (ne_peerB3 i) w w₁ w₂ _ _ hwf2 hi hw hw₁ hw₂ hne1 hne2
    ((hsubB _ _).symm ▸ hB.1) ((hsubB _ _).symm ▸ hB.2.1) ((hsubB _ _).symm ▸ hB.2.2.1)
    ((hsubB _ _).symm ▸ hB.2.2.2.1) ((hsubB _ _).symm ▸ hB.2.2.2.2.1)
    ((hsubB _ _).symm ▸ hB.2.2.2.2.2)]
  rw [pure_bind, authGMWUpdSubPair_ne _ hneAB, authGMWUpdSub0_succ]
  exact authGMWRunSub_pure _ _

/-- Single-peer helper for committing and opening the cross-share in `finishAndShare`. -/
private theorem runSub_finishAnd_peer {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (i j : Fin 3) (h : i ≠ j) (w : ℕ) (u1 u2 : Bool)
    {sub : AuthGMWSubState 3 cap κ C} (hwf : AuthGMWSubWF cap κ C sub)
    (hi : i ∉ C) (hw : w < cap κ)
    (hmC : ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ w (.cross j)) = none)
    (hpC : ((sub (findPair i j h).succ).hcomAnd.hcom.bank (pairRoleOf i j)).bits
      (mpGMWPairSlot κ w .cross) = none)
    (hp1 : ((sub (findPair i j h).succ).hcomAnd.hcom.bank (pairRoleOf i j)).bits
      (mpGMWPairSlot κ w .mulAB) = some u1)
    (hp2 : ((sub (findPair i j h).succ).hcomAnd.hcom.bank (pairRoleOf i j)).bits
      (mpGMWPairSlot κ w .mulBA) = some u2) :
    let e := findPair i j h
    let r := pairRoleOf i j
    (AuthGMWRSub3 cap κ C).runFrom (liftHetMultiParty (do
      let _ ← authGMWQueryMH i (.commit (mpGMWMultiSlot 3 κ w (.cross j)) (u1 ^^ u2))
      let _ ← authGMWQueryPair i j h (.commit (mpGMWPairSlot κ w .cross) (u1 ^^ u2))
      let _ ← authGMWQueryPair i j h (.openLin (mpGMWPairLinCross κ w))
      pure ())) (authGMWMkSub sub) = pure ((), authGMWMkSub
        (Function.update (Function.update sub 0 (mhUpdBank (sub 0) i fun bk =>
          { bk with
              bits := Function.update bk.bits (mpGMWMultiSlot 3 κ w (.cross j))
                (some (u1 ^^ u2)) }))
          e.succ (hmUpdBank (sub e.succ) r fun bk =>
            { bk with
              bits := Function.update bk.bits (mpGMWPairSlot κ w .cross) (some (u1 ^^ u2))
              opened := Function.update bk.opened (mpGMWPairLinCross κ w) (some false) }))) := by
  intro e r
  have hne1 : mpGMWPairSlot κ w .mulAB ≠ mpGMWPairSlot κ w .cross := fun heq => by
    cases (mpGMWPairSlot_inj (s₁ := .mulAB) (s₂ := .cross) trivial trivial heq).2
  have hne2 : mpGMWPairSlot κ w .mulBA ≠ mpGMWPairSlot κ w .cross := fun heq => by
    cases (mpGMWPairSlot_inj (s₁ := .mulBA) (s₂ := .cross) trivial trivial heq).2
  rw [authGMWRunSub_qMH_bind hi,
    mh_stepInput_commit (sub 0) i _ (u1 ^^ u2) (hwf.mhCap i ▸ mpGMWMultiSlot_lt hw trivial) hmC]
  dsimp only
  rw [authGMWRunSub_qPair_bind h hi, authGMWUpdSub0_succ,
    hm_stepInput_commit (sub e.succ) r _ (u1 ^^ u2)
      (hwf.pairCap e r ▸ mpGMWPairSlot_lt hw trivial) hpC]
  dsimp only
  rw [authGMWRunSub_qPair_bind h hi, authGMWUpdSubPair_self]
  dsimp only
  rw [authGMWUpdSubPair_idem,
    hm_stepInput_openLin_eq _ r (mpGMWPairLinCross κ w) false
      (by simp [mpGMWPairLinCross, HComState.allCommitted, hmUpdBank, e, r, hne1, hne2, hp1, hp2])
      (by simp [mpGMWPairLinCross, xorBits, hmUpdBank, e, r, hne1, hne2, hp1, hp2]
          cases u1 <;> cases u2 <;> rfl)]
  dsimp only
  simp only [r, hmUpdBank, Function.update_idem, Function.update_self]
  exact authGMWRunSub_pure () _

private theorem runSub_queryMulPair {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (i j : Fin 3) (hj : i ≠ j) (m1 m2 : ℕ) (u1 v1 u2 v2 : Bool)
    {sub : AuthGMWSubState 3 cap κ C} (hwf : AuthGMWSubWF cap κ C sub) (hi : i ∉ C)
    (hm1 : m1 < authGMWPairCap cap κ) (hm2 : m2 < authGMWPairCap cap κ)
    {α : Type} (f : Option HComMulOutput → Option HComMulOutput → α)
    (hd1 : ((sub (findPair i j hj).succ).mulSlots m1).delivered (pairRoleOf i j) = true)
    (hs1 : ((sub (findPair i j hj).succ).mulSlots m1).shares = some (u1, v1))
    (hd2 : ((sub (findPair i j hj).succ).mulSlots m2).delivered (pairRoleOf i j) = true)
    (hs2 : ((sub (findPair i j hj).succ).mulSlots m2).shares = some (u2, v2)) :
    let r := pairRoleOf i j
    (AuthGMWRSub3 cap κ C).runFrom (liftHetMultiParty (do
      let r1 ← authGMWQueryPair i j hj (.queryMul m1)
      let r2 ← authGMWQueryPair i j hj (.queryMul m2)
      pure (f r1 r2))) (authGMWMkSub sub) =
      pure (f (some (.mulShare m1 (if r = 0 then u1 else v1)))
        (some (.mulShare m2 (if r = 0 then u2 else v2))), authGMWMkSub sub) := by
  rw [authGMWRunSub_qPair_bind hj hi, hm_stepInput_queryMul _ (pairRoleOf i j) m1 u1 v1
    ((hwf.pairStateCap _).symm ▸ hm1) hd1 hs1]
  dsimp only
  rw [Function.update_eq_self, authGMWRunSub_qPair_bind hj hi,
    hm_stepInput_queryMul _ (pairRoleOf i j) m2 u2 v2 ((hwf.pairStateCap _).symm ▸ hm2) hd2 hs2]
  dsimp only
  rw [Function.update_eq_self, authGMWRunSub_pure]

/-- `finishAndShare i w` for honest party `i`. -/
theorem closeEval_finishAndShare {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (i : Fin 3) (w w₁ w₂ : ℕ) (uA1 vA1 uA2 vA2 uB1 vB1 uB2 vB2 : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hi : i ∉ C) (hw : w < cap κ)
    (hnab : (st.party i).aborted = false) (hst : (st.party i).started w = true)
    (hnc : (st.party i).shareCommitted w = false)
    (hcmd : (st.party i).wireCmd w = some (.gate (.and w₁ w₂)))
    (hmLoc : ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ w .locAnd) = some ((st.party i).locAnd w))
    (hmCA : ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ w (.cross (peerA3 i))) = none)
    (hmCB : ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ w (.cross (peerB3 i))) = none)
    (hmSh : ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ w .share) = none)
    (hA : let e := findPair i (peerA3 i) (ne_peerA3 i); let r := pairRoleOf i (peerA3 i)
      let s1 := if r = 0 then uA1 else vA1; let s2 := if r = 0 then uA2 else vA2
      ((sub e.succ).mulSlots (mpGMWMulId κ w .ab)).delivered r = true ∧
      ((sub e.succ).mulSlots (mpGMWMulId κ w .ab)).shares = some (uA1, vA1) ∧
      ((sub e.succ).mulSlots (mpGMWMulId κ w .ba)).delivered r = true ∧
      ((sub e.succ).mulSlots (mpGMWMulId κ w .ba)).shares = some (uA2, vA2) ∧
      ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w .cross) = none ∧
      ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w .share) = none ∧
      ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w .mulAB) = some s1 ∧
      ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w .mulBA) = some s2)
    (hB : let e := findPair i (peerB3 i) (ne_peerB3 i); let r := pairRoleOf i (peerB3 i)
      let s1 := if r = 0 then uB1 else vB1; let s2 := if r = 0 then uB2 else vB2
      ((sub e.succ).mulSlots (mpGMWMulId κ w .ab)).delivered r = true ∧
      ((sub e.succ).mulSlots (mpGMWMulId κ w .ab)).shares = some (uB1, vB1) ∧
      ((sub e.succ).mulSlots (mpGMWMulId κ w .ba)).delivered r = true ∧
      ((sub e.succ).mulSlots (mpGMWMulId κ w .ba)).shares = some (uB2, vB2) ∧
      ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w .cross) = none ∧
      ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w .share) = none ∧
      ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w .mulAB) = some s1 ∧
      ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w .mulBA) = some s2) :
    let eA := findPair i (peerA3 i) (ne_peerA3 i)
    let eB := findPair i (peerB3 i) (ne_peerB3 i)
    let rA := pairRoleOf i (peerA3 i)
    let rB := pairRoleOf i (peerB3 i)
    let cA := (if rA = 0 then uA1 else vA1) ^^ (if rA = 0 then uA2 else vA2)
    let cB := (if rB = 0 then uB1 else vB1) ^^ (if rB = 0 then uB2 else vB2)
    let sh := (st.party i).locAnd w ^^ (cA ^^ cB)
    let cross := Function.update (Function.update (fun _ : Fin 3 => false) (peerA3 i) cA)
      (peerB3 i) cB
    Machine.closeEval (((AuthGMWR3 cap κ C).handle
      (.inr (.inr (.outer (.finishAndShare i w))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt
        (st.updParty i { st.party i with
          shareCommitted := Function.update (st.party i).shareCommitted w true
          share := Function.update (st.party i).share w sh
          crossShare := fun k => if k.1 = w then cross k.2 else (st.party i).crossShare k })
        (Function.update (Function.update (Function.update sub 0 (mhUpdBank (sub 0) i fun bk =>
          { bk with
            bits := Function.update (Function.update (Function.update bk.bits
              (mpGMWMultiSlot 3 κ w (.cross (peerA3 i))) (some cA))
              (mpGMWMultiSlot 3 κ w (.cross (peerB3 i))) (some cB))
              (mpGMWMultiSlot 3 κ w .share) (some sh)
            opened := Function.update bk.opened (mpGMWLinAnd κ w i) (some false) }))
          eA.succ (hmUpdBank (sub eA.succ) rA fun bk =>
            { bk with
              bits := Function.update (Function.update bk.bits
                (mpGMWPairSlot κ w .cross) (some cA)) (mpGMWPairSlot κ w .share) (some sh)
              opened := Function.update bk.opened (mpGMWPairLinCross κ w) (some false) }))
          eB.succ (hmUpdBank (sub eB.succ) rB fun bk =>
            { bk with
              bits := Function.update (Function.update bk.bits
                (mpGMWPairSlot κ w .cross) (some cB)) (mpGMWPairSlot κ w .share) (some sh)
              opened := Function.update bk.opened (mpGMWPairLinCross κ w) (some false) }))) := by
  intro eA eB rA rB cA cB sh cross
  have hneAB := (findPair_peerA3_ne_peerB3 i).symm
  have hneP : peerA3 i ≠ peerB3 i := by fin_cases i <;> decide
  have hmCB_ne := mpGMWMultiSlot_ne_of (n := 3) (κ := κ) (w₁ := w) (w₂ := w)
    (s₁ := .cross (peerB3 i)) (s₂ := .cross (peerA3 i)) trivial trivial
    (.inr fun h => hneP.symm (AuthGMWMultiSlot.cross.inj h))
  have hsubB : ∀ m hm, Function.update (Function.update sub 0 m) eA.succ hm eB.succ =
      sub eB.succ := fun m hm => (authGMWUpdSubPair_ne _ hneAB hm).trans (authGMWUpdSub0_succ _ m _)
  refine closeEval_authGMWNet_pure ?_
  dsimp only [authGMWNetHandle, authGMWHandleFinishAnd]
  rw [ite_eq_right hi, ite_eq_left (by simp [hw, hnab, hst, hnc]), hcmd, authGMWRunSub_bind,
    foldlM_finRange3_peers i]
  dsimp only
  rw [authGMWRunSub_bind, runSub_queryMulPair i (peerA3 i) (ne_peerA3 i) _ _
    uA1 vA1 uA2 vA2 hwf hi (mpGMWMulId_lt (mid := .ab) hw trivial)
    (mpGMWMulId_lt (mid := .ba) hw trivial) _ hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1]
  dsimp only [authGMWExtractMulShare]
  rw [pure_bind, runSub_queryMulPair i (peerB3 i) (ne_peerB3 i) _ _
    uB1 vB1 uB2 vB2 hwf hi (mpGMWMulId_lt (mid := .ab) hw trivial)
    (mpGMWMulId_lt (mid := .ba) hw trivial) _ hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1]
  dsimp only [authGMWExtractMulShare]
  rw [pure_bind]
  dsimp only
  rw [ite_eq_left rfl, authGMWRunSub_bind, authGMWForPeers_fin3, authGMWRunSub_bind]
  simp only [Function.update_of_ne hneP, Function.update_self]
  rw [runSub_finishAnd_peer i (peerA3 i) (ne_peerA3 i) w _ _ hwf hi hw hmCA hA.2.2.2.2.1
    hA.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2, pure_bind]
  dsimp only
  rw [runSub_finishAnd_peer i (peerB3 i) (ne_peerB3 i) w _ _
    (authGMWSubWF_updPair (hwf.mhUpd i (fun bk => { bk with
      bits := Function.update bk.bits (mpGMWMultiSlot 3 κ w (.cross (peerA3 i))) (some cA) })
      (fun _ => rfl) (fun _ => rfl)) eA
      (hm := hmUpdBank (sub eA.succ) rA fun bk => { bk with
        bits := Function.update bk.bits (mpGMWPairSlot κ w .cross) (some cA)
        opened := Function.update bk.opened (mpGMWPairLinCross κ w) (some false) })
      (fun r => by by_cases h : r = rA <;> simp [hmUpdBank, h, hwf.pairCap])
      (fun r => by by_cases h : r = rA <;> simp [hmUpdBank, h, hwf.pairNab]) (hwf.pairCor eA))
    hi hw
    (by
      rw [authGMWUpdSubPair_zero, authGMWUpdSub0_zero]
      simp [mhUpdBank, hmCB_ne, hmCB])
    ((hsubB _ _).symm ▸ hB.2.2.2.2.1) ((hsubB _ _).symm ▸ hB.2.2.2.2.2.2.1)
    ((hsubB _ _).symm ▸ hB.2.2.2.2.2.2.2), pure_bind]
  dsimp only
  rw [xorPeers_fin3 i cross, show cross (peerA3 i) = cA by simp [cross, hneP],
    show cross (peerB3 i) = cB by simp [cross]]
  rw [authGMWRunSub_qMH_bind hi, authGMWUpdSubPair_zero, authGMWUpdSub0_zero,
    authGMWUpdSubPair_zero, authGMWUpdSub0_zero, mh_stepInput_commit _ i _ sh
      (by simpa [mhUpdBank, hwf.mhCap, authGMWMultiCap] using
        mpGMWMultiSlot_lt (n := 3) (sl := .share) hw trivial)
      (by simp [mhUpdBank, hmSh])]
  dsimp only
  rw [authGMWRunSub_bind, authGMWQueryPairAllPeers_fin3, authGMWRunSub_qPair_bind (ne_peerA3 i) hi,
    authGMWUpdSub0_succ, authGMWUpdSubPair_ne _ hneAB.symm, authGMWUpdSub0_succ,
    authGMWUpdSubPair_self, hm_stepInput_commit _ rA _ sh
      (by simpa [hmUpdBank, hwf.pairCap, authGMWPairCap] using
        mpGMWPairSlot_lt (sl := .share) hw trivial)
      (by simp [hmUpdBank, eA, rA, hA.2.2.2.2.2.1])]
  dsimp only
  rw [authGMWRunSub_qPair_bind (ne_peerB3 i) hi, authGMWUpdSubPair_ne _ hneAB,
    authGMWUpdSub0_succ, authGMWUpdSubPair_self, hm_stepInput_commit _ rB _ sh
      (by rw [authGMWUpdSubPair_ne _ hneAB, authGMWUpdSub0_succ]
          simpa [hmUpdBank, rB, hwf.pairCap, authGMWPairCap] using
            mpGMWPairSlot_lt (sl := .share) hw trivial)
      (by rw [authGMWUpdSubPair_ne _ hneAB, authGMWUpdSub0_succ]
          simp [hmUpdBank, rB, hB.2.2.2.2.2.1])]
  dsimp only
  rw [authGMWRunSub_pure, pure_bind]
  have hlinIds : mpGMWLinAnd κ w i = [mpGMWMultiSlot 3 κ w .share, mpGMWMultiSlot 3 κ w .locAnd,
      mpGMWMultiSlot 3 κ w (.cross (peerA3 i)), mpGMWMultiSlot 3 κ w (.cross (peerB3 i))] := by
    fin_cases i <;> simp [mpGMWLinAnd, peerA3, peerB3, List.finRange_succ, List.finRange_zero]
  rw [authGMWRunSub_qMH_bind hi, authGMWUpdSubPair_zero, authGMWUpdSubPair_zero,
    authGMWUpdSub0_zero, mh_stepInput_openLin_eq _ i (mpGMWLinAnd κ w i) false
      (by simp [hlinIds, MultiHComBank.allCommitted, mhUpdBank, hmCB_ne.symm, hmLoc])
      (by
        have hx : ∀ l x y, ((((false ^^ (l ^^ (x ^^ y))) ^^ l) ^^ x) ^^ y) = false := by decide
        simpa [hlinIds, xorBits, mhUpdBank, hmCB_ne.symm, hmLoc, sh, cA, cB, rA, rB] using
          hx ((st.party i).locAnd w) cA cB)]
  dsimp only
  rw [authGMWRunSub_pure]
  iterate 3 congr 1
  funext j
  refine Fin.cases ?_ (fun e' => ?_) j
  · simp only [eA, eB, authGMWUpdSubPair_zero, authGMWUpdSub0_zero, mhUpdBank,
      Function.update_idem, Function.update_self]
    rfl
  · by_cases hB' : e' = eB
    · subst hB'
      simp only [eA, eB, rB, authGMWUpdSubPair_self, authGMWUpdSubPair_ne _ hneAB,
        authGMWUpdSub0_succ, hmUpdBank, Function.update_idem, Function.update_self]
      rfl
    · by_cases hA' : e' = eA
      · subst hA'
        simp only [eA, eB, rA, authGMWUpdSubPair_self, authGMWUpdSubPair_ne _ hB',
          authGMWUpdSub0_succ, hmUpdBank, Function.update_idem, Function.update_self]
        rfl
      · simp only [eA, eB, authGMWUpdSubPair_ne _ hB', authGMWUpdSubPair_ne _ hA',
          authGMWUpdSub0_succ]

/-! ### Sacrificing multiplication-check honest activation step laws -/

/-- Single-peer helper for `sacStart i w t`. -/
private theorem runSub_sacStart_peer {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (i j : Fin 3) (h : i ≠ j) (w w₂ t : ℕ) (a : Bool)
    {sub : AuthGMWSubState 3 cap κ C} (hwf : AuthGMWSubWF cap κ C sub)
    (hi : i ∉ C) (hw : w < cap κ) (hw₂ : w₂ < cap κ) (ht : t < κ + 1)
    (hm : ((sub (findPair i j h).succ).hcomAnd.hcom.bank (pairRoleOf i j)).bits
      (mpGMWPairSlot κ w (.sacMask t)) = none)
    (hay : ((sub (findPair i j h).succ).mulSlots (mpGMWMulId κ w (.sacAY t))).req
      (pairRoleOf i j) = none)
    (hya : ((sub (findPair i j h).succ).mulSlots (mpGMWMulId κ w (.sacYA t))).req
      (pairRoleOf i j) = none) :
    let e := findPair i j h
    let r := pairRoleOf i j
    let hm1 := hmUpdBank (sub e.succ) r fun bk =>
      { bk with bits := Function.update bk.bits (mpGMWPairSlot κ w (.sacMask t)) (some a) }
    let hm2 := hm1.setMul (mpGMWMulId κ w (.sacAY t))
      { hm1.mulSlots (mpGMWMulId κ w (.sacAY t)) with
        req := Function.update (hm1.mulSlots (mpGMWMulId κ w (.sacAY t))).req r
          (some (mpGMWSpecSacAY κ w w₂ t)) }
    let hm3 := hm2.setMul (mpGMWMulId κ w (.sacYA t))
      { hm2.mulSlots (mpGMWMulId κ w (.sacYA t)) with
        req := Function.update (hm2.mulSlots (mpGMWMulId κ w (.sacYA t))).req r
          (some (mpGMWSpecSacYA κ w w₂ t)) }
    (AuthGMWRSub3 cap κ C).runFrom (liftHetMultiParty (do
      let _ ← authGMWQueryPair i j h (.commit (mpGMWPairSlot κ w (.sacMask t)) a)
      let _ ← authGMWQueryPair i j h
        (.reqMul (mpGMWMulId κ w (.sacAY t)) (mpGMWSpecSacAY κ w w₂ t))
      let _ ← authGMWQueryPair i j h
        (.reqMul (mpGMWMulId κ w (.sacYA t)) (mpGMWSpecSacYA κ w w₂ t))
      pure ())) (authGMWMkSub sub) = pure ((), authGMWMkSub (Function.update sub e.succ hm3)) := by
  intro e r hm1 hm2 hm3
  have hmNe : mpGMWMulId κ w (.sacYA t) ≠ mpGMWMulId κ w (.sacAY t) := fun heq => by
    cases (mpGMWMulId_inj (m₁ := .sacYA t) (m₂ := .sacAY t) ht ht heq).2
  rw [authGMWRunSub_qPair_bind h hi,
    hm_stepInput_commit (sub e.succ) r _ a (hwf.pairCap e r ▸ mpGMWPairSlot_lt hw ht) hm]
  dsimp only
  have hcap1 : hm1.cap = authGMWPairCap cap κ := by
    by_cases hr0 : (0 : Fin 2) = r <;> simp [hm1, hmUpdBank, HComMulState.cap, hr0, hwf.pairCap]
  rw [authGMWRunSub_qPair_bind h hi, authGMWUpdSubPair_self,
    hm_stepInput_reqMul hm1 r _ _ (hcap1.symm ▸ mpGMWMulId_lt hw ht)
      (hcap1.symm ▸ mpGMWSpecSacAY_inBounds hw hw₂ ht) hay]
  dsimp only
  have hcap2 : hm2.cap = authGMWPairCap cap κ := hcap1
  rw [authGMWRunSub_qPair_bind h hi, authGMWUpdSubPair_self]
  dsimp only
  rw [authGMWUpdSubPair_idem,
    hm_stepInput_reqMul hm2 r _ _ (hcap2.symm ▸ mpGMWMulId_lt hw ht)
      (hcap2.symm ▸ mpGMWSpecSacYA_inBounds hw hw₂ ht)
      (by simp [hm2, hm1, hmUpdBank, HComMulState.setMul, e, r, hmNe, hya])]
  dsimp only; rw [authGMWUpdSubPair_idem]
  exact authGMWRunSub_pure () _

/-- `sacStart i w t` samples `a ← unifBool` and commits/requests `sacMask`, `sacAY`, `sacYA`. -/
theorem closeEval_sacStart {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (i : Fin 3) (w w₁ w₂ t : ℕ) {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hi : i ∉ C)
    (hw : w < cap κ) (hw₂ : w₂ < cap κ) (ht : t < κ + 1)
    (hnab : (st.party i).aborted = false) (hst : (st.party i).started w = true)
    (hns : (st.party i).sacStarted (w, t) = false)
    (hcmd : (st.party i).wireCmd w = some (.gate (.and w₁ w₂)))
    (hmM : ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ w (.sacMask t)) = none)
    (hA : ((sub (findPair i (peerA3 i) (ne_peerA3 i)).succ).hcomAnd.hcom.bank
        (pairRoleOf i (peerA3 i))).bits (mpGMWPairSlot κ w (.sacMask t)) = none ∧
      ((sub (findPair i (peerA3 i) (ne_peerA3 i)).succ).mulSlots (mpGMWMulId κ w (.sacAY t))).req
        (pairRoleOf i (peerA3 i)) = none ∧
      ((sub (findPair i (peerA3 i) (ne_peerA3 i)).succ).mulSlots (mpGMWMulId κ w (.sacYA t))).req
        (pairRoleOf i (peerA3 i)) = none)
    (hB : ((sub (findPair i (peerB3 i) (ne_peerB3 i)).succ).hcomAnd.hcom.bank
        (pairRoleOf i (peerB3 i))).bits (mpGMWPairSlot κ w (.sacMask t)) = none ∧
      ((sub (findPair i (peerB3 i) (ne_peerB3 i)).succ).mulSlots (mpGMWMulId κ w (.sacAY t))).req
        (pairRoleOf i (peerB3 i)) = none ∧
      ((sub (findPair i (peerB3 i) (ne_peerB3 i)).succ).mulSlots (mpGMWMulId κ w (.sacYA t))).req
        (pairRoleOf i (peerB3 i)) = none) :
    let eA := findPair i (peerA3 i) (ne_peerA3 i)
    let eB := findPair i (peerB3 i) (ne_peerB3 i)
    let rA := pairRoleOf i (peerA3 i)
    let rB := pairRoleOf i (peerB3 i)
    let updHM (hm : HComMulState) (r : Fin 2) (a : Bool) : HComMulState :=
      let hm1 := hmUpdBank hm r fun bk =>
        { bk with bits := Function.update bk.bits (mpGMWPairSlot κ w (.sacMask t)) (some a) }
      let hm2 := hm1.setMul (mpGMWMulId κ w (.sacAY t))
        { hm1.mulSlots (mpGMWMulId κ w (.sacAY t)) with
          req := Function.update (hm1.mulSlots (mpGMWMulId κ w (.sacAY t))).req r
            (some (mpGMWSpecSacAY κ w w₂ t)) }
      hm2.setMul (mpGMWMulId κ w (.sacYA t))
        { hm2.mulSlots (mpGMWMulId κ w (.sacYA t)) with
          req := Function.update (hm2.mulSlots (mpGMWMulId κ w (.sacYA t))).req r
            (some (mpGMWSpecSacYA κ w w₂ t)) }
    Machine.closeEval (((AuthGMWR3 cap κ C).handle
      (.inr (.inr (.outer (.sacStart i w t))))).run (authGMWMkSt st sub)) =
      unifBool.eval.map fun a =>
        (.inr (.inl .ack), authGMWMkSt
          (st.updParty i { st.party i with
            sacStarted := Function.update (st.party i).sacStarted (w, t) true
            sacMask := Function.update (st.party i).sacMask (w, t) a })
          (Function.update (Function.update (Function.update sub 0
            (mhUpdBank (sub 0) i fun bk =>
              { bk with
                  bits := Function.update bk.bits
                    (mpGMWMultiSlot 3 κ w (.sacMask t)) (some a) }))
            eA.succ (updHM (sub eA.succ) rA a)) eB.succ (updHM (sub eB.succ) rB a))) := by
  intro eA eB rA rB updHM
  have hneAB := (findPair_peerA3_ne_peerB3 i).symm
  refine closeEval_authGMWNet_unifBool ?_
  dsimp only [authGMWNetHandle, authGMWHandleSacStartProd]
  rw [ite_eq_right hi]
  have hgd : (decide (w < cap κ) && decide (t < κ + 1) && !(st.party i).aborted &&
      (st.party i).started w && !(st.party i).sacStarted (w, t)) = true := by
    simp [hw, ht, hnab, hst, hns]
  rw [ite_eq_left hgd, hcmd, authGMWRunSub_sample_bind]
  refine congrArg _ (funext fun a => ?_)
  rw [authGMWRunSub_qMH_bind hi,
    mh_stepInput_commit (sub 0) i _ a (hwf.mhCap i ▸ mpGMWMultiSlot_lt hw ht) hmM]
  dsimp only
  have hwf1 : AuthGMWSubWF cap κ C (Function.update sub 0 (mhUpdBank (sub 0) i fun bk =>
      { bk with bits := Function.update bk.bits (mpGMWMultiSlot 3 κ w (.sacMask t)) (some a) })) :=
    authGMWSubWF_upd0 hwf (fun j => by by_cases h : j = i <;> simp [mhUpdBank, h, hwf.mhCap])
      (fun j => by by_cases h : j = i <;> simp [mhUpdBank, h, hwf.mhNab])
  rw [authGMWRunSub_bind, authGMWForPeers_fin3, authGMWRunSub_bind]
  rw [runSub_sacStart_peer i (peerA3 i) (ne_peerA3 i) w w₂ t a hwf1 hi hw hw₂ ht
    (by rw [authGMWUpdSub0_succ]; exact hA.1) (by rw [authGMWUpdSub0_succ]; exact hA.2.1)
    (by rw [authGMWUpdSub0_succ]; exact hA.2.2), pure_bind, authGMWUpdSub0_succ]
  have hwf2 : AuthGMWSubWF cap κ C (Function.update (Function.update sub 0
      (mhUpdBank (sub 0) i fun bk =>
        { bk with bits := Function.update bk.bits (mpGMWMultiSlot 3 κ w (.sacMask t)) (some a) }))
      eA.succ (updHM (sub eA.succ) rA a)) := authGMWSubWF_updPair hwf1 eA
    (fun r => by by_cases h : r = rA <;>
      simp [updHM, hmUpdBank, HComMulState.setMul, h, hwf.pairCap])
    (fun r => by by_cases h : r = rA <;>
      simp [updHM, hmUpdBank, HComMulState.setMul, h, hwf.pairNab])
    (by simpa [updHM, hmUpdBank, HComMulState.setMul] using hwf.pairCor eA)
  rw [runSub_sacStart_peer i (peerB3 i) (ne_peerB3 i) w w₂ t a hwf2 hi hw hw₂ ht
    (by rw [authGMWUpdSubPair_ne _ hneAB, authGMWUpdSub0_succ]; exact hB.1)
    (by rw [authGMWUpdSubPair_ne _ hneAB, authGMWUpdSub0_succ]; exact hB.2.1)
    (by rw [authGMWUpdSubPair_ne _ hneAB, authGMWUpdSub0_succ]; exact hB.2.2),
    pure_bind, authGMWUpdSubPair_ne _ hneAB, authGMWUpdSub0_succ]
  exact authGMWRunSub_pure _ _

/-- `sacFinishProd i w t` computes and commits `sacProd (w, t)` in `fMultiHCom`. -/
theorem closeEval_sacFinishProd {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (i : Fin 3) (w w₁ w₂ t : ℕ) (uA1 vA1 uA2 vA2 uB1 vB1 uB2 vB2 : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hi : i ∉ C) (hw : w < cap κ) (ht : t < κ + 1)
    (hnab : (st.party i).aborted = false) (hst : (st.party i).sacStarted (w, t) = true)
    (hnc : (st.party i).sacProdCommitted (w, t) = false)
    (hcmd : (st.party i).wireCmd w = some (.gate (.and w₁ w₂)))
    (hmP : ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ w (.sacProd t)) = none)
    (hA : let e := findPair i (peerA3 i) (ne_peerA3 i); let r := pairRoleOf i (peerA3 i)
      ((sub e.succ).mulSlots (mpGMWMulId κ w (.sacAY t))).delivered r = true ∧
      ((sub e.succ).mulSlots (mpGMWMulId κ w (.sacAY t))).shares = some (uA1, vA1) ∧
      ((sub e.succ).mulSlots (mpGMWMulId κ w (.sacYA t))).delivered r = true ∧
      ((sub e.succ).mulSlots (mpGMWMulId κ w (.sacYA t))).shares = some (uA2, vA2))
    (hB : let e := findPair i (peerB3 i) (ne_peerB3 i); let r := pairRoleOf i (peerB3 i)
      ((sub e.succ).mulSlots (mpGMWMulId κ w (.sacAY t))).delivered r = true ∧
      ((sub e.succ).mulSlots (mpGMWMulId κ w (.sacAY t))).shares = some (uB1, vB1) ∧
      ((sub e.succ).mulSlots (mpGMWMulId κ w (.sacYA t))).delivered r = true ∧
      ((sub e.succ).mulSlots (mpGMWMulId κ w (.sacYA t))).shares = some (uB2, vB2)) :
    let rA := pairRoleOf i (peerA3 i)
    let rB := pairRoleOf i (peerB3 i)
    let cProd := ((st.party i).sacMask (w, t) && (st.party i).share w₂) ^^
      (((if rA = 0 then uA1 else vA1) ^^ (if rA = 0 then uA2 else vA2)) ^^
        ((if rB = 0 then uB1 else vB1) ^^ (if rB = 0 then uB2 else vB2)))
    Machine.closeEval (((AuthGMWR3 cap κ C).handle
      (.inr (.inr (.outer (.sacFinishProd i w t))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt
        (st.updParty i { st.party i with
          sacProdCommitted := Function.update (st.party i).sacProdCommitted (w, t) true
          sacProd := Function.update (st.party i).sacProd (w, t) cProd })
        (Function.update sub 0 (mhUpdBank (sub 0) i fun bk =>
          { bk with
              bits := Function.update bk.bits
                (mpGMWMultiSlot 3 κ w (.sacProd t)) (some cProd) }))) := by
  intro rA rB cProd
  have hltAY : mpGMWMulId κ w (.sacAY t) < authGMWPairCap cap κ := mpGMWMulId_lt hw ht
  have hltYA : mpGMWMulId κ w (.sacYA t) < authGMWPairCap cap κ := mpGMWMulId_lt hw ht
  refine closeEval_authGMWNet_pure ?_
  dsimp only [authGMWNetHandle, authGMWHandleSacStartProd]
  rw [ite_eq_right hi]
  have hgd : (decide (w < cap κ) && decide (t < κ + 1) && !(st.party i).aborted &&
      (st.party i).sacStarted (w, t) && !(st.party i).sacProdCommitted (w, t)) = true := by
    simp [hw, ht, hnab, hst, hnc]
  rw [ite_eq_left hgd, hcmd, authGMWRunSub_bind, foldlM_finRange3_peers i]
  rw [authGMWRunSub_bind, runSub_queryMulPair i (peerA3 i) (ne_peerA3 i) _ _
    uA1 vA1 uA2 vA2 hwf hi hltAY hltYA _ hA.1 hA.2.1 hA.2.2.1 hA.2.2.2]
  dsimp only [authGMWExtractMulShare]
  rw [pure_bind, runSub_queryMulPair i (peerB3 i) (ne_peerB3 i) _ _
    uB1 vB1 uB2 vB2 hwf hi hltAY hltYA _ hB.1 hB.2.1 hB.2.2.1 hB.2.2.2]
  dsimp only [authGMWExtractMulShare]
  simp only [Bool.false_xor]
  rw [pure_bind]
  dsimp only
  rw [authGMWRunSub_qMH_bind hi,
    mh_stepInput_commit (sub 0) i _ cProd (hwf.mhCap i ▸ mpGMWMultiSlot_lt hw ht) hmP]
  dsimp only
  exact authGMWRunSub_pure _ _

/-- `sacCommitCoin i w t` samples `eBit ← unifBool` and commits it at `sacCoin t`. -/
theorem closeEval_sacCommitCoin {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (i : Fin 3) (w w₁ w₂ t : ℕ) {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hi : i ∉ C) (hw : w < cap κ) (ht : t < κ + 1)
    (hnab : (st.party i).aborted = false) (hsh : (st.party i).shareCommitted w = true)
    (hpr : (st.party i).sacProdCommitted (w, t) = true)
    (hnc : (st.party i).sacCoinCommitted (w, t) = false)
    (hcmd : (st.party i).wireCmd w = some (.gate (.and w₁ w₂)))
    (hsyncA : authGMWAllSyncVerified κ (st.party i) (peerA3 i) i (.sacMask t) w = true)
    (hsyncB : authGMWAllSyncVerified κ (st.party i) (peerB3 i) i (.sacMask t) w = true)
    (hA : ((sub 0).bank (peerA3 i)).comDelivered (mpGMWMultiSlot 3 κ w .share, i) = true ∧
      ((sub 0).bank (peerA3 i)).comDelivered (mpGMWMultiSlot 3 κ w (.sacMask t), i) = true ∧
      ((sub 0).bank (peerA3 i)).comDelivered (mpGMWMultiSlot 3 κ w (.sacProd t), i) = true)
    (hB : ((sub 0).bank (peerB3 i)).comDelivered (mpGMWMultiSlot 3 κ w .share, i) = true ∧
      ((sub 0).bank (peerB3 i)).comDelivered (mpGMWMultiSlot 3 κ w (.sacMask t), i) = true ∧
      ((sub 0).bank (peerB3 i)).comDelivered (mpGMWMultiSlot 3 κ w (.sacProd t), i) = true)
    (hmCoin : ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ w (.sacCoin t)) = none) :
    Machine.closeEval (((AuthGMWR3 cap κ C).handle
      (.inr (.inr (.outer (.sacCommitCoin i w t))))).run (authGMWMkSt st sub)) =
      unifBool.eval.map fun eBit =>
        (.inr (.inl .ack), authGMWMkSt
          (st.updParty i { st.party i with
            sacCoinCommitted := Function.update (st.party i).sacCoinCommitted (w, t) true
            sacCoinBit := Function.update (st.party i).sacCoinBit (w, t) eBit })
          (Function.update sub 0 (mhUpdBank (sub 0) i fun bk =>
            { bk with
                bits := Function.update bk.bits
                  (mpGMWMultiSlot 3 κ w (.sacCoin t)) (some eBit) }))) := by
  refine closeEval_authGMWNet_unifBool ?_
  dsimp only [authGMWNetHandle, authGMWHandleSacCoin]
  rw [ite_eq_right hi]
  have hgd : (decide (w < cap κ) && decide (t < κ + 1) && !(st.party i).aborted &&
      (st.party i).shareCommitted w && (st.party i).sacProdCommitted (w, t) &&
      !(st.party i).sacCoinCommitted (w, t)) = true := by simp [hw, ht, hnab, hsh, hpr, hnc]
  rw [ite_eq_left hgd, hcmd, authGMWRunSub_bind, foldlM_finRange3_peers_ne i]
  rw [authGMWRunSub_bind, authGMWRunSub_qMH_bind hi,
    mh_queryCommit (sub 0) i (peerA3 i) _ (ne_peerA3 i) hA.1]
  dsimp only
  rw [Function.update_eq_self, authGMWRunSub_qMH_bind hi,
    mh_queryCommit (sub 0) i (peerA3 i) _ (ne_peerA3 i) hA.2.1]
  dsimp only
  rw [Function.update_eq_self, authGMWRunSub_qMH_bind hi,
    mh_queryCommit (sub 0) i (peerA3 i) _ (ne_peerA3 i) hA.2.2]
  dsimp only
  rw [Function.update_eq_self, hsyncA]
  simp only [decide_true, Bool.and_self]
  rw [authGMWRunSub_pure, pure_bind]
  rw [authGMWRunSub_qMH_bind hi, mh_queryCommit (sub 0) i (peerB3 i) _ (ne_peerB3 i) hB.1]
  dsimp only
  rw [Function.update_eq_self, authGMWRunSub_qMH_bind hi,
    mh_queryCommit (sub 0) i (peerB3 i) _ (ne_peerB3 i) hB.2.1]
  dsimp only
  rw [Function.update_eq_self, authGMWRunSub_qMH_bind hi,
    mh_queryCommit (sub 0) i (peerB3 i) _ (ne_peerB3 i) hB.2.2]
  dsimp only
  rw [Function.update_eq_self, hsyncB]
  simp only [decide_true, Bool.and_self]
  rw [authGMWRunSub_pure, pure_bind, ite_eq_left rfl]
  rw [authGMWRunSub_sample_bind]
  refine congrArg _ (funext fun eBit => ?_)
  rw [authGMWRunSub_qMH_bind hi,
    mh_stepInput_commit (sub 0) i _ eBit (hwf.mhCap i ▸ mpGMWMultiSlot_lt hw ht) hmCoin]
  dsimp only
  exact authGMWRunSub_pure _ _

/-- `sacOpenCoin i w t` opens `sacCoin t` once both peers' coin commitments are delivered. -/
theorem closeEval_sacOpenCoin {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (i : Fin 3) (w t : ℕ) (eSelf : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hi : i ∉ C) (hw : w < cap κ) (ht : t < κ + 1)
    (hnab : (st.party i).aborted = false) (hcc : (st.party i).sacCoinCommitted (w, t) = true)
    (hno : (st.party i).sacCoinOpened (w, t) = false)
    (hA : ((sub 0).bank (peerA3 i)).comDelivered (mpGMWMultiSlot 3 κ w (.sacCoin t), i) = true)
    (hB : ((sub 0).bank (peerB3 i)).comDelivered (mpGMWMultiSlot 3 κ w (.sacCoin t), i) = true)
    (hmBit : ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ w (.sacCoin t)) = some eSelf) :
    Machine.closeEval (((AuthGMWR3 cap κ C).handle
      (.inr (.inr (.outer (.sacOpenCoin i w t))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt
        (st.updParty i { st.party i with
          sacCoinOpened := Function.update (st.party i).sacCoinOpened (w, t) true })
        (Function.update sub 0 (mhUpdBank (sub 0) i fun bk =>
          { bk with
              opened := Function.update bk.opened
                (mpGMWSacCoinIds 3 κ w t) (some eSelf) }))) := by
  refine closeEval_authGMWNet_pure ?_
  dsimp only [authGMWNetHandle, authGMWHandleSacCoin]
  rw [ite_eq_right hi]
  have hgd : (decide (w < cap κ) && decide (t < κ + 1) && !(st.party i).aborted &&
      (st.party i).sacCoinCommitted (w, t) && !(st.party i).sacCoinOpened (w, t)) = true := by
    simp [hw, ht, hnab, hcc, hno]
  rw [ite_eq_left hgd, authGMWRunSub_bind, foldlM_finRange3_peers_ne i]
  rw [authGMWRunSub_bind, authGMWRunSub_qMH_bind hi,
    mh_queryCommit (sub 0) i (peerA3 i) _ (ne_peerA3 i) hA]
  dsimp only; rw [Function.update_eq_self]
  simp only [decide_true, Bool.and_self]; rw [authGMWRunSub_pure, pure_bind]
  rw [authGMWRunSub_qMH_bind hi, mh_queryCommit (sub 0) i (peerB3 i) _ (ne_peerB3 i) hB]
  dsimp only; rw [Function.update_eq_self]
  simp only [decide_true, Bool.and_self]; rw [authGMWRunSub_pure, pure_bind, ite_eq_left rfl]
  rw [authGMWRunSub_qMH_bind hi, mh_stepInput_openLin_eq (sub 0) i (mpGMWSacCoinIds 3 κ w t) eSelf
    (by simp [mpGMWSacCoinIds, MultiHComBank.allCommitted, hmBit])
    (by simp [mpGMWSacCoinIds, xorBits, hmBit])]
  dsimp only
  exact authGMWRunSub_pure _ _

/-- `sacOpenD i w t` reconstructs public coin `e` and opens `d_i = a_{t,i} ^^ (e && x_i)`. -/
theorem closeEval_sacOpenD {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (i : Fin 3) (w w₁ w₂ t : ℕ) (eA eB aSelf xSelf : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hi : i ∉ C) (hw : w < cap κ) (ht : t < κ + 1)
    (hnab : (st.party i).aborted = false) (hco : (st.party i).sacCoinOpened (w, t) = true)
    (hnd : (st.party i).sacDOpened (w, t) = false)
    (hcmd : (st.party i).wireCmd w = some (.gate (.and w₁ w₂)))
    (hdelA : ((sub 0).bank (peerA3 i)).openDelivered (mpGMWSacCoinIds 3 κ w t, i) = true)
    (hopA : ((sub 0).bank (peerA3 i)).opened (mpGMWSacCoinIds 3 κ w t) = some eA)
    (hdelB : ((sub 0).bank (peerB3 i)).openDelivered (mpGMWSacCoinIds 3 κ w t, i) = true)
    (hopB : ((sub 0).bank (peerB3 i)).opened (mpGMWSacCoinIds 3 κ w t) = some eB)
    (hmA : ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ w (.sacMask t)) = some aSelf)
    (hmX : ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ w₁ .share) = some xSelf) :
    let e := (st.party i).sacCoinBit (w, t) ^^ (eA ^^ eB)
    let dSelf := aSelf ^^ (e && xSelf)
    Machine.closeEval (((AuthGMWR3 cap κ C).handle
      (.inr (.inr (.outer (.sacOpenD i w t))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt
        (st.updParty i { st.party i with
          sacDOpened := Function.update (st.party i).sacDOpened (w, t) true
          sacCoinVal := Function.update (st.party i).sacCoinVal (w, t) e })
        (Function.update sub 0 (mhUpdBank (sub 0) i fun bk =>
          { bk with
              opened := Function.update bk.opened
                (mpGMWSacDIds 3 κ w w₁ t e) (some dSelf) }))) := by
  intro e dSelf
  refine closeEval_authGMWNet_pure ?_
  dsimp only [authGMWNetHandle, authGMWHandleSacOpenVerify]
  rw [ite_eq_right hi]
  have hgd : (decide (w < cap κ) && decide (t < κ + 1) && !(st.party i).aborted &&
      (st.party i).sacCoinOpened (w, t) && !(st.party i).sacDOpened (w, t)) = true := by
    simp [hw, ht, hnab, hco, hnd]
  rw [ite_eq_left hgd, hcmd, authGMWRunSub_bind,
    runSub_collectPeerMultiOpen i (mpGMWSacCoinIds 3 κ w t) eA eB hi hdelA hopA hdelB hopB,
    pure_bind]
  rw [authGMWRunSub_qMH_bind hi, mh_stepInput_openLin_eq (sub 0) i (mpGMWSacDIds 3 κ w w₁ t e) dSelf
    (by cases e <;> simp [mpGMWSacDIds, MultiHComBank.allCommitted, hmA, hmX])
    (by dsimp only [dSelf]; cases e <;> simp [mpGMWSacDIds, xorBits, hmA, hmX])]
  dsimp only
  exact authGMWRunSub_pure _ _

/-- `sacOpenV i w t` reconstructs public `d` and opens `v_i = c_i ^^ (e && z_i) ^^ (d && y_i)`. -/
theorem closeEval_sacOpenV {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (i : Fin 3) (w w₁ w₂ t : ℕ) (dA dB cSelf zSelf ySelf : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hi : i ∉ C) (hw : w < cap κ) (ht : t < κ + 1)
    (hnab : (st.party i).aborted = false) (hdo : (st.party i).sacDOpened (w, t) = true)
    (hnv : (st.party i).sacVOpened (w, t) = false)
    (hcmd : (st.party i).wireCmd w = some (.gate (.and w₁ w₂)))
    (hdelA : ((sub 0).bank (peerA3 i)).openDelivered
      (mpGMWSacDIds 3 κ w w₁ t ((st.party i).sacCoinVal (w, t)), i) = true)
    (hopA : ((sub 0).bank (peerA3 i)).opened
      (mpGMWSacDIds 3 κ w w₁ t ((st.party i).sacCoinVal (w, t))) = some dA)
    (hdelB : ((sub 0).bank (peerB3 i)).openDelivered
      (mpGMWSacDIds 3 κ w w₁ t ((st.party i).sacCoinVal (w, t)), i) = true)
    (hopB : ((sub 0).bank (peerB3 i)).opened
      (mpGMWSacDIds 3 κ w w₁ t ((st.party i).sacCoinVal (w, t))) = some dB)
    (hmC : ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ w (.sacProd t)) = some cSelf)
    (hmZ : ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ w .share) = some zSelf)
    (hmY : ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ w₂ .share) = some ySelf) :
    let e := (st.party i).sacCoinVal (w, t)
    let d := (st.party i).sacMask (w, t) ^^ (e && (st.party i).share w₁) ^^ (dA ^^ dB)
    let vSelf := cSelf ^^ (e && zSelf) ^^ (d && ySelf)
    Machine.closeEval (((AuthGMWR3 cap κ C).handle
      (.inr (.inr (.outer (.sacOpenV i w t))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt
        (st.updParty i { st.party i with
          sacVOpened := Function.update (st.party i).sacVOpened (w, t) true
          sacDVal := Function.update (st.party i).sacDVal (w, t) d })
        (Function.update sub 0 (mhUpdBank (sub 0) i fun bk =>
          { bk with
              opened := Function.update bk.opened
                (mpGMWSacVIds 3 κ w w₂ t e d) (some vSelf) }))) := by
  intro e d vSelf
  refine closeEval_authGMWNet_pure ?_
  dsimp only [authGMWNetHandle, authGMWHandleSacOpenVerify]
  rw [ite_eq_right hi]
  have hgd : (decide (w < cap κ) && decide (t < κ + 1) && !(st.party i).aborted &&
      (st.party i).sacDOpened (w, t) && !(st.party i).sacVOpened (w, t)) = true := by
    simp [hw, ht, hnab, hdo, hnv]
  rw [ite_eq_left hgd, hcmd, authGMWRunSub_bind,
    runSub_collectPeerMultiOpen i (mpGMWSacDIds 3 κ w w₁ t e) dA dB hi hdelA hopA hdelB hopB,
    pure_bind]
  rw [authGMWRunSub_qMH_bind hi,
    mh_stepInput_openLin_eq (sub 0) i (mpGMWSacVIds 3 κ w w₂ t e d)
    vSelf (by cases e <;> cases d <;>
      simp [mpGMWSacVIds, MultiHComBank.allCommitted, hmC, hmZ, hmY])
    (by dsimp only [vSelf]; cases e <;> cases d <;> simp [mpGMWSacVIds, xorBits, hmC, hmZ, hmY])]
  dsimp only
  exact authGMWRunSub_pure _ _

/-- `sacVerify i w t` marks `sacVerified (w, t) = true` when `vSelf ^^ vA ^^ vB = false`. -/
theorem closeEval_sacVerify_pass {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (i : Fin 3) (w w₁ w₂ t : ℕ) (vA vB : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hi : i ∉ C) (hw : w < cap κ) (ht : t < κ + 1)
    (hnab : (st.party i).aborted = false) (hvo : (st.party i).sacVOpened (w, t) = true)
    (hnv : (st.party i).sacVerified (w, t) = false)
    (hcmd : (st.party i).wireCmd w = some (.gate (.and w₁ w₂)))
    (hdelA : ((sub 0).bank (peerA3 i)).openDelivered
      (mpGMWSacVIds 3 κ w w₂ t ((st.party i).sacCoinVal (w, t))
        ((st.party i).sacDVal (w, t)), i) = true)
    (hopA : ((sub 0).bank (peerA3 i)).opened
      (mpGMWSacVIds 3 κ w w₂ t ((st.party i).sacCoinVal (w, t))
        ((st.party i).sacDVal (w, t))) = some vA)
    (hdelB : ((sub 0).bank (peerB3 i)).openDelivered
      (mpGMWSacVIds 3 κ w w₂ t ((st.party i).sacCoinVal (w, t))
        ((st.party i).sacDVal (w, t)), i) = true)
    (hopB : ((sub 0).bank (peerB3 i)).opened
      (mpGMWSacVIds 3 κ w w₂ t ((st.party i).sacCoinVal (w, t))
        ((st.party i).sacDVal (w, t))) = some vB)
    (hzero : (((st.party i).sacProd (w, t) ^^
      ((st.party i).sacCoinVal (w, t) && (st.party i).share w) ^^
      ((st.party i).sacDVal (w, t) && (st.party i).share w₂)) ^^ (vA ^^ vB)) = false) :
    Machine.closeEval (((AuthGMWR3 cap κ C).handle
      (.inr (.inr (.outer (.sacVerify i w t))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt
        (st.updParty i { st.party i with
          sacVerified := Function.update (st.party i).sacVerified (w, t) true }) sub) := by
  refine closeEval_authGMWNet_pure ?_
  dsimp only [authGMWNetHandle, authGMWHandleSacOpenVerify]
  rw [ite_eq_right hi]
  have hgd : (decide (w < cap κ) && decide (t < κ + 1) && !(st.party i).aborted &&
      (st.party i).sacVOpened (w, t) && !(st.party i).sacVerified (w, t)) = true := by
    simp [hw, ht, hnab, hvo, hnv]
  rw [ite_eq_left hgd, hcmd, authGMWRunSub_bind,
    runSub_collectPeerMultiOpen i _ vA vB hi hdelA hopA hdelB hopB, pure_bind]
  simp only [hzero, Bool.not_false, ↓reduceIte]
  exact authGMWRunSub_pure _ sub

/-- `sacVerify i w t` leaves `st` unchanged when `vSelf ^^ vA ^^ vB = true` (cheating detected!). -/
theorem closeEval_sacVerify_fail {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (i : Fin 3) (w w₁ w₂ t : ℕ) (vA vB : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hi : i ∉ C) (hw : w < cap κ) (ht : t < κ + 1)
    (hnab : (st.party i).aborted = false) (hvo : (st.party i).sacVOpened (w, t) = true)
    (hnv : (st.party i).sacVerified (w, t) = false)
    (hcmd : (st.party i).wireCmd w = some (.gate (.and w₁ w₂)))
    (hdelA : ((sub 0).bank (peerA3 i)).openDelivered
      (mpGMWSacVIds 3 κ w w₂ t ((st.party i).sacCoinVal (w, t))
        ((st.party i).sacDVal (w, t)), i) = true)
    (hopA : ((sub 0).bank (peerA3 i)).opened
      (mpGMWSacVIds 3 κ w w₂ t ((st.party i).sacCoinVal (w, t))
        ((st.party i).sacDVal (w, t))) = some vA)
    (hdelB : ((sub 0).bank (peerB3 i)).openDelivered
      (mpGMWSacVIds 3 κ w w₂ t ((st.party i).sacCoinVal (w, t))
        ((st.party i).sacDVal (w, t)), i) = true)
    (hopB : ((sub 0).bank (peerB3 i)).opened
      (mpGMWSacVIds 3 κ w w₂ t ((st.party i).sacCoinVal (w, t))
        ((st.party i).sacDVal (w, t))) = some vB)
    (hone : (((st.party i).sacProd (w, t) ^^
      ((st.party i).sacCoinVal (w, t) && (st.party i).share w) ^^
      ((st.party i).sacDVal (w, t) && (st.party i).share w₂)) ^^ (vA ^^ vB)) = true) :
    Machine.closeEval (((AuthGMWR3 cap κ C).handle
      (.inr (.inr (.outer (.sacVerify i w t))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt st sub) := by
  refine closeEval_authGMWNet_pure ?_
  dsimp only [authGMWNetHandle, authGMWHandleSacOpenVerify]
  rw [ite_eq_right hi]
  have hgd : (decide (w < cap κ) && decide (t < κ + 1) && !(st.party i).aborted &&
      (st.party i).sacVOpened (w, t) && !(st.party i).sacVerified (w, t)) = true := by
    simp [hw, ht, hnab, hvo, hnv]
  rw [ite_eq_left hgd, hcmd, authGMWRunSub_bind,
    runSub_collectPeerMultiOpen i _ vA vB hi hdelA hopA hdelB hopB, pure_bind]
  simp only [hone, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact authGMWRunSub_pure _ sub

/-! ### Output-opening honest activation step laws -/

/-- `startOpen r w r` for honest receiver `r`. -/
theorem closeEval_startOpen_recv {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (r : Fin 3) (w : ℕ) {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hr : r ∉ C) (hw : w < cap κ)
    (hnab : (st.party r).aborted = false) (hrdy : (st.party r).ready w = true)
    (hzc : (st.party r).zeroCommitted = true) (hvote : (st.party r).openVote (w, r) = true)
    (hno : (st.party r).openStarted (w, r) = false)
    (hA : ((sub (findPair r (peerA3 r) (ne_peerA3 r)).succ).mulSlots
      (mpGMWMulId κ w (.pad (pairRoleOf r (peerA3 r))))).req (pairRoleOf r (peerA3 r)) = none)
    (hB : ((sub (findPair r (peerB3 r) (ne_peerB3 r)).succ).mulSlots
      (mpGMWMulId κ w (.pad (pairRoleOf r (peerB3 r))))).req (pairRoleOf r (peerB3 r)) = none) :
    let eA := findPair r (peerA3 r) (ne_peerA3 r)
    let eB := findPair r (peerB3 r) (ne_peerB3 r)
    let rA := pairRoleOf r (peerA3 r)
    let rB := pairRoleOf r (peerB3 r)
    Machine.closeEval (((AuthGMWR3 cap κ C).handle
      (.inr (.inr (.outer (.startOpen r w r))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt
        (st.updParty r { st.party r with
          openStarted := Function.update (st.party r).openStarted (w, r) true })
        (Function.update (Function.update sub eA.succ
          ((sub eA.succ).setMul (mpGMWMulId κ w (.pad rA))
            { (sub eA.succ).mulSlots (mpGMWMulId κ w (.pad rA)) with
              req := Function.update ((sub eA.succ).mulSlots (mpGMWMulId κ w (.pad rA))).req rA
                (some (mpGMWSpecPad κ w rA)) }))
          eB.succ ((sub eB.succ).setMul (mpGMWMulId κ w (.pad rB))
            { (sub eB.succ).mulSlots (mpGMWMulId κ w (.pad rB)) with
              req := Function.update ((sub eB.succ).mulSlots (mpGMWMulId κ w (.pad rB))).req rB
                (some (mpGMWSpecPad κ w rB)) }))) := by
  intro eA eB rA rB
  refine closeEval_authGMWNet_pure ?_
  dsimp only [authGMWNetHandle]
  rw [ite_eq_right hr]
  have hgd : (decide (w < cap κ) && !(st.party r).aborted && (st.party r).ready w &&
      (st.party r).zeroCommitted && (st.party r).openVote (w, r) &&
      !(st.party r).openStarted (w, r)) = true := by simp [hw, hnab, hrdy, hzc, hvote, hno]
  rw [ite_eq_left hgd, dite_eq_left rfl, authGMWRunSub_bind, authGMWForPeers_fin3,
    authGMWRunSub_bind, authGMWRunSub_qPair_bind (ne_peerA3 r) hr,
    hm_stepInput_reqMul (sub eA.succ) rA _ _ ((hwf.pairStateCap eA).symm ▸ mpGMWMulId_lt hw trivial)
      ((hwf.pairStateCap eA).symm ▸ mpGMWSpecPad_inBounds hw rA) hA]
  dsimp only; rw [authGMWRunSub_pure, pure_bind]
  rw [authGMWRunSub_qPair_bind (ne_peerB3 r) hr,
    authGMWUpdSubPair_ne _ (findPair_peerA3_ne_peerB3 r).symm,
    hm_stepInput_reqMul (sub eB.succ) rB _ _ ((hwf.pairStateCap eB).symm ▸ mpGMWMulId_lt hw trivial)
      ((hwf.pairStateCap eB).symm ▸ mpGMWSpecPad_inBounds hw rB) hB]
  dsimp only; rw [authGMWRunSub_pure, pure_bind]
  exact authGMWRunSub_pure _ _

/-- `startOpen i w r` for honest sender `i ≠ r`. -/
theorem closeEval_startOpen_peer {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (i r : Fin 3) (hir : i ≠ r) (w : ℕ)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hi : i ∉ C) (hw : w < cap κ)
    (hnab : (st.party i).aborted = false) (hrdy : (st.party i).ready w = true)
    (hzc : (st.party i).zeroCommitted = true) (hvote : (st.party i).openVote (w, r) = true)
    (hno : (st.party i).openStarted (w, r) = false)
    (hreq : ((sub (findPair i r hir).succ).mulSlots
      (mpGMWMulId κ w (.pad (pairRoleOf r i)))).req (pairRoleOf i r) = none) :
    let e := findPair i r hir
    let rRole := pairRoleOf r i
    let sRole := pairRoleOf i r
    Machine.closeEval (((AuthGMWR3 cap κ C).handle
      (.inr (.inr (.outer (.startOpen i w r))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt
        (st.updParty i { st.party i with
          openStarted := Function.update (st.party i).openStarted (w, r) true })
        (Function.update sub e.succ ((sub e.succ).setMul (mpGMWMulId κ w (.pad rRole))
          { (sub e.succ).mulSlots (mpGMWMulId κ w (.pad rRole)) with
            req := Function.update ((sub e.succ).mulSlots (mpGMWMulId κ w (.pad rRole))).req
              sRole (some (mpGMWSpecPad κ w rRole)) }))) := by
  intro e rRole sRole
  refine closeEval_authGMWNet_pure ?_
  dsimp only [authGMWNetHandle]
  rw [ite_eq_right hi]
  have hgd : (decide (w < cap κ) && !(st.party i).aborted && (st.party i).ready w &&
      (st.party i).zeroCommitted && (st.party i).openVote (w, r) &&
      !(st.party i).openStarted (w, r)) = true := by simp [hw, hnab, hrdy, hzc, hvote, hno]
  rw [ite_eq_left hgd, dite_eq_right hir, authGMWRunSub_qPair_bind hir hi,
    hm_stepInput_reqMul (sub e.succ) sRole _ _
      ((hwf.pairStateCap e).symm ▸ mpGMWMulId_lt hw trivial)
      ((hwf.pairStateCap e).symm ▸ mpGMWSpecPad_inBounds hw rRole) hreq]
  dsimp only
  exact authGMWRunSub_pure _ _

/-- `sendOpen s w r` opens the padded share `sh ^^ pad` on edge `(s, r)` once every honest party
has started opening `(w, r)`. -/
theorem closeEval_sendOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (s r : Fin 3) (hne : s ≠ r) (w : ℕ) (u v sh : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hs : s ∉ C) (hw : w < cap κ)
    (hnab : (st.party s).aborted = false)
    (hallOs : ∀ k : Fin 3, k ∉ C → (st.party k).openStarted (w, r) = true)
    (hns : (st.party s).openSent (w, r) = false)
    (hdel : ((sub (findPair s r hne).succ).mulSlots
      (mpGMWMulId κ w (.pad (pairRoleOf r s)))).delivered (pairRoleOf s r) = true)
    (hsh : ((sub (findPair s r hne).succ).mulSlots
      (mpGMWMulId κ w (.pad (pairRoleOf r s)))).shares = some (u, v))
    (hbitSh : ((sub (findPair s r hne).succ).hcomAnd.hcom.bank (pairRoleOf s r)).bits
      (mpGMWPairSlot κ w .share) = some sh)
    (hbitPad : ((sub (findPair s r hne).succ).hcomAnd.hcom.bank (pairRoleOf s r)).bits
      (mpGMWPairSlot κ w (.pad (pairRoleOf r s))) =
        some (if pairRoleOf s r = 0 then u else v)) :
    let e := findPair s r hne
    let rRole := pairRoleOf r s
    let sRole := pairRoleOf s r
    let pad := if sRole = 0 then u else v
    Machine.closeEval (((AuthGMWR3 cap κ C).handle
      (.inr (.inr (.outer (.sendOpen s w r))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt
        (st.updParty s { st.party s with
          openSent := Function.update (st.party s).openSent (w, r) true })
        (Function.update sub e.succ (hmUpdBank (sub e.succ) sRole fun bk =>
          { bk with
              opened := Function.update bk.opened
                (mpGMWPairLinOpen κ w rRole) (some (sh ^^ pad)) }))) := by
  intro e rRole sRole pad
  refine closeEval_authGMWNet_pure ?_
  dsimp only [authGMWNetHandle]
  rw [dite_eq_left hne, ite_eq_right hs]
  have hgd : (decide (w < cap κ) && !(st.party s).aborted && (st.party s).openStarted (w, r) &&
      !(st.party s).openSent (w, r) && authGMWAllOpenStarted C st w r) = true := by
    simp only [hw, decide_true, hnab, Bool.not_false, hallOs s hs, hns, Bool.and_self,
      Bool.true_and, authGMWAllOpenStarted, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true, decide_eq_true_eq]
    intro k
    exact (em (k ∈ C)).imp_right (hallOs k)
  rw [ite_eq_left hgd, authGMWRunSub_qPair_bind hne hs,
    hm_stepInput_queryMul (sub e.succ) sRole _ u v
      ((hwf.pairStateCap e).symm ▸ mpGMWMulId_lt hw trivial) hdel hsh]
  dsimp only [authGMWExtractMulShare]; rw [Function.update_eq_self]
  rw [authGMWRunSub_qPair_bind hne hs, hm_stepInput_openLin_eq (sub e.succ) sRole
    (mpGMWPairLinOpen κ w rRole) (sh ^^ pad)
    (by simp [mpGMWPairLinOpen, HComState.allCommitted, e, rRole, sRole, hbitSh, hbitPad])
    (by simp [mpGMWPairLinOpen, xorBits, e, rRole, sRole, hbitSh,
      hbitPad, pad])]
  dsimp only
  exact authGMWRunSub_pure _ _

/-- `finalizeOpen w r` reconstructs the opened wire bit at honest receiver `r`. -/
theorem closeEval_finalizeOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (r : Fin 3) (w : ℕ) (uA vA dA uB vB dB : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hr : r ∉ C) (hw : w < cap κ)
    (hnab : (st.party r).aborted = false) (hos : (st.party r).openStarted (w, r) = true)
    (hno : (st.party r).opened w = none)
    (hA : let e := findPair r (peerA3 r) (ne_peerA3 r)
      let rRole := pairRoleOf r (peerA3 r); let sRole := pairRoleOf (peerA3 r) r
      ((sub e.succ).mulSlots (mpGMWMulId κ w (.pad rRole))).delivered rRole = true ∧
      ((sub e.succ).mulSlots (mpGMWMulId κ w (.pad rRole))).shares = some (uA, vA) ∧
      ((sub e.succ).hcomAnd.hcom.bank sRole).openDelivered (mpGMWPairLinOpen κ w rRole) = true ∧
      ((sub e.succ).hcomAnd.hcom.bank sRole).opened (mpGMWPairLinOpen κ w rRole) = some dA)
    (hB : let e := findPair r (peerB3 r) (ne_peerB3 r)
      let rRole := pairRoleOf r (peerB3 r); let sRole := pairRoleOf (peerB3 r) r
      ((sub e.succ).mulSlots (mpGMWMulId κ w (.pad rRole))).delivered rRole = true ∧
      ((sub e.succ).mulSlots (mpGMWMulId κ w (.pad rRole))).shares = some (uB, vB) ∧
      ((sub e.succ).hcomAnd.hcom.bank sRole).openDelivered (mpGMWPairLinOpen κ w rRole) = true ∧
      ((sub e.succ).hcomAnd.hcom.bank sRole).opened (mpGMWPairLinOpen κ w rRole) = some dB) :
    let rA := pairRoleOf r (peerA3 r); let rB := pairRoleOf r (peerB3 r)
    let padA := if rA = 0 then uA else vA; let padB := if rB = 0 then uB else vB
    let out := (st.party r).share w ^^ ((dA ^^ padA) ^^ (dB ^^ padB))
    Machine.closeEval (((AuthGMWR3 cap κ C).handle
      (.inr (.inr (.outer (.finalizeOpen w r))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt
        (st.updParty r
          { st.party r with opened := Function.update (st.party r).opened w (some out) })
        sub) := by
  intro rA rB padA padB out
  have h1A : 1 - rA = pairRoleOf (peerA3 r) r := by fin_cases r <;> decide
  have h1B : 1 - rB = pairRoleOf (peerB3 r) r := by fin_cases r <;> decide
  have hidsA : (mpGMWPairLinOpen κ w rA).all (· < authGMWPairCap cap κ) = true := by
    simp only [mpGMWPairLinOpen, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨mpGMWPairSlot_lt (sl := .share) hw trivial,
      mpGMWPairSlot_lt (sl := .pad rA) hw trivial⟩
  have hidsB : (mpGMWPairLinOpen κ w rB).all (· < authGMWPairCap cap κ) = true := by
    simp only [mpGMWPairLinOpen, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨mpGMWPairSlot_lt (sl := .share) hw trivial,
      mpGMWPairSlot_lt (sl := .pad rB) hw trivial⟩
  refine closeEval_authGMWNet_pure ?_
  dsimp only [authGMWNetHandle]
  rw [ite_eq_right hr]
  have hgd : (decide (w < cap κ) && !(st.party r).aborted && (st.party r).openStarted (w, r) &&
      ((st.party r).opened w).isNone) = true := by simp [hw, hnab, hos, hno]
  rw [ite_eq_left hgd, authGMWRunSub_bind, foldlM_finRange3_peers r]
  rw [authGMWRunSub_bind, authGMWRunSub_qPair_bind (ne_peerA3 r) hr,
    hm_stepInput_queryMul _ rA _ uA vA ((hwf.pairStateCap _).symm ▸ mpGMWMulId_lt hw trivial)
      hA.1 hA.2.1]
  dsimp only; rw [Function.update_eq_self, authGMWRunSub_qPair_bind (ne_peerA3 r) hr,
    hm_queryOpen _ rA (pairRoleOf (peerA3 r) r) _ dA h1A ((hwf.pairStateCap _).symm ▸ hidsA)
      hA.2.2.1 hA.2.2.2]
  dsimp only [authGMWExtractMulShare, authGMWExtractPairOpened]
  rw [Function.update_eq_self, ite_eq_left rfl, authGMWRunSub_pure, pure_bind]
  rw [authGMWRunSub_qPair_bind (ne_peerB3 r) hr,
    hm_stepInput_queryMul _ rB _ uB vB ((hwf.pairStateCap _).symm ▸ mpGMWMulId_lt hw trivial)
      hB.1 hB.2.1]
  dsimp only; rw [Function.update_eq_self, authGMWRunSub_qPair_bind (ne_peerB3 r) hr,
    hm_queryOpen _ rB (pairRoleOf (peerB3 r) r) _ dB h1B ((hwf.pairStateCap _).symm ▸ hidsB)
      hB.2.2.1 hB.2.2.2]
  dsimp only [authGMWExtractMulShare, authGMWExtractPairOpened]
  rw [Function.update_eq_self, ite_eq_left rfl, Bool.false_xor, authGMWRunSub_pure, pure_bind]
  exact authGMWRunSub_pure _ sub

end Cslib.Crypto.Protocols.UC

end
