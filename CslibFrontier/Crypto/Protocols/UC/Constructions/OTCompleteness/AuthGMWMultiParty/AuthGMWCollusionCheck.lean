/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWCollusionBase

/-!
# Sacrifice-Round Coin and Check Steps for the `C = {1, 2}` Collusion Witness

Steps the coin commit/open (`envCollusionSacCoin`) and `d`/`v` open/verify
(`envCollusionSacOpenVerify`) sub-phases of sacrifice round `t` of `authGMW3CollusionEnv`
against `authGMWProtocol 3 cap`, starting from `SacPrep2Inv`.

Honest party `0` samples its coin share `e₀` in `sacCommitCoin` while corrupt parties `1` and `2`
commit coin share `false`, so the public challenge is `e = e₀`. Since the colluding parties
injected additive error `Δz = true` on wire `2`, the final `sacVerify` check value is
`cCorrupt ^^ e₀`: exactly one coin value passes (reaching `CollusionInv (t + 1) (t + 1)`) and
the other fails (reaching `FailInv t`).

## Main results

* `Cslib.Crypto.Protocols.UC.runs_envCollusionSacCheck`: the coin + check sub-phases of
  sacrifice round `t` survive with probability exactly `2⁻¹`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

/-! ### Generic single-bank and single-party rewriting helpers -/

private theorem mhUpdBank_bank (mh : MultiHComState 3) (i j : Fin 3)
    (f : MultiHComBank 3 → MultiHComBank 3) :
    (mhUpdBank mh i f).bank j = if j = i then f (mh.bank i) else mh.bank j := by
  simp [mhUpdBank, Function.update_apply]

private theorem mhUpdBank_sub_bank {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) (i j : Fin 3) (f : MultiHComBank 3 → MultiHComBank 3) :
    (mhUpdBank (sub 0) i f).bank j = if j = i then f ((sub 0).bank i) else (sub 0).bank j :=
  mhUpdBank_bank _ i j f

private theorem updParty_party (st : AuthGMWHybridState 3) (i j : Fin 3)
    (p : AuthGMWPartyState 3) :
    (st.updParty i p).party j = if j = i then p else st.party j := by
  simp [AuthGMWHybridState.updParty, Function.update_apply]

private theorem updParty_pub (st : AuthGMWHybridState 3) (i : Fin 3) (p : AuthGMWPartyState 3) :
    (st.updParty i p).pub = st.pub := rfl

private theorem extract_openedLin (ids : List ℕ) (v : Bool) :
    authGMWExtractBackMHOpen 0 ids
      (.inr (.inr ⟨0, .inr (some (.openedLin 0 ids v))⟩) : AuthGMWRealR 3) = v := by
  simp [authGMWExtractBackMHOpen]

attribute [local simp] mhUpdBank_bank mhUpdBank_sub_bank updParty_party updParty_pub
  authGMWUpdSub0_zero peerA3 peerB3

/-! ### Round-`t` frame lifting into `CollusionInv t (t + 1)` -/

/-- Party-`0` frame: only round-`t` sacrifice fields (and round-independent sacrifice
bookkeeping such as `sacCoinBit`/`sacCoinVal`/`sacDVal`) may change. -/
private def P0Frame (t : ℕ) (p p' : AuthGMWPartyState 3) : Prop :=
  p'.aborted = p.aborted ∧ p'.ready = p.ready ∧ p'.wireCmd = p.wireCmd ∧
    p'.started = p.started ∧ p'.shareCommitted = p.shareCommitted ∧ p'.share = p.share ∧
    p'.syncVerified = p.syncVerified ∧
    (∀ t' ≠ t, p'.sacStarted (2, t') = p.sacStarted (2, t') ∧
      p'.sacProdCommitted (2, t') = p.sacProdCommitted (2, t') ∧
      p'.sacCoinCommitted (2, t') = p.sacCoinCommitted (2, t') ∧
      p'.sacCoinOpened (2, t') = p.sacCoinOpened (2, t') ∧
      p'.sacDOpened (2, t') = p.sacDOpened (2, t') ∧
      p'.sacVOpened (2, t') = p.sacVOpened (2, t') ∧
      p'.sacVerified (2, t') = p.sacVerified (2, t'))

/-- Lift a round-`t` `fMultiHCom` update (touching only `sacCoin t` bits and openings outside
every `mpGMWLinAnd` list) plus a party-`0` frame step into `CollusionInv t (t + 1)`. -/
private theorem collusionInv_of_sacUpd {cap : ℕ → ℕ} {κ t : ℕ} {a b : Bool} (ht : t < κ + 1)
    {st st' : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12} {mh' : MultiHComState 3}
    (hinv : CollusionInv cap κ a b t (t + 1) st sub)
    (hp0 : P0Frame t (st.party 0) (st'.party 0)) (hpub : st'.pub = st.pub)
    (hcap : ∀ i, (mh'.bank i).cap = ((sub 0).bank i).cap)
    (hab : ∀ i, (mh'.bank i).aborted = ((sub 0).bank i).aborted)
    (hbits : ∀ i id, id ≠ mpGMWMultiSlot 3 κ 2 (.sacCoin t) →
      (mh'.bank i).bits id = ((sub 0).bank i).bits id)
    (hlin : ∀ j : Fin 3, (mh'.bank j).opened (mpGMWLinAnd κ 2 j) =
        ((sub 0).bank j).opened (mpGMWLinAnd κ 2 j) ∧
      (mh'.bank j).openDelivered (mpGMWLinAnd κ 2 j, 0) =
        ((sub 0).bank j).openDelivered (mpGMWLinAnd κ 2 j, 0)) :
    CollusionInv cap κ a b t (t + 1) st' (Function.update sub 0 mh') := by
  refine CollusionInv.of_mhRoundT hinv
    (authGMWSubWF_upd0 hinv.wf (fun i => (hcap i).trans (hinv.wf.mhCap i))
      (fun i => (hab i).trans (hinv.wf.mhNab i)))
    (fun e => authGMWUpdSub0_succ _ _ e) hp0 hpub (fun i w sl hsl hne => ?_) (fun j _ => ?_)
  · rw [authGMWUpdSub0_zero]
    exact hbits i _ (mpGMWMultiSlot_ne_of (s₂ := .sacCoin t) hsl ht (hne.imp id fun h => h.2.2))
  · rw [authGMWUpdSub0_zero, (hlin j).1, (hlin j).2]
    exact ⟨rfl, id⟩

/-! ### Single-step laws for corrupt `fMultiHCom` inputs and backdoor deliveries -/

/-- Corrupt party `i` commits bit `b` at a fresh in-bounds `fMultiHCom` slot `id`. -/
private theorem step_mhCommit {cap : ℕ → ℕ} {κ : ℕ} {i : Fin 3} (hi : i ∈ C12) {id : ℕ} {b : Bool}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12} {M : MultiHComState 3}
    {f : AuthGMWRealR 3 → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C12 → Prop}
    (hlt : id < (M.bank i).cap) (hnone : (M.bank i).bits id = none)
    (h : ∀ r, AuthGMWRunsUnit cap κ C12 st (Function.update sub 0 (mhUpdBank M i fun bk =>
      { bk with bits := Function.update bk.bits id (some b) })) (f r) P) :
    AuthGMWRunsUnit cap κ C12 st (Function.update sub 0 M)
      (authGMWEnvMHIn i (.commit id b) >>= f) P := by
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHIn_corrupt hi _ _ _) ?_
  rw [authGMWUpdSub0_zero, mh_stepInput_commit M i id b hlt hnone, authGMWUpdSub0_idem]
  exact h _

/-- Corrupt party `i` opens committed `fMultiHCom` slots `ids` with known XOR `v`. -/
private theorem step_mhOpen {cap : ℕ → ℕ} {κ : ℕ} {i : Fin 3} (hi : i ∈ C12) {ids : List ℕ}
    {v : Bool} {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    {M : MultiHComState 3} {f : AuthGMWRealR 3 → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C12 → Prop}
    (hall : (M.bank i).allCommitted ids = true) (hv : xorBits (M.bank i).bits ids = v)
    (h : ∀ r, AuthGMWRunsUnit cap κ C12 st (Function.update sub 0 (mhUpdBank M i fun bk =>
      { bk with opened := Function.update bk.opened ids (some v) })) (f r) P) :
    AuthGMWRunsUnit cap κ C12 st (Function.update sub 0 M)
      (authGMWEnvMHIn i (.openLin ids) >>= f) P := by
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHIn_corrupt hi _ _ _) ?_
  rw [authGMWUpdSub0_zero, mh_stepInput_openLin_eq M i ids v hall hv, authGMWUpdSub0_idem]
  exact h _

/-- Backdoor delivery of sender `s`'s opening of `ids` to party `0`. -/
private theorem step_mhDelivOpen {cap : ℕ → ℕ} {κ : ℕ} {s : Fin 3} {ids : List ℕ}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12} {M : MultiHComState 3}
    {f : AuthGMWRealR 3 → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C12 → Prop}
    (hne : (0 : Fin 3) ≠ s) (hnab : (M.bank s).aborted = false)
    (hsome : ((M.bank s).opened ids).isSome = true)
    (h : ∀ r, AuthGMWRunsUnit cap κ C12 st (Function.update sub 0 (mhUpdBank M s fun bk =>
      { bk with openDelivered := Function.update bk.openDelivered (ids, 0) true })) (f r) P) :
    AuthGMWRunsUnit cap κ C12 st (Function.update sub 0 M)
      (authGMWEnvMHBack (.deliverOpen s ids 0) >>= f) P := by
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHBack _ _ _) ?_
  rw [authGMWUpdSub0_zero, mh_stepBackdoor_deliverOpen M s 0 ids hne hnab hsome,
    authGMWUpdSub0_idem]
  exact h _

/-- Backdoor query of party `0`'s own opening of `ids` with value `v`. -/
private theorem step_mhQueryOpen {cap : ℕ → ℕ} {κ : ℕ} {ids : List ℕ} {v : Bool}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    {f : Bool → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C12 → Prop}
    (hop : ((sub 0).bank 0).opened ids = some v) (h : AuthGMWRunsUnit cap κ C12 st sub (f v) P) :
    AuthGMWRunsUnit cap κ C12 st sub
      (authGMWEnvMHBack (.queryOpen 0 ids) >>= fun r => f (authGMWExtractBackMHOpen 0 ids r))
      P := by
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHBack _ _ _) ?_
  rw [mh_backdoor_queryOpen _ 0 _ v hop]
  dsimp only
  rw [Function.update_eq_self, extract_openedLin]
  exact h

/-! ### Sub-phase decomposition of the coin and check schedules -/

/-- Coin sub-phase of sacrifice round `t` after honest party `0`'s `sacCommitCoin`. -/
private def sacCoinRest (κ t : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvMHIn 1 (.commit (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) false)
  let _ ← authGMWEnvMHIn 2 (.commit (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) false)
  let _ ← authGMWEnvMHBack (.deliverCommit 1 (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) 0)
  let _ ← authGMWEnvMHBack (.deliverCommit 2 (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) 0)
  let _ ← authGMWEnvN (.sacOpenCoin 0 2 t)
  let _ ← authGMWEnvMHIn 1 (.openLin (mpGMWSacCoinIds 3 κ 2 t))
  let _ ← authGMWEnvMHIn 2 (.openLin (mpGMWSacCoinIds 3 κ 2 t))
  let _ ← authGMWEnvMHBack (.deliverOpen 1 (mpGMWSacCoinIds 3 κ 2 t) 0)
  let _ ← authGMWEnvMHBack (.deliverOpen 2 (mpGMWSacCoinIds 3 κ 2 t) 0)
  pure ()

/-- `v`-open and verify tail of sacrifice round `t` for public coin `e` and public `d`. -/
private def sacVTail (κ t : ℕ) (e d : Bool) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvN (.sacOpenV 0 2 t)
  let _ ← authGMWEnvMHIn 1 (.openLin (mpGMWSacVIds 3 κ 2 1 t e d))
  let _ ← authGMWEnvMHIn 2 (.openLin (mpGMWSacVIds 3 κ 2 1 t e d))
  let _ ← authGMWEnvMHBack (.deliverOpen 1 (mpGMWSacVIds 3 κ 2 1 t e d) 0)
  let _ ← authGMWEnvMHBack (.deliverOpen 2 (mpGMWSacVIds 3 κ 2 1 t e d) 0)
  let _ ← authGMWEnvN (.sacVerify 0 2 t)
  pure ()

/-- `d`-open tail of sacrifice round `t` for public coin `e`. -/
private def sacDTail (κ t : ℕ) (e : Bool) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvN (.sacOpenD 0 2 t)
  let _ ← authGMWEnvMHIn 1 (.openLin (mpGMWSacDIds 3 κ 2 0 t e))
  let _ ← authGMWEnvMHIn 2 (.openLin (mpGMWSacDIds 3 κ 2 0 t e))
  let _ ← authGMWEnvMHBack (.deliverOpen 1 (mpGMWSacDIds 3 κ 2 0 t e) 0)
  let _ ← authGMWEnvMHBack (.deliverOpen 2 (mpGMWSacDIds 3 κ 2 0 t e) 0)
  let rD ← authGMWEnvMHBack (.queryOpen 0 (mpGMWSacDIds 3 κ 2 0 t e))
  sacVTail κ t e (authGMWExtractBackMHOpen 0 (mpGMWSacDIds 3 κ 2 0 t e) rD)

private theorem envCollusionSacCoin_eq (κ t : ℕ) :
    envCollusionSacCoin κ t = authGMWEnvN (.sacCommitCoin 0 2 t) >>= fun _ => sacCoinRest κ t :=
  rfl

private theorem envCollusionSacOpenVerify_eq (κ t : ℕ) :
    envCollusionSacOpenVerify κ t =
      authGMWEnvMHBack (.queryOpen 0 (mpGMWSacCoinIds 3 κ 2 t)) >>= fun rE =>
        sacDTail κ t (authGMWExtractBackMHOpen 0 (mpGMWSacCoinIds 3 κ 2 t) rE) :=
  rfl

/-! ### Coin sub-phase -/

/-- State after the coin sub-phase of sacrifice round `t` with honest coin share `e0`. -/
private structure SacCoinInv (cap : ℕ → ℕ) (κ : ℕ) (a b : Bool) (t : ℕ) (a0 cCor e0 : Bool)
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ C12) : Prop where
  base : CollusionInv cap κ a b t (t + 1) st sub
  p0Sac : (st.party 0).sacMask (2, t) = a0 ∧ (st.party 0).sacProd (2, t) = (a0 && b) ∧
    (st.party 0).sacCoinBit (2, t) = e0 ∧ (st.party 0).sacCoinOpened (2, t) = true ∧
    (st.party 0).sacDOpened (2, t) = false ∧ (st.party 0).sacVOpened (2, t) = false ∧
    (st.party 0).sacVerified (2, t) = false
  mhBits : ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) = some a0 ∧
    ((sub 0).bank 1).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) = some false ∧
    ((sub 0).bank 2).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) = some false ∧
    ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 2 (.sacProd t)) = some (a0 && b) ∧
    ((sub 0).bank 1).bits (mpGMWMultiSlot 3 κ 2 (.sacProd t)) = some cCor ∧
    ((sub 0).bank 2).bits (mpGMWMultiSlot 3 κ 2 (.sacProd t)) = some false
  mhCoin : ((sub 0).bank 0).opened (mpGMWSacCoinIds 3 κ 2 t) = some e0 ∧
    ((sub 0).bank 1).opened (mpGMWSacCoinIds 3 κ 2 t) = some false ∧
    ((sub 0).bank 1).openDelivered (mpGMWSacCoinIds 3 κ 2 t, 0) = true ∧
    ((sub 0).bank 2).opened (mpGMWSacCoinIds 3 κ 2 t) = some false ∧
    ((sub 0).bank 2).openDelivered (mpGMWSacCoinIds 3 κ 2 t, 0) = true

/-- Step `sacCoinRest` from the state right after honest party `0` committed coin share `e0`. -/
private theorem runs_sacCoinRest {cap : ℕ → ℕ} {κ t : ℕ} (hcap : 3 ≤ cap κ) (ht : t < κ + 1)
    {a b a0 cCor : Bool} (e0 : Bool) {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ C12} (hinv : SacPrep2Inv cap κ a b t a0 cCor st sub) :
    AuthGMWRunsUnit cap κ C12
      (st.updParty 0 { st.party 0 with
        sacCoinCommitted := Function.update (st.party 0).sacCoinCommitted (2, t) true
        sacCoinBit := Function.update (st.party 0).sacCoinBit (2, t) e0 })
      (Function.update sub 0 (mhUpdBank (sub 0) 0 fun bk =>
        { bk with bits := Function.update bk.bits (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) (some e0) }))
      (sacCoinRest κ t) (SacCoinInv cap κ a b t a0 cCor e0) := by
  have hw2 : 2 < cap κ := by omega
  have hlt : mpGMWMultiSlot 3 κ 2 (.sacCoin t) < authGMWMultiCap 3 cap κ :=
    mpGMWMultiSlot_lt (n := 3) (sl := .sacCoin t) hw2 ht
  have hwf := hinv.base.wf
  have hfr := hinv.mhBitsT.2.2.2.2.2.2
  unfold sacCoinRest
  refine step_mhCommit one_mem_C12 (by simp [hwf.mhCap, hlt]) (by simp [hfr 1]) fun _ => ?_
  refine step_mhCommit two_mem_C12 (by simp [hwf.mhCap, hlt]) (by simp [hfr 2]) fun _ => ?_
  refine step_mhDelivCommit (by decide) (by simp [hwf.mhNab]) (by simp) fun _ => ?_
  refine step_mhDelivCommit (by decide) (by simp [hwf.mhNab]) (by simp) fun _ => ?_
  refine AuthGMWRunsUnit.step_pure (closeEval_sacOpenCoin 0 2 t e0 zero_notMem_C12 hw2 ht
    (by simp [hinv.base.p0Ab]) (by simp) (by simp [hinv.p0Sac.2.2.2.2.2.1]) (by simp) (by simp)
    (by simp)) ?_
  rw [authGMWUpdSub0_zero, authGMWUpdSub0_idem]
  refine step_mhOpen one_mem_C12 (by simp [mpGMWSacCoinIds, MultiHComBank.allCommitted])
    (v := false) (by simp [mpGMWSacCoinIds, xorBits]) fun _ => ?_
  refine step_mhOpen two_mem_C12 (by simp [mpGMWSacCoinIds, MultiHComBank.allCommitted])
    (v := false) (by simp [mpGMWSacCoinIds, xorBits]) fun _ => ?_
  refine step_mhDelivOpen (by decide) (by simp [hwf.mhNab]) (by simp) fun _ => ?_
  refine step_mhDelivOpen (by decide) (by simp [hwf.mhNab]) (by simp) fun _ => ?_
  have hmc : mpGMWMultiSlot 3 κ 2 (.sacMask t) ≠ mpGMWMultiSlot 3 κ 2 (.sacCoin t) :=
    mpGMWMultiSlot_ne_of ht ht (.inr fun h => by cases h)
  have hpc : mpGMWMultiSlot 3 κ 2 (.sacProd t) ≠ mpGMWMultiSlot 3 κ 2 (.sacCoin t) :=
    mpGMWMultiSlot_ne_of ht ht (.inr fun h => by cases h)
  have hb := hinv.mhBitsT
  have hs := hinv.p0Sac
  refine AuthGMWRunsUnit.pure ⟨collusionInv_of_sacUpd ht hinv.base ?_ rfl ?_ ?_ ?_ ?_,
    by simp [hs.2.1, hs.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2],
    by simp [hmc, hpc, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1],
    by simp⟩
  · simp +contextual [P0Frame]
  · intro i
    fin_cases i <;> simp
  · intro i
    fin_cases i <;> simp
  · intro i id hid
    fin_cases i <;> simp [hid]
  · intro j
    fin_cases j <;> simp [mpGMWLinAnd_ne_of_length (mpGMWSacCoinIds_length_ne_four κ 2 t)]

/-! ### `d`-open sub-phase -/

/-- State after the `d`-open sub-phase of sacrifice round `t` with public coin `e0`. -/
private structure SacDInv (cap : ℕ → ℕ) (κ : ℕ) (a b : Bool) (t : ℕ) (a0 cCor e0 : Bool)
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ C12) : Prop where
  base : CollusionInv cap κ a b t (t + 1) st sub
  p0Sac : (st.party 0).sacMask (2, t) = a0 ∧ (st.party 0).sacProd (2, t) = (a0 && b) ∧
    (st.party 0).sacCoinVal (2, t) = e0 ∧ (st.party 0).sacDOpened (2, t) = true ∧
    (st.party 0).sacVOpened (2, t) = false ∧ (st.party 0).sacVerified (2, t) = false
  mhProd : ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 2 (.sacProd t)) = some (a0 && b) ∧
    ((sub 0).bank 1).bits (mpGMWMultiSlot 3 κ 2 (.sacProd t)) = some cCor ∧
    ((sub 0).bank 2).bits (mpGMWMultiSlot 3 κ 2 (.sacProd t)) = some false
  mhD : ((sub 0).bank 0).opened (mpGMWSacDIds 3 κ 2 0 t e0) = some (a0 ^^ (e0 && a)) ∧
    ((sub 0).bank 1).opened (mpGMWSacDIds 3 κ 2 0 t e0) = some false ∧
    ((sub 0).bank 1).openDelivered (mpGMWSacDIds 3 κ 2 0 t e0, 0) = true ∧
    ((sub 0).bank 2).opened (mpGMWSacDIds 3 κ 2 0 t e0) = some false ∧
    ((sub 0).bank 2).openDelivered (mpGMWSacDIds 3 κ 2 0 t e0, 0) = true

/-- Step the coin query and `d`-open sub-phase from `SacCoinInv` to `SacDInv`. -/
private theorem runs_sacDTail {cap : ℕ → ℕ} {κ t : ℕ} (hcap : 3 ≤ cap κ) (ht : t < κ + 1)
    {a b a0 cCor e0 : Bool} {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hC : SacCoinInv cap κ a b t a0 cCor e0 st sub)
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C12 → Prop}
    (hcont : ∀ st' sub', SacDInv cap κ a b t a0 cCor e0 st' sub' →
      AuthGMWRunsUnit cap κ C12 st' sub'
        (authGMWEnvMHBack (.queryOpen 0 (mpGMWSacDIds 3 κ 2 0 t e0)) >>= fun rD =>
          sacVTail κ t e0 (authGMWExtractBackMHOpen 0 (mpGMWSacDIds 3 κ 2 0 t e0) rD)) P) :
    AuthGMWRunsUnit cap κ C12 st sub (envCollusionSacOpenVerify κ t) P := by
  have hw2 : 2 < cap κ := by omega
  have hb := hC.base
  have hs := hC.p0Sac
  have hm := hC.mhBits
  have hc := hC.mhCoin
  rw [envCollusionSacOpenVerify_eq]
  refine step_mhQueryOpen hc.1 ?_
  unfold sacDTail
  have hD := closeEval_sacOpenD (st := st) (sub := sub) 0 2 0 1 t false false a0 a
    zero_notMem_C12 hw2 ht hb.p0Ab hs.2.2.2.1 hs.2.2.2.2.1 hb.p0Cmd2 hc.2.2.1 hc.2.1 hc.2.2.2.2
    hc.2.2.2.1 hm.1 hb.mhSh0.1
  simp only [hs.2.2.1, Bool.xor_false] at hD
  refine AuthGMWRunsUnit.step_pure hD ?_
  refine step_mhOpen one_mem_C12 (v := false)
    (by cases e0 <;> simp [mpGMWSacDIds, MultiHComBank.allCommitted, hm.2.1, hb.mhSh1.1])
    (by cases e0 <;> simp [mpGMWSacDIds, xorBits, hm.2.1, hb.mhSh1.1]) fun _ => ?_
  refine step_mhOpen two_mem_C12 (v := false)
    (by cases e0 <;> simp [mpGMWSacDIds, MultiHComBank.allCommitted, hm.2.2.1, hb.mhSh2.1])
    (by cases e0 <;> simp [mpGMWSacDIds, xorBits, hm.2.2.1, hb.mhSh2.1]) fun _ => ?_
  refine step_mhDelivOpen (by decide) (by simp [hb.wf.mhNab]) (by simp) fun _ => ?_
  refine step_mhDelivOpen (by decide) (by simp [hb.wf.mhNab]) (by simp) fun _ => ?_
  refine hcont _ _ ⟨collusionInv_of_sacUpd ht hb ?_ rfl ?_ ?_ ?_ ?_,
    by simp [hs.1, hs.2.1, hs.2.2.2.2.2],
    by simp [hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2], by simp⟩
  · simp +contextual [P0Frame]
  · intro i
    fin_cases i <;> simp
  · intro i
    fin_cases i <;> simp
  · intro i id _
    fin_cases i <;> simp
  · intro j
    fin_cases j <;> simp [mpGMWLinAnd_ne_of_length (mpGMWSacDIds_length_ne_four κ 2 0 t e0)]

/-! ### `v`-open sub-phase and final verification -/

/-- State right before `sacVerify 0 2 t` with public coin `e0` and public `d = a0 ^^ (e0 && a)`. -/
private structure SacVInv (cap : ℕ → ℕ) (κ : ℕ) (a b : Bool) (t : ℕ) (a0 cCor e0 : Bool)
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ C12) : Prop where
  base : CollusionInv cap κ a b t (t + 1) st sub
  p0Sac : (st.party 0).sacProd (2, t) = (a0 && b) ∧ (st.party 0).sacCoinVal (2, t) = e0 ∧
    (st.party 0).sacDVal (2, t) = (a0 ^^ (e0 && a)) ∧ (st.party 0).sacVOpened (2, t) = true ∧
    (st.party 0).sacVerified (2, t) = false
  mhV : ((sub 0).bank 1).opened (mpGMWSacVIds 3 κ 2 1 t e0 (a0 ^^ (e0 && a))) =
      some (cCor ^^ (e0 && true) ^^ ((a0 ^^ (e0 && a)) && b)) ∧
    ((sub 0).bank 1).openDelivered (mpGMWSacVIds 3 κ 2 1 t e0 (a0 ^^ (e0 && a)), 0) = true ∧
    ((sub 0).bank 2).opened (mpGMWSacVIds 3 κ 2 1 t e0 (a0 ^^ (e0 && a))) = some false ∧
    ((sub 0).bank 2).openDelivered (mpGMWSacVIds 3 κ 2 1 t e0 (a0 ^^ (e0 && a)), 0) = true

/-- Step the `d` query and `v`-open sub-phase from `SacDInv` to `SacVInv`. -/
private theorem runs_sacVTail {cap : ℕ → ℕ} {κ t : ℕ} (hcap : 3 ≤ cap κ) (ht : t < κ + 1)
    {a b a0 cCor e0 : Bool} {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hD : SacDInv cap κ a b t a0 cCor e0 st sub)
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C12 → Prop}
    (hcont : ∀ st' sub', SacVInv cap κ a b t a0 cCor e0 st' sub' →
      AuthGMWRunsUnit cap κ C12 st' sub' (authGMWEnvN (.sacVerify 0 2 t) >>= fun _ => pure ()) P) :
    AuthGMWRunsUnit cap κ C12 st sub
      (authGMWEnvMHBack (.queryOpen 0 (mpGMWSacDIds 3 κ 2 0 t e0)) >>= fun rD =>
        sacVTail κ t e0 (authGMWExtractBackMHOpen 0 (mpGMWSacDIds 3 κ 2 0 t e0) rD)) P := by
  have hw2 : 2 < cap κ := by omega
  have hb := hD.base
  have hs := hD.p0Sac
  have hm := hD.mhProd
  have hd := hD.mhD
  refine step_mhQueryOpen hd.1 ?_
  unfold sacVTail
  have hV := closeEval_sacOpenV (st := st) (sub := sub) 0 2 0 1 t false false (a0 && b) (a && b)
    false zero_notMem_C12 hw2 ht hb.p0Ab hs.2.2.2.1 hs.2.2.2.2.1 hb.p0Cmd2
    (by simpa only [hs.2.2.1, peerA3] using hd.2.2.1)
    (by simpa only [hs.2.2.1, peerA3] using hd.2.1)
    (by simpa only [hs.2.2.1, peerB3] using hd.2.2.2.2)
    (by simpa only [hs.2.2.1, peerB3] using hd.2.2.2.1) hm.1 hb.mhSh0.2.2 hb.mhSh0.2.1
  simp only [hs.1, hs.2.2.1, hb.p0Sh0, Bool.xor_false] at hV
  refine AuthGMWRunsUnit.step_pure hV ?_
  generalize hd0 : (a0 ^^ (e0 && a)) = d0
  refine step_mhOpen one_mem_C12 (v := cCor ^^ (e0 && true) ^^ (d0 && b))
    (by cases e0 <;> cases d0 <;>
      simp [mpGMWSacVIds, MultiHComBank.allCommitted, hm.2.1, hb.mhSh1.2.1, hb.mhSh1.2.2])
    (by cases e0 <;> cases d0 <;> simp [mpGMWSacVIds, xorBits, hm.2.1, hb.mhSh1.2.1, hb.mhSh1.2.2])
    fun _ => ?_
  refine step_mhOpen two_mem_C12 (v := false)
    (by cases e0 <;> cases d0 <;>
      simp [mpGMWSacVIds, MultiHComBank.allCommitted, hm.2.2, hb.mhSh2.2.1, hb.mhSh2.2.2])
    (by cases e0 <;> cases d0 <;> simp [mpGMWSacVIds, xorBits, hm.2.2, hb.mhSh2.2.1, hb.mhSh2.2.2])
    fun _ => ?_
  refine step_mhDelivOpen (by decide) (by simp [hb.wf.mhNab]) (by simp) fun _ => ?_
  refine step_mhDelivOpen (by decide) (by simp [hb.wf.mhNab]) (by simp) fun _ => ?_
  subst hd0
  refine hcont _ _ ⟨collusionInv_of_sacUpd ht hb ?_ rfl ?_ ?_ ?_ ?_,
    by simp [hs.2.1, hs.2.2.1, hs.2.2.2.2.2], by simp⟩
  · simp +contextual [P0Frame]
  · intro i
    fin_cases i <;> simp
  · intro i
    fin_cases i <;> simp
  · intro i id _
    fin_cases i <;> simp
  · intro j
    fin_cases j <;> simp [mpGMWLinAnd_ne_of_length
      (mpGMWSacVIds_length_ne_four κ 2 1 t e0 (a0 ^^ (e0 && a)))]

/-- Marking round `t` verified upgrades `CollusionInv t (t + 1)` to
`CollusionInv (t + 1) (t + 1)`. -/
private theorem collusionInv_verify {cap : ℕ → ℕ} {κ t : ℕ} {a b : Bool}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hinv : CollusionInv cap κ a b t (t + 1) st sub) :
    CollusionInv cap κ a b (t + 1) (t + 1) (st.updParty 0 { st.party 0 with
      sacVerified := Function.update (st.party 0).sacVerified (2, t) true }) sub := by
  refine ⟨hinv.wf, by simp [hinv.p0Ab], by simp [hinv.p0Rdy2], by simp [hinv.p0Cmd2],
    by simp [hinv.p0St2], by simp [hinv.p0ShC2], by simp [hinv.p0Sh0], by simp [hinv.p0Sh1],
    by simp [hinv.p0Sh2], fun t' ht' => ?_, fun t' ht' htk => ?_,
    by simpa using hinv.p0SyncWire2, by simpa using hinv.p0SyncSacFresh, hinv.pubSyncFresh,
    hinv.mhSh0, hinv.mhSh1, hinv.mhSh2, hinv.mhLin1, hinv.mhLin2, hinv.mhSacFresh,
    hinv.mhMaskFresh, hinv.e01State, hinv.e02State, hinv.pairSacFresh⟩
  · by_cases h : t' = t
    · simp [h]
    · simp [h, hinv.p0SacDone t' (by omega)]
  · have h : t' ≠ t := by omega
    simpa [h] using hinv.p0SacFresh t' ht' htk

/-- Final `sacVerify 0 2 t`: passes (reaching `CollusionInv (t + 1) (t + 1)`) iff `e0 = cCor`,
otherwise leaves the state unchanged (reaching `FailInv t`). -/
private theorem runs_sacVerify {cap : ℕ → ℕ} {κ t : ℕ} (hcap : 3 ≤ cap κ) (ht : t < κ + 1)
    {a b a0 cCor e0 : Bool} {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hV : SacVInv cap κ a b t a0 cCor e0 st sub) :
    AuthGMWRunsUnit cap κ C12 st sub (authGMWEnvN (.sacVerify 0 2 t) >>= fun _ => pure ())
      fun st' sub' => (e0 = cCor → CollusionInv cap κ a b (t + 1) (t + 1) st' sub') ∧
        (e0 ≠ cCor → FailInv t st') := by
  have hw2 : 2 < cap κ := by omega
  have hb := hV.base
  have hs := hV.p0Sac
  have hv := hV.mhV
  have hval : (((st.party 0).sacProd (2, t) ^^
      ((st.party 0).sacCoinVal (2, t) && (st.party 0).share 2) ^^
      ((st.party 0).sacDVal (2, t) && (st.party 0).share 1)) ^^
      ((cCor ^^ (e0 && true) ^^ ((a0 ^^ (e0 && a)) && b)) ^^ false)) = (e0 ^^ cCor) := by
    rw [hs.1, hs.2.1, hs.2.2.1, hb.p0Sh2, hb.p0Sh1]
    cases a0 <;> cases e0 <;> cases a <;> cases b <;> cases cCor <;> rfl
  have hdA : ((sub 0).bank (peerA3 0)).openDelivered (mpGMWSacVIds 3 κ 2 1 t
      ((st.party 0).sacCoinVal (2, t)) ((st.party 0).sacDVal (2, t)), 0) = true := by
    simpa only [hs.2.1, hs.2.2.1, peerA3] using hv.2.1
  have hoA : ((sub 0).bank (peerA3 0)).opened (mpGMWSacVIds 3 κ 2 1 t
      ((st.party 0).sacCoinVal (2, t)) ((st.party 0).sacDVal (2, t))) =
      some (cCor ^^ (e0 && true) ^^ ((a0 ^^ (e0 && a)) && b)) := by
    simpa only [hs.2.1, hs.2.2.1, peerA3] using hv.1
  have hdB : ((sub 0).bank (peerB3 0)).openDelivered (mpGMWSacVIds 3 κ 2 1 t
      ((st.party 0).sacCoinVal (2, t)) ((st.party 0).sacDVal (2, t)), 0) = true := by
    simpa only [hs.2.1, hs.2.2.1, peerB3] using hv.2.2.2
  have hoB : ((sub 0).bank (peerB3 0)).opened (mpGMWSacVIds 3 κ 2 1 t
      ((st.party 0).sacCoinVal (2, t)) ((st.party 0).sacDVal (2, t))) = some false := by
    simpa only [hs.2.1, hs.2.2.1, peerB3] using hv.2.2.1
  by_cases h : e0 = cCor
  · refine AuthGMWRunsUnit.step_pure (closeEval_sacVerify_pass 0 2 0 1 t _ false zero_notMem_C12
      hw2 ht hb.p0Ab hs.2.2.2.1 hs.2.2.2.2 hb.p0Cmd2 hdA hoA hdB hoB
      (hval.trans (by simp [h]))) ?_
    exact AuthGMWRunsUnit.pure ⟨fun _ => collusionInv_verify hb, fun h' => absurd h h'⟩
  · refine AuthGMWRunsUnit.step_pure (closeEval_sacVerify_fail 0 2 0 1 t _ false zero_notMem_C12
      hw2 ht hb.p0Ab hs.2.2.2.1 hs.2.2.2.2 hb.p0Cmd2 hdA hoA hdB hoB
      (hval.trans (by cases e0 <;> cases cCor <;> first | rfl | exact absurd rfl h))) ?_
    exact AuthGMWRunsUnit.pure ⟨fun h' => absurd h' h, fun _ => ⟨hb.p0Rdy2, hb.p0Ab, hs.2.2.2.2⟩⟩

/-! ### Main result -/

/-- Deterministic remainder of the coin + check sub-phases once honest party `0` committed coin
share `e0`. -/
private theorem runs_sacCheckRest {cap : ℕ → ℕ} {κ t : ℕ} (hcap : 3 ≤ cap κ) (ht : t < κ + 1)
    {a b a0 cCor : Bool} (e0 : Bool) {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ C12} (hinv : SacPrep2Inv cap κ a b t a0 cCor st sub) :
    AuthGMWRunsUnit cap κ C12
      (st.updParty 0 { st.party 0 with
        sacCoinCommitted := Function.update (st.party 0).sacCoinCommitted (2, t) true
        sacCoinBit := Function.update (st.party 0).sacCoinBit (2, t) e0 })
      (Function.update sub 0 (mhUpdBank (sub 0) 0 fun bk =>
        { bk with bits := Function.update bk.bits (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) (some e0) }))
      (sacCoinRest κ t >>= fun _ => envCollusionSacOpenVerify κ t)
      fun st' sub' => (e0 = cCor → CollusionInv cap κ a b (t + 1) (t + 1) st' sub') ∧
        (e0 ≠ cCor → FailInv t st') :=
  AuthGMWRunsUnit.bind (runs_sacCoinRest hcap ht e0 hinv) fun _ _ hC =>
    runs_sacDTail hcap ht hC fun _ _ hD => runs_sacVTail hcap ht hD fun _ _ hV =>
      runs_sacVerify hcap ht hV

/-- Coin commit/open and `d`/`v` open/verify sub-phases of sacrifice round `t` of the `C = {1, 2}`
collusion witness: from `SacPrep2Inv`, the round passes (reaching `CollusionInv (t + 1) (t + 1)`)
for exactly one of honest party `0`'s two equally likely coin shares and fails (reaching
`FailInv t`) for the other, so the success probability halves. -/
theorem runs_envCollusionSacCheck {cap : ℕ → ℕ} {κ t : ℕ} (hcap : 3 ≤ cap κ) (ht : t < κ + 1)
    {a b a0 cCor : Bool} {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hinv : SacPrep2Inv cap κ a b t a0 cCor st sub)
    {k : Unit → ProbOracleComp AuthGMWExecSpec3 Bool} {p : ℝ≥0∞}
    (hpass : ∀ st' sub', CollusionInv cap κ a b (t + 1) (t + 1) st' sub' →
      AuthGMWRunsProb cap κ C12 st' sub' (k ()) p)
    (hfail : ∀ st' sub', FailInv t st' → AuthGMWRunsProb cap κ C12 st' sub' (k ()) 0) :
    AuthGMWRunsProb cap κ C12 st sub
      ((envCollusionSacCoin κ t >>= fun _ => envCollusionSacOpenVerify κ t) >>= k) (2⁻¹ * p) := by
  have hw2 : 2 < cap κ := by omega
  have hsync : ∀ s : Fin 3, s ≠ 0 →
      authGMWAllSyncVerified κ (st.party 0) s 0 (.sacMask t) 2 = true := fun s hs => by
    rw [authGMWAllSyncVerified, List.all_eq_true]
    exact fun r hr => hinv.p0SyncSac s hs r (List.mem_range.mp hr)
  have hs := hinv.p0Sac
  have hd := hinv.mhDeliv
  rw [envCollusionSacCoin_eq, bind_assoc, bind_assoc]
  refine AuthGMWRunsProb.step_unifBool_half cCor (closeEval_sacCommitCoin 0 2 0 1 t hinv.base.wf
    zero_notMem_C12 hw2 ht hinv.base.p0Ab hinv.base.p0ShC2 hs.2.2.1 hs.2.2.2.2.1 hinv.base.p0Cmd2
    (hsync 1 (by decide)) (hsync 2 (by decide)) (hd 1 (by decide)) (hd 2 (by decide))
    (hinv.mhBitsT.2.2.2.2.2.2 0)) ?_ ?_
  · have h := runs_sacCheckRest hcap ht cCor hinv k p fun st' sub' h => hpass st' sub' (h.1 rfl)
    rwa [bind_assoc] at h
  · have h := runs_sacCheckRest hcap ht (!cCor) hinv k 0 fun st' sub' h =>
      hfail st' sub' (h.2 (by cases cCor <;> decide))
    rwa [bind_assoc] at h

end Cslib.Crypto.Protocols.UC

end
