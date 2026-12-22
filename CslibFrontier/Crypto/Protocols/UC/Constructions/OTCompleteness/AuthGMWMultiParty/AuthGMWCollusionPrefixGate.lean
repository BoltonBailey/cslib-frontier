/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWCollusionBase
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWCollusionPrefix

/-!
# Deterministic Prefix of the `C = {1, 2}` Collusion Witness: Colluding Cheat Phase

Steps the colluding cheat phase `envCollusionWire2Cheat` of `authGMW3CollusionEnv` (corrupt
parties `1` and `2` flip `cross_{1, 2}` and `share_1` on wire `2 = and 0 1`, open every linear
check, pass all `κ + 1`-round sync checks toward honest party `0`, and get every proof delivered)
and combines it with `runs_envCollusionPrefixStart` into the full deterministic prefix.

## Main results

* `Cslib.Crypto.Protocols.UC.runs_envCollusionPrefix`: the deterministic prefix of
  `authGMW3CollusionEnv` drives the initial state of `authGMWProtocol 3 cap` into
  `CollusionInv cap κ a b 0 0`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal
open AuthGMWCollusionPrefix

attribute [local simp] authGMWUpdSub0_zero
  authGMWUpdSub0_succ authGMWUpdSubPair_zero authGMWUpdSubPair_self authGMWUpdSubPair_ne e01_ne_e02
  mhUpdBank hmUpdBank HComMulState.setMul HComMulState.setBankBit HComAndState.setAnd
  AuthGMWHybridState.updParty authGMWUpdShare mpGMWSpecIn mpGMWSpecAB mpGMWSpecBA

/-! ### Wire `2`: colluding cheat inputs -/

/-- Sacrifice-slot freshness of wire `2` (masks only for sacrifice sync kinds). -/
private structure SacFresh (cap : ℕ → ℕ) (κ : ℕ) (sub : AuthGMWSubState 3 cap κ C12) : Prop where
  mhSac : ∀ (i : Fin 3) (t : ℕ), t < κ + 1 →
    ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) = none ∧
    ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacProd t)) = none ∧
    ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) = none
  mhMask : ∀ (i : Fin 3) (t r : ℕ), t < κ + 1 → r < κ + 1 →
    ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 2 (.mask 0 (.sacMask t) r)) = none
  pSac : ∀ e ∈ E2, ∀ (role : Fin 2) (t : ℕ), t < κ + 1 →
    ((sub e.succ).hcomAnd.hcom.bank role).bits (mpGMWPairSlot κ 2 (.sacMask t)) = none ∧
    ((sub e.succ).hcomAnd.hcom.bank role).bits (mpGMWPairSlot κ 2 (.sacMulAY t)) = none ∧
    ((sub e.succ).hcomAnd.hcom.bank role).bits (mpGMWPairSlot κ 2 (.sacMulYA t)) = none
  pMask : ∀ e ∈ E2, ∀ (t r : ℕ), t < κ + 1 → r < κ + 1 →
    ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 (.mask (.sacMask t) r)) = none
  pMul : ∀ e ∈ E2, ∀ t : ℕ, t < κ + 1 →
    (sub e.succ).mulSlots (mpGMWMulId κ 2 (.sacAY t)) = {} ∧
    (sub e.succ).mulSlots (mpGMWMulId κ 2 (.sacYA t)) = {}

/-- Wire-2 sync kinds checked before the sacrifice rounds. -/
private abbrev W2Kind (k : AuthGMWSyncKind) : Prop := k = .share ∨ k = .locAnd ∨ k = .cross

/-- State during the wire-2 sync checks once the sender/kind pairs in `D` are synced. -/
private structure W2Pre (cap : ℕ → ℕ) (κ : ℕ) (a b : Bool) (D : Fin 3 → AuthGMWSyncKind → Prop)
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ C12) : Prop where
  wf : AuthGMWSubWF cap κ C12 sub
  party : P0Base a b (st.party 0)
  svDone : ∀ (s : Fin 3) (k : AuthGMWSyncKind) (r : ℕ), D s k → r < κ + 1 →
    (st.party 0).syncVerified ⟨s, 0, k, 2, r⟩ = true
  svTodo : ∀ sk : AuthGMWSyncKey 3, sk.wire = 2 → ¬(sk.verifier = 0 ∧ D sk.sender sk.kind) →
    (st.party 0).syncVerified sk = false
  pub : ∀ sk : AuthGMWSyncKey 3, sk.wire ≠ 0 → sk.wire ≠ 1 →
    ¬(sk.verifier = 0 ∧ D sk.sender sk.kind) →
    st.pub.syncChallenge sk = none ∧ st.pub.syncResponse sk = none
  fresh : SacFresh cap κ sub
  mhMask : ∀ (s : Fin 3) (k : AuthGMWSyncKind) (r : ℕ), ¬D s k → W2Kind k → r < κ + 1 →
    ((sub 0).bank s).bits (mpGMWMultiSlot 3 κ 2 (.mask 0 k r)) = none
  pMask : ∀ (s : Fin 3) (hs : s ≠ 0) (k : AuthGMWSyncKind) (r : ℕ), ¬D s k → W2Kind k →
    r < κ + 1 → ((sub (findPair s 0 hs).succ).hcomAnd.hcom.bank (pairRoleOf s 0)).bits
      (mpGMWPairSlot κ 2 (.mask k r)) = none
  mhSh : ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 0 .share) = some a ∧
    ((sub 0).bank 1).bits (mpGMWMultiSlot 3 κ 0 .share) = some false ∧
    ((sub 0).bank 2).bits (mpGMWMultiSlot 3 κ 0 .share) = some false ∧
    ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 1 .share) = some false ∧
    ((sub 0).bank 1).bits (mpGMWMultiSlot 3 κ 1 .share) = some b ∧
    ((sub 0).bank 2).bits (mpGMWMultiSlot 3 κ 1 .share) = some false ∧
    ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 2 .share) = some (a && b) ∧
    ((sub 0).bank 1).bits (mpGMWMultiSlot 3 κ 2 .share) = some true ∧
    ((sub 0).bank 2).bits (mpGMWMultiSlot 3 κ 2 .share) = some false
  mhData : ∀ s : Fin 3, s ≠ 0 →
    ((sub 0).bank s).bits (mpGMWMultiSlot 3 κ 2 .locAnd) = some false ∧
    ((sub 0).bank s).bits (mpGMWMultiSlot 3 κ 2 (.cross 0)) = some false
  mhLin : ((sub 0).bank 1).opened (mpGMWLinAnd κ 2 (1 : Fin 3)) = some false ∧
    ((sub 0).bank 2).opened (mpGMWLinAnd κ 2 (2 : Fin 3)) = some false
  pair : ∀ e ∈ E2,
    ((sub e.succ).hcomAnd.hcom.bank 0).bits (mpGMWPairSlot κ 1 .share) = some false ∧
    ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 .locAnd) = some false ∧
    ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 .cross) = some false ∧
    ((sub e.succ).hcomAnd.hcom.bank 1).opened (mpGMWPairLinCross κ 2) = some false ∧
    (sub e.succ).hcomAnd.andSlots 1 (mpGMWPairSlot κ 2 .locAnd) =
      .pending (mpGMWPairSlot κ 0 .share) (mpGMWPairSlot κ 1 .share)
  pSh : ((sub authGMWE01.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 1 .share) = some b ∧
    ((sub authGMWE02.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 1 .share) = some false ∧
    ((sub authGMWE01.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 .share) = some true ∧
    ((sub authGMWE02.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 .share) = some false

private theorem fin3_ne0 {s : Fin 3} (hs : s ≠ 0) : s = 1 ∨ s = 2 := by
  fin_cases s <;> simp_all

/-- Wire-2 colluding cheat commitments and openings (before the sync checks). -/
private def envW2b (κ : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvMHIn 1 (.commit (mpGMWMultiSlot 3 κ 2 (.cross 0)) false)
  let _ ← authGMWEnvMHIn 1 (.commit (mpGMWMultiSlot 3 κ 2 (.cross 2)) true)
  let _ ← authGMWEnvPairIn authGMWE01 1 (.commit (mpGMWPairSlot κ 2 .cross) false)
  let _ ← authGMWEnvPairIn authGMWE01 1 (.openLin (mpGMWPairLinCross κ 2))
  let _ ← authGMWEnvMHIn 1 (.commit (mpGMWMultiSlot 3 κ 2 .share) true)
  let _ ← authGMWEnvPairIn authGMWE01 1 (.commit (mpGMWPairSlot κ 2 .share) true)
  let _ ← authGMWEnvMHIn 1 (.openLin (mpGMWLinAnd κ 2 (1 : Fin 3)))
  let _ ← authGMWEnvMHIn 2 (.commit (mpGMWMultiSlot 3 κ 2 (.cross 0)) false)
  let _ ← authGMWEnvMHIn 2 (.commit (mpGMWMultiSlot 3 κ 2 (.cross 1)) false)
  let _ ← authGMWEnvPairIn authGMWE02 2 (.commit (mpGMWPairSlot κ 2 .cross) false)
  let _ ← authGMWEnvPairIn authGMWE02 2 (.openLin (mpGMWPairLinCross κ 2))
  let _ ← authGMWEnvMHIn 2 (.commit (mpGMWMultiSlot 3 κ 2 .share) false)
  let _ ← authGMWEnvPairIn authGMWE02 2 (.commit (mpGMWPairSlot κ 2 .share) false)
  let _ ← authGMWEnvMHIn 2 (.openLin (mpGMWLinAnd κ 2 (2 : Fin 3)))
  pure ()

private theorem runs_envW2b {cap : ℕ → ℕ} {κ : ℕ} (hcap : 3 ≤ cap κ) (a b : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hinv : W2tInv cap κ a b st sub) :
    AuthGMWRunsUnit cap κ C12 st sub (envW2b κ) (W2Pre cap κ a b fun _ _ => False) := by
  have hw2 : 2 < cap κ := by omega
  have hm1 := hinv.mh12 1 (by decide)
  have hm2 := hinv.mh12 2 (by decide)
  obtain ⟨h1f, h1L, h1A, h1B, h1C, h1S, h1And⟩ := hinv.pair authGMWE01 (by simp)
  obtain ⟨h2f, h2L, h2A, h2B, h2C, h2S, h2And⟩ := hinv.pair authGMWE02 (by simp)
  have hc0 : mpGMWMultiSlot 3 κ 2 (.cross 0) < authGMWMultiCap 3 cap κ :=
    mpGMWMultiSlot_lt hw2 trivial
  have hc1 : mpGMWMultiSlot 3 κ 2 (.cross 1) < authGMWMultiCap 3 cap κ :=
    mpGMWMultiSlot_lt hw2 trivial
  have hc2 : mpGMWMultiSlot 3 κ 2 (.cross 2) < authGMWMultiCap 3 cap κ :=
    mpGMWMultiSlot_lt hw2 trivial
  have hms : mpGMWMultiSlot 3 κ 2 .share < authGMWMultiCap 3 cap κ := mpGMWMultiSlot_lt hw2 trivial
  have hpc : mpGMWPairSlot κ 2 .cross < authGMWPairCap cap κ := mpGMWPairSlot_lt hw2 trivial
  have hps : mpGMWPairSlot κ 2 .share < authGMWPairCap cap κ := mpGMWPairSlot_lt hw2 trivial
  unfold envW2b
  refine runs_mhCommit hinv.wf one_mem_C12 hc0 (by simp [hm1]) fun _ hwf1 => ?_
  refine runs_mhCommit hwf1 one_mem_C12 hc2 (by simp [hm1]) fun _ hwf2 => ?_
  refine runs_pairCommit authGMWE01 hwf2 one_mem_C12 pairIndex_e01_1 hpc (by simp [h1C])
    fun _ hwf3 => ?_
  refine runs_pairOpen authGMWE01 false hwf3 one_mem_C12 pairIndex_e01_1
    (by simp [HComState.allCommitted, mpGMWPairLinCross, h1A, h1B])
    (by simp [xorBits, mpGMWPairLinCross, h1A, h1B]) fun _ hwf4 => ?_
  refine runs_mhCommit hwf4 one_mem_C12 hms (by simp [hm1]) fun _ hwf5 => ?_
  refine runs_pairCommit authGMWE01 hwf5 one_mem_C12 pairIndex_e01_1 hps (by simp [h1S])
    fun _ hwf6 => ?_
  refine runs_mhOpen false hwf6 one_mem_C12
    (by simp [MultiHComBank.allCommitted, mpGMWLinAnd, List.finRange_succ, List.finRange_zero, hm1])
    (by simp [xorBits, mpGMWLinAnd, List.finRange_succ, List.finRange_zero, hm1]) fun _ hwf7 => ?_
  refine runs_mhCommit hwf7 two_mem_C12 hc0 (by simp [hm2]) fun _ hwf8 => ?_
  refine runs_mhCommit hwf8 two_mem_C12 hc1 (by simp [hm2]) fun _ hwf9 => ?_
  refine runs_pairCommit authGMWE02 hwf9 two_mem_C12 pairIndex_e02_2 hpc (by simp [h2C])
    fun _ hwf10 => ?_
  refine runs_pairOpen authGMWE02 false hwf10 two_mem_C12 pairIndex_e02_2
    (by simp [HComState.allCommitted, mpGMWPairLinCross, h2A, h2B])
    (by simp [xorBits, mpGMWPairLinCross, h2A, h2B]) fun _ hwf11 => ?_
  refine runs_mhCommit hwf11 two_mem_C12 hms (by simp [hm2]) fun _ hwf12 => ?_
  refine runs_pairCommit authGMWE02 hwf12 two_mem_C12 pairIndex_e02_2 hps (by simp [h2S])
    fun _ hwf13 => ?_
  refine runs_mhOpen false hwf13 two_mem_C12
    (by simp [MultiHComBank.allCommitted, mpGMWLinAnd, List.finRange_succ, List.finRange_zero, hm2])
    (by simp [xorBits, mpGMWLinAnd, List.finRange_succ, List.finRange_zero, hm2])
    fun _ hwf14 => ?_
  refine AuthGMWRunsUnit.pure ⟨hwf14, hinv.party, fun _ _ _ h _ => h.elim,
    fun sk hsk _ => hinv.sv sk hsk, fun sk h0 h1 _ => hinv.pub sk h0 h1, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, by simp [hinv.mhSh0, hinv.mhSh1, hinv.mh0], ?_, by simp,
    E2_cases (by simp [h1f, h1L, h1And]) (by simp [h2f, h2L, h2And]), by simp [hinv.pSh1]⟩
  · intro i t ht
    fin_cases i <;> simp [ht, hinv.fresh.mhSac]
  · intro i t r ht hr
    fin_cases i <;> simp [ht, hr, hinv.fresh.mhMask]
  · refine E2_cases ?_ ?_ <;> intro role t ht <;> fin_cases role <;>
      simp [ht, hinv.fresh.pSac]
  · refine E2_cases ?_ ?_ <;> intro t r ht hr <;> simp [ht, hr, hinv.fresh.pMask]
  · refine E2_cases ?_ ?_ <;> intro t ht <;> simp [ht, hinv.fresh.pMul]
  · intro s k r _ hk hr
    rcases hk with rfl | rfl | rfl <;> fin_cases s <;> simp [hr, hinv.fresh.mhMask]
  · intro s hs k r _ hk hr
    rcases fin3_ne0 hs with rfl | rfl
    · rw [findPair_eq_edge3, edge3_10, pairRoleOf_10]
      rcases hk with rfl | rfl | rfl <;> simp [hr, hinv.fresh.pMask]
    · rw [findPair_eq_edge3, edge3_20, pairRoleOf_20]
      rcases hk with rfl | rfl | rfl <;> simp [hr, hinv.fresh.pMask]
  · intro s hs
    rcases fin3_ne0 hs with rfl | rfl <;> simp [hm1, hm2]


/-! ### Wire `2`: sync checks -/

private theorem SacFresh.of_sync {cap : ℕ → ℕ} {κ : ℕ} {s : Fin 3} {hs : s ≠ 0}
    {k : AuthGMWSyncKind} {sub sub' : AuthGMWSubState 3 cap κ C12} (hF : SacFresh cap κ sub)
    (hfr : SyncAllSubFrame s 0 hs k 2 sub sub') (hkB : k.inBounds κ)
    (hkS : ∀ t, AuthGMWSyncKind.sacMask t ≠ k) : SacFresh cap κ sub' :=
  ⟨fun i t ht => ⟨(hfr.mhBits i _ fun r hr => by simp [hr, hkB, ht]).trans (hF.mhSac i t ht).1,
      (hfr.mhBits i _ fun r hr => by simp [hr, hkB, ht]).trans (hF.mhSac i t ht).2.1,
      (hfr.mhBits i _ fun r hr => by simp [hr, hkB, ht]).trans (hF.mhSac i t ht).2.2⟩,
    fun i t r ht hr => (hfr.mhBits i _ fun r' hr' => by simp [hr, hr', hkB, ht, hkS]).trans
      (hF.mhMask i t r ht hr),
    fun e he role t ht =>
      ⟨(hfr.pairBits e role _ fun r hr => by simp [hr, hkB, ht]).trans (hF.pSac e he role t ht).1,
        (hfr.pairBits e role _ fun r hr => by simp [hr, hkB, ht]).trans
          (hF.pSac e he role t ht).2.1,
        (hfr.pairBits e role _ fun r hr => by simp [hr, hkB, ht]).trans
          (hF.pSac e he role t ht).2.2⟩,
    fun e he t r ht hr => (hfr.pairBits e 1 _ fun r' hr' => by simp [hr, hr', hkB, ht, hkS]).trans
      (hF.pMask e he t r ht hr),
    fun e he t ht => by
      rw [hfr.muls e]
      exact hF.pMul e he t ht⟩

private theorem findPair_ne_of_ne {s s' : Fin 3} (hs : s ≠ 0) (hs' : s' ≠ 0) (h : s' ≠ s) :
    findPair s' 0 hs' ≠ findPair s 0 hs := by
  rcases fin3_ne0 hs with rfl | rfl <;> rcases fin3_ne0 hs' with rfl | rfl <;>
    first | exact absurd rfl h | simp [findPair_eq_edge3, edge3_10, findPair_eq_edge3, edge3_20]

private theorem W2Pre.party_of_sync {cap : ℕ → ℕ} {κ : ℕ} {a b : Bool}
    {D : Fin 3 → AuthGMWSyncKind → Prop} {s : Fin 3} {k : AuthGMWSyncKind}
    {st st' : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hinv : W2Pre cap κ a b D st sub)
    (hp' : st'.party = Function.update st.party 0 { st.party 0 with
      syncVerified := fun sk =>
        if sk.sender = s ∧ sk.verifier = 0 ∧ sk.kind = k ∧ sk.wire = 2 ∧ sk.round < κ + 1
        then true else (st.party 0).syncVerified sk })
    (hpub' : ∀ sk, ¬(sk.sender = s ∧ sk.verifier = 0 ∧ sk.kind = k ∧ sk.wire = 2 ∧
        sk.round < κ + 1) →
      st'.pub.syncChallenge sk = st.pub.syncChallenge sk ∧
      st'.pub.syncResponse sk = st.pub.syncResponse sk) :
    P0Base a b (st'.party 0) ∧
    (∀ (s' : Fin 3) (k' : AuthGMWSyncKind) (r : ℕ), (D s' k' ∨ (s' = s ∧ k' = k)) → r < κ + 1 →
      (st'.party 0).syncVerified ⟨s', 0, k', 2, r⟩ = true) ∧
    (∀ sk : AuthGMWSyncKey 3, sk.wire = 2 →
      ¬(sk.verifier = 0 ∧ (D sk.sender sk.kind ∨ (sk.sender = s ∧ sk.kind = k))) →
      (st'.party 0).syncVerified sk = false) ∧
    (∀ sk : AuthGMWSyncKey 3, sk.wire ≠ 0 → sk.wire ≠ 1 →
      ¬(sk.verifier = 0 ∧ (D sk.sender sk.kind ∨ (sk.sender = s ∧ sk.kind = k))) →
      st'.pub.syncChallenge sk = none ∧ st'.pub.syncResponse sk = none) := by
  have hp0 : st'.party 0 = { st.party 0 with
      syncVerified := fun sk =>
        if sk.sender = s ∧ sk.verifier = 0 ∧ sk.kind = k ∧ sk.wire = 2 ∧ sk.round < κ + 1
        then true else (st.party 0).syncVerified sk } := by
    rw [hp', Function.update_self]
  refine ⟨by
    rw [hp0]
    exact ⟨hinv.party.ab, hinv.party.rdy2, hinv.party.cmd2, hinv.party.st2,
      hinv.party.shc2, hinv.party.sh0, hinv.party.sh1, hinv.party.sh2, hinv.party.sac⟩,
    fun s' k' r hD hr => ?_, fun sk hw hnot => ?_, fun sk h0 h1 hnot => ?_⟩
  · rw [hp0]
    dsimp only
    split_ifs with hc
    · rfl
    · rcases hD with hD | ⟨rfl, rfl⟩
      · exact hinv.svDone s' k' r hD hr
      · exact absurd ⟨rfl, rfl, rfl, rfl, hr⟩ hc
  · rw [hp0]
    dsimp only
    rw [ite_eq_right fun hc => hnot ⟨hc.2.1, .inr ⟨hc.1, hc.2.2.1⟩⟩]
    exact hinv.svTodo sk hw fun ⟨h1, h2⟩ => hnot ⟨h1, .inl h2⟩
  · have h := hpub' sk fun hc => hnot ⟨hc.2.1, .inr ⟨hc.1, hc.2.2.1⟩⟩
    rw [h.1, h.2]
    exact hinv.pub sk h0 h1 fun ⟨hv, hD⟩ => hnot ⟨hv, .inl hD⟩

private theorem W2Pre.of_sync {cap : ℕ → ℕ} {κ : ℕ} {a b : Bool}
    {D : Fin 3 → AuthGMWSyncKind → Prop} {s : Fin 3} (hs : s ≠ 0) {k : AuthGMWSyncKind}
    (hk : W2Kind k) {st st' : AuthGMWHybridState 3} {sub sub' : AuthGMWSubState 3 cap κ C12}
    (hinv : W2Pre cap κ a b D st sub)
    (hp' : st'.party = Function.update st.party 0 { st.party 0 with
      syncVerified := fun sk =>
        if sk.sender = s ∧ sk.verifier = 0 ∧ sk.kind = k ∧ sk.wire = 2 ∧ sk.round < κ + 1
        then true else (st.party 0).syncVerified sk })
    (hpub' : ∀ sk, ¬(sk.sender = s ∧ sk.verifier = 0 ∧ sk.kind = k ∧ sk.wire = 2 ∧
        sk.round < κ + 1) →
      st'.pub.syncChallenge sk = st.pub.syncChallenge sk ∧
      st'.pub.syncResponse sk = st.pub.syncResponse sk)
    (hfr : SyncAllSubFrame s 0 hs k 2 sub sub') :
    W2Pre cap κ a b (fun s' k' => D s' k' ∨ (s' = s ∧ k' = k)) st' sub' := by
  have hkB : k.inBounds κ := by rcases hk with rfl | rfl | rfl <;> trivial
  have hkS : ∀ t, AuthGMWSyncKind.sacMask t ≠ k := by
    rcases hk with rfl | rfl | rfl <;> intro t h <;> cases h
  obtain ⟨hP, hD, hT, hU⟩ := hinv.party_of_sync hp' hpub'
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := hinv.mhSh
  have hmb : ∀ (i : Fin 3) (w : ℕ) (sl : AuthGMWMultiSlot 3), sl.inBounds κ →
      (∀ v k' r, sl ≠ .mask v k' r) →
      ((sub' 0).bank i).bits (mpGMWMultiSlot 3 κ w sl) =
        ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ w sl) := fun i w sl hsl hne =>
    hfr.mhBits i _ fun r hr h =>
      hne 0 k r (mpGMWMultiSlot_inj (s₂ := .mask 0 k r) hsl ⟨hkB, hr⟩ h).2
  have hpb : ∀ (e : Fin (pairCount 3)) (role : Fin 2) (w : ℕ) (sl : AuthGMWPairSlot),
      sl.inBounds κ → (∀ k' r, sl ≠ .mask k' r) →
      ((sub' e.succ).hcomAnd.hcom.bank role).bits (mpGMWPairSlot κ w sl) =
        ((sub e.succ).hcomAnd.hcom.bank role).bits (mpGMWPairSlot κ w sl) :=
    fun e role w sl hsl hne =>
      hfr.pairBits e role _ fun r hr h =>
        hne k r (mpGMWPairSlot_inj (s₂ := .mask k r) hsl ⟨hkB, hr⟩ h).2
  refine ⟨hfr.wf, hP, hD, hT, hU, hinv.fresh.of_sync hfr hkB hkS, ?_, ?_,
    ⟨(hmb 0 0 .share trivial (by simp)).trans m1, (hmb 1 0 .share trivial (by simp)).trans m2,
      (hmb 2 0 .share trivial (by simp)).trans m3, (hmb 0 1 .share trivial (by simp)).trans m4,
      (hmb 1 1 .share trivial (by simp)).trans m5, (hmb 2 1 .share trivial (by simp)).trans m6,
      (hmb 0 2 .share trivial (by simp)).trans m7, (hmb 1 2 .share trivial (by simp)).trans m8,
      (hmb 2 2 .share trivial (by simp)).trans m9⟩,
    fun s' hs' => ⟨(hmb s' 2 .locAnd trivial (by simp)).trans (hinv.mhData s' hs').1,
      (hmb s' 2 (.cross 0) trivial (by simp)).trans (hinv.mhData s' hs').2⟩,
    ⟨hfr.mhOpened 1 _ _
        (fun r _ ch => mpGMWLinAnd_ne_of_length (mpGMWSyncCheckIds_length_ne_four κ 2 r 0 k ch))
        hinv.mhLin.1,
      hfr.mhOpened 2 _ _
        (fun r _ ch => mpGMWLinAnd_ne_of_length (mpGMWSyncCheckIds_length_ne_four κ 2 r 0 k ch))
        hinv.mhLin.2⟩,
    fun e he => ⟨(hpb e 0 1 .share trivial (by simp)).trans (hinv.pair e he).1,
      (hpb e 1 2 .locAnd trivial (by simp)).trans (hinv.pair e he).2.1,
      (hpb e 1 2 .cross trivial (by simp)).trans (hinv.pair e he).2.2.1,
      hfr.pairOpened e 1 _ _ (fun r _ ch => mpGMWPairLinCross_ne_pairCheck κ 2 r k ch)
        (hinv.pair e he).2.2.2.1,
      by
        rw [hfr.ands e]
        exact (hinv.pair e he).2.2.2.2⟩,
    ⟨(hpb _ 1 1 .share trivial (by simp)).trans hinv.pSh.1,
      (hpb _ 1 1 .share trivial (by simp)).trans hinv.pSh.2.1,
      (hpb _ 1 2 .share trivial (by simp)).trans hinv.pSh.2.2.1,
      (hpb _ 1 2 .share trivial (by simp)).trans hinv.pSh.2.2.2⟩⟩
  · intro s' k' r hnot hk' hr
    have hk'B : k'.inBounds κ := by rcases hk' with rfl | rfl | rfl <;> trivial
    by_cases hss : s' = s
    · subst hss
      have hkk : k' ≠ k := fun h => hnot (.inr ⟨rfl, h⟩)
      rw [hfr.mhBitsOther _ fun r' hr' h => hkk (by
        have h2 := (mpGMWMultiSlot_inj (s₁ := .mask 0 k' r) (s₂ := .mask 0 k r') ⟨hk'B, hr⟩
          ⟨hkB, hr'⟩ h).2
        cases h2
        rfl)]
      exact hinv.mhMask s' k' r (fun h => hnot (.inl h)) hk' hr
    · rw [hfr.otherMHBank s' hss]
      exact hinv.mhMask s' k' r (fun h => hnot (.inl h)) hk' hr
  · intro s' hs' k' r hnot hk' hr
    have hk'B : k'.inBounds κ := by rcases hk' with rfl | rfl | rfl <;> trivial
    by_cases hss : s' = s
    · subst hss
      have hkk : k' ≠ k := fun h => hnot (.inr ⟨rfl, h⟩)
      rw [hfr.pairBitsOther _ fun r' hr' h => hkk (by
        have h2 := (mpGMWPairSlot_inj (s₁ := .mask k' r) (s₂ := .mask k r') ⟨hk'B, hr⟩
          ⟨hkB, hr'⟩ h).2
        cases h2
        rfl)]
      exact hinv.pMask s' hs k' r (fun h => hnot (.inl h)) hk' hr
    · rw [hfr.sess (findPair_ne_of_ne hs hs' hss)]
      exact hinv.pMask s' hs' k' r (fun h => hnot (.inl h)) hk' hr

private theorem runs_w2sync {cap : ℕ → ℕ} {κ : ℕ} (hcap : 3 ≤ cap κ) {a b : Bool}
    {D : Fin 3 → AuthGMWSyncKind → Prop} (s : Fin 3) (hs : s ≠ 0) (k : AuthGMWSyncKind)
    (hk : W2Kind k) (bit : Bool) (hnd : ¬D s k) {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ C12} (hinv : W2Pre cap κ a b D st sub)
    (hbM : ((sub 0).bank s).bits (mpGMWMultiSlot 3 κ 2 (k.multiSlot 0)) = some bit)
    (hbP : ((sub (findPair s 0 hs).succ).hcomAnd.hcom.bank (pairRoleOf s 0)).bits
      (mpGMWPairSlot κ 2 k.pairSlot) = some bit)
    {f : Unit → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C12 → Prop}
    (hf : ∀ st' sub', W2Pre cap κ a b (fun s' k' => D s' k' ∨ (s' = s ∧ k' = k)) st' sub' →
      AuthGMWRunsUnit cap κ C12 st' sub' (f ()) P) :
    AuthGMWRunsUnit cap κ C12 st sub (authGMWEnvSyncCorruptAll κ s 0 hs k 2 bit >>= f) P := by
  have hw2 : 2 < cap κ := by omega
  have hsC : s ∈ C12 := by rcases fin3_ne0 hs with rfl | rfl <;> decide
  have hkB : k.inBounds κ := by rcases hk with rfl | rfl | rfl <;> trivial
  exact AuthGMWRunsUnit.bind (runs_authGMWSyncCorruptAll s 0 hs k 2 bit hinv.wf hsC
    zero_notMem_C12 hw2 hkB (fun _ _ => (hinv.pub _ (by simp) (by simp) (by simp [hnd])).1)
    (fun _ _ => (hinv.pub _ (by simp) (by simp) (by simp [hnd])).2)
    (fun _ _ => hinv.svTodo _ rfl (by simp [hnd])) hbM hbP
    (fun r hr => hinv.mhMask s k r hnd hk hr) (fun r hr => hinv.pMask s hs k r hnd hk hr))
    fun st' sub' ⟨hp', hpub', hfr⟩ => hf st' sub' (hinv.of_sync hs hk hp' hpub' hfr)

/-- Wire-2 corrupt-sender sync sub-phase. -/
private def envW2c (κ : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvSyncCorruptAll κ 1 0 (by decide) .share 2 true
  let _ ← authGMWEnvSyncCorruptAll κ 2 0 (by decide) .share 2 false
  let _ ← authGMWEnvSyncCorruptAll κ 1 0 (by decide) .locAnd 2 false
  let _ ← authGMWEnvSyncCorruptAll κ 2 0 (by decide) .locAnd 2 false
  let _ ← authGMWEnvSyncCorruptAll κ 1 0 (by decide) .cross 2 false
  let _ ← authGMWEnvSyncCorruptAll κ 2 0 (by decide) .cross 2 false
  pure ()

private theorem runs_envW2c {cap : ℕ → ℕ} {κ : ℕ} (hcap : 3 ≤ cap κ) (a b : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hinv : W2Pre cap κ a b (fun _ _ => False) st sub) :
    AuthGMWRunsUnit cap κ C12 st sub (envW2c κ) fun st' sub' =>
      ∃ D : Fin 3 → AuthGMWSyncKind → Prop, (∀ s : Fin 3, s ≠ 0 → ∀ k, W2Kind k → D s k) ∧
        (∀ (s : Fin 3) (t : ℕ), ¬D s (.sacMask t)) ∧ W2Pre cap κ a b D st' sub' := by
  unfold envW2c
  refine runs_w2sync hcap 1 (by decide) .share (.inl rfl) true (by simp) hinv
    (by simpa [AuthGMWSyncKind.multiSlot] using hinv.mhSh.2.2.2.2.2.2.2.1)
    (by
      rw [findPair_eq_edge3, edge3_10, pairRoleOf_10]
      exact hinv.pSh.2.2.1) fun st1 sub1 h1 => ?_
  refine runs_w2sync hcap 2 (by decide) .share (.inl rfl) false (by simp) h1
    (by simpa [AuthGMWSyncKind.multiSlot] using h1.mhSh.2.2.2.2.2.2.2.2)
    (by
      rw [findPair_eq_edge3, edge3_20, pairRoleOf_20]
      exact h1.pSh.2.2.2) fun st2 sub2 h2 => ?_
  refine runs_w2sync hcap 1 (by decide) .locAnd (.inr (.inl rfl)) false (by simp) h2
    (by simpa [AuthGMWSyncKind.multiSlot] using (h2.mhData 1 (by decide)).1)
    (by
      rw [findPair_eq_edge3, edge3_10, pairRoleOf_10]
      exact (h2.pair _ (by simp)).2.1)
    fun st3 sub3 h3 => ?_
  refine runs_w2sync hcap 2 (by decide) .locAnd (.inr (.inl rfl)) false (by simp) h3
    (by simpa [AuthGMWSyncKind.multiSlot] using (h3.mhData 2 (by decide)).1)
    (by
      rw [findPair_eq_edge3, edge3_20, pairRoleOf_20]
      exact (h3.pair _ (by simp)).2.1)
    fun st4 sub4 h4 => ?_
  refine runs_w2sync hcap 1 (by decide) .cross (.inr (.inr rfl)) false (by simp) h4
    (by simpa [AuthGMWSyncKind.multiSlot] using (h4.mhData 1 (by decide)).2)
    (by
      rw [findPair_eq_edge3, edge3_10, pairRoleOf_10]
      exact (h4.pair _ (by simp)).2.2.1)
    fun st5 sub5 h5 => ?_
  refine runs_w2sync hcap 2 (by decide) .cross (.inr (.inr rfl)) false (by simp) h5
    (by simpa [AuthGMWSyncKind.multiSlot] using (h5.mhData 2 (by decide)).2)
    (by
      rw [findPair_eq_edge3, edge3_20, pairRoleOf_20]
      exact (h5.pair _ (by simp)).2.2.1)
    fun st6 sub6 h6 => AuthGMWRunsUnit.pure ⟨_, ?_, ?_, h6⟩
  · intro s hs k hk
    rcases fin3_ne0 hs with rfl | rfl <;> rcases hk with rfl | rfl | rfl <;> simp
  · intro s t
    simp


/-! ### Wire `2`: deliveries and the main prefix theorem -/

/-- Wire-2 AND-proof and opening deliveries toward honest party `0`. -/
private def envW2d (κ : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvPairBack authGMWE01 (.hcomAnd (.deliverAnd 1 (mpGMWPairSlot κ 2 .locAnd)))
  let _ ← authGMWEnvPairBack authGMWE02 (.hcomAnd (.deliverAnd 1 (mpGMWPairSlot κ 2 .locAnd)))
  let _ ← authGMWEnvDelivPairOpen authGMWE01 1 (mpGMWPairLinCross κ 2)
  let _ ← authGMWEnvDelivPairOpen authGMWE02 1 (mpGMWPairLinCross κ 2)
  let _ ← authGMWEnvMHBack (.deliverOpen 1 (mpGMWLinAnd κ 2 (1 : Fin 3)) 0)
  let _ ← authGMWEnvMHBack (.deliverOpen 2 (mpGMWLinAnd κ 2 (2 : Fin 3)) 0)
  pure ()

private theorem runs_envW2d {cap : ℕ → ℕ} {κ : ℕ} {a b : Bool}
    {D : Fin 3 → AuthGMWSyncKind → Prop} (hD : ∀ s : Fin 3, s ≠ 0 → ∀ k, W2Kind k → D s k)
    (hDs : ∀ (s : Fin 3) (t : ℕ), ¬D s (.sacMask t)) {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ C12} (hinv : W2Pre cap κ a b D st sub) :
    AuthGMWRunsUnit cap κ C12 st sub (envW2d κ) (CollusionInv cap κ a b 0 0) := by
  obtain ⟨p1f, -, -, p1O, p1And⟩ := hinv.pair authGMWE01 (by simp)
  obtain ⟨p2f, -, -, p2O, p2And⟩ := hinv.pair authGMWE02 (by simp)
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := hinv.mhSh
  unfold envW2d
  refine runs_pairDeliverAnd authGMWE01 hinv.wf p1And fun _ hwf1 => ?_
  refine runs_pairDeliverAnd (idA := mpGMWPairSlot κ 0 .share) (idB := mpGMWPairSlot κ 1 .share)
    authGMWE02 hwf1 (by simp [p2And]) fun _ hwf2 => ?_
  refine runs_pairDelivOpen authGMWE01 1 _ hwf2 (by simp [p1O]) fun hwf3 => ?_
  refine runs_pairDelivOpen authGMWE02 1 _ hwf3 (by simp [p2O]) fun hwf4 => ?_
  refine runs_mhDelivOpen hwf4 (by decide) (by simp [hinv.mhLin]) fun _ hwf5 => ?_
  refine runs_mhDelivOpen hwf5 (by decide) (by simp [hinv.mhLin]) fun _ hwf6 => ?_
  refine AuthGMWRunsUnit.pure ⟨hwf6, hinv.party.ab, hinv.party.rdy2, hinv.party.cmd2,
    hinv.party.st2, hinv.party.shc2, hinv.party.sh0, hinv.party.sh1, hinv.party.sh2,
    fun t ht => absurd ht (Nat.not_lt_zero t), fun t _ _ => hinv.party.sac t,
    fun s hs r hr => ⟨hinv.svDone s _ r (hD s hs _ (.inl rfl)) hr,
      hinv.svDone s _ r (hD s hs _ (.inr (.inl rfl))) hr,
      hinv.svDone s _ r (hD s hs _ (.inr (.inr rfl))) hr⟩,
    fun s _ t _ _ r _ => hinv.svTodo _ rfl fun ⟨_, h⟩ => hDs s t h,
    fun s _ t _ _ r _ => hinv.pub _ (by simp) (by simp) fun ⟨_, h⟩ => hDs s t h,
    ⟨by simp [m1], by simp [m4], by simp [m7]⟩, ⟨by simp [m2], by simp [m5], by simp [m8]⟩,
    ⟨by simp [m3], by simp [m6], by simp [m9]⟩, ⟨by simp [hinv.mhLin], by simp⟩,
    ⟨by simp [hinv.mhLin], by simp⟩, ?_, ?_, ⟨by simp [p1f], by simp [hinv.pSh], by simp,
      by simp [p1O], by simp⟩, ⟨by simp [p2f], by simp [hinv.pSh], by simp, by simp [p2O],
      by simp⟩, ?_⟩
  · intro i t _ ht
    fin_cases i <;> simp [ht, hinv.fresh.mhSac]
  · intro s _ t _ ht r hr
    fin_cases s <;> simp [ht, hr, hinv.fresh.mhMask]
  · refine E2_cases ?_ ?_ <;> intro t _ ht <;>
      exact ⟨fun r => by fin_cases r <;> simp [ht, hinv.fresh.pSac],
        fun r hr => by simp [ht, hr, hinv.fresh.pMask], by simp [ht, hinv.fresh.pMul],
        by simp [ht, hinv.fresh.pMul]⟩

private theorem envCollusionWire2Cheat_eq (κ : ℕ) :
    envCollusionWire2Cheat κ = (envW2b κ >>= fun _ => envW2c κ >>= fun _ => envW2d κ) := by
  unfold envCollusionWire2Cheat envW2b envW2c envW2d
  simp only [bind_assoc, pure_bind]

private theorem runs_envCollusionWire2Cheat {cap : ℕ → ℕ} {κ : ℕ} (hcap : 3 ≤ cap κ) (a b : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hinv : W2tInv cap κ a b st sub) :
    AuthGMWRunsUnit cap κ C12 st sub (envCollusionWire2Cheat κ) (CollusionInv cap κ a b 0 0) := by
  rw [envCollusionWire2Cheat_eq]
  exact AuthGMWRunsUnit.bind (runs_envW2b hcap a b hinv) fun _ _ h =>
    AuthGMWRunsUnit.bind (runs_envW2c hcap a b h) fun _ _ ⟨_, hD, hDs, h⟩ => runs_envW2d hD hDs h

/-- The deterministic prefix `envCollusionInit`, `envCollusionWire0 κ a`, `envCollusionWire1 κ b`,
`envCollusionWire2Start κ`, `envCollusionWire2Cheat κ` of `authGMW3CollusionEnv` drives the
initial state of `authGMWProtocol 3 cap` (as used by `eval_exec_of_authGMWRunsProb`) into
`CollusionInv cap κ a b 0 0`. -/
theorem runs_envCollusionPrefix {cap : ℕ → ℕ} {κ : ℕ} (hcap : 3 ≤ cap κ) (a b : Bool) :
    AuthGMWRunsUnit cap κ C12 {}
      (Fin.cases (MultiHComState.init 3 (authGMWMultiCap 3 cap κ))
        (fun e => HComMulState.init (authGMWPairCap cap κ)
          (pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C12)))
      (do
        let _ ← envCollusionInit
        let _ ← envCollusionWire0 κ a
        let _ ← envCollusionWire1 κ b
        let _ ← envCollusionWire2Start κ
        envCollusionWire2Cheat κ)
      fun st sub => CollusionInv cap κ a b 0 0 st sub :=
  runs_envCollusionPrefixStart hcap a b fun _ _ h => runs_envCollusionWire2Cheat hcap a b h

end Cslib.Crypto.Protocols.UC

end
