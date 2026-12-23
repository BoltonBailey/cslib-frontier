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

private theorem runs_corruptW2Cheat {cap : ℕ → ℕ} {κ : ℕ} (hcap : 3 ≤ cap κ)
    (i p : Fin 3) (e : Fin (pairCount 3)) (b : Bool)
    (hi : i ∈ C12) (hidx : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i = some 1)
    (hp : p ≠ 0 ∧ p ≠ i) (hlin : mpGMWLinAnd κ 2 i =
      [mpGMWMultiSlot 3 κ 2 .share, mpGMWMultiSlot 3 κ 2 .locAnd,
        mpGMWMultiSlot 3 κ 2 (.cross 0), mpGMWMultiSlot 3 κ 2 (.cross p)])
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hwf : AuthGMWSubWF cap κ C12 sub)
    (hmL : ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 2 .locAnd) = some false)
    (hmS : ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 2 .share) = none)
    (hmC : ∀ q : Fin 3, ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 2 (.cross q)) = none)
    (hA : ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 .mulAB) = some false)
    (hB : ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 .mulBA) = some false)
    (hC : ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 .cross) = none)
    (hS : ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 .share) = none)
    {f : AuthGMWRealR 3 → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C12 → Prop}
    (hk : ∀ r,
      let sub' := Function.update (Function.update sub 0 (mhUpdBank (sub 0) i fun bk =>
          { bk with
              bits := Function.update (Function.update (Function.update bk.bits
                (mpGMWMultiSlot 3 κ 2 (.cross 0)) (some false))
                (mpGMWMultiSlot 3 κ 2 (.cross p)) (some b))
                (mpGMWMultiSlot 3 κ 2 .share) (some b)
              opened := Function.update bk.opened (mpGMWLinAnd κ 2 i) (some false) }))
        e.succ (hmUpdBank (sub e.succ) 1 fun bk =>
          { bk with
              bits := Function.update (Function.update bk.bits
                (mpGMWPairSlot κ 2 .cross) (some false))
                (mpGMWPairSlot κ 2 .share) (some b)
              opened := Function.update bk.opened (mpGMWPairLinCross κ 2) (some false) })
      AuthGMWSubWF cap κ C12 sub' → AuthGMWRunsUnit cap κ C12 st sub' (f r) P) :
    AuthGMWRunsUnit cap κ C12 st sub (do
      let _ ← authGMWEnvMHIn i (.commit (mpGMWMultiSlot 3 κ 2 (.cross 0)) false)
      let _ ← authGMWEnvMHIn i (.commit (mpGMWMultiSlot 3 κ 2 (.cross p)) b)
      let _ ← authGMWEnvPairIn e i (.commit (mpGMWPairSlot κ 2 .cross) false)
      let _ ← authGMWEnvPairIn e i (.openLin (mpGMWPairLinCross κ 2))
      let _ ← authGMWEnvMHIn i (.commit (mpGMWMultiSlot 3 κ 2 .share) b)
      let _ ← authGMWEnvPairIn e i (.commit (mpGMWPairSlot κ 2 .share) b)
      let r ← authGMWEnvMHIn i (.openLin (mpGMWLinAnd κ 2 i))
      f r) P := by
  have hw2 : 2 < cap κ := by omega
  have hne : p ≠ 0 := hp.1
  refine runs_mhCommit hwf hi (mpGMWMultiSlot_lt hw2 trivial) (hmC 0) fun _ hwf1 => ?_
  refine runs_mhCommit hwf1 hi (mpGMWMultiSlot_lt hw2 trivial) (by simp [hne, hmC]) fun _ hwf2 => ?_
  refine runs_pairCommit e hwf2 hi hidx (mpGMWPairSlot_lt hw2 trivial) (by simp [hC])
    fun _ hwf3 => ?_
  refine runs_pairOpen e false hwf3 hi hidx
    (by simp [HComState.allCommitted, mpGMWPairLinCross, hA, hB])
    (by simp [xorBits, mpGMWPairLinCross, hA, hB]) fun _ hwf4 => ?_
  refine runs_mhCommit hwf4 hi (mpGMWMultiSlot_lt hw2 trivial) (by simp [hmS]) fun _ hwf5 => ?_
  refine runs_pairCommit e hwf5 hi hidx (mpGMWPairSlot_lt hw2 trivial) (by simp [hS])
    fun _ hwf6 => ?_
  have hcr : mpGMWMultiSlot 3 κ 2 (.cross 0) ≠ mpGMWMultiSlot 3 κ 2 (.cross p) :=
    mpGMWMultiSlot_ne_of trivial trivial (.inr fun h => hne.symm (AuthGMWMultiSlot.cross.inj h))
  refine runs_mhOpen false hwf6 hi
    (by simp [MultiHComBank.allCommitted, hlin, hmL, hcr])
    (by cases b <;> simp [xorBits, hlin, hmL, hcr]) fun r hwf7 => ?_
  have heq : ∀ {s1 s2 : AuthGMWSubState 3 cap κ C12}, s1 = s2 → AuthGMWSubWF cap κ C12 s1 →
      (AuthGMWSubWF cap κ C12 s2 → AuthGMWRunsUnit cap κ C12 st s2 (f r) P) →
      AuthGMWRunsUnit cap κ C12 st s1 (f r) P := fun h hw hfn => h ▸ hfn (h ▸ hw)
  refine heq ?_ hwf7 (hk r)
  funext j
  refine Fin.cases ?_ (fun e' => ?_) j
  · simp only [authGMWUpdSub0_zero, authGMWUpdSubPair_zero, mhUpdBank, Function.update_self,
      Function.update_idem]
    refine congrArg MultiHComState.mk (funext fun k => ?_)
    by_cases hk : k = i <;> simp [hk]
  · rcases eq_or_ne e' e with rfl | he
    · simp only [authGMWUpdSub0_succ, authGMWUpdSubPair_self, hmUpdBank, Function.update_self,
        Function.update_idem]
      refine congrArg (fun b => HComMulState.mk _ ⟨⟨b⟩, _⟩ _) (funext fun k => ?_)
      by_cases hk : k = 1 <;> simp [hk]
    · simp [he]

private theorem runs_envW2b {cap : ℕ → ℕ} {κ : ℕ} (hcap : 3 ≤ cap κ) (a b : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hinv : W2tInv cap κ a b st sub) :
    AuthGMWRunsUnit cap κ C12 st sub (envW2b κ) (W2Pre cap κ a b fun _ _ => False) := by
  have hm1 := hinv.mh12 1 (by decide)
  have hm2 := hinv.mh12 2 (by decide)
  obtain ⟨h1f, h1L, h1A, h1B, h1C, h1S, h1And⟩ := hinv.pair authGMWE01 (by simp)
  obtain ⟨h2f, h2L, h2A, h2B, h2C, h2S, h2And⟩ := hinv.pair authGMWE02 (by simp)
  unfold envW2b
  refine runs_corruptW2Cheat hcap 1 2 authGMWE01 true one_mem_C12 pairIndex_e01_1 (by decide)
    (by simp [mpGMWLinAnd, List.finRange_succ, List.finRange_zero])
    hinv.wf hm1.1 hm1.2.1 hm1.2.2 h1A h1B h1C h1S fun _ hwf7 => ?_
  refine runs_corruptW2Cheat hcap 2 1 authGMWE02 false two_mem_C12 pairIndex_e02_2 (by decide)
    (by simp [mpGMWLinAnd, List.finRange_succ, List.finRange_zero])
    hwf7 (by simp [hm2.1]) (by simp [hm2.2.1]) (fun q => by simp [hm2.2.2])
    (by simp [h2A]) (by simp [h2B]) (by simp [h2C]) (by simp [h2S]) fun _ hwf14 => ?_
  refine AuthGMWRunsUnit.pure ⟨hwf14, hinv.party, fun _ _ _ h _ => h.elim,
    fun sk hsk _ => hinv.sv sk hsk, fun sk h0 h1 _ => hinv.pub sk h0 h1,
    ⟨fun i t ht => by fin_cases i <;> simp [ht, hinv.fresh.mhSac],
     fun i t r ht hr => by fin_cases i <;> simp [ht, hr, hinv.fresh.mhMask],
     fun e he role t ht => by
       rcases (by simpa [E2] using he : e = authGMWE01 ∨ e = authGMWE02) with rfl | rfl <;>
         fin_cases role <;> simp [ht, hinv.fresh.pSac],
     fun e he t r ht hr => by
       rcases (by simpa [E2] using he : e = authGMWE01 ∨ e = authGMWE02) with rfl | rfl <;>
         simp [ht, hr, hinv.fresh.pMask],
     fun e he t ht => by
       rcases (by simpa [E2] using he : e = authGMWE01 ∨ e = authGMWE02) with rfl | rfl <;>
         simp [ht, hinv.fresh.pMul]⟩,
    fun s k r _ hk hr => by rcases hk with rfl | rfl | rfl <;> fin_cases s <;>
      simp [hr, hinv.fresh.mhMask],
    fun s hs k r _ hk hr => by
      rcases fin3_ne0 hs with rfl | rfl
      · rw [findPair_eq_edge3, edge3_10, pairRoleOf_10]
        rcases hk with rfl | rfl | rfl <;> simp [hr, hinv.fresh.pMask]
      · rw [findPair_eq_edge3, edge3_20, pairRoleOf_20]
        rcases hk with rfl | rfl | rfl <;> simp [hr, hinv.fresh.pMask],
    by simp [hinv.mhSh0, hinv.mhSh1, hinv.mh0],
    fun s hs => by rcases fin3_ne0 hs with rfl | rfl <;> simp [hm1, hm2], by simp,
    E2_cases (by simp [h1f, h1L, h1And]) (by simp [h2f, h2L, h2And]), by simp [hinv.pSh1]⟩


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
  have hp0 := congrFun hp' 0
  simp only [Function.update_self] at hp0
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := hinv.mhSh
  have hmb (i : Fin 3) (w : ℕ) (sl : AuthGMWMultiSlot 3) (hsl : sl.inBounds κ)
      (hne : ∀ v k' r, sl ≠ .mask v k' r) :=
    hfr.mhBits i (mpGMWMultiSlot 3 κ w sl) fun r hr h =>
      hne 0 k r (mpGMWMultiSlot_inj (s₂ := .mask 0 k r) hsl ⟨hkB, hr⟩ h).2
  have hpb (e : Fin (pairCount 3)) (role : Fin 2) (w : ℕ) (sl : AuthGMWPairSlot)
      (hsl : sl.inBounds κ) (hne : ∀ k' r, sl ≠ .mask k' r) :=
    hfr.pairBits e role (mpGMWPairSlot κ w sl) fun r hr h =>
      hne k r (mpGMWPairSlot_inj (s₂ := .mask k r) hsl ⟨hkB, hr⟩ h).2
  let hlin (j : Fin 3) := hfr.mhOpened j (mpGMWLinAnd κ 2 j) false fun r _ ch =>
    mpGMWLinAnd_ne_of_length (mpGMWSyncCheckIds_length_ne_four κ 2 r 0 k ch)
  refine ⟨hfr.wf,
    hp0.symm ▸ ⟨hinv.party.ab, hinv.party.rdy2, hinv.party.cmd2, hinv.party.st2, hinv.party.shc2,
      hinv.party.sh0, hinv.party.sh1, hinv.party.sh2, hinv.party.sac⟩,
    fun s' k' r hD hr => by
      rw [hp0]
      grind [hinv.svDone],
    fun sk hw hnot => by
      rw [hp0]
      grind [hinv.svTodo],
    fun sk h0 h1 hnot => by grind [hinv.pub], hinv.fresh.of_sync hfr hkB hkS,
    fun s' k' r hnot hk' hr => by
      have hk'B : k'.inBounds κ := by rcases hk' with rfl | rfl | rfl <;> trivial
      rcases eq_or_ne s' s with rfl | hss
      · rw [hfr.mhBitsOther _ fun r' hr' h => hnot (.inr ⟨rfl, (AuthGMWMultiSlot.mask.inj
          (mpGMWMultiSlot_inj (s₁ := .mask 0 k' r) (s₂ := .mask 0 k r')
            ⟨hk'B, hr⟩ ⟨hkB, hr'⟩ h).2).2.1⟩)]
        exact hinv.mhMask s' k' r (fun h => hnot (.inl h)) hk' hr
      · rw [hfr.otherMHBank s' hss]
        exact hinv.mhMask s' k' r (fun h => hnot (.inl h)) hk' hr,
    fun s' hs' k' r hnot hk' hr => by
      have hk'B : k'.inBounds κ := by rcases hk' with rfl | rfl | rfl <;> trivial
      rcases eq_or_ne s' s with rfl | hss
      · rw [hfr.pairBitsOther _ fun r' hr' h => hnot (.inr ⟨rfl, (AuthGMWPairSlot.mask.inj
          (mpGMWPairSlot_inj (s₁ := .mask k' r) (s₂ := .mask k r') ⟨hk'B, hr⟩ ⟨hkB, hr'⟩ h).2).1⟩)]
        exact hinv.pMask s' hs k' r (fun h => hnot (.inl h)) hk' hr
      · rw [hfr.sess (findPair_ne_of_ne hs hs' hss)]
        exact hinv.pMask s' hs' k' r (fun h => hnot (.inl h)) hk' hr,
    ⟨(hmb 0 0 .share trivial (by simp)).trans m1, (hmb 1 0 .share trivial (by simp)).trans m2,
      (hmb 2 0 .share trivial (by simp)).trans m3, (hmb 0 1 .share trivial (by simp)).trans m4,
      (hmb 1 1 .share trivial (by simp)).trans m5, (hmb 2 1 .share trivial (by simp)).trans m6,
      (hmb 0 2 .share trivial (by simp)).trans m7, (hmb 1 2 .share trivial (by simp)).trans m8,
      (hmb 2 2 .share trivial (by simp)).trans m9⟩,
    fun s' hs' => ⟨(hmb s' 2 .locAnd trivial (by simp)).trans (hinv.mhData s' hs').1,
      (hmb s' 2 (.cross 0) trivial (by simp)).trans (hinv.mhData s' hs').2⟩,
    ⟨hlin 1 hinv.mhLin.1, hlin 2 hinv.mhLin.2⟩,
    fun e he => ⟨(hpb e 0 1 .share trivial (by simp)).trans (hinv.pair e he).1,
      (hpb e 1 2 .locAnd trivial (by simp)).trans (hinv.pair e he).2.1,
      (hpb e 1 2 .cross trivial (by simp)).trans (hinv.pair e he).2.2.1,
      hfr.pairOpened e 1 _ _ (fun r _ ch => mpGMWPairLinCross_ne_pairCheck κ 2 r k ch)
        (hinv.pair e he).2.2.2.1, (hfr.ands e).symm ▸ (hinv.pair e he).2.2.2.2⟩,
    ⟨(hpb _ 1 1 .share trivial (by simp)).trans hinv.pSh.1,
      (hpb _ 1 1 .share trivial (by simp)).trans hinv.pSh.2.1,
      (hpb _ 1 2 .share trivial (by simp)).trans hinv.pSh.2.2.1,
      (hpb _ 1 2 .share trivial (by simp)).trans hinv.pSh.2.2.2⟩⟩

private theorem runs_w2sync {cap : ℕ → ℕ} {κ : ℕ} (hcap : 3 ≤ cap κ) {a b : Bool}
    {D : Fin 3 → AuthGMWSyncKind → Prop} (s : Fin 3) (hs : s ≠ 0) (k : AuthGMWSyncKind)
    (hk : W2Kind k) (bit : Bool) (hnd : ¬D s k) {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ C12} (hinv : W2Pre cap κ a b D st sub)
    (hbM : ((sub 0).bank s).bits (mpGMWMultiSlot 3 κ 2 (k.multiSlot 0)) = some bit)
    (hbP : ((sub (edge3 s 0).succ).hcomAnd.hcom.bank (pairRoleOf s 0)).bits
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
    (fun _ _ => hinv.svTodo _ rfl (by simp [hnd])) hbM
    (by
      rw [findPair_eq_edge3]
      exact hbP)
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
    hinv.mhSh.2.2.2.2.2.2.2.1 hinv.pSh.2.2.1 fun _ _ h1 => ?_
  refine runs_w2sync hcap 2 (by decide) .share (.inl rfl) false (by simp) h1
    h1.mhSh.2.2.2.2.2.2.2.2 h1.pSh.2.2.2 fun _ _ h2 => ?_
  refine runs_w2sync hcap 1 (by decide) .locAnd (.inr (.inl rfl)) false (by simp) h2
    (h2.mhData 1 (by decide)).1 (h2.pair _ (by simp)).2.1 fun _ _ h3 => ?_
  refine runs_w2sync hcap 2 (by decide) .locAnd (.inr (.inl rfl)) false (by simp) h3
    (h3.mhData 2 (by decide)).1 (h3.pair _ (by simp)).2.1 fun _ _ h4 => ?_
  refine runs_w2sync hcap 1 (by decide) .cross (.inr (.inr rfl)) false (by simp) h4
    (h4.mhData 1 (by decide)).2 (h4.pair _ (by simp)).2.2.1 fun _ _ h5 => ?_
  refine runs_w2sync hcap 2 (by decide) .cross (.inr (.inr rfl)) false (by simp) h5
    (h5.mhData 2 (by decide)).2 (h5.pair _ (by simp)).2.2.1 fun _ _ h6 => ?_
  refine AuthGMWRunsUnit.pure ⟨_, fun s hs k hk => ?_, fun _ _ => by simp, h6⟩
  rcases fin3_ne0 hs with rfl | rfl <;> rcases hk with rfl | rfl | rfl <;> simp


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
    ⟨by simp [hinv.mhLin], by simp⟩,
    fun i t _ ht => by fin_cases i <;> simp [ht, hinv.fresh.mhSac],
    fun s _ t _ ht r hr => by fin_cases s <;> simp [ht, hr, hinv.fresh.mhMask],
    ⟨by simp [p1f], by simp [hinv.pSh], by simp, by simp [p1O], by simp⟩,
    ⟨by simp [p2f], by simp [hinv.pSh], by simp, by simp [p2O], by simp⟩,
    fun e he t _ ht => by
      rcases (by simpa [E2] using he : e = authGMWE01 ∨ e = authGMWE02) with rfl | rfl <;>
        exact ⟨fun r => by fin_cases r <;> simp [ht, hinv.fresh.pSac],
          fun r hr => by simp [ht, hr, hinv.fresh.pMask],
          by simp [ht, hinv.fresh.pMul], by simp [ht, hinv.fresh.pMul]⟩⟩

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
