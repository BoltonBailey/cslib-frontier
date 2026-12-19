/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinkableRingSig.Anonymity.Defs
public import CslibFrontier.Crypto.Computational.LinkableRingSig.Anonymity.Internal.Sim
import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.IdealSign
import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.IdealSignCache
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop

/-!
# Real-to-ideal statistical transition for word-level LSAG signer anonymity

This internal module proves the real-to-ideal advantage bound (`advantage_lsagAnonGame_ideal_split`)
between the real word-level LSAG signer anonymity game `lsagAnonGame` and the keyless idealized
game `lsagAnonIdealGame` across four hybrid hops: replacing setup tag-base and key generation with
uniform exponents, replacing Phase 2 signing queries with `lsagRestrictedIdealROHandler`, replacing
the challenge signature with `lsagSignIdeal`, and replacing Phase 1 signing queries with
`lsagIdealROHandler`.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_lsagAnonGame_ideal_split`:
  real-to-ideal advantage bound decomposed into dyadic `2 ^ (-n)` and inverse-order terms.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM OracleComp
open scoped ENNReal NNReal Cslib.Probability.PMF

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

private noncomputable def lsagAnonRealTail (n : ℕ) (d : F.Desc) (m : ℕ)
    (hWord : List Bool) (keyPairs : List (List Bool × List Bool))
    (adv : WordLSAGAnonAdversary F) (bit : Bool)
    (h2 : (List Bool → Bool) → Bool × List Bool → StateT LSAGOracleState PMF (List Bool))
    (res1 : (WordLSAGAnonChallenge × List Bool) × LSAGOracleState) : Game :=
  let (out1, st1) := res1
  let (chal, _) := out1
  if F.lsagAnonChallengeValid d hWord (keyPairs.map Prod.fst) st1 chal then
    let idx := if bit then chal.idx1 else chal.idx0
    match keyPairs.find? (fun p => p.1 == chal.ring.getD idx []) with
    | some (_, skWord) =>
      F.lsagAnonRunTail adv n h2 res1 (ProbOracleComp.runWith
        (fun (q : Bool × List Bool) s => lsagHashStep m q.2 s)
        (F.lsagSignWord n d m hWord chal.ring chal.msg idx skWord) st1.table)
    | none => PMF.pure false
  else PMF.pure false

private theorem lsagSignIdeal_congr_lookup {α : Type} (d : F.Desc) (m : ℕ)
    (hWord keyImage : List Bool) (ring : List (List Bool)) (msg : List Bool)
    {t₁ t₂ : List (List Bool × List Bool)}
    (htbl : (fun y => t₁.lookup y) = fun y => t₂.lookup y)
    (cont : WordLSAGSig × List (List Bool × List Bool) → PMF α)
    (hinv : ∀ sig a b, (fun y => a.lookup y) = (fun y => b.lookup y) →
      cont (sig, a) = cont (sig, b)) :
    (F.lsagSignIdeal d m hWord keyImage ring msg t₁).bind cont =
      (F.lsagSignIdeal d m hWord keyImage ring msg t₂).bind cont := by
  simp only [lsagSignIdeal, lsagSignIdealWithCoins, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ => ?_))
  refine hinv _ _ _ (funext fun y => ?_)
  simp only [lookup_lsagInsertFreshTable, htbl]

private theorem exists_lsagAnonGuessBounds (setup : ℕ → PMF F.Desc) {chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    {outLen1 : ℕ → ℕ} (hout1 : PolynomiallyBounded outLen1)
    {adv : WordLSAGAnonAdversary F} (hPPT : adv.IsPPT) :
    ∃ Q2 rm2 : ℕ → ℕ, PolynomiallyBounded Q2 ∧ PolynomiallyBounded rm2 ∧
      ∀ n, ∀ d ∈ (setup n).support,
        ∀ (beta s : ZMod (F.order d)) (chal : WordLSAGAnonChallenge) (idx : ℕ)
          (stWord : List Bool) (tbl : List (List Bool × List Bool))
          (sigRes : WordLSAGSig × List (List Bool × List Bool)),
        (encProd encWordLSAGAnonChallenge encBits (chal, stWord)).length ≤ outLen1 n →
        (idx = chal.idx0 ∨ idx = chal.idx1) →
        sigRes ∈ (ProbOracleComp.runWith
          (fun (q : Bool × List Bool) t => lsagHashStep (chalBits n) q.2 t)
          (F.lsagSignWord n d (chalBits n) (F.encode d (beta • F.generator d))
            chal.ring chal.msg idx s.val.bits) tbl).support →
        F.LSAGAnonGuessBounds adv n (Q2 n) (rm2 n) stWord sigRes.1 := by
  have ⟨cd, kd, hd⟩ := hdesc
  obtain ⟨elemB, ordB, heB, hoB, helem, hord⟩ :=
    F.exists_setupEncodeBounds setup hdesc
  have hcb := hchal.polynomiallyBounded
  obtain ⟨cS, dS, hsOut⟩ := F.isOraclePPTOn_lsagSignWord.length_le
  let signInB : ℕ → ℕ := fun n =>
    16 * (n + cd * (n + 1) ^ kd + chalBits n + elemB n + outLen1 n + ordB n + 4)
  let sigLenB : ℕ → ℕ := fun n => cS * (signInB n + 1) ^ dS
  have hsigP : PolynomiallyBounded sigLenB := by
    dsimp [sigLenB, signInB]
    fun_prop
  obtain ⟨Q2, rm2, hQ2, hrm2, hGuess⟩ := F.exists_guessBounds_of_sigLen hout1 hsigP hPPT
  refine ⟨Q2, rm2, hQ2, hrm2, fun n d hdn beta s chal idx stWord tbl sigRes hc hidx hmem => ?_⟩
  obtain ⟨_, hrl, hml, hi0, hi1, hstl⟩ := lsagAnonChallenge_lens hc
  have hidx_le : idx ≤ outLen1 n := by rcases hidx with rfl | rfl <;> assumption
  have hin : (encWordLSAGSignInput F ⟨n, d, chalBits n, F.encode d (beta • F.generator d),
      chal.ring, chal.msg, idx, s.val.bits⟩).length ≤ signInB n := by
    have hd_le := hd n d hdn
    have hw_le := helem n d hdn (beta • F.generator d)
    have hsk_le := hord n d hdn s
    dsimp [signInB]
    enc_len [encWordLSAGSignInput_apply]
  have hsig_le : (encWordLSAGSig sigRes.1).length ≤ sigLenB n :=
    (hsOut ⟨n, d, chalBits n, F.encode d (beta • F.generator d),
      chal.ring, chal.msg, idx, s.val.bits⟩ _ _ tbl sigRes.2 sigRes.1 hmem).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hin 1) _))
  exact hGuess n stWord sigRes.1 hstl hsig_le

private theorem lsagAnonPhase1_res_bounds {n Q1 rm1 out1 : ℕ} {d : F.Desc}
    {ringSize chalBits : ℕ → ℕ} (beta : ZMod (F.order d))
    (sks : Fin (ringSize n) → ZMod (F.order d)) (adv : WordLSAGAnonAdversary F)
    (hP1 : F.LSAGAnonPhase1Bounds adv n d (F.encode d (beta • F.generator d))
      (List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)) Q1 rm1 out1)
    {res1 : (WordLSAGAnonChallenge × List Bool) × LSAGOracleState}
    (hres1 : res1 ∈ (ProbOracleComp.runWith
      (F.lsagWordROHandler n d (chalBits n) (F.encode d (beta • F.generator d))
        (List.ofFn fun i : Fin (ringSize n) =>
          (F.encode d (sks i • F.generator d), (sks i).val.bits)))
      (adv.choose (n, ⟨d, F.encode d (beta • F.generator d),
        List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)⟩)) {}).support) :
    res1.2.table.length ≤ Q1 * max 1 rm1 ∧ res1.1.1.ring.length ≤ out1 := by
  obtain ⟨hQ1, hRm1, hChoose⟩ := hP1
  have hres1' : res1 ∈ (ProbOracleComp.runWith
      (F.lsagRestrictedWordROHandler n d (chalBits n) (F.encode d (beta • F.generator d))
        (List.ofFn fun i : Fin (ringSize n) =>
          (F.encode d (sks i • F.generator d), (sks i).val.bits)) (fun _ => false))
      (adv.choose (n, ⟨d, F.encode d (beta • F.generator d),
        List.ofFn fun i : Fin (ringSize n) =>
          F.encode d (sks i • F.generator d)⟩)) {}).support := by
    simpa only [F.lsagRestrictedWordROHandler_false] using hres1
  have htbl1 : res1.2.table.length ≤ Q1 * max 1 rm1 := by
    simpa using F.table_length_runWith_lsagRestrictedWordROHandler_le hQ1 hRm1 hres1'
  exact ⟨htbl1, (lsagAnonChallenge_lens (hChoose LSAGOracleState _ {} res1 hres1)).1⟩

private theorem lsagAnonPhase2_closeTo_ideal {n : ℕ} {d : F.Desc} {ringSize chalBits : ℕ → ℕ}
    (Q1 rm1 out1 Q2 rm2 : ℕ) (beta : ZMod (F.order d))
    (sks : Fin (ringSize n) → ZMod (F.order d)) (adv : WordLSAGAnonAdversary F) (bit : Bool)
    (hP1 : F.LSAGAnonPhase1Bounds adv n d (F.encode d (beta • F.generator d))
      (List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)) Q1 rm1 out1)
    (hGuess : ∀ (s : ZMod (F.order d)) (chal : WordLSAGAnonChallenge) (idx : ℕ)
      (stWord : List Bool) (tbl : List (List Bool × List Bool))
      (sigRes : WordLSAGSig × List (List Bool × List Bool)),
      (encProd encWordLSAGAnonChallenge encBits (chal, stWord)).length ≤ out1 →
      (idx = chal.idx0 ∨ idx = chal.idx1) →
      sigRes ∈ (ProbOracleComp.runWith
        (fun (q : Bool × List Bool) t => lsagHashStep (chalBits n) q.2 t)
        (F.lsagSignWord n d (chalBits n) (F.encode d (beta • F.generator d))
          chal.ring chal.msg idx s.val.bits) tbl).support →
      F.LSAGAnonGuessBounds adv n Q2 rm2 stWord sigRes.1) :
    let hWord := F.encode d (beta • F.generator d)
    let keyPairs := List.ofFn fun i : Fin (ringSize n) =>
      (F.encode d (sks i • F.generator d), (sks i).val.bits)
    let pkList := keyPairs.map Prod.fst
    let err2 : ℝ≥0 := ((Q2 : ℕ) : ℝ≥0) * ((((rm2 + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
      ((rm2 * (Q1 * max 1 rm1 + max 1 out1 + Q2 * max 1 rm2 + rm2) : ℕ) : ℝ≥0) / F.order d)
    CloseTo
      ((ProbOracleComp.runWith (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
          (adv.choose (n, ⟨d, hWord, pkList⟩)) {}).bind
        (F.lsagAnonRealTail n d (chalBits n) hWord keyPairs adv bit
          (F.lsagRestrictedWordROHandler n d (chalBits n) hWord keyPairs)))
      ((ProbOracleComp.runWith (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
          (adv.choose (n, ⟨d, hWord, pkList⟩)) {}).bind
        (F.lsagAnonRealTail n d (chalBits n) hWord keyPairs adv bit
          (F.lsagRestrictedIdealROHandler d (chalBits n) hWord pkList beta)))
      (err2 : ℝ≥0∞) := by
  intro hWord keyPairs pkList err2
  have hpkEq : pkList =
      List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d) := by
    simp only [pkList, keyPairs, List.map_ofFn]
    rfl
  refine CloseTo.bind_right _ fun res1 hres1 => ?_
  dsimp only [lsagAnonRealTail, lsagAnonRunTail]
  rw [show keyPairs.map Prod.fst = pkList from rfl]
  by_cases hval : F.lsagAnonChallengeValid d hWord pkList res1.2 res1.1.1
  · simp only [hval, ↓reduceIte]
    have hres1' := hpkEq ▸ hres1
    obtain ⟨htbl1, hring_le⟩ := F.lsagAnonPhase1_res_bounds beta sks adv hP1 hres1'
    cases hfind : keyPairs.find? fun p =>
        p.1 == res1.1.1.ring.getD (if bit then res1.1.1.idx1 else res1.1.1.idx0) [] with
    | none => exact (CloseTo.refl _).mono zero_le
    | some p =>
      rcases p with ⟨pk', skWord⟩
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp (List.mem_of_find?_eq_some hfind)
      rcases Prod.mk.inj hj with ⟨_, rfl⟩
      refine CloseTo.bind_right _ fun sigRes hsig => ?_
      have htbl2 : sigRes.2.length ≤ Q1 * max 1 rm1 + max 1 out1 :=
        (F.table_length_runWith_lsagSignWord_le hsig).trans
          (Nat.add_le_add htbl1 (max_le_max_left 1 hring_le))
      have hidx : (if bit then res1.1.1.idx1 else res1.1.1.idx0) = res1.1.1.idx0 ∨
          (if bit then res1.1.1.idx1 else res1.1.1.idx0) = res1.1.1.idx1 := by
        cases bit <;> simp
      obtain ⟨hq2, hrm2⟩ := hGuess (sks j) res1.1.1 _ res1.1.2 res1.2.table sigRes
        (hP1.2.2 LSAGOracleState _ {} res1 hres1') hidx hsig
      have hc := F.closeTo_bind_lsagRestrictedWordROHandler_ideal (n := n) (m := chalBits n)
        d beta sks (fun k => k == res1.1.1.ring.getD res1.1.1.idx0 [] ||
          k == res1.1.1.ring.getD res1.1.1.idx1 [])
        (adv.guess (n, res1.1.2, sigRes.1)) hq2 hrm2 { res1.2 with table := sigRes.2 } htbl2
        (fun p => PMF.pure p.1) (fun _ _ _ _ _ _ => rfl)
      dsimp only at hc
      simpa only [← hpkEq] using hc.mono (by
        dsimp only [err2]
        gcongr)
  · simp only [hval, Bool.false_eq_true, ↓reduceIte]
    exact (CloseTo.refl _).mono zero_le

private theorem lsagAnonChallenge_closeTo_ideal {n : ℕ} {d : F.Desc} {ringSize chalBits : ℕ → ℕ}
    (Q1 rm1 out1 : ℕ) (beta : ZMod (F.order d))
    (sks : Fin (ringSize n) → ZMod (F.order d)) (adv : WordLSAGAnonAdversary F) (bit : Bool)
    (hP1 : F.LSAGAnonPhase1Bounds adv n d (F.encode d (beta • F.generator d))
      (List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)) Q1 rm1 out1) :
    let hWord := F.encode d (beta • F.generator d)
    let keyPairs := List.ofFn fun i : Fin (ringSize n) =>
      (F.encode d (sks i • F.generator d), (sks i).val.bits)
    let pkList := keyPairs.map Prod.fst
    let errC : ℝ≥0 := ((out1 + 1 : ℕ) : ℝ≥0) / 2 ^ n +
      ((out1 * (Q1 * max 1 rm1 + out1) : ℕ) : ℝ≥0) / F.order d
    CloseTo
      ((ProbOracleComp.runWith (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
          (adv.choose (n, ⟨d, hWord, pkList⟩)) {}).bind
        (F.lsagAnonRealTail n d (chalBits n) hWord keyPairs adv bit
          (F.lsagRestrictedIdealROHandler d (chalBits n) hWord pkList beta)))
      ((ProbOracleComp.runWith (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
          (adv.choose (n, ⟨d, hWord, pkList⟩)) {}).bind
        (F.lsagAnonIdealTail n d (chalBits n) hWord pkList beta adv bit))
      (errC : ℝ≥0∞) := by
  intro hWord keyPairs pkList errC
  have hpkEq : pkList =
      List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d) := by
    simp only [pkList, keyPairs, List.map_ofFn]
    rfl
  refine CloseTo.bind_right _ fun res1 hres1 => ?_
  dsimp only [lsagAnonRealTail, lsagAnonIdealTail, lsagAnonRunTail]
  rw [show keyPairs.map Prod.fst = pkList from rfl]
  by_cases hval : F.lsagAnonChallengeValid d hWord pkList res1.2 res1.1.1
  · simp only [hval, ↓reduceIte]
    obtain ⟨htbl1, hring_le⟩ := F.lsagAnonPhase1_res_bounds beta sks adv hP1 (hpkEq ▸ hres1)
    have hval' := hval
    simp only [lsagAnonChallengeValid, Bool.and_eq_true, Bool.not_eq_true'] at hval'
    have hpreIdx : F.lsagSignPrecheck d hWord res1.1.1.ring
        (if bit then res1.1.1.idx1 else res1.1.1.idx0) = true := by
      cases bit <;> simp_all
    have hpkCont : pkList.contains
        (res1.1.1.ring.getD (if bit then res1.1.1.idx1 else res1.1.1.idx0) []) = true := by
      cases bit <;> simp_all
    obtain ⟨⟨pk', skWord⟩, hmem, hfind, hpkEq'⟩ :=
      List.find?_of_mem_map (List.contains_iff_mem.mp hpkCont)
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hmem
    rcases Prod.mk.inj hj with ⟨rfl, rfl⟩
    rw [hfind]
    have hpre' := hpreIdx
    simp only [lsagSignPrecheck, Bool.and_eq_true, decide_eq_true_eq] at hpre'
    let π : Fin res1.1.1.ring.length := ⟨_, hpre'.1.2⟩
    have hc := closeTo_bind_lsagSignWord_lsagSignIdeal F (n := n) (m := chalBits n)
      (beta • F.generator d) (sks j) res1.1.1.ring res1.1.1.msg π hpkEq'.symm hpreIdx res1.2.table
      (fun sig table => (ProbOracleComp.runWith
        (F.lsagRestrictedIdealROHandler d (chalBits n) hWord pkList beta
          (fun k => k == res1.1.1.ring.getD res1.1.1.idx0 [] ||
            k == res1.1.1.ring.getD res1.1.1.idx1 []))
        (adv.guess (n, res1.1.2, sig)) { res1.2 with table := table }).bind
        fun p => PMF.pure p.1)
      (fun sig t₁ t₂ hlk => by
        have hmap := F.runWith_lsagRestrictedIdealROHandler_congr_state d (chalBits n) hWord
          pkList beta
          (fun k => k == res1.1.1.ring.getD res1.1.1.idx0 [] ||
            k == res1.1.1.ring.getD res1.1.1.idx1 [])
          (adv.guess (n, res1.1.2, sig))
          (s₁ := { res1.2 with table := t₁ }) (s₂ := { res1.2 with table := t₂ }) hlk rfl rfl
        simpa only [← PMF.bind_pure_comp, Function.comp_def] using hmap)
    have hki : F.encode d (sks j • (beta • F.generator d)) =
        F.smul (d, beta.val, res1.1.1.ring.getD
          (if bit then res1.1.1.idx1 else res1.1.1.idx0) []) := by
      rw [← hpkEq', F.smul_encode, ZMod.natCast_zmod_val, smul_smul, mul_comm, ← smul_smul]
    rw [hki] at hc
    simpa only [PMF.bind_bind] using hc.mono (by
      dsimp only [errC]
      gcongr)
  · simp only [hval, Bool.false_eq_true, ↓reduceIte]
    exact (CloseTo.refl _).mono zero_le

private theorem lsagAnonPhase1_closeTo_ideal {n : ℕ} {d : F.Desc} {ringSize chalBits : ℕ → ℕ}
    (Q1 rm1 out1 : ℕ) (beta : ZMod (F.order d))
    (sks : Fin (ringSize n) → ZMod (F.order d)) (adv : WordLSAGAnonAdversary F) (bit : Bool)
    (hP1 : F.LSAGAnonPhase1Bounds adv n d (F.encode d (beta • F.generator d))
      (List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)) Q1 rm1 out1) :
    let hWord := F.encode d (beta • F.generator d)
    let keyPairs := List.ofFn fun i : Fin (ringSize n) =>
      (F.encode d (sks i • F.generator d), (sks i).val.bits)
    let pkList := keyPairs.map Prod.fst
    let err1 : ℝ≥0 := ((Q1 : ℕ) : ℝ≥0) * ((((rm1 + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
      ((rm1 * (Q1 * max 1 rm1 + rm1) : ℕ) : ℝ≥0) / F.order d)
    CloseTo
      ((ProbOracleComp.runWith (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
          (adv.choose (n, ⟨d, hWord, pkList⟩)) {}).bind
        (F.lsagAnonIdealTail n d (chalBits n) hWord pkList beta adv bit))
      (F.lsagAnonIdealInner chalBits adv bit n d beta pkList) (err1 : ℝ≥0∞) := by
  intro hWord keyPairs pkList err1
  have hpkEq : pkList =
      List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d) := by
    simp only [pkList, keyPairs, List.map_ofFn]
    rfl
  obtain ⟨hQ1, hRm1, _⟩ := hpkEq ▸ hP1
  have hinv : ∀ a s₁ s₂, (fun y => s₁.table.lookup y) = (fun y => s₂.table.lookup y) →
      s₁.signedPairs = s₂.signedPairs → s₁.signedHonestKeys = s₂.signedHonestKeys →
      F.lsagAnonIdealTail n d (chalBits n) hWord pkList beta adv bit (a, s₁) =
        F.lsagAnonIdealTail n d (chalBits n) hWord pkList beta adv bit (a, s₂) := by
    intro a s₁ s₂ htbl hsp hkeys
    dsimp only [lsagAnonIdealTail, lsagAnonRunTail]
    have hcv : F.lsagAnonChallengeValid d hWord pkList s₁ a.1 =
        F.lsagAnonChallengeValid d hWord pkList s₂ a.1 := by
      simp only [lsagAnonChallengeValid, hkeys]
    rw [hcv]
    by_cases hcv' : F.lsagAnonChallengeValid d hWord pkList s₂ a.1
    · simp only [hcv', ↓reduceIte]
      rw [hsp, hkeys]
      refine F.lsagSignIdeal_congr_lookup d (chalBits n) hWord _ a.1.ring a.1.msg htbl _
        fun sig t₁ t₂ ht => ?_
      have hmap := F.runWith_lsagRestrictedIdealROHandler_congr_state d (chalBits n) hWord
        pkList beta
        (fun k => k == a.1.ring.getD a.1.idx0 [] || k == a.1.ring.getD a.1.idx1 [])
        (adv.guess (n, a.2, sig))
        (s₁ := { s₂ with table := t₁ }) (s₂ := { s₂ with table := t₂ }) ht rfl rfl
      simpa only [← PMF.bind_pure_comp, Function.comp_def] using hmap
    · simp only [hcv', Bool.false_eq_true, ↓reduceIte]
  have hc := F.closeTo_bind_lsagRestrictedWordROHandler_ideal (n := n) (m := chalBits n) (b := 0)
    d beta sks (fun _ => false) (adv.choose (n, ⟨d, hWord, pkList⟩)) hQ1 hRm1 {} (by simp)
    (F.lsagAnonIdealTail n d (chalBits n) hWord pkList beta adv bit) hinv
  simpa only [← hpkEq, F.lsagRestrictedWordROHandler_false, F.lsagRestrictedIdealROHandler_false,
    lsagAnonIdealInner, err1, zero_add] using hc

private theorem lsagAnonInner_closeTo_ideal {n : ℕ} {d : F.Desc} {ringSize chalBits : ℕ → ℕ}
    (Q1 rm1 out1 Q2 rm2 : ℕ) (beta : ZMod (F.order d))
    (sks : Fin (ringSize n) → ZMod (F.order d)) (adv : WordLSAGAnonAdversary F) (bit : Bool)
    (hP1 : F.LSAGAnonPhase1Bounds adv n d (F.encode d (beta • F.generator d))
      (List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)) Q1 rm1 out1)
    (hGuess : ∀ (s : ZMod (F.order d)) (chal : WordLSAGAnonChallenge) (idx : ℕ)
      (stWord : List Bool) (tbl : List (List Bool × List Bool))
      (sigRes : WordLSAGSig × List (List Bool × List Bool)),
      (encProd encWordLSAGAnonChallenge encBits (chal, stWord)).length ≤ out1 →
      (idx = chal.idx0 ∨ idx = chal.idx1) →
      sigRes ∈ (ProbOracleComp.runWith
        (fun (q : Bool × List Bool) t => lsagHashStep (chalBits n) q.2 t)
        (F.lsagSignWord n d (chalBits n) (F.encode d (beta • F.generator d))
          chal.ring chal.msg idx s.val.bits) tbl).support →
      F.LSAGAnonGuessBounds adv n Q2 rm2 stWord sigRes.1) :
    let hWord := F.encode d (beta • F.generator d)
    let keyPairs := List.ofFn fun i : Fin (ringSize n) =>
      (F.encode d (sks i • F.generator d), (sks i).val.bits)
    let pkList := List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)
    let aIn := Q2 * (rm2 + 1) + (out1 + 1) + Q1 * (rm1 + 1)
    let bOrd := Q2 * (rm2 * (Q1 * max 1 rm1 + max 1 out1 + Q2 * max 1 rm2 + rm2)) +
      out1 * (Q1 * max 1 rm1 + out1) + Q1 * (rm1 * (Q1 * max 1 rm1 + rm1))
    CloseTo
      ((ProbOracleComp.runWith (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
          (adv.choose (n, ⟨d, hWord, keyPairs.map Prod.fst⟩)) {}).bind
        (F.lsagAnonRealTail n d (chalBits n) hWord keyPairs adv bit
          (F.lsagRestrictedWordROHandler n d (chalBits n) hWord keyPairs)))
      (F.lsagAnonIdealInner chalBits adv bit n d beta pkList)
      ((((aIn : ℝ≥0) / 2 ^ n + (bOrd : ℝ≥0) * (F.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) := by
  intro hWord keyPairs pkList aIn bOrd
  have hP2 := F.lsagAnonPhase2_closeTo_ideal Q1 rm1 out1 Q2 rm2 (ringSize := ringSize)
    (chalBits := chalBits) beta sks adv bit hP1 hGuess
  have hCh := F.lsagAnonChallenge_closeTo_ideal Q1 rm1 out1 (ringSize := ringSize)
    (chalBits := chalBits) beta sks adv bit hP1
  have hP1' := F.lsagAnonPhase1_closeTo_ideal Q1 rm1 out1 (ringSize := ringSize)
    (chalBits := chalBits) beta sks adv bit hP1
  dsimp only at hP2 hCh hP1'
  have hpkMap : keyPairs.map Prod.fst = pkList := by
    simp [keyPairs, pkList, List.map_ofFn, Function.comp_def]
  rw [hpkMap] at hP2 hCh hP1' ⊢
  have herr : ((((aIn : ℝ≥0) / 2 ^ n + (bOrd : ℝ≥0) * (F.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞)) =
      (((Q2 : ℕ) : ℝ≥0) * ((((rm2 + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
        ((rm2 * (Q1 * max 1 rm1 + max 1 out1 + Q2 * max 1 rm2 + rm2) : ℕ) : ℝ≥0) / F.order d) :
        ℝ≥0) +
      ((((out1 + 1 : ℕ) : ℝ≥0) / 2 ^ n +
        ((out1 * (Q1 * max 1 rm1 + out1) : ℕ) : ℝ≥0) / F.order d) : ℝ≥0) +
      (((Q1 : ℕ) : ℝ≥0) * ((((rm1 + 1 : ℕ) : ℝ≥0) / 2 ^ n) +
        ((rm1 * (Q1 * max 1 rm1 + rm1) : ℕ) : ℝ≥0) / F.order d) : ℝ≥0) := by
    rw [← ENNReal.coe_add, ← ENNReal.coe_add]
    refine congrArg ENNReal.ofNNReal ?_
    dsimp only [aIn, bOrd]
    simp only [div_eq_mul_inv]
    push_cast
    ring
  rw [herr]
  game_trans using [hP2, hCh, hP1']

/-- Real-to-ideal distinguishing advantage bound between `lsagAnonGame` and `lsagAnonIdealGame`,
decomposed into a `2 ^ (-n)` dyadic term and an expected inverse-order term. -/
theorem advantage_lsagAnonGame_ideal_split (setup : ℕ → PMF F.Desc)
    {ringSize chalBits : ℕ → ℕ} (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    (adv : WordLSAGAnonAdversary F) (hPPT : adv.IsPPT) (bit : Bool) :
    ∃ A B : ℕ → ℕ, PolynomiallyBounded A ∧ PolynomiallyBounded B ∧
      ∀ n, Game.advantage
        (F.lsagAnonGame setup ringSize chalBits adv bit n)
        (F.lsagAnonIdealGame setup ringSize chalBits adv bit n) ≤
        ((A n : ℝ≥0) / 2 ^ n) +
          (B n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  obtain ⟨Q1, rm1, out1, hQ1P, hrm1P, hout1P, hChoose⟩ :=
    F.exists_lsagAnonChooseBounds setup hdesc hring hPPT
  obtain ⟨Q2, rm2, hQ2P, hrm2P, hGuess⟩ :=
    F.exists_lsagAnonGuessBounds setup hchal hdesc hout1P hPPT
  let A_inner : ℕ → ℕ := fun n => Q2 n * (rm2 n + 1) + (out1 n + 1) + Q1 n * (rm1 n + 1)
  let A : ℕ → ℕ := fun n => 1 + ringSize n + A_inner n
  let B : ℕ → ℕ := fun n =>
    Q2 n * (rm2 n * (Q1 n * max 1 (rm1 n) + max 1 (out1 n) + Q2 n * max 1 (rm2 n) + rm2 n)) +
      out1 n * (Q1 n * max 1 (rm1 n) + out1 n) +
      Q1 n * (rm1 n * (Q1 n * max 1 (rm1 n) + rm1 n))
  have hringP := hring.polynomiallyBounded
  refine ⟨A, B, ?_, ?_, fun n => ?_⟩
  · dsimp [A, A_inner]
    fun_prop
  · dsimp [B]
    fun_prop
  let realBody (d : F.Desc) (hWord : List Bool) (keyPairs : List (List Bool × List Bool)) : Game :=
    (ProbOracleComp.runWith (F.lsagWordROHandler n d (chalBits n) hWord keyPairs)
        (adv.choose (n, ⟨d, hWord, keyPairs.map Prod.fst⟩)) {}).bind
      (F.lsagAnonRealTail n d (chalBits n) hWord keyPairs adv bit
        (F.lsagRestrictedWordROHandler n d (chalBits n) hWord keyPairs))
  change Game.advantage ((setup n).bind fun d => (ProbComp.eval (F.lsagTagBaseGen n d)).bind
      fun hWord => (ProbComp.eval (F.lsagKeysGen (ringSize n) n d)).bind (realBody d hWord)) _ ≤ _
  unfold lsagAnonIdealGame
  simp only [PMF.monad_bind_eq_bind]
  refine F.toPrimeOrderGroupFamily.advantage_bind_le_add_mul_expected_inv_order
    (setup n) ((A n : ℝ≥0) / 2 ^ n) (B n) _ _ fun d hdn => ?_
  refine Game.closeTo_iff_advantage_le.mp ?_
  have htag : CloseTo (ProbComp.eval (F.lsagTagBaseGen n d))
      ((PMF.uniformOfFintype (ZMod (F.order d))).map fun beta =>
        F.encode d (beta • F.generator d)) (1 / 2 ^ n : ℝ≥0) := by
    simpa using (F.closeTo_lsagTagBaseGen n d).symm
  have hgen := htag.bind fun hWord _ =>
    (F.closeTo_lsagKeysGen_ideal (ringSize n) n d).symm.bind_left (realBody d hWord)
  simp only [PMF.bind_map, Function.comp_def] at hgen
  refine (hgen.trans (δ := ((((A_inner n : ℝ≥0) / 2 ^ n +
      (B n : ℝ≥0) * (F.order d : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞))) ?_).mono (le_of_eq ?_)
  · peel_binds beta sks
    exact F.lsagAnonInner_closeTo_ideal (Q1 n) (rm1 n) (out1 n) (Q2 n) (rm2 n)
      (ringSize := ringSize) (chalBits := chalBits) beta sks adv bit
      (hChoose n d hdn beta sks)
      fun s chal idx stWord tbl sigRes hc hidx hmem =>
        hGuess n d hdn beta s chal idx stWord tbl sigRes hc hidx hmem
  · rw [← ENNReal.coe_add, ← ENNReal.coe_add]
    congr 1
    dsimp only [A]
    push_cast
    ring

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
