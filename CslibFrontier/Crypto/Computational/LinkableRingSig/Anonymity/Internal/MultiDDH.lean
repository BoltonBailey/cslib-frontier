/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH
public import CslibFrontier.Crypto.Computational.LinkableRingSig.Anonymity.Defs
public import CslibFrontier.Crypto.Computational.LinkableRingSig.Anonymity.Internal.Sim
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Multi-DDH real-world closeness and random-world invariance for LSAG anonymity

This internal module proves the two Multi-DDH reduction bridges for `lsagAnonToMultiDDH`:

1. **Real Multi-DDH advantage (`advantage_multiDDHReal_lsagAnonToMultiDDH_ideal`)**: running
   `lsagAnonToMultiDDH` in `singleSecretMultiDDHRealGame` is statistically close to the idealized
   anonymity game `lsagAnonIdealGame` up to `poly(n) / 2 ^ n`.
2. **Random Multi-DDH invariance (`singleSecretMultiDDHRandom_lsagAnonToMultiDDH_eq`)**: in
   `singleSecretMultiDDHRandomGame`, swapping the independent random key-image exponents at the
   two challenge indices equates the `bit = false` and `bit = true` distributions identically.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_multiDDHReal_lsagAnonToMultiDDH_ideal`:
  distinguishing advantage bound between `singleSecretMultiDDHRealGame` and `lsagAnonIdealGame`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.singleSecretMultiDDHRandom_lsagAnonToMultiDDH_eq`:
  zero distinguishing advantage between `bit = false` and `bit = true` in
  `singleSecretMultiDDHRandomGame`.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM OracleComp
open scoped ENNReal NNReal Cslib.Probability.PMF

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Evaluated simulator game and real Multi-DDH closeness -/

private noncomputable def lsagAnonSimPhase1 (chalBits : ℕ → ℕ)
    (adv : WordLSAGAnonAdversary F) (n : ℕ) (d : F.Desc)
    (hWord : List Bool) (pkKeyImgs : List (List Bool × List Bool)) :
    PMF ((WordLSAGAnonChallenge × List Bool) × LSAGOracleState) :=
  ProbOracleComp.runWith
    (fun q s => ProbComp.eval (F.lsagAnonSimHandler n d (chalBits n) hWord pkKeyImgs
      (fun _ => false) q s))
    (adv.choose (n, ⟨d, hWord, pkKeyImgs.map Prod.fst⟩)) {}

private noncomputable def lsagAnonSimTail (chalBits : ℕ → ℕ)
    (adv : WordLSAGAnonAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc)
    (hWord : List Bool) (pkKeyImgs : List (List Bool × List Bool))
    (res1 : (WordLSAGAnonChallenge × List Bool) × LSAGOracleState) : Game :=
  let (out1, st1) := res1
  let (chal, _) := out1
  let pk := chal.ring.getD (if bit then chal.idx1 else chal.idx0) []
  let opt := pkKeyImgs.find? fun p => p.1 == pk
  if F.lsagAnonChallengeValid d hWord (pkKeyImgs.map Prod.fst) st1 chal && opt.isSome then
    F.lsagAnonRunTail adv n
      (fun forbid q s => ProbComp.eval
        (F.lsagAnonSimHandler n d (chalBits n) hWord pkKeyImgs forbid q s))
      res1
      (ProbComp.eval (F.lsagSampleIdealSign n d (chalBits n) hWord (opt.getD ([], [])).2
        chal.ring chal.msg st1.table))
  else PMF.pure false

private noncomputable def lsagAnonSimInner (chalBits : ℕ → ℕ)
    (adv : WordLSAGAnonAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc)
    (hWord : List Bool) (pkKeyImgs : List (List Bool × List Bool)) : Game :=
  (F.lsagAnonSimPhase1 chalBits adv n d hWord pkKeyImgs).bind
    (F.lsagAnonSimTail chalBits adv bit n d hWord pkKeyImgs)

private theorem lsagAnonHashSim_eval (m : ℕ) (x : List Bool)
    (table : List (List Bool × List Bool)) :
    ProbComp.eval (lsagAnonHashSim m x table) = lsagHashStep m x table := by
  simp only [lsagAnonHashSim, lsagHashStep, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, BitString.uniformList, List.lookup_eq_map_find?,
    BEq.comm (b := x)]
  cases List.find? (fun p => x == p.1) table with
  | none => simp [Function.comp_def, ← PMF.bind_pure_comp]
  | some _ => simp [PMF.bind_const]

private theorem eval_lsagAnonToMultiDDH (chalBits : ℕ → ℕ)
    (adv : WordLSAGAnonAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc)
    (u : F.Carrier d) (pairs : List (F.Carrier d × F.Carrier d)) :
    ProbComp.eval (F.lsagAnonToMultiDDH chalBits adv bit n d u pairs) =
      F.lsagAnonSimInner chalBits adv bit n d (F.encode d u)
        (pairs.map fun p => (F.encode d p.1, F.encode d p.2)) := by
  dsimp only [lsagAnonToMultiDDH, lsagAnonSimInner, lsagAnonSimPhase1]
  simp only [ProbComp.eval_bind, ProbOracleComp.eval_run_interpret_eq_runWith]
  refine congrArg (PMF.bind _) (funext fun res1 => ?_)
  dsimp only [lsagAnonSimTail, lsagAnonRunTail]
  by_cases hc : F.lsagAnonChallengeValid d (F.encode d u)
      ((pairs.map fun p => (F.encode d p.1, F.encode d p.2)).map Prod.fst)
      res1.2 res1.1.1 && ((pairs.map fun p => (F.encode d p.1, F.encode d p.2)).find? fun p =>
        p.1 == res1.1.1.ring.getD (if bit then res1.1.1.idx1 else res1.1.1.idx0) []).isSome
  · simp only [hc, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.eval_run_interpret_eq_runWith]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]

private theorem find?_fst_isSome_eq_contains (l : List (List Bool × List Bool)) (pk : List Bool) :
    (l.find? fun p => p.1 == pk).isSome = (l.map Prod.fst).contains pk := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.find?_isSome, List.contains_iff_mem, List.mem_map, beq_iff_eq]

private theorem lsagAnonSimHandler_closeTo_ideal {n m ringMax : ℕ} {d : F.Desc}
    {hWord : List Bool} {pkKeyImgs : List (List Bool × List Bool)}
    {beta : ZMod (F.order d)} (forbid : List Bool → Bool)
    (hInv : ∀ kv ∈ pkKeyImgs, kv.2 = F.smul (d, beta.val, kv.1))
    (q : Bool × List Bool)
    (hq : q.1 = false → (decoderWordLSAGSignReq.decode q.2).ring.length ≤ ringMax)
    (st : LSAGOracleState) :
    CloseTo
      (ProbComp.eval (F.lsagAnonSimHandler n d m hWord pkKeyImgs forbid q st))
      (F.lsagRestrictedIdealROHandler d m hWord (pkKeyImgs.map Prod.fst) beta forbid q st)
      ((ringMax : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  rcases q with ⟨_ | _, word⟩
  · dsimp only [lsagAnonSimHandler, lsagRestrictedIdealROHandler, lsagIdealROHandler]
    simp only [Bool.false_eq_true, ↓reduceIte]
    set req := decoderWordLSAGSignReq.decode word
    set pk := req.ring.getD req.signerIdx []
    rw [← find?_fst_isSome_eq_contains pkKeyImgs pk]
    by_cases hf : forbid pk
    · simp only [hf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_pure]
      exact (CloseTo.refl _).mono zero_le
    · have hf' : forbid pk = false := Bool.eq_false_iff.mpr hf
      by_cases hp : F.lsagSignPrecheck d hWord req.ring req.signerIdx
      · by_cases hs : (pkKeyImgs.find? fun p => p.1 == pk).isSome
        · obtain ⟨kv, hkv⟩ := Option.isSome_iff_exists.mp hs
          have hpk_eq : kv.1 = pk :=
            beq_iff_eq.mp (List.find?_some (p := fun p : List Bool × List Bool => p.1 == pk) hkv)
          have hki : kv.2 = F.smul (d, beta.val, pk) := by
            rw [← hpk_eq]
            exact hInv kv (List.mem_of_find?_eq_some hkv)
          have hc := (F.closeTo_lsagSampleIdealSign_ideal n d m hWord
            (F.smul (d, beta.val, pk)) req.ring req.msg st.table).map
            (fun res => (encWordLSAGSig res.1,
              ({ table := res.2
                 signedPairs := (req.ring, req.msg) :: st.signedPairs
                 signedHonestKeys := pk :: st.signedHonestKeys } : LSAGOracleState)))
          have hrm : ((req.ring.length : ℕ) : ℝ≥0) / 2 ^ n ≤ ((ringMax : ℕ) : ℝ≥0) / 2 ^ n := by
            gcongr
            exact hq rfl
          simpa [hf', hp, hs, hkv, hki, ProbComp.eval_bind, ProbComp.eval_pure,
            ← PMF.bind_pure_comp, Function.comp_def] using hc.mono (ENNReal.coe_le_coe.mpr hrm)
        · have hs' : (pkKeyImgs.find? fun p => p.1 == pk).isSome = false := Bool.eq_false_iff.mpr hs
          simp only [hf', hp, hs', Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            ProbComp.eval_pure]
          exact (CloseTo.refl _).mono zero_le
      · have hp' : F.lsagSignPrecheck d hWord req.ring req.signerIdx = false :=
          Bool.eq_false_iff.mpr hp
        simp only [hf', hp', Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, ProbComp.eval_pure]
        exact (CloseTo.refl _).mono zero_le
  · simp only [lsagAnonSimHandler, lsagRestrictedIdealROHandler, lsagIdealROHandler,
      ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, lsagAnonHashSim_eval]
    exact (CloseTo.refl _).mono zero_le

private theorem exists_lsagAnonDDHGuessBounds (setup : ℕ → PMF F.Desc) {chalBits : ℕ → ℕ}
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    {outLen1 : ℕ → ℕ} (hout1 : PolynomiallyBounded outLen1)
    {adv : WordLSAGAnonAdversary F} (hPPT : adv.IsPPT) :
    ∃ Q2 rm2 : ℕ → ℕ, PolynomiallyBounded Q2 ∧ PolynomiallyBounded rm2 ∧
      ∀ n, ∀ d ∈ (setup n).support, ∀ (v ki : F.Carrier d)
        (chal : WordLSAGAnonChallenge) (stWord : List Bool)
        (tbl : List (List Bool × List Bool)) (sigRes : WordLSAGSig × List (List Bool × List Bool)),
        (encProd encWordLSAGAnonChallenge encBits (chal, stWord)).length ≤ outLen1 n →
        sigRes ∈ (ProbComp.eval (F.lsagSampleIdealSign n d (chalBits n)
          (F.encode d v) (F.encode d ki) chal.ring chal.msg tbl)).support →
        F.LSAGAnonGuessBounds adv n (Q2 n) (rm2 n) stWord sigRes.1 := by
  have ⟨cd, kd, hd⟩ := hdesc
  obtain ⟨elemB, _, heB, _, helem, _⟩ := F.exists_setupEncodeBounds setup hdesc
  have hcb := hchal.polynomiallyBounded
  obtain ⟨cS, dS, hsOut⟩ := F.length_lsagSampleIdealSign_sig_le
  let signInB : ℕ → ℕ := fun n =>
    16 * (n + cd * (n + 1) ^ kd + chalBits n + 2 * elemB n + outLen1 n + 6)
  let sigLenB : ℕ → ℕ := fun n => cS * (signInB n + 1) ^ dS
  have hsigP : PolynomiallyBounded sigLenB := by
    dsimp [sigLenB, signInB]
    fun_prop
  obtain ⟨Q2, rm2, hQ2, hrm2, hGuess⟩ := F.exists_guessBounds_of_sigLen hout1 hsigP hPPT
  refine ⟨Q2, rm2, hQ2, hrm2, fun n d hdn v ki chal stWord tbl sigRes hc hmem => ?_⟩
  obtain ⟨_, hrl, hml, _, _, hstl⟩ := lsagAnonChallenge_lens hc
  have hlen0 := hsOut n d (chalBits n) (F.encode d v) (F.encode d ki) chal.ring chal.msg
    tbl sigRes.1 sigRes.2 hmem
  have hin : (encLSAGSampleIdealSignParams F ⟨n, d, chalBits n, F.encode d v, F.encode d ki,
      chal.ring, chal.msg⟩).length ≤ signInB n := by
    have hd_le := hd n d hdn
    have hv_le := helem n d hdn v
    have hki_le := helem n d hdn ki
    dsimp [signInB]
    enc_len [encLSAGSampleIdealSignParams_apply, encWordLSAGAnonChallenge_apply]
  have hsig_le : (encWordLSAGSig sigRes.1).length ≤ sigLenB n :=
    hlen0.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hin 1) _))
  exact hGuess n stWord sigRes.1 hstl hsig_le

private theorem lsagAnonDDHReal_opt_eq {L : ℕ} {d : F.Desc}
    (b : ZMod (F.order d)) (sks : Fin L → ZMod (F.order d))
    (pk : List Bool)
    (hcont : ((List.ofFn fun i : Fin L =>
      (F.encode d (sks i • F.generator d),
       F.smul (d, b.val, F.encode d (sks i • F.generator d)))).map Prod.fst).contains pk = true) :
    let pkKeyImgs := List.ofFn fun i : Fin L =>
      (F.encode d (sks i • F.generator d), F.smul (d, b.val, F.encode d (sks i • F.generator d)))
    let opt := pkKeyImgs.find? fun p => p.1 == pk
    opt.isSome = true ∧ (opt.getD ([], [])).2 = F.smul (d, b.val, pk) ∧
      ∃ j : Fin L, F.smul (d, b.val, pk) = F.encode d ((b * sks j) • F.generator d) := by
  intro pkKeyImgs opt
  obtain ⟨kv, hmem, hkv, hpk_eq⟩ := List.find?_of_mem_map (List.contains_iff_mem.mp hcont)
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmem
  dsimp only at hpk_eq
  refine ⟨?_, ?_, j, ?_⟩
  · rw [show opt = some _ from hkv]
    rfl
  · rw [show opt = some _ from hkv, Option.getD_some]
    dsimp only
    rw [hpk_eq]
  · rw [← hpk_eq, F.smul_encode, ZMod.natCast_zmod_val, smul_smul]

private theorem lsagAnonDDHReal_phase2_closeTo {n Q2 rm2 out1 : ℕ} {d : F.Desc}
    {ringSize chalBits : ℕ → ℕ} (b : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d))
    (adv : WordLSAGAnonAdversary F) (bit : Bool)
    {res1 : (WordLSAGAnonChallenge × List Bool) × LSAGOracleState}
    (hOut1 : (encProd encWordLSAGAnonChallenge encBits res1.1).length ≤ out1)
    (hGuess : ∀ (v ki : F.Carrier d) (sigRes : WordLSAGSig × List (List Bool × List Bool)),
      sigRes ∈ (ProbComp.eval (F.lsagSampleIdealSign n d (chalBits n)
        (F.encode d v) (F.encode d ki) res1.1.1.ring res1.1.1.msg res1.2.table)).support →
      F.LSAGAnonGuessBounds adv n Q2 rm2 res1.1.2 sigRes.1) :
    let hWord := F.encode d (b • F.generator d)
    let pkKeyImgs := List.ofFn fun i : Fin (ringSize n) =>
      (F.encode d (sks i • F.generator d), F.smul (d, b.val, F.encode d (sks i • F.generator d)))
    CloseTo
      (F.lsagAnonSimTail chalBits adv bit n d hWord pkKeyImgs res1)
      (F.lsagAnonIdealTail n d (chalBits n) hWord (pkKeyImgs.map Prod.fst) b adv bit res1)
      ((((Q2 * rm2 + out1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  intro hWord pkKeyImgs
  dsimp only [lsagAnonSimTail, lsagAnonIdealTail]
  set chal := res1.1.1
  set pk := chal.ring.getD (if bit then chal.idx1 else chal.idx0) []
  by_cases hval : F.lsagAnonChallengeValid d hWord (pkKeyImgs.map Prod.fst) res1.2 chal
  · have hval' := hval
    simp only [lsagAnonChallengeValid, Bool.and_eq_true, and_assoc] at hval'
    rcases hval' with ⟨_, _, hc0, hc1, _⟩
    have hcont : (pkKeyImgs.map Prod.fst).contains pk = true := by
      cases bit <;> simp only [↓reduceIte, Bool.false_eq_true, pk] <;> assumption
    obtain ⟨his, hki_eq, j, hsmul_pk⟩ := F.lsagAnonDDHReal_opt_eq b sks pk hcont
    have hInv : ∀ kv ∈ pkKeyImgs, kv.2 = F.smul (d, b.val, kv.1) := by
      simp only [pkKeyImgs, List.mem_ofFn]
      rintro _ ⟨i, rfl⟩
      rfl
    have his' : (pkKeyImgs.find? fun p => p.1 == pk).isSome = true := his
    have hki' : ((pkKeyImgs.find? fun p => p.1 == pk).getD ([], [])).2 = F.smul (d, b.val, pk) :=
      hki_eq
    simp only [hval, his', Bool.and_self, ↓reduceIte, hki']
    let sigSim := ProbComp.eval (F.lsagSampleIdealSign n d (chalBits n) hWord
      (F.smul (d, b.val, pk)) chal.ring chal.msg res1.2.table)
    let idealTail := F.lsagAnonRunTail adv n
      (F.lsagRestrictedIdealROHandler d (chalBits n) hWord (pkKeyImgs.map Prod.fst) b) res1
    have hP2 : CloseTo
        (F.lsagAnonRunTail adv n (fun forbid q s => ProbComp.eval
          (F.lsagAnonSimHandler n d (chalBits n) hWord pkKeyImgs forbid q s)) res1 sigSim)
        (idealTail sigSim)
        ((((Q2 : ℕ) : ℝ≥0) * ((rm2 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
      dsimp only [idealTail, lsagAnonRunTail]
      refine (CloseTo.bind_right _ (ε :=
          (((((Q2 : ℕ) : ℝ≥0) * (((rm2 : ℕ) : ℝ≥0) / 2 ^ n)) : ℝ≥0) : ℝ≥0∞))
        fun sigRes hmem => ?_).mono (ENNReal.coe_le_coe.mpr (le_of_eq (by ring)))
      have hmem' : sigRes ∈ (ProbComp.eval (F.lsagSampleIdealSign n d (chalBits n)
          (F.encode d (b • F.generator d)) (F.encode d ((b * sks j) • F.generator d))
          chal.ring chal.msg res1.2.table)).support := by
        simpa only [sigSim, hWord, hsmul_pk] using hmem
      obtain ⟨hqb, hqs⟩ := hGuess (b • F.generator d) ((b * sks j) • F.generator d) sigRes hmem'
      exact ((ProbOracleComp.closeTo_runWith_of_queriesSatisfy
        (fun q hq st => F.lsagAnonSimHandler_closeTo_ideal _ hInv q hq st)
        hqb hqs { res1.2 with table := sigRes.2 }).map Prod.fst).mono (le_of_eq (by
          simp only [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_mul,
            ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat]))
    obtain ⟨hrl, _, _, _, _, _⟩ := lsagAnonChallenge_lens hOut1
    have hCh : CloseTo (idealTail sigSim)
        (idealTail (F.lsagSignIdeal d (chalBits n) hWord (F.smul (d, b.val, pk))
          chal.ring chal.msg res1.2.table)) (((out1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) :=
      ((F.closeTo_lsagSampleIdealSign_ideal n d (chalBits n) hWord
        (F.smul (d, b.val, pk)) chal.ring chal.msg res1.2.table).bind_left _).mono
        (ENNReal.coe_le_coe.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr hrl) (by positivity)))
    refine (hP2.trans hCh).mono ?_
    rw [← ENNReal.coe_add]
    refine ENNReal.coe_le_coe.mpr (le_of_eq ?_)
    simp only [Nat.cast_add, Nat.cast_mul]
    ring
  · simp only [hval, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact (CloseTo.refl _).mono zero_le

private theorem closeTo_ddhReal_lsagAnonToDDH_inner {n Q1 rm1 out1 Q2 rm2 : ℕ} {d : F.Desc}
    {ringSize chalBits : ℕ → ℕ} (b : ZMod (F.order d)) (sks : Fin (ringSize n) → ZMod (F.order d))
    (adv : WordLSAGAnonAdversary F) (bit : Bool)
    (hP1B : F.LSAGAnonPhase1Bounds adv n d (F.encode d (b • F.generator d))
      (List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)) Q1 rm1 out1)
    (hGuess : ∀ (v ki : F.Carrier d) (chal : WordLSAGAnonChallenge) (stWord : List Bool)
      (tbl : List (List Bool × List Bool)) (sigRes : WordLSAGSig × List (List Bool × List Bool)),
      (encProd encWordLSAGAnonChallenge encBits (chal, stWord)).length ≤ out1 →
      sigRes ∈ (ProbComp.eval (F.lsagSampleIdealSign n d (chalBits n)
        (F.encode d v) (F.encode d ki) chal.ring chal.msg tbl)).support →
      F.LSAGAnonGuessBounds adv n Q2 rm2 stWord sigRes.1) :
    let pkKeyImgs := List.ofFn fun i : Fin (ringSize n) =>
      (F.encode d (sks i • F.generator d), F.smul (d, b.val, F.encode d (sks i • F.generator d)))
    let pkList := List.ofFn fun i : Fin (ringSize n) => F.encode d (sks i • F.generator d)
    CloseTo
      (F.lsagAnonSimInner chalBits adv bit n d (F.encode d (b • F.generator d)) pkKeyImgs)
      (F.lsagAnonIdealInner chalBits adv bit n d b pkList)
      ((((Q1 * rm1 + Q2 * rm2 + out1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  intro pkKeyImgs pkList
  obtain ⟨hQ1, hRm1, hOut1⟩ := hP1B
  have hpkL : pkKeyImgs.map Prod.fst = pkList := by
    simp [pkKeyImgs, pkList, List.map_ofFn, Function.comp_def]
  have hInv : ∀ kv ∈ pkKeyImgs, kv.2 = F.smul (d, b.val, kv.1) := by
    simp only [pkKeyImgs, List.mem_ofFn]
    rintro _ ⟨i, rfl⟩
    rfl
  dsimp only [lsagAnonSimInner, lsagAnonSimPhase1, lsagAnonIdealInner]
  have hP1 : CloseTo
      (ProbOracleComp.runWith
        (fun q s => ProbComp.eval (F.lsagAnonSimHandler n d (chalBits n)
          (F.encode d (b • F.generator d)) pkKeyImgs (fun _ => false) q s))
        (adv.choose (n, ⟨d, F.encode d (b • F.generator d), pkList⟩)) {})
      (ProbOracleComp.runWith
        (F.lsagIdealROHandler d (chalBits n) (F.encode d (b • F.generator d)) pkList b)
        (adv.choose (n, ⟨d, F.encode d (b • F.generator d), pkList⟩)) {})
      ((((Q1 * rm1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← F.lsagRestrictedIdealROHandler_false]
    refine (ProbOracleComp.closeTo_runWith_of_queriesSatisfy
      (fun q hq st => by
        simpa only [hpkL] using F.lsagAnonSimHandler_closeTo_ideal
          (n := n) (m := chalBits n) (ringMax := rm1) (d := d)
          (hWord := F.encode d (b • F.generator d)) (pkKeyImgs := pkKeyImgs) (beta := b)
          (fun _ => false) hInv q hq st)
      hQ1 hRm1 ({} : LSAGOracleState)).mono (le_of_eq (by
        simp [ENNReal.coe_div (pow_ne_zero n two_ne_zero), mul_div_assoc]))
  rw [hpkL]
  refine (hP1.bind (δ := ((((Q2 * rm2 + out1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞))
    fun res1 hmem => ?_).mono ?_
  · have hmem' : (encProd encWordLSAGAnonChallenge encBits res1.1).length ≤ out1 := by
      rw [← F.lsagRestrictedIdealROHandler_false] at hmem
      exact hOut1 _ _ {} res1 hmem
    rw [← hpkL]
    exact F.lsagAnonDDHReal_phase2_closeTo b sks adv bit hmem'
      fun v ki sigRes hs => hGuess v ki res1.1.1 res1.1.2 res1.2.table sigRes hmem' hs
  · rw [← ENNReal.coe_add]
    refine ENNReal.coe_le_coe.mpr (le_of_eq ?_)
    simp only [Nat.cast_add]
    ring

/-- In `singleSecretMultiDDHRealGame`, `lsagAnonToMultiDDH` has distinguishing advantage at most
`poly(n) / 2 ^ n` from the idealized anonymity game `lsagAnonIdealGame`. -/
theorem advantage_multiDDHReal_lsagAnonToMultiDDH_ideal (setup : ℕ → PMF F.Desc)
    {ringSize chalBits : ℕ → ℕ} (hring : ComputableInPolyTime ringSize encUnary encUnary)
    (hchal : ComputableInPolyTime chalBits encUnary encUnary)
    (hdesc : ∃ c k, ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ c * (n + 1) ^ k)
    (adv : WordLSAGAnonAdversary F) (hPPT : adv.IsPPT) (bit : Bool) :
    ∃ num : ℕ → ℕ, PolynomiallyBounded num ∧
      ∀ n, Game.advantage
        (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup ringSize
          (F.lsagAnonToMultiDDH chalBits adv bit) n)
        (F.lsagAnonIdealGame setup ringSize chalBits adv bit n) ≤
        (num n : ℝ≥0) / 2 ^ n := by
  obtain ⟨Q1, rm1, out1, hQ1P, hrm1P, hout1P, hChoose⟩ :=
    F.exists_lsagAnonChooseBounds setup hdesc hring hPPT
  obtain ⟨Q2, rm2, hQ2P, hrm2P, hGuess⟩ :=
    F.exists_lsagAnonDDHGuessBounds setup hchal hdesc hout1P hPPT
  let num : ℕ → ℕ := fun n => Q1 n * rm1 n + Q2 n * rm2 n + out1 n
  refine ⟨num, ?_, fun n => Game.closeTo_iff_advantage_le.mp ?_⟩
  · dsimp [num]
    fun_prop
  simp only [PrimeOrderGroupFamily.singleSecretMultiDDHRealGame, lsagAnonIdealGame,
    PrimeOrderGroupFamily.multiDDHRealTupleLaw, PMF.monad_bind_eq_bind]
  refine CloseTo.bind_right _ fun d hdn => ?_
  peel_binds b
  rw [PMF.bind_map, ← Probability.PMF.iid_uniformOfFintype]
  peel_binds sks
  dsimp only [Function.comp_def]
  rw [eval_lsagAnonToMultiDDH, List.map_ofFn]
  have hmapEq : (List.ofFn ((fun p : F.Carrier d × F.Carrier d =>
      (F.encode d p.1, F.encode d p.2)) ∘ fun i : Fin (ringSize n) =>
        (sks i • F.generator d, (b * sks i) • F.generator d))) =
      List.ofFn fun i : Fin (ringSize n) =>
        (F.encode d (sks i • F.generator d),
          F.smul (d, b.val, F.encode d (sks i • F.generator d))) := by
    refine congrArg List.ofFn (funext fun i => Prod.ext rfl ?_)
    simp only [Function.comp_def, F.smul_encode, ZMod.natCast_zmod_val, smul_smul]
  rw [hmapEq]
  exact F.closeTo_ddhReal_lsagAnonToDDH_inner b sks adv bit (hChoose n d hdn b sks)
    fun v ki chal stWord tbl sigRes hc hs =>
      hGuess n d hdn v ki chal stWord tbl sigRes hc hs

/-! ### Random Multi-DDH experiment anonymity invariance -/

private theorem list_map_pair_find? {α : Type*} (l : List α) (f : α → List Bool)
    (pk : List Bool) (hmem : pk ∈ l.map f) :
    ∃ j ∈ l, f j = pk ∧ ∀ (g : α → List Bool),
      (l.map fun i => (f i, g i)).find? (fun p => p.1 == pk) = some (pk, g j) := by
  induction l with
  | nil => simp at hmem
  | cons a t ih =>
    by_cases ha : f a == pk
    · refine ⟨a, List.mem_cons_self, beq_iff_eq.mp ha, fun g => ?_⟩
      simp only [List.map_cons, List.find?, beq_iff_eq.mp ha, beq_self_eq_true]
    · simp only [List.map_cons, List.mem_cons, beq_iff_eq] at hmem ha
      rcases hmem with rfl | hmem'
      · exact absurd rfl ha
      · obtain ⟨j, hj, hfj, hfind⟩ := ih hmem'
        refine ⟨j, List.mem_cons_of_mem _ hj, hfj, fun g => ?_⟩
        simp only [List.map_cons, List.find?, beq_false_of_ne ha, hfind g]

private theorem list_ofFn_swap_find?_ne {L : ℕ} (f g : Fin L → List Bool) (j0 j1 : Fin L)
    {pk0 pk1 : List Bool} (h0 : f j0 = pk0) (h1 : f j1 = pk1)
    (k : List Bool) (hk0 : k ≠ pk0) (hk1 : k ≠ pk1) :
    (List.ofFn fun i => (f i, g (Equiv.swap j0 j1 i))).find? (fun p => p.1 == k) =
      (List.ofFn fun i => (f i, g i)).find? (fun p => p.1 == k) := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  by_cases hmem : k ∈ (List.finRange L).map f
  · obtain ⟨jk, _, hjk, hfind⟩ := list_map_pair_find? (List.finRange L) f k hmem
    rw [hfind (fun i => g (Equiv.swap j0 j1 i)), hfind g]
    have hne0 : jk ≠ j0 := fun e => hk0 (hjk.symm.trans (e ▸ h0))
    have hne1 : jk ≠ j1 := fun e => hk1 (hjk.symm.trans (e ▸ h1))
    rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  · have hnone (ψ : Fin L → List Bool) :
        ((List.finRange L).map fun i => (f i, ψ i)).find? (fun p => p.1 == k) = none := by
      rw [List.find?_eq_none]
      intro p hp heq
      rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
      exact hmem (List.mem_map.mpr ⟨i, hi, beq_iff_eq.mp heq⟩)
    rw [hnone, hnone]

private theorem lsagAnonSimHandler_mono {n : ℕ} {d : F.Desc} {m : ℕ} {hWord : List Bool}
    {pkKeyImgs : List (List Bool × List Bool)} {forbid : List Bool → Bool}
    {q : Bool × List Bool} {st st' : LSAGOracleState} {out : List Bool}
    (hmem : (out, st') ∈ (ProbComp.eval
      (F.lsagAnonSimHandler n d m hWord pkKeyImgs forbid q st)).support) :
    ∀ k ∈ st.signedHonestKeys, k ∈ st'.signedHonestKeys := by
  rcases q with ⟨_ | _, word⟩
  · dsimp only [lsagAnonSimHandler] at hmem
    simp only [Bool.false_eq_true, ↓reduceIte] at hmem
    split_ifs at hmem
    · supp_cases hmem with ⟨_, _, _, rfl⟩
      exact fun _ hk => List.mem_cons_of_mem _ hk
    · supp_cases hmem
      exact fun _ hk => hk
  · dsimp only [lsagAnonSimHandler] at hmem
    simp only [↓reduceIte] at hmem
    supp_cases hmem with ⟨_, _, _, rfl⟩
    exact fun _ hk => hk

private theorem runWith_lsagAnonSim_mono {α : Type} {n : ℕ} {d : F.Desc} {m : ℕ}
    {hWord : List Bool} {pkKeyImgs : List (List Bool × List Bool)} {forbid : List Bool → Bool}
    (prog : FunctionOracleComp Bool α) (st : LSAGOracleState) (res : α × LSAGOracleState)
    (hmem : res ∈ (ProbOracleComp.runWith
      (fun q s => ProbComp.eval (F.lsagAnonSimHandler n d m hWord pkKeyImgs forbid q s))
      prog st).support) :
    ∀ k ∈ st.signedHonestKeys, k ∈ res.2.signedHonestKeys := by
  induction prog using ProbOracleComp.induction generalizing st with
  | pure a =>
    rw [ProbOracleComp.runWith_pure] at hmem
    supp_cases hmem
    exact fun _ hk => hk
  | sample_bind k cont ih =>
    rw [ProbOracleComp.runWith_sample_bind] at hmem
    supp_cases hmem with ⟨a', hc⟩
    exact ih a' st hc
  | query_bind q cont ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hmem
    supp_cases hmem with ⟨⟨out, st1⟩, hq, hcont⟩
    exact fun k hk => ih out st1 hcont k (F.lsagAnonSimHandler_mono hq k hk)

private theorem runWith_lsagAnonSim_signed_eq_zero {α : Type} {n : ℕ} {d : F.Desc} {m : ℕ}
    {hWord : List Bool} (pkKeyImgs : List (List Bool × List Bool))
    (word : List Bool) (st : LSAGOracleState) (cont : List Bool → FunctionOracleComp Bool α)
    (out : α) (finalSt : LSAGOracleState)
    (hnot : (decoderWordLSAGSignReq.decode word).ring.getD
      (decoderWordLSAGSignReq.decode word).signerIdx [] ∉ finalSt.signedHonestKeys)
    (hcond : (F.lsagSignPrecheck d hWord (decoderWordLSAGSignReq.decode word).ring
        (decoderWordLSAGSignReq.decode word).signerIdx &&
      (pkKeyImgs.find? fun p => p.1 == (decoderWordLSAGSignReq.decode word).ring.getD
        (decoderWordLSAGSignReq.decode word).signerIdx []).isSome) = true) :
    ((ProbComp.eval (F.lsagAnonSimHandler n d m hWord pkKeyImgs (fun _ => false)
      (false, word) st)).bind fun x =>
      ProbOracleComp.runWith (fun q s => ProbComp.eval
        (F.lsagAnonSimHandler n d m hWord pkKeyImgs (fun _ => false) q s))
        (cont x.1) x.2) (out, finalSt) = 0 := by
  set req := decoderWordLSAGSignReq.decode word
  set pk := req.ring.getD req.signerIdx []
  rw [PMF.bind_apply, tsum_eq_zero_iff]
  intro ⟨w, xst⟩
  by_cases h1 : (ProbComp.eval (F.lsagAnonSimHandler n d m hWord pkKeyImgs (fun _ => false)
      (false, word) st)) (w, xst) = 0
  · simp [h1]
  · have hmem1 : (w, xst) ∈ (ProbComp.eval (F.lsagAnonSimHandler n d m hWord pkKeyImgs
        (fun _ => false) (false, word) st)).support := h1
    dsimp only [lsagAnonSimHandler] at hmem1
    have hcond' : (!(fun _ : List Bool => false) pk &&
        F.lsagSignPrecheck d hWord req.ring req.signerIdx &&
        (pkKeyImgs.find? fun p => p.1 == pk).isSome) = true := by
      simpa only [Bool.not_false, Bool.true_and] using hcond
    simp only [Bool.false_eq_true, ↓reduceIte] at hmem1
    rw [hcond'] at hmem1
    simp only [↓reduceIte] at hmem1
    supp_cases hmem1 with ⟨_, _, _, rfl⟩
    refine mul_eq_zero.mpr (Or.inr ?_)
    by_contra hne
    exact hnot (F.runWith_lsagAnonSim_mono (cont w) _ (out, finalSt) hne pk List.mem_cons_self)

private theorem runWith_lsagAnonSim_congr_avoid {α : Type} {n : ℕ} {d : F.Desc} {m : ℕ}
    {hWord : List Bool} {pkKeyImgs₁ pkKeyImgs₂ : List (List Bool × List Bool)}
    {avoid : List Bool → Bool}
    (hmap : pkKeyImgs₁.map Prod.fst = pkKeyImgs₂.map Prod.fst)
    (hfind : ∀ k, avoid k = false →
      pkKeyImgs₁.find? (fun p => p.1 == k) = pkKeyImgs₂.find? (fun p => p.1 == k))
    (prog : FunctionOracleComp Bool α) (st : LSAGOracleState) (out : α) (finalSt : LSAGOracleState)
    (hfinal : ∀ k, avoid k = true → k ∉ finalSt.signedHonestKeys) :
    ProbOracleComp.runWith
      (fun q s => ProbComp.eval
        (F.lsagAnonSimHandler n d m hWord pkKeyImgs₁ (fun _ => false) q s))
      prog st (out, finalSt) =
    ProbOracleComp.runWith
      (fun q s => ProbComp.eval
        (F.lsagAnonSimHandler n d m hWord pkKeyImgs₂ (fun _ => false) q s))
      prog st (out, finalSt) := by
  induction prog using ProbOracleComp.induction generalizing st with
  | pure a => simp only [ProbOracleComp.runWith_pure]
  | sample_bind k cont ih =>
    simp only [runWith_norm, pmf_norm, PMF.bind_apply]
    exact tsum_congr fun a => congrArg (_ * ·) (ih a st)
  | query_bind q cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    rcases q with ⟨_ | _, word⟩
    · set req := decoderWordLSAGSignReq.decode word
      set pk := req.ring.getD req.signerIdx []
      by_cases hav : avoid pk = false
      · have hqeq : F.lsagAnonSimHandler n d m hWord pkKeyImgs₁ (fun _ => false) (false, word) st =
            F.lsagAnonSimHandler n d m hWord pkKeyImgs₂ (fun _ => false) (false, word) st := by
          dsimp only [lsagAnonSimHandler]
          rw [hfind _ hav]
        rw [hqeq, PMF.bind_apply, PMF.bind_apply]
        exact tsum_congr fun x => congrArg (_ * ·) (ih x.1 x.2)
      · have havT : avoid pk = true := Bool.eq_true_of_not_eq_false hav
        have his : (pkKeyImgs₁.find? fun p => p.1 == pk).isSome =
            (pkKeyImgs₂.find? fun p => p.1 == pk).isSome := by
          rw [find?_fst_isSome_eq_contains, find?_fst_isSome_eq_contains, hmap]
        by_cases hcond : (F.lsagSignPrecheck d hWord req.ring req.signerIdx &&
            (pkKeyImgs₁.find? fun p => p.1 == pk).isSome) = true
        · have hcond2 : (F.lsagSignPrecheck d hWord req.ring req.signerIdx &&
              (pkKeyImgs₂.find? fun p => p.1 == pk).isSome) = true := by
            simpa only [← his] using hcond
          rw [F.runWith_lsagAnonSim_signed_eq_zero pkKeyImgs₁ word st cont out finalSt
              (hfinal pk havT) hcond,
            F.runWith_lsagAnonSim_signed_eq_zero pkKeyImgs₂ word st cont out finalSt
              (hfinal pk havT) hcond2]
        · have hfalse (imgs : List (List Bool × List Bool))
              (h : (F.lsagSignPrecheck d hWord req.ring req.signerIdx &&
                (imgs.find? fun p => p.1 == pk).isSome) = false) :
              F.lsagAnonSimHandler n d m hWord imgs (fun _ => false) (false, word) st =
                pure ([], st) := by
            dsimp only [lsagAnonSimHandler]
            have hc : (!(fun _ : List Bool => false) pk &&
                F.lsagSignPrecheck d hWord req.ring req.signerIdx &&
                (imgs.find? fun p => p.1 == pk).isSome) = false := by
              simpa only [Bool.not_false, Bool.true_and] using h
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hc]
            rfl
          have h1F := Bool.eq_false_iff.mpr hcond
          rw [hfalse pkKeyImgs₁ h1F, hfalse pkKeyImgs₂ (by simpa only [← his] using h1F)]
          simp only [ProbComp.eval_pure, PMF.pure_bind]
          exact ih [] st
    · simp only [lsagAnonSimHandler, PMF.bind_apply]
      exact tsum_congr fun x => congrArg (_ * ·) (ih x.1 x.2)

private theorem lsagAnonSimHandler_congr_forbid {n : ℕ} {d : F.Desc} {m : ℕ}
    {hWord : List Bool} {pkKeyImgs₁ pkKeyImgs₂ : List (List Bool × List Bool)}
    {forbid : List Bool → Bool}
    (hfind : ∀ k, forbid k = false →
      pkKeyImgs₁.find? (fun p => p.1 == k) = pkKeyImgs₂.find? (fun p => p.1 == k))
    (q : Bool × List Bool) (st : LSAGOracleState) :
    F.lsagAnonSimHandler n d m hWord pkKeyImgs₁ forbid q st =
      F.lsagAnonSimHandler n d m hWord pkKeyImgs₂ forbid q st := by
  rcases q with ⟨_ | _, word⟩
  · dsimp only [lsagAnonSimHandler]
    simp only [Bool.false_eq_true, ↓reduceIte]
    set req := decoderWordLSAGSignReq.decode word
    set pk := req.ring.getD req.signerIdx []
    by_cases hf : forbid pk
    · simp [hf]
    · have hf' : forbid pk = false := Bool.eq_false_iff.mpr hf
      simp only [hf', hfind pk hf']
  · simp only [lsagAnonSimHandler, ↓reduceIte]

private theorem lsagAnonDDHRandBody_swap_term {L : ℕ} {d : F.Desc}
    (chalBits : ℕ → ℕ) (adv : WordLSAGAnonAdversary F) (n : ℕ)
    (b : ZMod (F.order d)) (xVec yVec : Fin L → ZMod (F.order d))
    (res1 : (WordLSAGAnonChallenge × List Bool) × LSAGOracleState)
    (j0 j1 : Fin L)
    (hj0 : F.encode d (xVec j0 • F.generator d) = res1.1.1.ring.getD res1.1.1.idx0 [])
    (hj1 : F.encode d (xVec j1 • F.generator d) = res1.1.1.ring.getD res1.1.1.idx1 [])
    (hfind0 : ∀ g : Fin L → List Bool, ((List.finRange L).map fun i =>
      (F.encode d (xVec i • F.generator d), g i)).find?
        (fun p => p.1 == res1.1.1.ring.getD res1.1.1.idx0 []) =
      some (res1.1.1.ring.getD res1.1.1.idx0 [], g j0))
    (hfind1 : ∀ g : Fin L → List Bool, ((List.finRange L).map fun i =>
      (F.encode d (xVec i • F.generator d), g i)).find?
        (fun p => p.1 == res1.1.1.ring.getD res1.1.1.idx1 []) =
      some (res1.1.1.ring.getD res1.1.1.idx1 [], g j1))
    (hval : F.lsagAnonChallengeValid d (F.encode d (b • F.generator d))
      (List.ofFn fun i : Fin L => F.encode d (xVec i • F.generator d)) res1.2 res1.1.1 = true)
    (hn0 : (!res1.2.signedHonestKeys.contains (res1.1.1.ring.getD res1.1.1.idx0 [])) = true)
    (hn1 : (!res1.2.signedHonestKeys.contains (res1.1.1.ring.getD res1.1.1.idx1 [])) = true) :
    let hWord := F.encode d (b • F.generator d)
    let pkKeyImgs := fun yV : Fin L → ZMod (F.order d) => List.ofFn fun i : Fin L =>
      (F.encode d (xVec i • F.generator d), F.encode d (yV i • F.generator d))
    let μ := PMF.uniformOfFintype (ZMod (F.order d))
    let ySw : Fin L → ZMod (F.order d) := yVec ∘ Equiv.swap j0 j1
    PMF.iid μ L ySw *
      (F.lsagAnonSimPhase1 chalBits adv n d hWord (pkKeyImgs ySw) res1 *
        F.lsagAnonSimTail chalBits adv false n d hWord (pkKeyImgs ySw) res1 true) =
    PMF.iid μ L yVec *
      (F.lsagAnonSimPhase1 chalBits adv n d hWord (pkKeyImgs yVec) res1 *
        F.lsagAnonSimTail chalBits adv true n d hWord (pkKeyImgs yVec) res1 true) := by
  intro hWord pkKeyImgs μ ySw
  set chal := res1.1.1
  set pk0 := chal.ring.getD chal.idx0 []
  set pk1 := chal.ring.getD chal.idx1 []
  let pkList := List.ofFn fun i : Fin L => F.encode d (xVec i • F.generator d)
  have hiid : PMF.iid μ L ySw = PMF.iid μ L yVec := by
    simp only [PMF.iid_apply, ySw, Function.comp_def]
    exact Equiv.prod_comp (Equiv.swap j0 j1) (fun x => μ (yVec x))
  have hmap (yV : Fin L → ZMod (F.order d)) : (pkKeyImgs yV).map Prod.fst = pkList := by
    simp [pkKeyImgs, pkList, List.map_ofFn, Function.comp_def]
  have hne_find : ∀ k, (k == pk0 || k == pk1) = false →
      (pkKeyImgs ySw).find? (fun p => p.1 == k) = (pkKeyImgs yVec).find? (fun p => p.1 == k) := by
    intro k hk
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hk
    exact list_ofFn_swap_find?_ne (fun i => F.encode d (xVec i • F.generator d))
      (fun i => F.encode d (yVec i • F.generator d)) j0 j1 hj0 hj1 k hk.1 hk.2
  have hfinal : ∀ k, (k == pk0 || k == pk1) = true → k ∉ res1.2.signedHonestKeys := by
    intro k hk hm
    simp only [Bool.or_eq_true, beq_iff_eq] at hk
    simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at hn0 hn1
    rcases hk with rfl | rfl
    · exact hn0 hm
    · exact hn1 hm
  have hp1 : F.lsagAnonSimPhase1 chalBits adv n d hWord (pkKeyImgs ySw) res1 =
      F.lsagAnonSimPhase1 chalBits adv n d hWord (pkKeyImgs yVec) res1 := by
    dsimp only [lsagAnonSimPhase1]
    rw [hmap ySw, hmap yVec]
    exact F.runWith_lsagAnonSim_congr_avoid ((hmap ySw).trans (hmap yVec).symm) hne_find _ {}
      res1.1 res1.2 hfinal
  have hp2 : F.lsagAnonSimHandler n d (chalBits n) hWord (pkKeyImgs ySw)
        (fun k => k == pk0 || k == pk1) =
      F.lsagAnonSimHandler n d (chalBits n) hWord (pkKeyImgs yVec)
        (fun k => k == pk0 || k == pk1) :=
    funext fun q => funext fun s => F.lsagAnonSimHandler_congr_forbid hne_find q s
  have hopt0 : (pkKeyImgs ySw).find? (fun p => p.1 == pk0) =
      some (pk0, F.encode d (yVec j1 • F.generator d)) := by
    have hf := hfind0 (fun i => F.encode d (ySw i • F.generator d))
    simp only [ySw, Function.comp_def, Equiv.swap_apply_left] at hf
    simpa only [pkKeyImgs, List.ofFn_eq_map, ySw, Function.comp_def] using hf
  have hopt1 : (pkKeyImgs yVec).find? (fun p => p.1 == pk1) =
      some (pk1, F.encode d (yVec j1 • F.generator d)) := by
    simpa only [pkKeyImgs, List.ofFn_eq_map] using
      hfind1 (fun i => F.encode d (yVec i • F.generator d))
  have hval' : F.lsagAnonChallengeValid d hWord pkList res1.2 res1.1.1 = true := hval
  dsimp only [chal, pk0, pk1] at hopt0 hopt1 hp2
  rw [hiid, hp1]
  dsimp only [lsagAnonSimTail, lsagAnonRunTail]
  rw [hmap ySw, hmap yVec, hval']
  simp only [Bool.false_eq_true, ↓reduceIte, hopt0, hopt1, hp2,
    Option.isSome_some, Option.getD_some, Bool.and_self]

private theorem lsagAnonDDHRandBody_swap_inner {L : ℕ} {d : F.Desc}
    (chalBits : ℕ → ℕ) (adv : WordLSAGAnonAdversary F) (n : ℕ)
    (b : ZMod (F.order d)) (xVec : Fin L → ZMod (F.order d))
    (res1 : (WordLSAGAnonChallenge × List Bool) × LSAGOracleState) :
    let hWord := F.encode d (b • F.generator d)
    let pkKeyImgs := fun yVec : Fin L → ZMod (F.order d) => List.ofFn fun i : Fin L =>
      (F.encode d (xVec i • F.generator d), F.encode d (yVec i • F.generator d))
    let μ := PMF.uniformOfFintype (ZMod (F.order d))
    (∑' yVec, PMF.iid μ L yVec *
      (F.lsagAnonSimPhase1 chalBits adv n d hWord (pkKeyImgs yVec) res1 *
        F.lsagAnonSimTail chalBits adv false n d hWord (pkKeyImgs yVec) res1 true)) =
    (∑' yVec, PMF.iid μ L yVec *
      (F.lsagAnonSimPhase1 chalBits adv n d hWord (pkKeyImgs yVec) res1 *
        F.lsagAnonSimTail chalBits adv true n d hWord (pkKeyImgs yVec) res1 true)) := by
  intro hWord pkKeyImgs μ
  let pkList := List.ofFn fun i : Fin L => F.encode d (xVec i • F.generator d)
  set chal := res1.1.1
  set pk0 := chal.ring.getD chal.idx0 []
  set pk1 := chal.ring.getD chal.idx1 []
  by_cases hval : F.lsagAnonChallengeValid d hWord pkList res1.2 chal
  · have hval' := hval
    simp only [lsagAnonChallengeValid, Bool.and_eq_true, and_assoc] at hval'
    rcases hval' with ⟨_, _, hc0, hc1, hn0, hn1⟩
    have hmem0 : pk0 ∈ (List.finRange L).map fun i => F.encode d (xVec i • F.generator d) := by
      simpa only [← List.ofFn_eq_map] using List.mem_of_elem_eq_true hc0
    have hmem1 : pk1 ∈ (List.finRange L).map fun i => F.encode d (xVec i • F.generator d) := by
      simpa only [← List.ofFn_eq_map] using List.mem_of_elem_eq_true hc1
    obtain ⟨j0, _, hj0, hfind0⟩ := list_map_pair_find? (List.finRange L)
      (fun i => F.encode d (xVec i • F.generator d)) pk0 hmem0
    obtain ⟨j1, _, hj1, hfind1⟩ := list_map_pair_find? (List.finRange L)
      (fun i => F.encode d (xVec i • F.generator d)) pk1 hmem1
    let sw := Equiv.arrowCongr (Equiv.swap j0 j1) (Equiv.refl (ZMod (F.order d)))
    rw [← sw.tsum_eq]
    exact tsum_congr fun yVec => F.lsagAnonDDHRandBody_swap_term chalBits adv n b xVec yVec res1
      j0 j1 hj0 hj1 hfind0 hfind1 hval hn0 hn1
  · have hmap (yVec : Fin L → ZMod (F.order d)) : (pkKeyImgs yVec).map Prod.fst = pkList := by
      simp [pkKeyImgs, pkList, List.map_ofFn, Function.comp_def]
    have hvalF : F.lsagAnonChallengeValid d hWord pkList res1.2 res1.1.1 = false :=
      Bool.eq_false_iff.mpr hval
    simp only [lsagAnonSimTail, hmap, hvalF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem lsagAnonDDHRandBody_swap_eq (ringSize chalBits : ℕ → ℕ)
    (adv : WordLSAGAnonAdversary F) (n : ℕ) {d : F.Desc}
    (b : ZMod (F.order d)) (xVec : Fin (ringSize n) → ZMod (F.order d)) :
    let hWord := F.encode d (b • F.generator d)
    let μ := PMF.uniformOfFintype (ZMod (F.order d))
    ((PMF.iid μ (ringSize n)).bind fun yVec =>
      F.lsagAnonSimInner chalBits adv false n d hWord (List.ofFn fun i : Fin (ringSize n) =>
        (F.encode d (xVec i • F.generator d), F.encode d (yVec i • F.generator d)))) true =
    ((PMF.iid μ (ringSize n)).bind fun yVec =>
      F.lsagAnonSimInner chalBits adv true n d hWord (List.ofFn fun i : Fin (ringSize n) =>
        (F.encode d (xVec i • F.generator d), F.encode d (yVec i • F.generator d)))) true := by
  intro hWord μ
  dsimp only [lsagAnonSimInner]
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  symm
  rw [tsum_comm]
  exact tsum_congr fun res1 => (F.lsagAnonDDHRandBody_swap_inner chalBits adv n b xVec res1).symm

/-- In `singleSecretMultiDDHRandomGame`, the `bit = false` and `bit = true` distributions of
`lsagAnonToMultiDDH` are identical. -/
theorem singleSecretMultiDDHRandom_lsagAnonToMultiDDH_eq (setup : ℕ → PMF F.Desc)
    (ringSize chalBits : ℕ → ℕ) (adv : WordLSAGAnonAdversary F) (n : ℕ) :
    F.toPrimeOrderGroupFamily.singleSecretMultiDDHRandomGame setup ringSize
      (F.lsagAnonToMultiDDH chalBits adv false) n =
    F.toPrimeOrderGroupFamily.singleSecretMultiDDHRandomGame setup ringSize
      (F.lsagAnonToMultiDDH chalBits adv true) n := by
  simp only [PrimeOrderGroupFamily.singleSecretMultiDDHRandomGame,
    PrimeOrderGroupFamily.multiDDHRandomTupleLaw, PMF.monad_bind_eq_bind]
  refine congrArg (PMF.bind _) (funext fun d =>
    congrArg (PMF.bind _) (funext fun b => ?_))
  let μ := PMF.uniformOfFintype (ZMod (F.order d))
  let e : (Fin (ringSize n) → ZMod (F.order d) × ZMod (F.order d)) ≃
      (Fin (ringSize n) → ZMod (F.order d)) × (Fin (ringSize n) → ZMod (F.order d)) :=
    ⟨fun B => (fun i => (B i).1, fun i => (B i).2), fun p i => (p.1 i, p.2 i),
      fun _ => rfl, fun ⟨_, _⟩ => rfl⟩
  have hlaw (bit : Bool) :
      ((PMF.uniformOfFintype (Fin (ringSize n) → ZMod (F.order d) × ZMod (F.order d))).map fun B =>
        fun i : Fin (ringSize n) => ((B i).1 • F.generator d, (B i).2 • F.generator d)).bind
          (fun tuple => ProbComp.eval (F.lsagAnonToMultiDDH chalBits adv bit n d
            (b • F.generator d) (List.ofFn tuple))) =
      ((PMF.iid μ (ringSize n)).bind fun xVec =>
        (PMF.iid μ (ringSize n)).bind fun yVec =>
          F.lsagAnonSimInner chalBits adv bit n d (F.encode d (b • F.generator d))
            (List.ofFn fun i : Fin (ringSize n) =>
              (F.encode d (xVec i • F.generator d), F.encode d (yVec i • F.generator d)))) := by
    dsimp only [μ]
    simp only [Probability.PMF.iid_uniformOfFintype, eval_lsagAnonToMultiDDH, PMF.bind_map,
      List.map_ofFn, Function.comp_def]
    relabel_uniform e with xy
  rw [hlaw false, hlaw true]
  refine congrArg (PMF.bind _) (funext fun xVec => ?_)
  exact Cslib.Probability.PMF.ext_bool
    (F.lsagAnonDDHRandBody_swap_eq ringSize chalBits adv n b xVec)

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
