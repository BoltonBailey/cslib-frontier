/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.AnonymousToken.CRTDecouplingPolyTime
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Tests for `CslibFrontier.Crypto.Protocols.AnonymousToken.CRTDecouplingPolyTime`

Checks projection bounds, malformed non-codeword boundaries, `BitString.bitsToZMod` /
`BitString.zmodToBits` padding and truncation, lazy `H5` repeated-query and out-of-range-gate
boundaries, positive hiding-advantage (`1 / 2`) and binding-extraction (`1 / 4`, refuting
`CommitmentScheme.Binding`) witnesses for `badH5HidingReductionWord` and
`badH5BindingReductionWord`, hiding/binding separation witnesses, and zero/unit IV-collision
witnesses.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AnonymousTokenCRTDecouplingPolyTime

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.AnonymousToken
open Cslib.BitString (bitsToZMod zmodToBits)
open Cslib.Crypto.AnonymousToken.Unlinkability
open Cslib.Crypto.AnonymousToken.CRTDecoupling
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Structure field projections, malformed words, and `bitsToZMod` boundaries -/

example :
    ComputableInPolyTime (fun t : WordCRTToken => t.cmult) encWordCRTToken encWordGateTable := by
  fun_prop

example :
    ComputableInPolyTime (fun x : WordCRTInput => x.tokens)
      encWordCRTInput encWordCRTTokenList := by
  fun_prop

-- Total decoders remain well-defined on malformed non-codewords (empty, truncated, stray tag).
example :
    wordH5QueryDecoder.decode [] = ⟨[], 0, []⟩ ∧
      wordH5QueryDecoder.decode [true] = ⟨[], 0, []⟩ ∧
      wordH5QueryDecoder.decode [false, true] = ⟨[], 0, []⟩ ∧
      wordBadH5HidingStateDecoder.decode [] = ⟨[], 0, false⟩ ∧
      wordBadH5HidingStateDecoder.decode [true] = ⟨[], 0, false⟩ ∧
      wordBadH5HidingStateDecoder.decode [false, true] = ⟨[], 0, false⟩ := by
  decide

-- Short word padding (`false`), overlong word truncation, and exact-width round-trip.
example :
    zmodToBits (bitsToZMod 3 [true]) = [true, false, false] ∧
      zmodToBits (bitsToZMod 2 [true, false, true]) = [true, false] ∧
      zmodToBits (bitsToZMod 2 [false, true]) = [false, true] := by
  decide

/-! ### 2. Lazy `H5` cache boundaries (out-of-range gate, normalization, repeated query) -/

private theorem lazyH5_outOfRange_ignores_cache (cache : WordH5Cache) :
    ProbComp.eval (lazyH5HandlerWord 1 1 1 1 ((), encWordH5Query ⟨[false], 1, [false]⟩) cache) =
      PMF.pure ([], cache) := by
  simp only [lazyH5HandlerWord, wordH5QueryDecoder.decode_enc, lt_self_iff_false, ↓reduceIte,
    ProbComp.eval_pure]

private theorem lazyH5_repeated_normalized_query_consistent :
    ProbComp.eval (do
      let (r1, c1) ← lazyH5HandlerWord 1 1 1 1 ((), encWordH5Query ⟨[], 0, [false, true]⟩) []
      let (r2, c2) ← lazyH5HandlerWord 1 1 1 1 ((), encWordH5Query ⟨[false], 0, [false]⟩) c1
      return (decide (r1 = r2), c2.length)) =
      PMF.pure (true, 1) := by
  have hcan : canonicalizeWordH5Query 1 1 ⟨[], 0, [false, true]⟩ = ⟨[false], 0, [false]⟩ := by
    decide
  have hcan2 : canonicalizeWordH5Query 1 1 ⟨[false], 0, [false]⟩ = ⟨[false], 0, [false]⟩ := by
    decide
  simp only [lazyH5HandlerWord, wordH5QueryDecoder.decode_enc, Nat.zero_lt_one, ↓reduceIte,
    hcan, hcan2, Cslib.memoize, List.lookup_nil, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
    List.lookup_cons, beq_self_eq_true, decide_true, List.length_singleton]
  exact PMF.bind_const _ _

/-! ### 3. Concrete PPT fixtures and oracle-PPT adversaries -/

private def constOne (_ : ℕ) : ℕ := 1
private def constTwo (_ : ℕ) : ℕ := 2
private def baseMsg : CommitMsg (List Bool) (List Bool) := ⟨[], [], 1⟩

private def msgLeakCom : WordOpeningCommitment where
  keyGen _ := pure []
  openSample _ := pure [false]
  eval _ _ msg _ := msg
  keyGen_ppt := by ppt
  openSample_ppt := by ppt
  eval_polyTime := by fun_prop

private def openRevealCom : WordOpeningCommitment where
  keyGen _ := pure []
  openSample _ := pure [false]
  eval _ _ _ r := r
  keyGen_ppt := by ppt
  openSample_ppt := by ppt
  eval_polyTime := by fun_prop

private def mkOneTokenSetup (Com : WordOpeningCommitment)
    (hlen : ∀ n r, r ∈ (ProbComp.eval (Com.openSample n)).support → r.length = 1) :
    WordG85Setup where
  Com := Com
  nMult := constOne
  lam := constOne
  nMask := constOne
  qTok := constOne
  ivLen := constOne
  qTok_pos _ := Nat.one_pos
  openSample_len := hlen
  msgs _ _ _ := baseMsg
  ivGen _ _ _ := pure [false]
  ivGen_len _ _ _ iv hiv := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hiv
    simp [hiv, constOne]
  baseLabel _ _ _ _ := [false]
  nMult_polyTime := by unfold constOne; polytime
  lam_polyTime := by unfold constOne; polytime
  nMask_polyTime := by unfold constOne; polytime
  qTok_polyTime := by unfold constOne; polytime
  ivLen_polyTime := by unfold constOne; polytime
  msgs_polyTime := ComputableInPolyTime.const baseMsg
  ivGen_ppt := by ppt
  baseLabel_polyTime := ComputableInPolyTime.const [false]

private def msgLeakSetup : WordG85Setup :=
  mkOneTokenSetup msgLeakCom fun _ r hr => by
    simp only [msgLeakCom, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
    simp [hr]

private def openRevealSetup : WordG85Setup :=
  mkOneTokenSetup openRevealCom fun _ r hr => by
    simp only [openRevealCom, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
    simp [hr]

private def mkTwoTokenSetup (ivFn : ℕ → List Bool)
    (hivLen : ∀ j, (ivFn j).length = 1)
    (hivPT : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => ivFn p.2.2)
      encSecKeyIdx encBits) : WordG85Setup where
  Com := openRevealCom
  nMult := constOne
  lam := constOne
  nMask := constOne
  qTok := constTwo
  ivLen := constOne
  qTok_pos _ := Nat.two_pos
  openSample_len _ r hr := by
    simp only [openRevealCom, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
    simp [hr, constOne]
  msgs _ _ _ := baseMsg
  ivGen _ _ j := pure (ivFn j)
  ivGen_len _ _ j iv hiv := by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hiv
    rw [hiv, hivLen j]; rfl
  baseLabel _ _ _ _ := [false]
  nMult_polyTime := by unfold constOne; polytime
  lam_polyTime := by unfold constOne; polytime
  nMask_polyTime := by unfold constOne; polytime
  qTok_polyTime := by unfold constTwo; polytime
  ivLen_polyTime := by unfold constOne; polytime
  msgs_polyTime := ComputableInPolyTime.const baseMsg
  ivGen_ppt := by ppt
  baseLabel_polyTime := ComputableInPolyTime.const [false]

private def counterSetup : WordG85Setup :=
  mkTwoTokenSetup (fun j => [decide (j = 0)]) (fun _ => rfl) (by
    have hEq : ComputableInPolyTime (fun p : ℕ × List Bool × ℕ => decide (p.2.2 = 0))
        encSecKeyIdx encBool :=
      ComputableInPolyTime.decide_eq' (by fun_prop) (ComputableInPolyTime.const 0)
    have hCons : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := by polytime
    exact hCons.comp hEq)

private def collidingSetup : WordG85Setup :=
  mkTwoTokenSetup (fun _ => [false]) (fun _ => rfl) (ComputableInPolyTime.const [false])

-- Queries with short `iv = []` (padded to `[false]`) and overlong `label = [false, true]`
-- (truncated to `[false]`) at valid gate `0`.
private def normHitReq : List Bool := encWordH5Query ⟨[], 0, [false, true]⟩

private def constHitAdv : WordCRTAdversary := fun _ _ => do
  let _ ← List.take 1 <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), normHitReq)
  return true

private theorem isOraclePPT_constHitAdv : IsOraclePPT encBool constHitAdv := by
  have hq : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun _ : ℕ × List Bool => List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), normHitReq)) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const normHitReq)
      (ComputableInPolyTime.const 1)
  simpa only [constHitAdv, bind_pure_comp] using
    (hq.map (ComputableInPolyTime.const true)).isOraclePPT

-- Queries out-of-range gate `1 = nMult n`.
private def outOfRangeReq : List Bool := encWordH5Query ⟨[false], 1, [false]⟩

private def outOfRangeAdv : WordCRTAdversary := fun _ _ => do
  let _ ← List.take 1 <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), outOfRangeReq)
  return true

private theorem isOraclePPT_outOfRangeAdv : IsOraclePPT encBool outOfRangeAdv := by
  have hq : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun _ : ℕ × List Bool => List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), outOfRangeReq)) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const outOfRangeReq)
      (ComputableInPolyTime.const 1)
  simpa only [outOfRangeAdv, bind_pure_comp] using
    (hq.map (ComputableInPolyTime.const true)).isOraclePPT

-- Adaptive two-query adversary repeating a canonical query and checking consistency.
private def repeatQueryAdv : WordCRTAdversary := fun _ _ => do
  let r1 ← List.take 1 <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), encWordH5Query ⟨[false], 0, [false]⟩)
  let r2 ← List.take 1 <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), encWordH5Query ⟨[false], 0, [false]⟩)
  return decide (r1 = r2)

private theorem isOraclePPT_repeatQueryAdv : IsOraclePPT encBool repeatQueryAdv := by
  let qWord := encWordH5Query ⟨[false], 0, [false]⟩
  have hq1 : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun _ : ℕ × List Bool => List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), qWord)) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const qWord)
      (ComputableInPolyTime.const 1)
  have hq2 : IsOraclePPTOn (encProd (encProd encUnary encBits) encBits) encBits
      (fun _ : (ℕ × List Bool) × List Bool => List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), qWord)) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const qWord)
      (ComputableInPolyTime.const 1)
  have hret : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool => decide (p.1.2 = p.2))
      (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBool :=
    ComputableInPolyTime.decide_eq' (by fun_prop) (by fun_prop)
  have hstep2 : IsOraclePPTOn (encProd (encProd encUnary encBits) encBits) encBool
      (fun p : (ℕ × List Bool) × List Bool => do
        let r2 ← List.take 1 <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), qWord)
        return decide (p.2 = r2)) := by
    simpa only [bind_pure_comp] using hq2.map_with hret
  exact (hq1.bind_with hstep2).isOraclePPT

/-! ### 4. Positive hiding-advantage & binding-extraction witnesses and out-of-range zeros -/

private theorem dyadicSize_one : dyadicSize 1 = 2 := by
  unfold dyadicSize; norm_num

private theorem sampleList_one_eq_false_prob :
    Game.succProbability ((ProbComp.eval (BitString.sampleList 1)).bind fun d =>
      PMF.pure (decide (d = [false]))) = 1 / 2 := by
  have h : ((ProbComp.eval (BitString.sampleList 1)).bind fun d =>
      PMF.pure (decide (d = [false]))) true = (1 / 2 : ℝ≥0∞) := by
    simp [BitString.sampleList, ProbComp.eval_uniform]
  simp only [Game.succProbability, h, one_div, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]

private theorem eval_oneQuery_run (req : List Bool) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (lazyH5HandlerWord 1 1 1 1))
      (do
        let _ ← List.take 1 <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), req)
        return true)).run []) =
    (ProbComp.eval (lazyH5HandlerWord 1 1 1 1 ((), req) [])).map fun p => (true, p.2) := by
  simp only [ProbOracleComp.query, OracleComp.interpret_bind, OracleComp.interpret_map,
    OracleComp.interpret_query, OracleComp.interpret_pure,
    StateT.run_bind, StateT.run_map, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.bind_map, Function.comp_def]
  rfl

private theorem succProb_slotOne {q : ℕ} (hq : q = 1) (f : ℕ → Game) :
    Game.succProbability ((PMF.uniformOfFintype (Fin (dyadicSize q))).bind fun j =>
      if j.val < q then f j.val else PMF.pure false) = Game.succProbability (f 0) / 2 := by
  subst hq
  rw [Game.succProbability_uniform]
  have hsum : (∑ j : Fin (dyadicSize 1),
      Game.succProbability (if j.val < 1 then f j.val else PMF.pure false)) =
      ∑ j : Fin 2, Game.succProbability (if j.val < 1 then f j.val else PMF.pure false) :=
    Fintype.sum_equiv (finCongr dyadicSize_one) _ _ fun _ => rfl
  rw [hsum, Fintype.card_fin, dyadicSize_one]
  simp [Fin.sum_univ_two, Game.succProbability]

private theorem msgLeak_hiding_advantage_pos (n : ℕ) :
    Game.advantage
      (msgLeakCom.toCommitmentScheme.hidingGame msgLeakCom.keyDist
        (badH5HidingReductionWord msgLeakSetup constHitAdv) false n)
      (msgLeakCom.toCommitmentScheme.hidingGame msgLeakCom.keyDist
        (badH5HidingReductionWord msgLeakSetup constHitAdv) true n) = 1 / 2 := by
  have hcan : canonicalizeWordH5Query 1 1 ⟨[], 0, [false, true]⟩ = ⟨[false], 0, [false]⟩ := by
    decide
  have hne : encCommitMsg baseMsg ≠ encCommitMsg baseMsg.bumpBal := by
    intro h; exact baseMsg.bumpBal_ne (encCommitMsg.injective h).symm
  have hslot (b : Bool) : badH5HideSlotGame msgLeakSetup constHitAdv n b 0 = PMF.pure (!b) := by
    cases b <;>
      simp only [badH5HideSlotGame, msgLeakSetup, mkOneTokenSetup, msgLeakCom, constOne,
        runBadH5WordWithChallenge, constHitAdv, eval_oneQuery_run, normHitReq,
        lazyH5HandlerWord, wordH5QueryDecoder.decode_enc, Nat.zero_lt_one, hcan, Cslib.memoize,
        List.lookup_nil, badH5WordPred, List.range_one, List.mapM_cons, List.mapM_nil,
        List.getD_cons_zero, List.any_cons, List.any_nil, Bool.false_eq_true, Bool.not_false,
        Bool.not_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.bind_bind, PMF.map_bind, PMF.pure_map,
        Bool.or_false, decide_true, Bool.true_and, decide_eq_false_iff_not.mpr hne, PMF.bind_const]
  have hsp (b : Bool) :
      Game.succProbability (msgLeakCom.toCommitmentScheme.hidingGame msgLeakCom.keyDist
        (badH5HidingReductionWord msgLeakSetup constHitAdv) b n) =
        Game.succProbability (PMF.pure (!b)) / 2 := by
    change Game.succProbability (msgLeakSetup.Com.toCommitmentScheme.hidingGame
      msgLeakSetup.Com.keyDist (badH5HidingReductionWord msgLeakSetup constHitAdv) b n) = _
    rw [eval_word_hiding_eq_uniform, succProb_slotOne (q := msgLeakSetup.qTok n) rfl, hslot b]
  rw [← NNReal.coe_inj, Game.coe_advantage, hsp false, hsp true]
  simp [Game.succProbability]

private theorem openReveal_binding_prob_pos (n : ℕ) :
    Game.succProbability
      (openRevealCom.toCommitmentScheme.bindingGame openRevealCom.keyDist
        (badH5BindingReductionWord openRevealSetup constHitAdv) n) = 1 / 4 := by
  have hcan : canonicalizeWordH5Query 1 1 ⟨[], 0, [false, true]⟩ = ⟨[false], 0, [false]⟩ := by
    decide
  have hslot : badH5HideSlotGame openRevealSetup constHitAdv n true 0 =
      (ProbComp.eval (BitString.sampleList 1)).bind fun d =>
        PMF.pure (decide (d = [false])) := by
    simp only [badH5HideSlotGame, openRevealSetup, mkOneTokenSetup, openRevealCom, constOne,
      runBadH5WordWithChallenge, constHitAdv, eval_oneQuery_run, normHitReq,
      lazyH5HandlerWord, wordH5QueryDecoder.decode_enc, Nat.zero_lt_one, hcan, Cslib.memoize,
      List.lookup_nil, badH5WordPred, List.range_one, List.mapM_cons, List.mapM_nil,
      List.getD_cons_zero, List.any_cons, List.any_nil, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.bind_bind, PMF.map_bind,
      PMF.pure_map, Bool.or_false, decide_true, Bool.true_and, PMF.bind_const]
    simp only [BitString.sampleList, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun b => ?_)
    have hb : BitString.listXor 1 [[false], [false], [b]] = [b] := by cases b <;> decide
    simp only [hb, PMF.bind_const]
  change Game.succProbability (openRevealSetup.Com.toCommitmentScheme.bindingGame
    openRevealSetup.Com.keyDist (badH5BindingReductionWord openRevealSetup constHitAdv) n) = 1 / 4
  rw [eval_word_binding_eq_uniform, succProb_slotOne (q := openRevealSetup.qTok n) rfl, hslot,
    sampleList_one_eq_false_prob]
  norm_num

private theorem not_binding_openRevealCom :
    ¬ openRevealCom.toCommitmentScheme.Binding openRevealCom.keyDist := by
  intro hbind
  have hneg := hbind (badH5BindingReductionWord openRevealSetup constHitAdv)
    (isPPTOn_badH5BindingReductionWord openRevealSetup constHitAdv isOraclePPT_constHitAdv)
  exact not_negligible_const (by norm_num : (1 / 4 : ℝ≥0) ≠ 0)
    (by simpa only [openReveal_binding_prob_pos] using hneg)

-- Out-of-range gate queries leave the cache empty, giving zero hiding advantage and zero binding
-- success probability.
private theorem outOfRange_hiding_and_binding_zero (n : ℕ) :
    Game.advantage
      (msgLeakCom.toCommitmentScheme.hidingGame msgLeakCom.keyDist
        (badH5HidingReductionWord msgLeakSetup outOfRangeAdv) false n)
      (msgLeakCom.toCommitmentScheme.hidingGame msgLeakCom.keyDist
        (badH5HidingReductionWord msgLeakSetup outOfRangeAdv) true n) = 0 ∧
    Game.succProbability
      (openRevealCom.toCommitmentScheme.bindingGame openRevealCom.keyDist
        (badH5BindingReductionWord openRevealSetup outOfRangeAdv) n) = 0 := by
  have hH (b : Bool) : badH5HideSlotGame msgLeakSetup outOfRangeAdv n b 0 = PMF.pure false := by
    simp only [badH5HideSlotGame, msgLeakSetup, mkOneTokenSetup, msgLeakCom, constOne,
      runBadH5WordWithChallenge, outOfRangeAdv, eval_oneQuery_run, outOfRangeReq,
      lazyH5HandlerWord, wordH5QueryDecoder.decode_enc, lt_self_iff_false, ↓reduceIte,
      List.range_one, List.mapM_cons, List.mapM_nil, List.any_nil, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.bind_bind, PMF.map_bind,
      PMF.pure_map, PMF.bind_const]
  have hB : badH5HideSlotGame openRevealSetup outOfRangeAdv n true 0 = PMF.pure false := by
    simp only [badH5HideSlotGame, openRevealSetup, mkOneTokenSetup, openRevealCom, constOne,
      runBadH5WordWithChallenge, outOfRangeAdv, eval_oneQuery_run, outOfRangeReq,
      lazyH5HandlerWord, wordH5QueryDecoder.decode_enc, lt_self_iff_false, ↓reduceIte,
      List.range_one, List.mapM_cons, List.mapM_nil, List.any_nil, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.bind_bind, PMF.map_bind,
      PMF.pure_map, PMF.bind_const]
  constructor
  · have hsp (b : Bool) :
        Game.succProbability (msgLeakCom.toCommitmentScheme.hidingGame msgLeakCom.keyDist
          (badH5HidingReductionWord msgLeakSetup outOfRangeAdv) b n) = 0 := by
      change Game.succProbability (msgLeakSetup.Com.toCommitmentScheme.hidingGame
        msgLeakSetup.Com.keyDist (badH5HidingReductionWord msgLeakSetup outOfRangeAdv) b n) = 0
      rw [eval_word_hiding_eq_uniform, succProb_slotOne (q := msgLeakSetup.qTok n) rfl, hH b]
      simp [Game.succProbability]
    rw [← NNReal.coe_inj, Game.coe_advantage, hsp false, hsp true]
    simp
  · change Game.succProbability (openRevealSetup.Com.toCommitmentScheme.bindingGame
      openRevealSetup.Com.keyDist (badH5BindingReductionWord openRevealSetup outOfRangeAdv) n) = 0
    rw [eval_word_binding_eq_uniform, succProb_slotOne (q := openRevealSetup.qTok n) rfl, hB]
    simp [Game.succProbability]

-- Dyadic-scaled transfer to the typed binding experiment yields `1 / 2`.
private theorem openReveal_typed_binding_prob (n : ℕ) :
    (Experiment.succProbability
      ((openingCommitmentZMod openRevealCom constOne n).toScheme.bindingExperiment
        (badH5BindingReduction (openRevealSetup.toTyped constHitAdv n))) : ℝ) = 1 / 2 := by
  have h := succProbability_bindingGame_badH5BindingReductionWord_eq openRevealSetup constHitAdv n
  change ((1 : ℕ) : ℝ) *
      (Experiment.succProbability
        ((openingCommitmentZMod openRevealCom constOne n).toScheme.bindingExperiment
          (badH5BindingReduction (openRevealSetup.toTyped constHitAdv n))) : ℝ) =
    ((dyadicSize 1 : ℕ) : ℝ) *
      (Game.succProbability
        (openRevealCom.toCommitmentScheme.bindingGame openRevealCom.keyDist
          (badH5BindingReductionWord openRevealSetup constHitAdv) n) : ℝ) at h
  have hp : (Game.succProbability
      (openRevealCom.toCommitmentScheme.bindingGame openRevealCom.keyDist
        (badH5BindingReductionWord openRevealSetup constHitAdv) n) : ℝ) = 1 / 4 := by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) (openReveal_binding_prob_pos n)
    simpa using this
  rw [dyadicSize_one, hp] at h
  norm_num at h
  exact h

/-! ### 5. IV-collision boundaries, assumption witnesses, and decoupling theorems -/

private theorem negligible_zero_fn : Negligible (fun _ : ℕ => (0 : ℝ≥0)) := fun _ => by simp

private theorem counterSetup_ivCollision_zero (n : ℕ) :
    Game.succProbability (ivCollisionWordGame counterSetup n) = 0 := by
  have h : ivCollisionWordGame counterSetup n = PMF.pure false := by
    simp [ivCollisionWordGame, counterSetup, mkTwoTokenSetup, openRevealCom, constTwo,
      List.range_succ]
  simp [h, Game.succProbability]

private theorem collidingSetup_ivCollision_one (n : ℕ) :
    Game.succProbability (ivCollisionWordGame collidingSetup n) = 1 := by
  have h : ivCollisionWordGame collidingSetup n = PMF.pure true := by
    simp [ivCollisionWordGame, collidingSetup, mkTwoTokenSetup, openRevealCom, constTwo,
      List.range_succ]
  simp [h, Game.succProbability]

example (n : ℕ) :
    g85IvCollisionProb (counterSetup.toTyped repeatQueryAdv n) = 0 := by
  rw [g85IvCollisionProb_toTyped_eq, counterSetup_ivCollision_zero]
  simp

private theorem openRevealCom_hiding :
    openRevealCom.toCommitmentScheme.ComputationalHiding openRevealCom.keyDist := by
  intro A _
  refine negligible_of_le negligible_zero_fn fun n => ?_
  have hEq :
      openRevealCom.toCommitmentScheme.hidingGame openRevealCom.keyDist A false n =
        openRevealCom.toCommitmentScheme.hidingGame openRevealCom.keyDist A true n := by
    simp only [CommitmentScheme.hidingGame, CommitmentScheme.hidingForKey,
      WordOpeningCommitment.toCommitmentScheme, openRevealCom]
  simp [Game.advantage, hEq]

private theorem msgLeakCom_binding :
    msgLeakCom.toCommitmentScheme.Binding msgLeakCom.keyDist := by
  intro A _
  refine negligible_of_le negligible_zero_fn fun n => ?_
  have hEq :
      msgLeakCom.toCommitmentScheme.bindingGame msgLeakCom.keyDist A n = PMF.pure false := by
    simp only [CommitmentScheme.bindingGame, WordOpeningCommitment.toCommitmentScheme,
      msgLeakCom, CommitmentScheme.isBindingCollision, PMF.monad_bind_eq_bind]
    have hfalse : ∀ x : WordBindingCollision,
        (let (c, (m0, _), (m1, _)) := x
         decide (m0 ≠ m1) && decide (m0 = c) && decide (m1 = c)) = false := by
      rintro ⟨c, ⟨m0, _⟩, ⟨m1, _⟩⟩
      by_cases h1 : m0 = c <;> by_cases h2 : m1 = c <;> simp [h1, h2]
    have hinner (k : ℕ × List Bool) :
        ((ProbComp.eval (A n (encProd encUnary encBits k))).bind fun out =>
          PMF.pure (let (c, (m0, _), (m1, _)) := out
            decide (m0 ≠ m1) && decide (m0 = c) && decide (m1 = c))) = PMF.pure false := by
      simp only [hfalse, PMF.bind_const]
    have hinner' (k : ℕ × List Bool) := hinner k
    refine (congrArg (PMF.bind _) (funext fun k => hinner' k)).trans (PMF.bind_const _ _)
  simp [Game.succProbability, hEq]

-- Ordinary-`import` unfolding checks for `@[expose]` definitions and `DecidableEq`.
example :
    decide ((⟨[], [], [], []⟩ : WordCRTToken) = ⟨[], [], [], []⟩) = true ∧
    decide ((⟨[], []⟩ : WordCRTInput) = ⟨[], []⟩) = true ∧
    WordCRTAdversary.toTyped constHitAdv 1 1 1 1 0 0 [] Fin.elim0 =
      liftWordH5 1 1 1 1 (constHitAdv 0 (encWordCRTInput ⟨[], []⟩)) ∧
    (badH5HidingReductionWord openRevealSetup constHitAdv).guess = (fun n stateWord cStar => do
      let st := wordBadH5HidingStateDecoder.decode stateWord
      if h : st.active ∧ st.jStar < openRevealSetup.qTok n then
        (badH5HidingReduction (openRevealSetup.toTyped constHitAdv n)).guess
          ⟨st.ck, ⟨st.jStar, h.2⟩⟩ cStar
      else
        return false) ∧
    badH5BindingReductionWord openRevealSetup constHitAdv = (fun n keyWord => do
      let ck := ((Decoder.pair Decoder.unary Decoder.bits).decode keyWord).2
      let j ← ProbComp.sampleDyadicIndex (openRevealSetup.qTok n)
      if j < openRevealSetup.qTok n then
        let col ← badH5BindingReduction (openRevealSetup.toTyped constHitAdv n) ck
        return (col.commitment, (encCommitMsg col.msg₀, zmodToBits col.opening₀),
          (encCommitMsg col.msg₁, zmodToBits col.opening₁))
      else
        return ([], ([], []), ([], []))) := by
  refine ⟨by decide, by decide, rfl, rfl, rfl⟩

end CslibFrontierTests.Crypto.AnonymousTokenCRTDecouplingPolyTime
