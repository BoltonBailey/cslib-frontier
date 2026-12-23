/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MAC.VariableLength.Concrete
import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle.Concrete
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Efficient.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime
import CslibFrontier.Crypto.Computational.ZeroKnowledge.Amplification.Concrete

/-!
# Concrete Sigma-Protocol PoK and ZK Amplification Tests

Consolidated concrete witnesses for variable-length MAC word-ROM Sigma PoK and ZK amplification.
-/

set_option linter.privateModule false

section

namespace CslibFrontierTests.Crypto.ConcreteVarMacWordRomSigmaPoK

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.BlockwiseMAC
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Cslib.Crypto.Protocols.SigmaProtocol
open Turing.MultiTapeTM
open scoped ENNReal NNReal

/- ### Section 1: Concrete VarMAC (`fixed12MAC`) query expansion and breaks -/

private noncomputable def fixed12MAC : MACScheme where
  msgLen _ := 12
  msgLen_polyTime := by realize_ppt
  keyGen _ := pure [true, false]
  sign sk msg := pure (sk ++ msg)
  verify sk msg tag := decide (tag = sk ++ msg)
  keyGen_ppt := by realize_ppt
  sign_ppt := by realize_ppt
  verify_polyTime := by realize_ppt
  verify_sign _ _ _ _ _ tag htag := by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
    simp [htag]

private theorem fixed12_fieldWidth (n : ℕ) : fieldWidth (fixed12MAC.msgLen n) = 3 := by
  simp [fixed12MAC, fieldWidth]

private example :
    Game.WithinQueries 0 6
      (fixed12MAC.blockwiseBoundedReduction fullEncoder (fun _ => 14)
        (fixed12MAC.swapBlocksAdversary.toForger fun _ _ => 10)) := by
  have hwithin :
      BlockwiseMACForger.WithinQueries 0 (1, 6)
        (fixed12MAC.swapBlocksAdversary.toForger fun _ _ => 10) := by
    simpa [fixed12_fieldWidth] using withinQueries_swapBlocksAdversary fixed12MAC (fun _ _ => 10) 0
  simpa using
    isQueryBounded_blockwiseBoundedReduction fixed12MAC fullEncoder (fun _ => 14) _ 0 1 6 hwithin

private example :
    Game.WithinQueries 0 12
      (fixed12MAC.blockwiseBoundedReduction fullEncoder (fun _ => 14)
        (fixed12MAC.mixBlocksAdversary.toForger fun _ _ => 10)) := by
  have hwithin :
      BlockwiseMACForger.WithinQueries 0 (2, 6)
        (fixed12MAC.mixBlocksAdversary.toForger fun _ _ => 10) := by
    simpa [fixed12_fieldWidth] using withinQueries_mixBlocksAdversary fixed12MAC (fun _ _ => 10) 0
  simpa using
    isQueryBounded_blockwiseBoundedReduction fixed12MAC fullEncoder (fun _ => 14) _ 0 2 6 hwithin

private example :
    ¬ Game.SuccWithin
      (fun (F : BlockwiseMACForger) n =>
        ProbComp.eval (fixed12MAC.blockwiseGame noIndexEncoder F.toAdversary n))
      BlockwiseMACForger.WithinQueries (fun _ _ => (3 : ℝ≥0) / 4) :=
  not_succWithin_blockwiseGame_noIndex fixed12MAC ⟨0, by decide, by norm_num⟩

private example :
    ¬ Game.SuccWithin
      (fun (F : BlockwiseMACForger) n =>
        ProbComp.eval (fixed12MAC.blockwiseGame noLengthEncoder F.toAdversary n))
      BlockwiseMACForger.WithinQueries (fun _ _ => (3 : ℝ≥0) / 4) :=
  not_succWithin_blockwiseGame_noLength fixed12MAC ⟨0, by decide, by norm_num⟩

private example :
    ¬ Game.SuccWithin
      (fun (F : BlockwiseMACForger) n =>
        ProbComp.eval (fixed12MAC.blockwiseGame noIdentifierEncoder F.toAdversary n))
      BlockwiseMACForger.WithinQueries (fun _ _ => (3 : ℝ≥0) / 4) :=
  not_succWithin_blockwiseGame_noIdentifier fixed12MAC ⟨0, by decide, by norm_num⟩

/- ### Section 2: Concrete WordROM (`malleableScheme`) 1-query SUF/EUF separation -/

private def encUnitDigest : Unit ↪ List Bool where
  toFun _ := []
  inj' _ _ _ := rfl

private noncomputable def malleableScheme :
    ℕ → Scheme (List Bool) Unit (List Bool) (List Bool) (List Bool) Unit := fun _ =>
  { keyGen := PMF.pure ([true, false], ())
    SignCoins := Unit
    signCoins := fun _ _ => PMF.pure ()
    sign := fun _ msg _ => pure msg
    verify := fun pk msg sig => pure (decide (sig = msg ∨ sig = pk ++ msg)) }

private def pkPrefixTweak : ℕ → List Bool → List Bool → List Bool :=
  fun _ pk sig => pk ++ sig

private def msgConst : ℕ → List Bool := fun _ => [false]
private def replyCap : ℕ → ℕ := fun n => n + 1

private theorem replyCap_poly : ComputableInPolyTime replyCap encUnary encUnary := by
  unfold replyCap
  fun_prop

private theorem msgConst_poly : ComputableInPolyTime msgConst encUnary encBits := by
  unfold msgConst
  fun_prop

private theorem pkPrefixTweak_poly :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => pkPrefixTweak p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) encBits := by
  realize_ppt [pkPrefixTweak]

private theorem pkPrefixTweak_distinct_and_valid (n : ℕ) :
    ∀ keys ∈ (malleableScheme n).keyGen.support,
      ∀ sc ∈ ((malleableScheme n).signCoins keys.2 (msgConst n)).support,
      ∀ out ∈ ((OracleComp.interpret (ROMSignature.oracle Unit)
        ((malleableScheme n).sign keys.2 (msgConst n) sc)).run []).support,
      out.1.length ≤ replyCap n ∧
        pkPrefixTweak n keys.1 out.1 ≠ out.1 ∧
        ∀ ver ∈ ((OracleComp.interpret (ROMSignature.oracle Unit)
          ((malleableScheme n).verify keys.1 (msgConst n)
            (pkPrefixTweak n keys.1 out.1))).run out.2).support,
          ver.1 = true := by
  intro ⟨pk, sk⟩ hkeys sc hsc out hout
  simp only [malleableScheme, PMF.mem_support_pure_iff, Prod.mk.injEq] at hkeys
  rcases hkeys with ⟨rfl, _⟩
  cases sk
  cases sc
  clear hsc
  simp only [malleableScheme, OracleComp.interpret_pure, StateT.run_pure,
    PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hout
  subst hout
  refine ⟨by simp [msgConst, replyCap], by simp [pkPrefixTweak, msgConst], fun ver hver => ?_⟩
  simp only [malleableScheme, OracleComp.interpret_pure, StateT.run_pure,
    PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hver
  subst hver
  simp [pkPrefixTweak]

private example :
    wordEufCmaGame encUnitDigest (malleableScheme 0)
      (tweakForger replyCap msgConst pkPrefixTweak 0) = PMF.pure false :=
  wordEufCmaGame_tweakForger encUnitDigest (malleableScheme 0) replyCap msgConst pkPrefixTweak 0

private example :
    wordSufCmaGame encUnitDigest (malleableScheme 0)
      (tweakForger replyCap msgConst pkPrefixTweak 0) = PMF.pure true :=
  wordSufCmaGame_tweakForger_eq_one encUnitDigest (malleableScheme 0) replyCap msgConst
    pkPrefixTweak 0 (pkPrefixTweak_distinct_and_valid 0)

private example :
    ¬ Game.SuccWithin
      (fun forger n => wordSufCmaGame encUnitDigest (malleableScheme n) (forger n))
      Game.WithinAllQueries (fun _ _ => (3 : ℝ≥0) / 4) :=
  not_succWithin_wordSufCmaGame_of_malleable
    (withinAllQueries_tweakForger replyCap msgConst pkPrefixTweak 0)
    (pkPrefixTweak_distinct_and_valid 0) (by norm_num)

private example : ¬ SUFCMA (fun _ => encUnitDigest) malleableScheme :=
  not_sufCma_of_malleable (fun _ => encUnitDigest) malleableScheme replyCap msgConst pkPrefixTweak
    replyCap_poly msgConst_poly pkPrefixTweak_poly
    (Filter.Frequently.of_forall pkPrefixTweak_distinct_and_valid)

/- ### Section 3: Concrete Sigma witnessless soundness & `1 / 4` guessing break -/

private instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩

private abbrev zmod2Refl : ZMod 2 ↪ ZMod 2 := Function.Embedding.refl _

private def encZMod2 : ZMod 2 ↪ List Bool where
  toFun z := [decide (z = 1)]
  inj' a b h := by fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

private def zmod2Enc :
    Encoding Unit (fun _ => ZMod 2) (fun _ => ZMod 2) (fun _ => ZMod 2) (fun _ => ZMod 2) where
  index := encFinEnum Unit
  statement _ := encZMod2
  commitment _ := encZMod2
  challenge _ := encZMod2
  response _ := encZMod2

private noncomputable def zmod2ZeroProto :
    Unit → SigmaProtocol (ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2) :=
  fun _ => schnorr zmod2Refl (0 : ZMod 2)

private noncomputable def zmod2Sim :
    ∀ _ : Unit, ZMod 2 → ZMod 2 → PMF (ZMod 2 × ZMod 2) :=
  fun _ y c => PMF.pure (c * y, 0)

private theorem zmod2Sim_accepts (y c : ZMod 2)
    (tz : ZMod 2 × ZMod 2) (htz : tz ∈ (zmod2Sim () y c).support) :
    (zmod2ZeroProto ()).Accepts y tz.1 c tz.2 := by
  rw [zmod2Sim, PMF.mem_support_pure_iff] at htz
  subst htz
  simp only [zmod2ZeroProto, schnorr_accepts_iff, zmod2Refl, Function.Embedding.refl_apply,
    smul_zero]
  fin_cases y <;> fin_cases c <;> decide

private noncomputable def zmod2SampleChall : Unit → ProbComp (ZMod 2) := fun _ => do
  let bs ← BitString.sampleList 1
  return if bs == [true] then 1 else 0

private noncomputable def zmod2HalfWordSim :
    Unit × List Bool × List Bool → ProbComp (List Bool × List Bool) :=
  fun input => do
    let bs ← BitString.sampleList 1
    let tWord := if (input.2.1 == [true]) && (input.2.2 == [true]) then [true] else [false]
    return (if bs == [true] then tWord else [], [false])

private theorem eval_sampleList_one_bind_apply {α : Type} (f : List Bool → PMF α) (a : α) :
    ((ProbComp.eval (BitString.sampleList 1)).bind f) a =
      2⁻¹ * f [true] a + 2⁻¹ * f [false] a := by
  conv_lhs =>
    rw [BitString.eval_sampleList, show (1 : ℕ) = 0 + 1 from rfl,
      BitString.uniformList_succ, BitString.uniformList_zero]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_apply, PMF.bind_apply,
    PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, tsum_fintype, Fintype.sum_bool]

private theorem zmod2SampleChall_ppt :
    IsPPTOn zmod2Enc.index encBits fun i => zmod2Enc.challenge i <$> zmod2SampleChall i := by
  have heq : (fun i => zmod2Enc.challenge i <$> zmod2SampleChall i) =
      (fun _ => do
        let bs ← BitString.sampleList 1
        pure (if bs == [true] then [true] else [false])) := by
    funext i
    simp only [zmod2SampleChall, zmod2Enc, map_bind]
    congr 1; funext bs
    by_cases h : bs == [true]
    · simp only [h, ↓reduceIte]; rw [map_pure]; rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; rw [map_pure]; rfl
  rw [heq]
  change IsPPTOn (encFinEnum Unit) encBits _
  realize_ppt

private theorem zmod2HalfWordSim_ppt :
    IsPPTOn (encSimulatorWordInput zmod2Enc.index) (encProd encBits encBits)
      zmod2HalfWordSim := by
  realize_ppt [zmod2HalfWordSim]

private theorem zmod2HalfWordSim_close :
    WordSimulatorRealizedBy zmod2Enc zmod2Sim zmod2HalfWordSim
      (fun _ => (2⁻¹ : ℝ≥0∞)) := by
  intro i y c E
  cases i
  have hideal :
      ((zmod2Sim () y c).map (Prod.map (zmod2Enc.commitment ()) (zmod2Enc.response ()))) =
        PMF.pure (encZMod2 (c * y), [false]) := by
    simp only [zmod2Sim, PMF.map, PMF.pure_bind, Function.comp_apply, Prod.map_apply, zmod2Enc]
    rw [show encZMod2 0 = [false] by decide]
  rw [hideal, PMF.toOuterMeasure_pure_apply]
  split_ifs with hmem
  · have hhalf : (2⁻¹ : ℝ≥0∞) ≤
        ProbComp.eval (zmod2HalfWordSim ((), zmod2Enc.statement () y, zmod2Enc.challenge () c))
          (encZMod2 (c * y), [false]) := by
      rw [zmod2HalfWordSim, ProbComp.eval_bind, eval_sampleList_one_bind_apply]
      have htarget :
          (if (zmod2Enc.statement () y == [true] && zmod2Enc.challenge () c == [true]) = true
            then [true] else [false]) = encZMod2 (c * y) := by
        fin_cases y <;> fin_cases c <;> decide
      simp only [ProbComp.eval_pure, htarget, BEq.rfl, ↓reduceIte, PMF.pure_apply, mul_one]
      exact le_add_of_le_of_nonneg le_rfl zero_le
    have hle :
        ProbComp.eval
            (zmod2HalfWordSim ((), zmod2Enc.statement () y, zmod2Enc.challenge () c))
            (encZMod2 (c * y), [false]) ≤
          (ProbComp.eval
            (zmod2HalfWordSim ((), zmod2Enc.statement () y,
              zmod2Enc.challenge () c))).toOuterMeasure E := by
      rw [← PMF.toOuterMeasure_apply_singleton]
      exact (ProbComp.eval
        (zmod2HalfWordSim ((), zmod2Enc.statement () y,
          zmod2Enc.challenge () c))).toOuterMeasure.mono (Set.singleton_subset_iff.mpr hmem)
    calc
      (1 : ℝ≥0∞) = 2⁻¹ + 2⁻¹ := ENNReal.inv_two_add_inv_two.symm
      _ ≤ _ := add_le_add (hhalf.trans hle) le_rfl
  · exact zero_le

private example :
    (1 - (1 : ℝ≥0) / 2) / Fintype.card (ZMod 2) ≤ Game.succProbability
      ((PMF.pure (1 : ZMod 2)).bind fun y =>
        wordAcceptanceGame zmod2ZeroProto zmod2Enc () y
          (wordGuessingProver zmod2Enc zmod2SampleChall zmod2HalfWordSim) 0) :=
  one_sub_div_card_le_bind_wordAcceptanceGame (P := zmod2ZeroProto) (enc := zmod2Enc)
    (PMF.pure 1) (fun y hy _ _ tz htz => by
      rw [PMF.mem_support_pure_iff] at hy; subst hy; exact zmod2Sim_accepts 1 _ tz htz)
    zmod2HalfWordSim_close (errBound := (1 : ℝ≥0) / 2)
    (by rw [ENNReal.coe_div two_ne_zero]; simp) 0

private example :
    ¬ Game.SuccWithin (wordAcceptanceGame zmod2ZeroProto zmod2Enc () 1)
      (fun _ (_ : ℕ) A => A.IsPPT zmod2Enc.index) (fun _ _ => (1 : ℝ≥0) / 8) := by
  have hsub : (1 : ℝ≥0) - 1 / 2 = 1 / 2 := by
    rw [← NNReal.coe_inj, NNReal.coe_sub (by norm_num)]
    norm_num
  refine not_wordAcceptanceGame_succWithin_lt_one_sub_div_card (P := zmod2ZeroProto)
    (enc := zmod2Enc) 1 (fun _ _ tz htz => zmod2Sim_accepts 1 _ tz htz) zmod2HalfWordSim_close
    (errBound := (1 : ℝ≥0) / 2) (by rw [ENNReal.coe_div two_ne_zero]; simp) (κ := 0) (r := 0)
    (isPPT_wordGuessingProver zmod2SampleChall_ppt zmod2HalfWordSim_ppt) ?_
  rw [hsub]
  norm_num

private example :
    Game.SuccWithin (wordAcceptanceGame zmod2ZeroProto zmod2Enc () 1)
      (fun _ (_ : ℕ) A => A.IsPPT zmod2Enc.index) (fun _ _ => (Fintype.card (ZMod 2) : ℝ≥0)⁻¹) :=
  succWithin_wordAcceptanceGame_of_not_exists schnorr_specialSoundness 1
    (fun x hx => by simp at hx) _

end CslibFrontierTests.Crypto.ConcreteVarMacWordRomSigmaPoK

end

section

namespace CslibFrontierTests.Crypto.ConcreteZkAmplification

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Probability Cslib.Logic.PL Turing.MultiTapeTM
open scoped NNReal ENNReal

private def unsatFormula : CNF ℕ := [[(0, true)], [(0, false)]]

private theorem unsatFormula_not_mem_ThreeSAT : unsatFormula ∉ ThreeSAT := by
  rintro ⟨_, ⟨assign, hsat⟩⟩
  have heval := (CNF.eval_eq_true_iff assign unsatFormula).mp hsat
  have h0 := heval [(0, true)] (by simp [unsatFormula])
  have h1 := heval [(0, false)] (by simp [unsatFormula])
  cases h : assign 0 <;> simp [Clause.eval, Literal.eval, h] at h0 h1

private theorem unsatFormula_width :
    (unsatFormula.all fun c => decide (c.length ≤ 3)) = true := by
  decide

private noncomputable def coinVerifier (_ : ℕ) : FunctionOracleComp Unit Bool :=
  (fun bs => bs.all id) <$> ProbOracleComp.sample (BitString.sampleList 1)

private theorem acceptProb_coinVerifier_eq (n : ℕ) (P : Prover Unit) :
    acceptProb (coinVerifier n) P = 1 / 2 := by
  have hsingle : BitString.uniformList 1 [true] = 1 / 2 := by
    have hcard : (Finset.univ.filter fun r : Fin 1 → Bool => List.ofFn r = [true]).card = 1 := by
      decide
    have h := BitString.uniformList_map_apply id 1 [true]
    simp only [PMF.map_id, id_eq, hcard, Nat.cast_one] at h
    simp [h]
  simp only [acceptProb, Prover.run, coinVerifier, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_sample, BitString.eval_sampleList, PMF.map_comp, Function.comp_def,
    Prod.map_fst, PMF.map_apply]
  rw [tsum_eq_single [true] (fun bs hbs => by
    by_cases hmem : bs ∈ (BitString.uniformList 1).support
    · have hlen := BitString.length_of_mem_support_uniformList hmem
      rcases bs with _ | ⟨b, _ | ⟨_, _⟩⟩ <;> simp at hlen
      cases b
      · simp
      · exact False.elim (hbs rfl)
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hmem])]
  simp [hsingle]

/-- Concrete `Game.SuccWithin` sequential repetition (`(1 / 2) ^ 3`), negligible verifier
acceptance recovery, and singleton cheating-prover refutation (`P = Prover.const []`). -/
private theorem test_soundness_replicate_and_sharpness :
    Game.SuccWithin
      (soundnessGame fun n => (fun bs => bs.all id) <$> OracleComp.replicate 3 (coinVerifier n))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0) ^ 3) ∧
    Negligible (fun n =>
      (acceptProb ((fun bs => bs.all id) <$> OracleComp.replicate (n + 1) (coinVerifier n))
        (Prover.const [])).toNNReal) ∧
    ¬ Game.SuccWithin
      (soundnessGame fun n => (fun bs => bs.all id) <$> OracleComp.replicate 3 (coinVerifier n))
      (fun _ (_ : Unit) P => P = Prover.const []) (fun _ _ => 1 / 9) := by
  have hrep3 :
      Game.SuccWithin
        (soundnessGame fun n => (fun bs => bs.all id) <$> OracleComp.replicate 3 (coinVerifier n))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0) ^ 3) :=
    soundness_replicate_succWithin (fun _ => 3) (c := fun _ => 1 / 2) fun n P => le_of_eq (by
      simpa only [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_one,
        ENNReal.coe_ofNat] using acceptProb_coinVerifier_eq n P)
  have hrepN :
      Game.SuccWithin
        (soundnessGame fun n =>
          (fun bs => bs.all id) <$> OracleComp.replicate (n + 1) (coinVerifier n))
        (fun _ (_ : Unit) _ => True) (fun n _ => (1 / 2 : ℝ≥0) ^ (n + 1)) :=
    soundness_replicate_succWithin (fun n => n + 1) (c := fun _ => 1 / 2) fun n P => le_of_eq (by
      simpa only [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_one,
        ENNReal.coe_ofNat] using acceptProb_coinVerifier_eq n P)
  have hneg :
      Negligible fun n =>
        (acceptProb ((fun bs => bs.all id) <$> OracleComp.replicate (n + 1) (coinVerifier n))
          (Prover.const [])).toNNReal :=
    succWithin_acceptProb_negligible (fun _ => Prover.const []) (fun _ => ()) (fun _ => trivial)
      hrepN (negligible_pow_of_lt_one (by norm_num) Nat.le_succ)
  refine ⟨hrep3, hneg, not_soundness_replicate_succWithin_of_reset_attack (k := fun _ => 3)
    (p := 1 / 2) (n := 0) (r := ()) (Prover.const []) ?_ ?_ rfl
    (NNReal.coe_lt_coe.mp (by norm_num))⟩
  · intro st' hmem
    simp only [Prover.run, coinVerifier, ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample,
      PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨_, _, h⟩
    exact (Prod.ext_iff.mp h).2.symm
  · simpa only [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_one,
      ENNReal.coe_ofNat] using le_of_eq (acceptProb_coinVerifier_eq 0 (Prover.const [])).symm

/-- Non-trivial `WithinSingle` invariant instantiation of
`soundness_replicate_succWithin_of_initInvariant`. -/
private theorem test_soundness_replicate_of_initInvariant :
    Game.SuccWithin
      (soundnessGame fun n => (fun bs => bs.all id) <$> OracleComp.replicate 3 (coinVerifier n))
      (fun _ (_ : Unit) P => P = ⟨Bool, true, fun _ _ => PMF.pure ([], false)⟩)
      (fun _ _ => (1 / 2 : ℝ≥0) ^ 3) := by
  refine soundness_replicate_succWithin_of_initInvariant
    (WithinSingle := fun _ (_ : Unit) P =>
      ∃ b : Bool, P = ⟨Bool, b, fun _ _ => PMF.pure ([], false)⟩)
    (fun _ => 3) (c := fun _ _ => 1 / 2)
    (fun _ _ P st ⟨_, hb⟩ _ => by subst hb; exact ⟨st, rfl⟩)
    (fun _ _ P h => ⟨true, h⟩) fun n _ P _ => by
      rw [succProbability_soundnessGame, acceptProb_coinVerifier_eq n P]
      simp only [ENNReal.toNNReal_div, ENNReal.toNNReal_one, ENNReal.toNNReal_ofNat, le_refl]

/-- Concrete ground `ZKProof` instance for `∅` with soundness `(1 / 3) ^ (n + 1)` for testing
`ZKProof.succWithin` and `ZKProof.negligibleSoundness_of_le_pow`. -/
private noncomputable def emptySeqZKProof :
    ZKProof encBits (∅ : Set (List Bool)) (fun n => (1 / 3 : ENNReal) ^ (n + 1)) where
  verifier _ _ := pure false
  prover _ _ _ :=
    { State := GMW.TwoRoundState
      init := .init
      respond := fun q s => PMF.pure (GMW.twoRoundStep (fun _ => []) (fun _ => []) q.2 s) }
  isWitness _ _ := false
  polyTime_isWitness := ComputableInPolyTime.const false
  polyBalanced_isWitness := ⟨fun _ => 0, .const 0, fun _ h => Bool.noConfusion h⟩
  mem_iff_exists_witness a := by simp
  isOraclePPT_verifier := (ComputableInPolyTime.const false).isOraclePPTOn
  interact _ _ _ prog :=
    Prod.fst <$> GMW.runTwoRound (fun _ => []) (fun _ => []) prog .init
  eval_interact _ _ _ prog :=
    (ProbComp.eval_map _ _).trans
      (congrArg (PMF.map Prod.fst)
        (GMW.eval_runTwoRound (fun _ => []) (fun _ => []) prog .init))
  isPPT_interact {Vstar} hV := by
    let eAux := encProd encUnary (encProd encBits (encProd encBits encBits))
    have hrun := GMW.isPPTOn_runTwoRound hV
      (input := eAux)
      (prepare := fun p : ℕ × List Bool × List Bool × List Bool => (p.1, p.2.1, p.2.2.2))
      (reply1 := fun _ => []) (reply2 := fun _ => []) (bound := fun _ => 0)
      ((ComputableInPolyTime.fst _ _).prod
        (((ComputableInPolyTime.snd _ _).fst').prod ((ComputableInPolyTime.snd _ _).snd').snd'))
      (ComputableInPolyTime.const []) (ComputableInPolyTime.const []) (ComputableInPolyTime.const 0)
      (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    exact hrun.map (ComputableInPolyTime.fst _ _)
  complete _ _ _ hw := Bool.noConfusion hw
  sound _ _ _ P := by simp [acceptProb, Prover.run]
  zero_knowledge {_} _ :=
    ⟨fun _ _ _ => pure [], (ComputableInPolyTime.const []).isPPTOn,
      fun _ _ _ _ _ _ hw => Bool.noConfusion (hw 0)⟩

/-- Ground instantiation of `ZKProof.succWithin` and `ZKProof.negligibleSoundness_of_le_pow` on
`emptySeqZKProof`. -/
private theorem test_zkProof_succWithin :
    Game.SuccWithin (soundnessGame fun n => emptySeqZKProof.verifier n [])
      (fun _ (_ : Unit) _ => True) (fun n _ => (1 / 3 : ℝ≥0) ^ (n + 1)) ∧
      emptySeqZKProof.NegligibleSoundness := by
  refine ⟨?_, emptySeqZKProof.negligibleSoundness_of_le_pow (c := 1 / 3) (by norm_num)
    Nat.le_succ fun _ => by
      have hcoe : ((1 / 3 : ℝ≥0) : ENNReal) = 1 / 3 := by
        rw [show (1 / 3 : ℝ≥0) = (3 : ℝ≥0)⁻¹ from one_div 3,
          ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat, ← one_div]
      rw [hcoe, Nat.succ_eq_add_one]⟩
  simpa only [ENNReal.toNNReal_pow, ENNReal.toNNReal_div, ENNReal.toNNReal_one,
    ENNReal.toNNReal_ofNat] using
    emptySeqZKProof.succWithin (fun _ => ENNReal.pow_ne_top (by norm_num))
      (fun _ => []) (fun _ => by simp)

/-- Concrete `(1 / 3) ^ 3 = 1 / 27` GMW soundness and singleton-class `1 / 8` / `1 / 64`
cheating-prover sharpness attacks on `unsatFormula`. -/
private theorem test_gmw_succWithin_and_cheat_sharpness :
    let gen : List Bool → List Bool := fun s => List.replicate (3 * s.length + 1) false
    let len : ℕ → ℕ := fun m => 3 * m + 1
    let cheat : ℕ → Prover Unit := fun n =>
      GMW.gmwFixedChallengeCheatProver gen (n + 7) (len (n + 7)) unsatFormula
    Game.SuccWithin
      (soundnessGame fun n => GMW.gmwSeqVerifier gen len id (fun _ => 3) n unsatFormula)
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 3 : ℝ≥0) ^ 3) ∧
    ¬ Game.SuccWithin
      (soundnessGame fun n => GMW.gmwVerifier gen len id n unsatFormula)
      (fun n (_ : Unit) P => P = cheat n) (fun _ _ => 1 / 9) ∧
    ¬ Game.SuccWithin
      (soundnessGame fun n => GMW.gmwSeqVerifier gen len id (fun _ => 2) n unsatFormula)
      (fun n (_ : Unit) P => P = cheat n) (fun _ _ => 1 / 65) := by
  intro gen len cheat
  refine ⟨GMW.gmwSeqVerifier_succWithin (fun _ => List.length_replicate) (fun _ => le_rfl)
      id (fun _ => unsatFormula) (fun _ => unsatFormula_not_mem_ThreeSAT),
    GMW.not_gmwVerifier_succWithin (Within := fun n (_ : Unit) P => P = cheat n)
      id (fun _ => unsatFormula) (n := 0) (r := ())
      (by simp [gen, len]) unsatFormula_width rfl (NNReal.coe_lt_coe.mp (by norm_num)),
    GMW.not_gmwSeqVerifier_succWithin (Within := fun n (_ : Unit) P => P = cheat n)
      (k := fun _ => 2) id (fun _ => unsatFormula) (n := 0) (r := ())
      (by simp [gen, len]) unsatFormula_width rfl (NNReal.coe_lt_coe.mp (by norm_num))⟩

private def satFormula : CNF ℕ := [[(0, true), (1, false)]]

private theorem satFormula_verified : ThreeSAT.verifier (satFormula, [true, false]) = true := by
  decide

private noncomputable def dummyVstar : ℕ → CNF ℕ → List Bool → FunctionOracleComp Unit
    (List Bool) :=
  fun _ _ _ => pure []

private theorem isOraclePPTOn_dummyVstar :
    IsOraclePPTOn (encInstanceAuxInput encCNF) encBits
      (fun (n, x, aux) => dummyVstar n x aux) :=
  (ComputableInPolyTime.const []).isOraclePPTOn

/-- Non-trivial `< 1` instantiation of `GMW.gmwSeqView_indistinguishableWithin_of_reduction_within`
on `satFormula` using `generator := id`, `length := id`, `k := fun _ => 1`, `δ := 0`, and
distinct auxiliary inputs `z := []`, `z' := [true]`, giving bound `(7 / 8 : ℝ≥0) ^ (n + 1) < 1`. -/
private theorem test_gmwSeqView_indistinguishableWithin_finite :
    Game.IndistinguishableWithin
      (fun (D : ZKDistinguisher (CNF ℕ)) n => distinguishingGame
        (zkRealView (GMW.gmwSeqProver id (n + 7) (n + 7) satFormula [true, false] 1)
          (dummyVstar n satFormula []))
        (D n satFormula [true]))
      (fun (D : ZKDistinguisher (CNF ℕ)) n => distinguishingGame
        (ProbComp.eval
          (GMW.gmwSeqSimulator encCNF id id id (fun _ => 1) dummyVstar n satFormula []))
        (D n satFormula [true]))
      (fun _ (_ : Unit) _ => True)
      (fun n _ => (7 / 8 : ℝ≥0) ^ (n + 1)) := by
  have h := GMW.gmwSeqView_indistinguishableWithin_of_reduction_within
    (Resource := Unit) (TargetResource := Unit) (α := CNF ℕ) (enc := encCNF)
    (WithinZK := fun _ (_ : Unit) _ => True) (WithinPRG := fun _ (_ : Unit) _ => True)
    (mapRes := fun _ r => r) id id id (fun _ => 1) isOraclePPTOn_dummyVstar
    (a := fun _ => satFormula) (w := fun _ => [true, false])
    (z := fun _ => []) (z' := fun _ => [true])
    (fun _ => satFormula_verified) (δ := fun _ _ => 0)
    (fun _ _ _ _ => trivial) fun n _ D _ => by
      simp only [ProbComp.eval_bind, ProbComp.eval_map, PMF.map_id, id_eq,
        Game.advantage_self, le_refl]
  simpa only [id_eq, Nat.cast_one, one_mul, mul_zero, add_zero] using h

end CslibFrontierTests.Crypto.ConcreteZkAmplification

end
