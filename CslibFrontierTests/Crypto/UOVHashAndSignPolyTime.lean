/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Tests for polynomial-time ROM UOV hash-and-sign reduction witnesses

Exercises `Cslib.Crypto.UOV.HashAndSign` (`HashAndSignPolyTime`) via a `module` client with
ordinary imports:
* checked `rfl` word-layout equalities for `encWordOptPair`, `encTrapdoorInput`,
  `encVerifyQueryInput`, and `encVerifyCheckInput`;
* checked decoding round-trips and domain-separation boundaries for `decodePreimageWord`,
  `decodeSaltedSig`, `parseSaltedQuery?`, `decodeWordPSReply`, `decodeWordPSReplyList`,
  `parseWordTag?`, and `parseSaltedTagQuery?`, plus malformed non-codeword rejection;
* a concrete PPT `WordTrapdoorPreimageSystem` (`idWordTrapdoorSys`) proving unconditionally that
  `WordPreimageSimulatable idWordTrapdoorSys` holds (`advantage = 0`) while
  `¬ WordPreimageResistant idWordTrapdoorSys` via an explicit PPT inverter (`succProbability = 1`),
  and a failing-inversion system (`noneWordTrapdoorSys`) witnessing
  `¬ WordPreimageSimulatable noneWordTrapdoorSys` (`advantage = 1`);
* concrete salt-width boundary checks (`¬ Negligible` at salt length `0` vs `Negligible` at linear
  salt `n`) and conditional instantiations of `wordDetScheme_eufCma_of_wordPreimageSimulatable`,
  `wordSaltedScheme_eufCma_of_wordPreimageSimulatable`, `isPPT_detCommitmentBindingReductionWord`,
  `isPPT_saltedCommitmentBindingReductionWord`,
  `negligible_romExtractedConservationWord_detScheme_of_wordPreimageSimulatable`, and
  `negligible_romExtractedConservationWord_saltedScheme_of_wordPreimageSimulatable`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UOVHashAndSignPolyTime

open Cslib Cslib.Crypto Cslib.Crypto.UOV.HashAndSign Cslib.Crypto.AnonymousToken
open Cslib.Crypto.AnonymousToken.Conservation Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Word-layout equalities and checked domain-separated decoders -/

example (p : List Bool × Option (List Bool)) :
    encWordOptPair p = encPair encBits (encOption encBits) p :=
  rfl

example (p : ℕ × List Bool × List Bool) :
    encTrapdoorInput p = encPair encUnary (encPair encBits encBits) p :=
  rfl

example (p : (ℕ × List Bool) × List Bool × List Bool) :
    encVerifyQueryInput p =
      encPair (encPair encUnary encBits) (encPair encBits encBits) p :=
  rfl

example (p : ((ℕ × List Bool) × List Bool × List Bool) × List Bool) :
    encVerifyCheckInput p = encPair encVerifyQueryInput encBits p :=
  rfl

-- `wordDetScheme` and `wordSaltedScheme` bodies are exposed cleanly to ordinary-import clients.
example (sys : WordTrapdoorPreimageSystem) (n : ℕ) :
    (wordDetScheme sys n).SignCoins = Unit :=
  rfl

example (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ) (n : ℕ) :
    (wordSaltedScheme sys saltLen n).SignCoins =
      (BitString (saltLen n) × (BitString (sys.targetLen n) → Option (List Bool))) :=
  rfl

example (xOpt : Option (List Bool)) :
    decodePreimageWord (encOption encBits xOpt) = xOpt := by
  cases xOpt <;> rfl

example (sLen : ℕ) (r : BitString sLen) (xOpt : Option (List Bool)) :
    decodeSaltedSig sLen (encWordOptPair (encBitString sLen r, xOpt)) = (r, xOpt) :=
  decodeSaltedSig_encPair sLen r xOpt

example (sLen : ℕ) (m : List Bool) (r : BitString sLen) :
    parseSaltedQuery? sLen (encPair encBits encBits (m, encBitString sLen r)) = some (m, r) :=
  parseSaltedQuery?_encPair sLen m r

-- Salt words with wrong bit-length (`≠ sLen`) are rejected cleanly (`none`) by `parseSaltedQuery?`.
example :
    parseSaltedQuery? 2 (encPair encBits encBits ([true], [false])) = none := by
  simp [parseSaltedQuery?, encPair, isValidWordPair, undelimit, dropDelimited, frame]

example (tLen : ℕ) (y : BitString tLen) (xOpt : Option (List Bool)) :
    decodeWordPSReply tLen (encPair encBits (encOption encBits) (encBitString tLen y, xOpt)) =
      (y, xOpt) :=
  decodeWordPSReply_encPair tLen y xOpt

example (x : List Bool) :
    decodeWordPSReplyList 2
        (encPair encBits (encOption encBits) ([true, false], some x)) =
      ([true, false], some x) :=
  decodeWordPSReplyList_encPair (p := ([true, false], some x)) rfl

example (c : List Bool) (t : ℕ) :
    parseWordTag? (wordTag c t) = some (c, t) :=
  parseWordTag?_wordTag c t

example (sLen : ℕ) (c : List Bool) (t : ℕ) (r : BitString sLen) :
    parseSaltedTagQuery? sLen (encPair encBits encBits (wordTag c t, encBitString sLen r)) =
      some ((c, t), r) :=
  (parseSaltedTagQuery?_eq_some_iff sLen _ c t r).mpr rfl

-- An unframed `[true]` without a stop bit is rejected cleanly (`none`) by `parseWordTag?`.
example : parseWordTag? [true] = none := by
  simp [parseWordTag?, isValidWordPair, undelimit, dropDelimited, frame]

/-! ### 2. Concrete trapdoor system (`WordPreimageSimulatable` vs `WordPreimageResistant`) -/

/-- Identity bitstring padding function `s ↦ (s ++ 0^n)[0..n)`, total and computable in
polynomial time. -/
private def idPadWord (n : ℕ) (s : List Bool) : List Bool :=
  (s ++ List.replicate n false).take n

private theorem idPadWord_length (n : ℕ) (s : List Bool) :
    (idPadWord n s).length = n := by
  simp [idPadWord]

private theorem idPadWord_of_length {n : ℕ} {s : List Bool} (hs : s.length = n) :
    idPadWord n s = s := by
  simp [idPadWord, List.take_append_of_le_length (le_of_eq hs.symm), hs]

private theorem computableInPolyTime_idPadWord :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => idPadWord p.1 p.2.2)
      encTrapdoorInput encBits := by
  have hn : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1)
      encTrapdoorInput encUnary :=
    ComputableInPolyTime.fst _ _
  have hs : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2)
      encTrapdoorInput encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hrep : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => List.replicate p.1 false)
      encTrapdoorInput encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp hn
  have happ : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => p.2.2 ++ List.replicate p.1 false)
      encTrapdoorInput encBits :=
    ComputableInPolyTime.bitsAppend hs hrep
  exact ComputableInPolyTime.bitsTakeWithInput happ hn

/-- Concrete PPT word-level trapdoor system using identity evaluation and deterministic inversion:
every sample matches real inversion identically (`WordPreimageSimulatable`), yet a trivial PPT
inverter recovers preimages with probability `1` (`¬ WordPreimageResistant`). -/
private noncomputable def idWordTrapdoorSys : WordTrapdoorPreimageSystem where
  keyGen _ := pure ([], [])
  targetLen n := n
  eval n _ s := idPadWord n s
  invert _ _ y := pure (some y)
  samplePreimage n _ := BitString.sampleList n
  keyGen_ppt := (ComputableInPolyTime.const ([], [])).isPPTOn
  targetLen_poly := ComputableInPolyTime.id'
  eval_poly := computableInPolyTime_idPadWord
  eval_length n _ s := idPadWord_length n s
  invert_ppt := by
    have hsnd : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => some p.2.2)
        encTrapdoorInput (encOption encBits) := by
      fun_prop
    exact hsnd.isPPTOn
  samplePreimage_ppt := by
    have hfst : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
        (encPair encUnary encBits) encUnary :=
      ComputableInPolyTime.fst _ _
    exact hfst.sampleList

-- Unconditional preimage simulatability: real and simulated pairs are identical distributions.
private theorem wordPreimageSimulatable_idWordTrapdoorSys :
    WordPreimageSimulatable idWordTrapdoorSys := by
  intro D _
  have hneg : Negligible (fun _ : ℕ => (0 : ℝ≥0)) := negligible_zero
  refine negligible_of_le hneg fun n => ?_
  have heq :
      ProbComp.eval (wordPsGameReal idWordTrapdoorSys D n) =
        ProbComp.eval (wordPsGameSim idWordTrapdoorSys D n) := by
    simp only [wordPsGameReal, wordPsGameSim, idWordTrapdoorSys, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, ProbOracleComp.eval_run]
    congr 1
    funext q
    cases q with
    | inl k => rfl
    | inr _ =>
      simp only [OracleComp.sumHandler, WordTrapdoorPreimageSystem.wordSampleRealPair,
        WordTrapdoorPreimageSystem.wordSampleSimPair, ProbComp.eval_map, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ fun w hw => ?_
      have hlen : w.length = n := by
        rw [BitString.eval_sampleList] at hw
        exact BitString.length_of_mem_support_uniformList hw
      simp [idPadWord_of_length hlen]
  dsimp only
  rw [heq]
  simp [Game.advantage]

-- Explicit PPT inverter breaking `idWordTrapdoorSys` with probability `1`.
private def idWordInverter : WordPreimageInverter :=
  fun _ p => pure (some p.2)

private theorem isPPT_idWordInverter : idWordInverter.IsPPT := by
  have hsnd : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => some p.2.2)
      (encPair encUnary (encPair encBits encBits)) (encOption encBits) := by
    fun_prop
  exact hsnd.isPPTOn

private theorem wordTargetGame_idWordInverter (n : ℕ) :
    Game.succProbability (ProbComp.eval (wordTargetGame idWordTrapdoorSys idWordInverter n)) =
      1 := by
  have heval :
      ProbComp.eval (wordTargetGame idWordTrapdoorSys idWordInverter n) = PMF.pure true := by
    simp only [wordTargetGame, idWordTrapdoorSys, idWordInverter,
      WordTrapdoorPreimageSystem.wordCheck, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rw [← PMF.bind_const (ProbComp.eval (BitString.sampleList n)) (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun y hy => ?_
    have hlen : y.length = n := by
      rw [BitString.eval_sampleList] at hy
      exact BitString.length_of_mem_support_uniformList hy
    simp [idPadWord_of_length hlen]
  simp [Game.succProbability, heval]

private theorem not_wordPreimageResistant_idWordTrapdoorSys :
    ¬ WordPreimageResistant idWordTrapdoorSys := by
  intro hPR
  have hneg := hPR idWordInverter isPPT_idWordInverter
  simp only [wordTargetGame_idWordInverter] at hneg
  exact not_negligible_const (c := 1) one_ne_zero hneg

/-- Concrete PPT word-level trapdoor system whose inverter always fails (`none`) while
`samplePreimage` succeeds (`some []`), refuting no-retry `WordPreimageSimulatable`. -/
private noncomputable def noneWordTrapdoorSys : WordTrapdoorPreimageSystem where
  keyGen _ := pure ([], [])
  targetLen _ := 0
  eval _ _ _ := []
  invert _ _ _ := pure none
  samplePreimage _ _ := pure []
  keyGen_ppt := (ComputableInPolyTime.const ([], [])).isPPTOn
  targetLen_poly := ComputableInPolyTime.const 0
  eval_poly := ComputableInPolyTime.const []
  eval_length _ _ _ := rfl
  invert_ppt := (ComputableInPolyTime.const (none : Option (List Bool))).isPPTOn
  samplePreimage_ppt := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn

private def simSomeDistinguisher : WordPSDistinguisher :=
  fun _ _ => do
    let yx ← List.take 2 <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), ([] : List Bool))
    return decide (yx = [false, true])

private theorem isOraclePPT_simSomeDistinguisher :
    IsOraclePPT encBool simSomeDistinguisher := by
  unfold IsOraclePPT simSomeDistinguisher
  have hq : IsOraclePPTOn (encPair encUnary encBits) encBits
      (fun _ : ℕ × List Bool =>
        List.take 2 <$>
          ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
            ((), ([] : List Bool))) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const ([] : List Bool))
      (ComputableInPolyTime.const 2)
  have hpost : IsOraclePPTOn (encPair (encPair encUnary encBits) encBits) encBool
      (fun p : (ℕ × List Bool) × List Bool =>
        (pure (decide (p.2 = [false, true])) : WordOracleComp Unit Bool)) := by
    have hf : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => decide (p.2 = [false, true]))
        (encPair (encPair encUnary encBits) encBits) encBool :=
      ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.snd (encPair encUnary encBits) encBits)
        (ComputableInPolyTime.const [false, true])
    exact ComputableInPolyTime.isOraclePPTOn hf
  exact hq.bind_with hpost

private theorem not_wordPreimageSimulatable_noneSys :
    ¬ WordPreimageSimulatable noneWordTrapdoorSys := by
  intro hPS
  have hneg := hPS.negligible simSomeDistinguisher isOraclePPT_simSomeDistinguisher
  have hreal : ∀ n, ProbComp.eval (wordPsGameReal noneWordTrapdoorSys simSomeDistinguisher n) =
      PMF.pure false := by
    intro n
    simp only [wordPsGameReal, noneWordTrapdoorSys, simSomeDistinguisher,
      WordTrapdoorPreimageSystem.wordSampleRealPair, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_map, BitString.eval_sampleList, ProbOracleComp.run_bind,
      ProbOracleComp.run_map, ProbOracleComp.run_query, ProbOracleComp.run_pure,
      PMF.pure_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [← PMF.bind_const (BitString.uniformList 0) (PMF.pure false)]
    refine PMF.bind_congr_on_support _ _ _ fun y hy => ?_
    have hy_nil : y = [] :=
      List.eq_nil_of_length_eq_zero (BitString.length_of_mem_support_uniformList hy)
    subst hy_nil
    simp [encPair, encOption, frame]
  have hsim : ∀ n, ProbComp.eval (wordPsGameSim noneWordTrapdoorSys simSomeDistinguisher n) =
      PMF.pure true := by
    intro n
    simp [wordPsGameSim, noneWordTrapdoorSys, simSomeDistinguisher,
      WordTrapdoorPreimageSystem.wordSampleSimPair, ProbComp.eval_pure, ProbOracleComp.run_query,
      encPair, encOption, frame]
  have hadv : ∀ n, Game.advantage
      (ProbComp.eval (wordPsGameReal noneWordTrapdoorSys simSomeDistinguisher n))
      (ProbComp.eval (wordPsGameSim noneWordTrapdoorSys simSomeDistinguisher n)) = 1 := by
    intro n
    simp [Game.advantage, Game.succProbability, hreal n, hsim n]
  simp only [hadv] at hneg
  exact not_negligible_const (c := 1) one_ne_zero hneg

/-! ### 3. Salt-width boundary and end-to-end EUF-CMA / conservation examples -/

-- Salt length `0` violates the collision-slack hypothesis `Negligible (2⁻¹ ^ saltLen n)`.
example : ¬ Negligible (fun _ : ℕ => (2⁻¹ : ℝ≥0) ^ 0) := by
  simpa using not_negligible_const (c := 1) one_ne_zero

-- Super-logarithmic (here linear) salt length satisfies `Negligible (2⁻¹ ^ saltLen n)`.
example : Negligible (fun n : ℕ => (2⁻¹ : ℝ≥0) ^ n) :=
  negligible_geometric (by norm_num)

-- Deterministic unsalted ROM EUF-CMA instantiation.
example (sys : WordTrapdoorPreimageSystem)
    (hPR : WordPreimageResistant sys) (hPS : WordPreimageSimulatable sys) :
    Crypto.Protocols.ROMSignature.EUFCMA
      (fun n => encBitString (sys.targetLen n)) (wordDetScheme sys) :=
  wordDetScheme_eufCma_of_wordPreimageSimulatable sys hPR hPS

-- Salted ROM EUF-CMA instantiation for linear salt width `n`.
example (sys : WordTrapdoorPreimageSystem)
    (hPR : WordPreimageResistant sys) (hPS : WordPreimageSimulatable sys) :
    Crypto.Protocols.ROMSignature.EUFCMA
      (fun n => encBitString (sys.targetLen n)) (wordSaltedScheme sys id) :=
  wordSaltedScheme_eufCma_of_wordPreimageSimulatable sys id ComputableInPolyTime.id'
    (negligible_geometric (by norm_num)) hPR hPS

-- Deterministic and salted schemes satisfy ROM correctness under `InvertCorrect`.
example (sys : WordTrapdoorPreimageSystem)
    (hcorr : ∀ n, (sys.toTyped n).InvertCorrect) (n : ℕ) :
    (wordDetScheme sys n).Correct ∧ (wordSaltedScheme sys id n).Correct :=
  ⟨wordDetScheme_correct sys hcorr n, wordSaltedScheme_correct sys id hcorr n⟩

-- Deterministic & salted word commitment-binding reductions inherit `IsPPTOn`.
example (sys : WordTrapdoorPreimageSystem)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p => com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      encComArgs encBits)
    {A : WordROMExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsPPTOn encParamInput encWordBindingCollision
      (fun p => detCommitmentBindingReductionWord sys com A p.1 p.2) :=
  isPPT_detCommitmentBindingReductionWord sys hcom hA

example (sys : WordTrapdoorPreimageSystem)
    {com : ℕ → List Bool → List Bool → List Bool → ℕ → List Bool → List Bool}
    (hcom : ComputableInPolyTime
      (fun p => com p.1.1 p.1.2 p.2.nullifier p.2.context p.2.credit p.2.opening)
      encComArgs encBits)
    {A : WordROMExtractedAdversary} (hA : IsOraclePPT encBits A) :
    IsPPTOn encParamInput encWordBindingCollision
      (fun p => saltedCommitmentBindingReductionWord sys id com A p.1 p.2) :=
  isPPT_saltedCommitmentBindingReductionWord sys ComputableInPolyTime.id' hcom hA

-- End-to-end extracted + ROM credit conservation for deterministic and salted UOV-style schemes.
example (sys : WordTrapdoorPreimageSystem)
    (hPR : WordPreimageResistant sys) (hPS : WordPreimageSimulatable sys)
    (H : List Bool → List Bool → List Bool)
    (hHPoly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hCR : CollisionResistant H)
    (A : WordROMExtractedAdversary) (hA : IsOraclePPT encBits A) :
    Negligible (fun n => Game.succProbability
      (romExtractedConservationWordGame (fun n => encBitString (sys.targetLen n))
        (wordDetScheme sys) H A n)) :=
  negligible_romExtractedConservationWord_detScheme_of_wordPreimageSimulatable sys hPR hPS H
    hHPoly hCR A hA

example (sys : WordTrapdoorPreimageSystem)
    (hPR : WordPreimageResistant sys) (hPS : WordPreimageSimulatable sys)
    (H : List Bool → List Bool → List Bool)
    (hHPoly : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encPair encBits encBits) encBits)
    (hCR : CollisionResistant H)
    (A : WordROMExtractedAdversary) (hA : IsOraclePPT encBits A) :
    Negligible (fun n => Game.succProbability
      (romExtractedConservationWordGame (fun n => encBitString (sys.targetLen n))
        (wordSaltedScheme sys id) H A n)) :=
  negligible_romExtractedConservationWord_saltedScheme_of_wordPreimageSimulatable sys id
    ComputableInPolyTime.id' (negligible_geometric (by norm_num)) hPR hPS H hHPoly hCR A hA

end CslibFrontierTests.Crypto.UOVHashAndSignPolyTime
