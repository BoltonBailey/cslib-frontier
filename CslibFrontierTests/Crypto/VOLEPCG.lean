/-
Copyright (c) 2026 D-Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: D-Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Crypto.Computational.DualLPN.PrimalToDual
import CslibFrontier.Crypto.Computational.PCG.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.VOLE.PCG.SubfieldVOLE.Concrete
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.RealizePPT

/-!
# Tests for regular dual/primal LPN, subfield-VOLE PCG, and silent random OT

1. Non-vacuity of `Cslib.Crypto.RegularCode.DualLPN` and `Cslib.Crypto.PrimalRegularCode.PrimalLPN`:
   the all-zero dual code and the weight-1 parity primal code are each distinguishable from uniform
   bit strings with advantage `1 / 2`.
2. Concrete efficiency check `zeroCode_isEfficient` and joint side-condition check
   `subfieldVOLE_secureAt_false_instantiation` for `subfieldVOLEPCG_secureAt_false`.
3. Concrete finite-control checks (`ConcreteControlChecks`): closed `PCG.Concrete` positive and
   `emptyPCG` refutation checks, non-trivial `< 1` parameter-regime bounds, and closed
   zero-column refutation checks.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.VOLEPCG

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.VOLE
open Cslib.Probability Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

section Nonvacuity

/-- A degenerate code with `1` block of depth `1`, syndrome length `1`, and zero column `[false]`.
-/
def zeroCode : RegularCode where
  blocks _ := 1
  blockDepth _ := 1
  length _ := 1
  column _ _ _ := [false]

theorem zeroCode_isEfficient : zeroCode.IsEfficient :=
  ⟨by unfold RegularCode.blocks zeroCode; realize_ppt,
   by unfold RegularCode.blockDepth zeroCode; realize_ppt,
   by unfold RegularCode.length zeroCode; realize_ppt,
   by unfold RegularCode.column zeroCode; realize_ppt⟩

/-- Accept when the first bit of the received word is `false`. -/
noncomputable def firstBitZero : Distinguisher :=
  fun _ w => pure !(w.headD true)

theorem firstBitZero_isPPT : IsPPT encBool firstBitZero := by
  realize_ppt [firstBitZero]

theorem eval_zeroCode_syndromeSample (n : ℕ) :
    ProbComp.eval (zeroCode.syndromeSample n) = PMF.pure [false] := by
  have hsyn (x : List Bool) : zeroCode.syndrome n [x] = [false] := by
    simp [RegularCode.syndrome, zeroCode, BitString.listXor]
  simp only [RegularCode.syndromeSample, show zeroCode.blocks n = 1 from rfl,
    show zeroCode.blockDepth n = 1 from rfl, OracleComp.replicate_succ,
    OracleComp.replicate_zero, map_pure, bind_pure_comp, Functor.map_map,
    ProbComp.eval_map, hsyn]
  exact PMF.map_const _ _

theorem distinguishingGame_zeroCode (n : ℕ) :
    distinguishingGame (ProbComp.eval (zeroCode.syndromeSample n)) (firstBitZero n) =
      PMF.pure true := by
  simp [distinguishingGame_eq_bind, eval_zeroCode_syndromeSample, firstBitZero]

theorem distinguishingGame_uniform_firstBitZero (n : ℕ) :
    distinguishingGame (BitString.uniformList (zeroCode.length n)) (firstBitZero n) =
      PMF.uniformOfFintype Bool := by
  have hbit : (PMF.uniformOfFintype (BitString 1)).map (fun u => u 0) =
      PMF.uniformOfFintype Bool := by
    rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map_eval]
  have hnot : (PMF.uniformOfFintype Bool).map Bool.not = PMF.uniformOfFintype Bool := by
    ext b
    cases b <;> simp [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  change distinguishingGame (BitString.uniformList 1) (firstBitZero n) = _
  simp only [distinguishingGame_eq_bind, BitString.uniformList, firstBitZero,
    PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def, ProbComp.eval_pure,
    List.ofFn_succ, List.ofFn_zero, List.headD_cons]
  change ((PMF.uniformOfFintype (BitString 1)).bind (PMF.pure ∘ (Bool.not ∘ fun u => u 0))) = _
  rw [PMF.bind_pure_comp, ← PMF.map_comp, hbit, hnot]

/-- **Non-vacuity of `RegularCode.DualLPN`**: `zeroCode` has distinguishing advantage `1 / 2` at
every security parameter. -/
theorem not_dualLPN_zeroCode : ¬ zeroCode.DualLPN := by
  intro h
  have hneg := h firstBitZero firstBitZero_isPPT
  simp only [distinguishingGame_zeroCode, distinguishingGame_uniform_firstBitZero] at hneg
  refine not_negligible_const ?_ hneg
  norm_num [Game.advantage, Game.succProbability, PMF.uniformOfFintype_apply,
    ENNReal.toNNReal_ofNat]

/-- A degenerate primal regular code with `1` block of depth `1`, error length `2`, secret
dimension `0`, and surjective parity-check row `[1, 1]`. -/
def parityPrimalCode : PrimalRegularCode where
  blocks _ := 1
  blockDepth _ := 1
  length _ := 1
  column _ _ _ := [true]
  secretLen _ := 0
  genCol _ _ := []
  parityCheck_mul_gen _ := by
    ext _ j
    exact j.elim0
  surjective_parityCheck _ y := by
    refine ⟨fun idx => if idx.val = 0 then y 0 else 0, funext fun i => ?_⟩
    fin_cases i
    simp [RegularCode.parityCheckMatrix, Matrix.mulVec, dotProduct]

/-- Accept when the parity of the first two bits is `true`. -/
noncomputable def parityTwoDist : Distinguisher :=
  fun _ w => pure (BitString.listDot [true, true] w)

theorem parityTwoDist_isPPT : IsPPT encBool parityTwoDist := by
  realize_ppt [parityTwoDist]

theorem distinguishingGame_parityPrimalCode (n : ℕ) :
    distinguishingGame (ProbComp.eval (parityPrimalCode.primalSample n)) (parityTwoDist n) =
      PMF.pure true := by
  have hgen : parityPrimalCode.genMulVecWord n [] = [false, false] := rfl
  have hdot (x : BitString 1) :
      BitString.listDot [true, true]
        (BitString.listXor 2
          [parityPrimalCode.genMulVecWord n [], regularErrorWord 1 [List.ofFn x]]) = true := by
    have hx : List.ofFn x = [x 0] := by simp [List.ofFn_succ]
    rw [hgen, hx]
    cases x 0 <;> decide
  simp only [distinguishingGame_eq_bind, PrimalRegularCode.primalSample,
    show parityPrimalCode.secretLen n = 0 from rfl,
    show parityPrimalCode.blocks n = 1 from rfl,
    show parityPrimalCode.blockDepth n = 1 from rfl,
    show parityPrimalCode.errorLen n = 2 from rfl,
    OracleComp.replicate_succ, OracleComp.replicate_zero, map_pure, bind_pure_comp,
    Functor.map_map, ProbComp.eval_bind, BitString.eval_sampleList, BitString.uniformList_zero,
    ProbComp.eval_map, ProbComp.eval_pure, PMF.monad_bind_eq_bind, PMF.pure_bind, PMF.bind_map,
    Function.comp_def, parityTwoDist]
  rw [BitString.uniformList, PMF.bind_map]
  simp only [Function.comp_def, hdot, PMF.bind_const]

theorem distinguishingGame_uniform_parityTwoDist (n : ℕ) :
    distinguishingGame (BitString.uniformList (parityPrimalCode.errorLen n)) (parityTwoDist n) =
      PMF.uniformOfFintype Bool := by
  have hfun : (BitString.listDot [true, true] ∘ List.ofFn : BitString 2 → Bool) =
      fun u => ∑ i ∈ (Finset.univ : Finset (Fin 2)), u i := by
    funext u
    simp [List.ofFn_succ, Fin.sum_univ_two, Bool.mul_eq_and, Bool.zero_eq_false]
  change distinguishingGame (BitString.uniformList 2) (parityTwoDist n) = _
  simp only [distinguishingGame_eq_bind, BitString.uniformList, parityTwoDist,
    PMF.monad_bind_eq_bind, PMF.bind_map, ProbComp.eval_pure]
  change (PMF.uniformOfFintype (BitString 2)).bind
      (PMF.pure ∘ (BitString.listDot [true, true] ∘ List.ofFn)) = _
  rw [PMF.bind_pure_comp, hfun]
  exact PMF.uniformOfFintype_map_sum (ι := Fin 2) (G := Bool) Finset.univ Finset.univ_nonempty

/-- **Non-vacuity of `PrimalRegularCode.PrimalLPN`**: `parityPrimalCode` has distinguishing
advantage `1 / 2` at every security parameter. -/
theorem not_primalLPN_parity : ¬ parityPrimalCode.PrimalLPN := by
  intro h
  have hneg := h parityTwoDist parityTwoDist_isPPT
  simp only [distinguishingGame_parityPrimalCode, distinguishingGame_uniform_parityTwoDist] at hneg
  refine not_negligible_const ?_ hneg
  norm_num [Game.advantage, Game.succProbability, PMF.uniformOfFintype_apply,
    ENNReal.toNNReal_ofNat]

end Nonvacuity

section SideConditions

private theorem zeroCode_blockLen : PolynomiallyBounded fun n => 2 ^ zeroCode.blockDepth n :=
  PolynomiallyBounded.const 2

/-- Concrete side conditions of `subfieldVOLEPCG_secureAt_false` (`hC` and `hblockLen`) are
jointly satisfiable on `zeroCode` given a PRG. -/
theorem subfieldVOLE_secureAt_false_instantiation {generator : List Bool → List Bool}
    (hprg : PseudorandomGenerator generator (fun n => 2 * n + 2)) :
    (subfieldVOLEPCG hprg.polyTime zeroCode_isEfficient zeroCode_blockLen).SecureAt false :=
  subfieldVOLEPCG_secureAt_false hprg zeroCode_isEfficient zeroCode_blockLen

end SideConditions

section ConcreteControlChecks

-- Closed concrete checks for `ReverseSampleableCorrelation.ofExact_indistinguishableWithin`,
-- `subfieldVOLECorrelation_indistinguishableWithin`, `PCG.trivial_secureAt_of_controlWithin`, and
-- `PCG.isSecure_of_controlWithin`.
example :
    let copyCorr : CorrelationGenerator :=
      { sample := fun _ => do
          let b ← BitString.sampleList 1
          return (b, b)
        isPPT := by realize_ppt }
    let rsample : Bool → ℕ → List Bool → ProbComp (List Bool) := fun _ _ w => pure w
    let hPPT : ∀ known, IsPPTOn (encProd encUnary encBits) encBits
        fun p => rsample known p.1 p.2 := fun _ => by realize_ppt
    let hexact : ∀ (known : Bool) (n : ℕ),
        ProbComp.eval (do
          let (r0, r1) ← copyCorr.sample n
          if known then
            let r0' ← rsample true n r1
            return (r0', r1)
          else
            let r1' ← rsample false n r0
            return (r0, r1')) = ProbComp.eval (copyCorr.sample n) := fun known _ => by
      cases known <;>
        simp only [copyCorr, rsample, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    let hM : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := by realize_ppt
    let C := subfieldVOLECorrelation (fun _ => 1) hM
    (∀ known, Game.IndistinguishableWithin
        (fun D n => distinguishingGame
          ((ReverseSampleableCorrelation.ofExact copyCorr rsample hPPT hexact).rsampleDist known n)
          (D n))
        (fun D n => distinguishingGame (copyCorr.dist n) (D n))
        WithinDistinguisherControl (fun _ _ => 0)) ∧
      (∀ corrupt : Bool,
        Game.IndistinguishableWithin
          (fun D n => distinguishingGame ((PCG.trivial C).realView corrupt n) (D n))
          (fun D n => distinguishingGame ((PCG.trivial C).idealView corrupt n) (D n))
          WithinDistinguisherControl (fun _ _ => (0 : ℝ≥0))) ∧
      (PCG.trivial C).IsSecure := by
  intro copyCorr rsample hPPT hexact hM C
  obtain ⟨_, _, _, _, _, _, htriv⟩ := PCG.trivial_secureAt_of_controlWithin
  have hS := htriv C
    (subfieldVOLECorrelation_indistinguishableWithin _ hM WithinDistinguisherControl false)
    (subfieldVOLECorrelation_indistinguishableWithin _ hM WithinDistinguisherControl true)
  refine ⟨fun known => ReverseSampleableCorrelation.ofExact_indistinguishableWithin copyCorr
      rsample hPPT hexact WithinDistinguisherControl known,
    fun corrupt => ?_, ?_⟩
  · simpa only [ite_self] using hS corrupt
  · refine PCG.isSecure_of_controlWithin (PCG.trivial C)
      (fun _ _ _ _ => by dsimp only; exact (Game.advantage_self _).le)
      (fun _ _ => negligible_zero) hS fun corrupt _ _ => ?_
    cases corrupt <;> simp [negligible_zero]

-- Exact `= 1` advantage, concrete `< 1` `WithinDistinguisherControl` refutation, and asymptotic
-- refutation for `PCG.emptyPCG` on `subfieldVOLECorrelation`.
example :
    let hM : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := by realize_ppt
    let C := subfieldVOLECorrelation (fun _ => 1) hM
    let G := PCG.emptyPCG C
    Game.advantage (distinguishingGame (G.realCorrelation 1) (emptyPairDist false 1))
        (distinguishingGame (C.dist 1) (emptyPairDist false 1)) = 1 ∧
      Game.advantage (distinguishingGame (G.realView false 1) (emptyPairDist true 1))
        (distinguishingGame (G.idealView false 1) (emptyPairDist true 1)) = 1 ∧
      Game.advantage (distinguishingGame (G.realView true 1) (emptyPairDist true 1))
        (distinguishingGame (G.idealView true 1) (emptyPairDist true 1)) = 1 ∧
      (¬ Game.IndistinguishableWithin
          (fun D n => distinguishingGame (G.realCorrelation n) (D n))
          (fun D n => distinguishingGame (C.dist n) (D n))
          WithinDistinguisherControl (fun _ _ => (1 / 2 : ℝ≥0))) ∧
      (∀ corrupt, ¬ Game.IndistinguishableWithin
          (fun D n => distinguishingGame (G.realView corrupt n) (D n))
          (fun D n => distinguishingGame (G.idealView corrupt n) (D n))
          WithinDistinguisherControl (fun _ _ => (1 / 2 : ℝ≥0))) ∧
      (¬ G.Correct ∧ ¬ G.SecureAt false ∧ ¬ G.SecureAt true) := by
  have hM : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := by realize_ppt
  obtain ⟨B₀, _, hB₀⟩ := exists_withinDistinguisherControl_emptyPairDist false
  obtain ⟨B₁, _, hB₁⟩ := exists_withinDistinguisherControl_emptyPairDist true
  refine ⟨advantage_emptyPCG_realCorrelation_eq_one hM (by decide),
    advantage_emptyPCG_realView_false_eq_one hM (by decide),
    advantage_emptyPCG_realView_true_eq_one hM (by decide),
    not_indistinguishableWithin_emptyPCG_correct_of_lt_one hM WithinDistinguisherControl
      (fun _ _ => (1 / 2 : ℝ≥0)) (by decide) (hB₀ 1) (by norm_num),
    fun corrupt => ?_,
    not_isSecure_emptyPCG hM (Filter.Eventually.of_forall fun _ => le_rfl).frequently⟩
  cases corrupt
  · exact not_indistinguishableWithin_emptyPCG_secureAt_of_lt_one hM false
      WithinDistinguisherControl (fun _ _ => (1 / 2 : ℝ≥0)) (by decide) (hB₁ 1) (by norm_num)
  · exact not_indistinguishableWithin_emptyPCG_secureAt_of_lt_one hM true
      WithinDistinguisherControl (fun _ _ => (1 / 2 : ℝ≥0)) (by decide) (hB₁ 1) (by norm_num)

-- Non-trivial `< 1` concrete parameter-regime bound on
-- `subfieldVOLEPCG_secureAt_false_controlWithin` instantiated on `zeroCode` with general `εPRG`
-- bounded only at `(n₀, lifted B)`.
example {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    {εPRG : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (generatorEnsemble generator n) (D n))
      (fun D n => distinguishingGame (BitString.uniformList (2 * n + 2)) (D n))
      WithinDistinguisherControl εPRG) :
    ∃ kPRG sPRG cPRG dPRG : ℕ, 1 ≤ cPRG ∧ 1 ≤ dPRG ∧
      ∀ n₀ B D, WithinDistinguisherControl n₀ B D →
        εPRG n₀ (oneCallControlProfile kPRG sPRG cPRG dPRG B) ≤ 1 / 16 →
        Game.advantage
            (distinguishingGame ((subfieldVOLEPCG hgen zeroCode_isEfficient
              zeroCode_blockLen).realView false n₀) (D n₀))
            (distinguishingGame ((subfieldVOLEPCG hgen zeroCode_isEfficient
              zeroCode_blockLen).idealView false n₀) (D n₀)) < 1 := by
  obtain ⟨kPRG, sPRG, cPRG, dPRG, hcPRG, hdPRG, hsec⟩ :=
    subfieldVOLEPCG_secureAt_false_controlWithin hgen hlen zeroCode_isEfficient zeroCode_blockLen
  refine ⟨kPRG, sPRG, cPRG, dPRG, hcPRG, hdPRG, fun n₀ B D hD hPRGBound => ?_⟩
  have hb : dyadicSize (zeroCode.blocks n₀) = 2 := by simp [zeroCode, dyadicSize]
  have hd : dyadicSize (zeroCode.blockDepth n₀) = 2 := by simp [zeroCode, dyadicSize]
  calc
    Game.advantage
        (distinguishingGame ((subfieldVOLEPCG hgen zeroCode_isEfficient zeroCode_blockLen).realView
          false n₀) (D n₀))
        (distinguishingGame ((subfieldVOLEPCG hgen zeroCode_isEfficient zeroCode_blockLen).idealView
          false n₀) (D n₀))
    _ ≤ 2 * (dyadicSize (zeroCode.blocks n₀) : ℝ≥0) * (dyadicSize (zeroCode.blockDepth n₀) : ℝ≥0) *
          εPRG n₀ (oneCallControlProfile kPRG sPRG cPRG dPRG B) := hsec hPRG n₀ B D hD
    _ ≤ 2 * (2 : ℝ≥0) * 2 * (1 / 16 : ℝ≥0) := by
      rw [hb, hd, Nat.cast_ofNat]
      gcongr
    _ < 1 := by norm_num

-- Non-degenerate concrete `< 1` parameter-regime bound on
-- `subfieldVOLEPCG_secureAt_true_controlWithin` covering compressing regular codes (`t ≤ 7`,
-- block depth `≤ 3`, e.g. `4` blocks of depth `3` and syndrome length `8 < 32`), with general
-- `εPRG`, `εLPN` bounded only at `(n₀, lifted B)`.
example {generator : List Bool → List Bool}
    (hgen : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ w, (generator w).length = 2 * w.length + 2)
    {C : RegularCode} (hC : C.IsEfficient)
    (hblockLen : PolynomiallyBounded fun n => 2 ^ C.blockDepth n)
    {εPRG εLPN : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (generatorEnsemble generator n) (D n))
      (fun D n => distinguishingGame (BitString.uniformList (2 * n + 2)) (D n))
      WithinDistinguisherControl εPRG)
    (hLPN : Game.IndistinguishableWithin
      (fun D n => distinguishingGame (ProbComp.eval (C.syndromeSample n)) (D n))
      (fun D n => distinguishingGame (BitString.uniformList (C.length n)) (D n))
      WithinDistinguisherControl εLPN) :
    ∃ kPRG sPRG cPRG dPRG kLPN sLPN cLPN dLPN : ℕ,
      1 ≤ cPRG ∧ 1 ≤ dPRG ∧ 1 ≤ cLPN ∧ 1 ≤ dLPN ∧
      ∀ n₀, C.blocks n₀ ≤ 7 → C.blockDepth n₀ ≤ 3 → ∀ B D,
        WithinDistinguisherControl n₀ B D →
        εPRG n₀ (oneCallControlProfile kPRG sPRG cPRG dPRG B) ≤ 1 / 512 →
        εLPN n₀ (samplePrepareControlProfile kLPN sLPN cLPN dLPN B) ≤ 1 / 4 →
        Game.advantage
            (distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).realView true n₀) (D n₀))
            (distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).idealView true n₀)
              (D n₀)) < 1 := by
  obtain ⟨kPRG, sPRG, cPRG, dPRG, kLPN, sLPN, cLPN, dLPN, hcPRG, hdPRG, hcLPN, hdLPN, hsec⟩ :=
    subfieldVOLEPCG_secureAt_true_controlWithin hgen hlen hC hblockLen
  refine ⟨kPRG, sPRG, cPRG, dPRG, kLPN, sLPN, cLPN, dLPN, hcPRG, hdPRG, hcLPN, hdLPN,
    fun n₀ hb hd B D hD hPRGBound hLPNBound => ?_⟩
  have hdyb : (dyadicSize (C.blocks n₀) : ℝ≥0) ≤ 16 := by
    exact_mod_cast (dyadicSize_le (C.blocks n₀)).trans (by omega)
  have hdyd : (dyadicSize (C.blockDepth n₀) : ℝ≥0) ≤ 8 := by
    exact_mod_cast (dyadicSize_le (C.blockDepth n₀)).trans (by omega)
  calc
    Game.advantage
        (distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).realView true n₀) (D n₀))
        (distinguishingGame ((subfieldVOLEPCG hgen hC hblockLen).idealView true n₀) (D n₀))
    _ ≤ 2 * (dyadicSize (C.blocks n₀) : ℝ≥0) * (dyadicSize (C.blockDepth n₀) : ℝ≥0) *
          εPRG n₀ (oneCallControlProfile kPRG sPRG cPRG dPRG B) +
          εLPN n₀ (samplePrepareControlProfile kLPN sLPN cLPN dLPN B) := by
        simpa using hsec hPRG hLPN n₀ B D hD
    _ ≤ 2 * (16 : ℝ≥0) * 8 * (1 / 512 : ℝ≥0) + 1 / 4 := by
      gcongr
    _ < 1 := by norm_num

-- Closed exact `= 1 / 2` advantage, concrete `< 1 / 2` `WithinDistinguisherControl` refutation,
-- and asymptotic refutation for `subfieldVOLEPCG.SecureAt true` on `zeroCode`.
example :
    let generator : List Bool → List Bool := fun w => w ++ w ++ [false, false]
    let hgen : ComputableInPolyTime generator encBits encBits := by realize_ppt
    Game.advantage
        (distinguishingGame ((subfieldVOLEPCG hgen zeroCode_isEfficient zeroCode_blockLen).realView
          true 0) (svoleFirstSyndromeBitDist 0))
        (distinguishingGame ((subfieldVOLEPCG hgen zeroCode_isEfficient zeroCode_blockLen).idealView
          true 0) (svoleFirstSyndromeBitDist 0)) = 1 / 2 ∧
      (¬ Game.IndistinguishableWithin
          (fun D n => distinguishingGame
            ((subfieldVOLEPCG hgen zeroCode_isEfficient zeroCode_blockLen).realView true n) (D n))
          (fun D n => distinguishingGame
            ((subfieldVOLEPCG hgen zeroCode_isEfficient zeroCode_blockLen).idealView true n) (D n))
          WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0))) ∧
      ¬ (subfieldVOLEPCG hgen zeroCode_isEfficient zeroCode_blockLen).SecureAt true := by
  let generator : List Bool → List Bool := fun w => w ++ w ++ [false, false]
  have hgen : ComputableInPolyTime generator encBits encBits := by realize_ppt
  obtain ⟨B, _, hB⟩ := exists_withinDistinguisherControl_svoleFirstSyndromeBitDist
  have hlen0 : 0 < zeroCode.length 0 := by decide
  have hcol0 : ∀ j < zeroCode.blocks 0, ∀ x : List Bool, x.length = zeroCode.blockDepth 0 →
      (zeroCode.column 0 j x).getD 0 false = false := fun _ _ _ _ => rfl
  refine ⟨advantage_subfieldVOLEPCG_true_zeroCol_eq_half hgen zeroCode_isEfficient zeroCode_blockLen
      hlen0 hcol0,
    not_indistinguishableWithin_subfieldVOLEPCG_true_zeroCol_of_lt_half hgen zeroCode_isEfficient
      zeroCode_blockLen WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0)) hlen0 hcol0
      (hB 0) (by norm_num),
    not_subfieldVOLEPCG_secureAt_true_of_zeroCol hgen zeroCode_isEfficient zeroCode_blockLen
      (Filter.Eventually.of_forall fun _ => ⟨Nat.zero_lt_one, fun _ _ _ _ => rfl⟩).frequently⟩

end ConcreteControlChecks

end CslibFrontierTests.Crypto.VOLEPCG
