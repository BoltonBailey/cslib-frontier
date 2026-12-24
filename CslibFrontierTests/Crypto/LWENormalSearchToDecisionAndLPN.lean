import CslibFrontier.Crypto.Computational.LWE.NormalForm.Concrete
import CslibFrontier.Crypto.Computational.LWE.SearchToDecision

namespace CslibFrontierTests.Crypto.LWENormalSearchToDecisionAndLPN

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.PrimeLWE

/-- Boundary example for decisionNormalForm: zero dims and zero samples -/
example {noise : PMF (ZMod 2)} (adversary : List Bool → ProbComp Bool) :
    ↑((distinguishingGame (realEnsembleErrorSecret (fun _ => 0) (fun _ => 0) (fun _ => 2)
      (fun _ => noise) 0) adversary).advantage
      (distinguishingGame (uniformEnsemble (fun _ => 0) (fun _ => 0) (fun _ => 2) 0)
      adversary)) ≤
    ↑((distinguishingGame (realEnsemble (fun _ => 0) (fun _ => 0) (fun _ => 2)
      (fun _ => noise) 0) (reduceNormalDecision (n := 0) (m := 0) (q := 2) adversary)).advantage
      (distinguishingGame (uniformEnsemble (fun _ => 0) (fun _ => 0) (fun _ => 2) 0)
      (reduceNormalDecision (n := 0) (m := 0) (q := 2) adversary))) +
    ((PMF.uniformOfFintype (Matrix (Fin 0) (Fin 0) (ZMod 2))).toOuterMeasure
      {A | A.det = 0}).toReal :=
  decisionNormalForm (n := 0) (m := 0) (q := 2) adversary

/-- Boundary example for searchNormalForm: zero dims and zero samples -/
example {noise : PMF (ZMod 2)} (adversary : List Bool → ProbComp (List Bool)) :
    ↑(searchGameErrorSecret 0 0 2 noise adversary).succProbability ≤
    ↑(searchGame 0 0 2 noise
      (reduceNormalSearch (n := 0) (m := 0) (q := 2) adversary)).succProbability +
    ((PMF.uniformOfFintype (Matrix (Fin 0) (Fin 0) (ZMod 2))).toOuterMeasure
      {A | A.det = 0}).toReal :=
  searchNormalForm (n := 0) (m := 0) (q := 2) adversary

/-- Genuine positive-gap LWE distinguisher testing `b = 0` (`[0 | 0]` or `[0 | 1]`). -/
def posGapDistinguisher (b : List Bool) : ProbComp Bool :=
  pure (decide
    (b = encMatrix 1 2 2 (Matrix.of ![![0, 0]]) ∨
      b = encMatrix 1 2 2 (Matrix.of ![![0, 1]])))

private def mat11Equiv : ZMod 2 ≃ Matrix (Fin 1) (Fin 1) (ZMod 2) where
  toFun a _ _ := a
  invFun A := A 0 0
  left_inv _ := rfl
  right_inv A := by ext i j; fin_cases i; fin_cases j; rfl

private def mat12Equiv : ZMod 2 × ZMod 2 ≃ Matrix (Fin 1) (Fin 2) (ZMod 2) where
  toFun p := Matrix.of fun _ => ![p.1, p.2]
  invFun M := (M 0 0, M 0 1)
  left_inv p := by cases p; rfl
  right_inv M := by ext i j; fin_cases i; fin_cases j <;> rfl

private theorem pi_fin1_pure_zero :
    PMF.pi (fun _ : Fin 1 => PMF.pure (0 : ZMod 2)) = PMF.pure (fun _ => 0) := by
  ext e
  have he : (e = fun _ => 0) ↔ e 0 = 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
  simp [PMF.pi_apply, PMF.pure_apply, he]

private theorem posGapDistinguisher_encMatrix (M : Matrix (Fin 1) (Fin 2) (ZMod 2)) :
    posGapDistinguisher (encMatrix 1 2 2 M) = pure (decide (M 0 0 = 0)) := by
  have hiff : (M = Matrix.of ![![0, 0]] ∨ M = Matrix.of ![![0, 1]]) ↔ M 0 0 = 0 := by
    revert M; decide
  simp only [posGapDistinguisher, EmbeddingLike.apply_eq_iff_eq]
  exact congrArg pure (decide_eq_decide.mpr hiff)

/-- With `noise = pure 0`, error-secret samples have `s = 0` and `e = 0`, so `b = 0` always and
`posGapDistinguisher` has error-secret advantage `|1 - 1 / 2| = 1 / 2`. -/
theorem posGapDistinguisher_errorSecret_advantage :
    (Game.advantage
      (distinguishingGame
        (realEnsembleErrorSecret (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => pure 0) 0)
        posGapDistinguisher)
      (distinguishingGame
        (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) 0)
        posGapDistinguisher) : ℝ) = 1 / 2 := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  have hreal :
      (distinguishingGame
        (realEnsembleErrorSecret (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => pure 0) 0)
        posGapDistinguisher true).toReal = 1 := by
    rw [distinguishingGame_eq_bind, realEnsembleErrorSecret, PMF.monad_bind_eq_bind, PMF.bind_map]
    change (((publicMatrixLawErrorSecret 1 1 2 (pure 0)).bind fun M =>
      ProbComp.eval (posGapDistinguisher (encMatrix 1 2 2 M))) true).toReal = 1
    simp only [posGapDistinguisher_encMatrix, ProbComp.eval_pure, publicMatrixLawErrorSecret,
      pi_fin1_pure_zero, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
      PMF.pure_bind]
    rw [← PMF.uniformOfFintype_map_equiv mat11Equiv]
    simp only [PMF.bind_map, Function.comp_def, PMF.bind_apply, PMF.uniformOfFintype_apply,
      PMF.pure_apply, LWE.publicMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Fin.cons_zero, mat11Equiv, mul_zero, add_zero, decide_true, ↓reduceIte,
      mul_one, tsum_fintype, ZMod.card]
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
    simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    norm_num [ENNReal.toReal_add]
  have hunif :
      (distinguishingGame
        (uniformEnsemble (fun _ => 1) (fun _ => 1) (fun _ => 2) 0)
        posGapDistinguisher true).toReal = 1 / 2 := by
    rw [distinguishingGame_eq_bind, uniformEnsemble, PMF.monad_bind_eq_bind, PMF.bind_map]
    change (((PMF.uniformOfFintype (Matrix (Fin 1) (Fin 2) (ZMod 2))).bind fun M =>
      ProbComp.eval (posGapDistinguisher (encMatrix 1 2 2 M))) true).toReal = 1 / 2
    simp only [posGapDistinguisher_encMatrix, ProbComp.eval_pure]
    rw [← PMF.uniformOfFintype_map_equiv mat12Equiv, ← PMF.uniformOfFintype_prod]
    simp only [PMF.bind_map, PMF.map_bind, PMF.bind_bind, Function.comp_def, PMF.bind_apply,
      PMF.uniformOfFintype_apply, PMF.pure_apply, mat12Equiv, Equiv.coe_fn_mk, Matrix.of_apply,
      Matrix.cons_val_zero, tsum_fintype, ZMod.card]
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
    simp only [Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    norm_num [ENNReal.toReal_add, ENNReal.toReal_mul]
  rw [hreal, hunif]
  norm_num

example :
    (1 / 2 : ℝ) ≤
    ↑((distinguishingGame (realEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2)
      (fun _ => pure 0) 0) (reduceNormalDecision (n := 1) (m := 1) (q := 2)
      posGapDistinguisher)).advantage
      (distinguishingGame (uniformEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) 0)
      (reduceNormalDecision (n := 1) (m := 1) (q := 2) posGapDistinguisher))) +
    ((PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (ZMod 2))).toOuterMeasure
      {A | A.det = 0}).toReal := by
  have h := decisionNormalForm (n := 1) (m := 1) (q := 2) (noise := pure 0) posGapDistinguisher
  rwa [posGapDistinguisher_errorSecret_advantage] at h

-- Singular top block reduction logic on zero word
example : reduceNormalDecision (n := 1) (m := 0) (q := 2) (fun _ => pure true) [false, false]
    = pure false := by
  have h : Turing.MultiTapeTM.frames [false, false] = [[], []] := by
    rw [Turing.MultiTapeTM.frames]
    dsimp [Cslib.Encoding.undelimit, Cslib.Encoding.dropDelimited]
    rw [Turing.MultiTapeTM.frames]
    dsimp [Cslib.Encoding.undelimit, Cslib.Encoding.dropDelimited]
    rw [Turing.MultiTapeTM.frames]
    rfl
  simp [reduceNormalDecision, topBlock, decodeMatrix, gaussInv?, h]

-- Genuine encoded singular block
example : reduceNormalDecision (n := 1) (m := 0) (q := 2) (fun _ => pure true)
    (encMatrix 1 2 2 ![![0, 0]]) = pure false := by
  change reduceNormalDecision (n := 1) (m := 0) (q := 2) (fun _ => pure true)
    (encMatrix 1 2 2 (Matrix.of ![![0, 0]])) = pure false
  unfold reduceNormalDecision
  rw [decodeMatrix_encMatrix]
  simp [gaussInv?, topBlock]

-- Genuine encoded invertible block
example : reduceNormalDecision (n := 1) (m := 0) (q := 2) (fun _ => pure true)
    (encMatrix 1 2 2 ![![0, 1]]) = pure true := by
  change reduceNormalDecision (n := 1) (m := 0) (q := 2) (fun _ => pure true)
    (encMatrix 1 2 2 (Matrix.of ![![0, 1]])) = pure true
  unfold reduceNormalDecision
  rw [decodeMatrix_encMatrix]
  simp [gaussInv?, topBlock]

section ConcreteChecks

open Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

example (n : ℕ → ℕ) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ¬ Game.IndistinguishableWithin
        (fun (D : Distinguisher) k =>
          distinguishingGame
            (realEnsembleErrorSecret n (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0) k) (D k))
        (fun (D : Distinguisher) k =>
          distinguishingGame (uniformEnsemble n (fun _ => 1) (fun _ => 2) k) (D k))
        WithinDistinguisherControl (fun _ _ => (1 / 4 : ℝ≥0)) := by
  have _ : ∀ _ : ℕ, Fact (Nat.Prime 2) := fun _ => ⟨Nat.prime_two⟩
  obtain ⟨B, hB, hnot⟩ :=
    exists_controlProfile_not_normalDecision_indistinguishableWithin_zeroNoise
      n (fun _ => 1) (fun _ => 2)
  refine ⟨B, hB, hnot 0 Nat.zero_lt_one ?_⟩
  simp only [Nat.cast_ofNat]
  have hle : (1 : ℝ≥0) / (2 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  rw [← NNReal.coe_lt_coe, NNReal.coe_sub hle]
  push_cast
  norm_num

example (n : ℕ → ℕ) :
    ¬ ComputationallyIndistinguishable
      (realEnsembleErrorSecret n (fun _ => 1) (fun _ => 2) (fun _ => PMF.pure 0))
      (uniformEnsemble n (fun _ => 1) (fun _ => 2)) := by
  have _ : ∀ _ : ℕ, Fact (Nat.Prime 2) := fun _ => ⟨Nat.prime_two⟩
  exact not_computationallyIndistinguishable_normalDecision_zeroNoise n (fun _ => 1) (fun _ => 2)
    (fun _ => Nat.zero_lt_one)

end ConcreteChecks

section CompiledNormalFormRegressions

set_option linter.hashCommand false

private local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Pivoted `12 x 12` matrix over `ZMod 17` whose leading `2 x 2` block `!![0, 3; 5, 1]` requires a
row swap (`A 0 0 = 0`) and whose remaining block is upper bidiagonal. -/
private def pivotedMat12 : Matrix (Fin 12) (Fin 12) (ZMod 17) :=
  fun i j =>
    if i.val = 0 ∧ j.val = 1 then 3
    else if i.val = 1 ∧ j.val = 0 then 5
    else if i.val = 1 ∧ j.val = 1 then 1
    else if 2 ≤ i.val ∧ i = j then 2
    else if 2 ≤ i.val ∧ i.val + 1 = j.val then 1
    else 0

/-- Singular `12 x 12` matrix over `ZMod 17` whose rows `0` and `1` are proportional. -/
private def singularMat12 : Matrix (Fin 12) (Fin 12) (ZMod 17) :=
  fun i j =>
    if i.val = 0 then (j.val + 1 : ZMod 17)
    else if i.val = 1 then (3 * (j.val + 1) : ZMod 17)
    else if i = j then 2
    else 0

private def fullSampleA16x12 : Matrix (Fin 16) (Fin 12) (ZMod 17) :=
  fun i j =>
    if h : i.val < 12 then pivotedMat12 ⟨i.val, h⟩ j
    else ((i.val + 1) * (j.val + 2) + 3 : ZMod 17)

private def singularSampleA16x12 : Matrix (Fin 16) (Fin 12) (ZMod 17) :=
  fun i j =>
    if h : i.val < 12 then singularMat12 ⟨i.val, h⟩ j
    else ((i.val + 1) * (j.val + 2) : ZMod 17)

private def secretVec12 : Fin 12 → ZMod 17 :=
  fun j => (2 * j.val + 5 : ZMod 17)

private def noiseVec16 : Fin 16 → ZMod 17 :=
  fun i => if i.val < 12 then (i.val % 3 : ZMod 17) else ((i.val + 2) % 5 : ZMod 17)

private def checkPureBool (p : ProbComp Bool) (expected : Bool) : Bool :=
  match p with
  | .pure b => b == expected
  | _ => false

private def checkPureBits (p : ProbComp (List Bool)) (expected : List Bool) : Bool :=
  match p with
  | .pure w => w == expected
  | _ => false

-- 1. Compiled `gaussInv?` at `n = 12` with row-swap pivoting verifies `A * inv = 1` and
-- `inv * A = 1` across all 144 entries (would require > 10^10 permutations under `Matrix.det`).
#guard
  match gaussInv? (n := 12) (q := 17) pivotedMat12 with
  | none => false
  | some inv =>
    (List.finRange 12).all fun i =>
      (List.finRange 12).all fun j =>
        let lhs := (List.finRange 12).foldl (fun acc k => acc + pivotedMat12 i k * inv k j) 0
        let rhs := (List.finRange 12).foldl (fun acc k => acc + inv i k * pivotedMat12 k j) 0
        let target : ZMod 17 := if i = j then 1 else 0
        lhs == target && rhs == target

-- 2. Compiled `gaussInv?` at `n = 12` rejects singular matrices with proportional rows.
#guard (gaussInv? (n := 12) (q := 17) singularMat12).isNone

-- 3. Compiled `decodeMatrix` and `decodeZModVec` round-trip all 208 entries of a `16 x 13` framed
-- sample matrix and pad truncated words with `0`.
#guard
  let M := LWE.publicMatrix fullSampleA16x12 secretVec12 noiseVec16
  let word := encMatrix 16 13 17 M
  let dec := decodeMatrix 16 13 17 word
  let vWord := encZModVec 12 17 secretVec12
  let decV := decodeZModVec 12 17 vWord
  ((List.finRange 16).all fun i => (List.finRange 13).all fun j => dec i j == M i j) &&
    ((List.finRange 12).all fun j => decV j == secretVec12 j) &&
    decodeMatrix 4 4 17 [] 2 3 == 0 &&
    decodeZModVec 4 17 [] 3 == 0

-- 4. Compiled `reduceNormalDecision` at `n = 12, m = 4, q = 17` produces a `4 x 13` transformed
-- error-secret batch `[A' * e1 + e2 | A']` whose secret is `topVec noiseVec16`.
#guard
  let word := encMatrix 16 13 17 (LWE.publicMatrix fullSampleA16x12 secretVec12 noiseVec16)
  let e1 := topVec (m := 4) (n := 12) noiseVec16
  let e2 := bottomVec (m := 4) (n := 12) noiseVec16
  let checkTransformed : List Bool → ProbComp Bool := fun w' =>
    let Ab' := decodeMatrix 4 13 17 w'
    let ok :=
      decide ((decodeZModRows 17 w').length = 4) &&
      (List.finRange 4).all fun i =>
        let b' := Ab' i 0
        let aDotE1 := (List.finRange 12).foldl (fun acc j => acc + Ab' i j.succ * e1 j) 0
        let nonZeroRow := (List.finRange 12).any fun j => Ab' i j.succ != 0
        b' == aDotE1 + e2 i && nonZeroRow
    pure ok
  checkPureBool (reduceNormalDecision (n := 12) (m := 4) (q := 17) checkTransformed word) true

-- 5. Compiled `reduceNormalSearch` at `n = 12, m = 4, q = 17` recovers the exact uniform secret
-- encoding `encZModVec 12 17 secretVec12` when the oracle returns the top error vector `e1`.
#guard
  let word := encMatrix 16 13 17 (LWE.publicMatrix fullSampleA16x12 secretVec12 noiseVec16)
  let e1Word := encZModVec 12 17 (topVec (m := 4) (n := 12) noiseVec16)
  let oracle : List Bool → ProbComp (List Bool) := fun w' =>
    if (decodeZModRows 17 w').length == 4 then pure e1Word else pure []
  checkPureBits (reduceNormalSearch (n := 12) (m := 4) (q := 17) oracle word)
    (encZModVec 12 17 secretVec12)

-- 6. Both compiled reductions abort cleanly (`pure false` and `pure []`) on a singular `12 x 12`
-- top block without invoking the inner adversary.
#guard
  let badWord := encMatrix 16 13 17 (LWE.publicMatrix singularSampleA16x12 secretVec12 noiseVec16)
  checkPureBool (reduceNormalDecision (n := 12) (m := 4) (q := 17) (fun _ => pure true) badWord)
      false &&
    checkPureBits (reduceNormalSearch (n := 12) (m := 4) (q := 17)
      (fun _ => pure [true]) badWord) []

end CompiledNormalFormRegressions

end CslibFrontierTests.Crypto.LWENormalSearchToDecisionAndLPN
