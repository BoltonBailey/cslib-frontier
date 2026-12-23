/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (test suite)

import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Primitives.UHF.Difference
import CslibFrontier.Crypto.Primitives.UHF.PolynomialPrediction
import CslibFrontier.Crypto.Primitives.UHF.XorHash.Reduction
import CslibFrontier.Crypto.Protocols.MAC.OneTime
import CslibFrontier.Probability.PMF.Uniform

set_option linter.privateModule false

/-!
# Single-pair universal hash games

The collision and difference experiments reject repeated messages, and the exhaustive search
examines all distinct pairs. A nonzero difference checks the order of the two hashes.
The prediction game reveals one digest and rejects a prediction for the queried message.
-/

namespace Cslib.Crypto.UHF.Tests

open Cslib.Probability
open scoped ENNReal NNReal

private def hash (_ : Unit) (m : Fin 3) : Bool := decide (m = 0)

example :
    (bestCollisionGuess hash [0, 1, 2]).map (fun guess => (guess.first, guess.second)) =
      some (1, 2) := by
  decide

example : (bestCollisionGuess hash [0, 0]).isNone := by
  decide

example : ProbComp.eval (collisionExperiment hash (pure ⟨0, 0⟩)) true = 0 := by
  simp [collisionExperiment, ProbComp.eval_uniform]

example :
    ProbComp.eval (differenceExperiment (fun (_ : Unit) (m : ZMod 3) => m)
      (pure ⟨⟨0, 1⟩, 1⟩)) true = 1 := by
  simp [differenceExperiment, DifferenceGuess.check, ProbComp.eval_uniform]

example :
    ProbComp.eval (differenceExperiment (fun (_ : Unit) (m : ZMod 3) => m)
      (pure ⟨⟨0, 0⟩, 0⟩)) true = 0 := by
  simp [differenceExperiment, DifferenceGuess.check, ProbComp.eval_uniform]

/-- A repeated message does not hide the collision of the two distinct messages. -/
example :
    1 ≤ ((3 : ℝ≥0∞) ^ 2 / 2) *
      ProbComp.eval (collisionExperiment (fun (_ : Unit) (_ : Bool) => false)
        (collisionPairReduction false (pure [false, true, false]))) true := by
  have h := eval_multiQueryExperiment_le_collisionPairReduction
    (fun (_ : Unit) (_ : Bool) => false) false (pure [false, true, false]) (Q := 3)
    (by simp)
  simpa [multiQueryExperiment, ProbComp.eval_uniform] using h

open Turing.MultiTapeTM in
/-- The actual wrapper on the repeated-message list is strict PPT. -/
example : IsPPTOn encUnit (encCollisionGuess encBool)
    (fun _ => collisionPairReduction false (pure [false, true, false])) :=
  isPPTOn_collisionPairReduction (encM := encBool) (A := fun _ : Unit => pure [false, true, false])
    (ComputableInPolyTime.const [false, true, false]).isPPTOn false

private def unitSetup (_ : ℕ) : ProbComp Unit := pure ()

private def boolHash (_ : ℕ) (_ : Unit) (_ : Unit) (m : Bool) : Bool := m

private def constHash (_ : ℕ) (_ : Unit) (_ : Unit) (_ : Bool) : Bool := false

open Turing.MultiTapeTM in
/-- An injective hash on both Boolean messages is secure in the asymptotic game. -/
example : IsMultiQueryUHF encUnit encBool unitSetup (fun _ _ _ => true) boolHash := by
  have h : IsComputationalUHF encUnit encBool unitSetup (fun _ _ _ => true) boolHash := by
    apply Game.Indistinguishable.of_negligible_succProbability
    intro A _
    have hfalse (n : ℕ) : collisionGame unitSetup (fun _ _ _ => true) boolHash A n =
        PMF.pure false := by
      simp [collisionGame, unitSetup, boolHash, ProbComp.eval_uniform, PMF.uniformOfFintype_unit]
    simp [hfalse, Game.succProbability]
  exact h.isMultiQueryUHF (ComputableInPolyTime.const ()).isPPTOn

open Turing.MultiTapeTM in
/-- A strict PPT adversary always wins the single-pair game against a constant hash. -/
theorem not_isComputationalUHF_const :
    ¬ IsComputationalUHF encUnit encBool unitSetup (fun _ _ _ => true) constHash := by
  intro h
  let guess : CollisionGuess Bool := ⟨false, true⟩
  have hwin (n : ℕ) :
      collisionGame unitSetup (fun _ _ _ => true) constHash (fun _ => pure guess) n =
        PMF.pure true := by
    simp [collisionGame, unitSetup, constHash, guess, ProbComp.eval_uniform,
      PMF.uniformOfFintype_unit]
  have hnegl := h.negligible_succProbability (fun _ => pure guess)
    (ComputableInPolyTime.const guess).isPPTOn
  exact not_negligible_const one_ne_zero (by simpa [hwin, Game.succProbability] using hnegl)

open Turing.MultiTapeTM in
/-- A strict PPT adversary always wins the multi-query game against a constant hash. -/
theorem not_isMultiQueryUHF_const :
    ¬ IsMultiQueryUHF encUnit encBool unitSetup (fun _ _ _ => true) constHash := by
  intro h
  let ms := [false, true, false]
  have hwin (n : ℕ) :
      multiQueryGame unitSetup (fun _ _ _ => true) constHash (fun _ => pure ms) n =
        PMF.pure true := by
    simp [multiQueryGame, unitSetup, constHash, ms, ProbComp.eval_uniform,
      PMF.uniformOfFintype_unit]
  have hnegl := h.negligible_succProbability (fun _ => pure ms)
    (ComputableInPolyTime.const ms).isPPTOn
  exact not_negligible_const one_ne_zero (by simpa [hwin, Game.succProbability] using hnegl)

/-- Invalid messages do not contribute collisions to the multi-query game. -/
example (n : ℕ) :
    multiQueryGame unitSetup (fun _ _ m => m) constHash (fun _ => pure [false, true, false]) n =
      PMF.pure false := by
  simp [multiQueryGame, unitSetup, constHash, ProbComp.eval_uniform, PMF.uniformOfFintype_unit]

private def residueHash (_ : ℕ) (_ : Unit) (_ : Unit) (m : Bool) : ZMod 3 :=
  if m then 1 else 0

open Turing.MultiTapeTM in
/-- The public prediction of one always succeeds on the ordered Boolean pair. -/
theorem not_isComputationalDUF_residueHash :
    ¬ IsComputationalDUF encUnit encBool unitSetup (fun _ _ _ => true) residueHash
      (fun _ => encZMod 3) := by
  intro h
  let guess : DifferenceGuess Bool (List Bool) := ⟨⟨false, true⟩, encZMod 3 1⟩
  have hwin (n : ℕ) : differenceGame unitSetup (fun _ _ _ => true) residueHash
      (fun _ => encZMod 3) (fun _ => pure guess) n = PMF.pure true := by
    simp [differenceGame, unitSetup, residueHash, guess, ProbComp.eval_uniform,
      PMF.uniformOfFintype_unit]
  have hnegl := h.negligible_succProbability (fun _ => pure guess)
    (ComputableInPolyTime.const guess).isPPTOn
  exact not_negligible_const one_ne_zero (by simpa [hwin, Game.succProbability] using hnegl)

/-- Repeating a block uses two distinct table entries, even against an empty comparison input. -/
example :
    (PMF.uniformOfFintype (Bool × Fin 2 → BitString 2)).map
        (fun f => xorHash f ⟨[true, true], by decide⟩ - xorHash f ⟨[], by decide⟩) =
      PMF.uniformOfFintype (BitString 2) :=
  uniform_xorHash_sub (by decide)

/-- The finite collision game uses the ideal table's pairwise bound. -/
example (A : ProbComp (CollisionGuess {m : List Bool // m.length ≤ 2})) :
    ProbComp.eval (collisionExperiment (xorHash (Y := BitString 2)) A) true ≤
      (Fintype.card (BitString 2) : ℝ≥0∞)⁻¹ :=
  (isUniversalHash_iff_eval_collisionExperiment_le _ _).mp
    isDeltaUniversalHash_xorHash.isUniversalHash A

/-- The finite reduction bounds success on short messages and uses at most four table calls. -/
example (F : Bool → Bool × Fin 2 → BitString 2)
    (A : ProbComp (CollisionGuess {m : List Bool // m.length ≤ 2})) :
    ProbComp.eval (collisionExperiment (fun k => xorHash (F k)) A) true ≤
      (PRF.advantage F (xorHashCollisionReduction A) : ℝ≥0∞) +
        (Fintype.card (BitString 2) : ℝ≥0∞)⁻¹ ∧
    (xorHashCollisionReduction (Y := BitString 2) A).IsQueryBounded 4 :=
  ⟨eval_collisionExperiment_xorHash_le_prfAdvantage F A,
    isQueryBounded_xorHashCollisionReduction A⟩

/-- Three messages of at most two blocks give three candidate pairs and at most six queries. -/
example (F : Bool → Bool × Fin 2 → BitString 2)
    (A : ProbComp (List {m : List Bool // m.length ≤ 2}))
    (hA : ∀ ms ∈ (ProbComp.eval A).support, ms.length ≤ 3) :
    ProbComp.eval (multiQueryExperiment (fun k => xorHash (F k)) A) true ≤
      (PRF.advantage F (xorHashMultiQueryReduction 3 A) : ℝ≥0∞) +
        (3 : ℝ≥0∞) * (Fintype.card (BitString 2) : ℝ≥0∞)⁻¹ ∧
    (xorHashMultiQueryReduction (Y := BitString 2) 3 A).IsQueryBounded 6 := by
  refine ⟨?_, isQueryBounded_xorHashMultiQueryReduction 3 A⟩
  simpa only [show (3 : ℕ).choose 2 = 3 by decide, Nat.cast_ofNat] using
    eval_multiQueryExperiment_xorHash_le_prfAdvantage F A hA

/-- The wrapper rejects a repeated message and detects the collision once it sees a distinct one. -/
example :
    let m₀ : {m : List Bool // m.length ≤ 1} := ⟨[false], by decide⟩
    let m₁ : {m : List Bool // m.length ≤ 1} := ⟨[true], by decide⟩
    let A : ProbComp (List {m : List Bool // m.length ≤ 1}) := pure [m₀, m₀, m₁]
    let oracle (_ : Bool × Fin 1) : ProbComp (BitString 2) := pure 0
    (xorHashMultiQueryReduction 2 A).run oracle = pure false ∧
      (xorHashMultiQueryReduction 3 A).run oracle = pure true :=
  ⟨rfl, rfl⟩

/-- Equal blocks at different positions use different queries, and the extra block is ignored. -/
example :
    (xorHashWordQueries 2 2 [[false], [false], [true]]).run
        (fun q => pure (if q.2.headD false then [true, true] else [false, true])) =
      pure [true, false] := rfl

/-- No reply is needed to produce the initial zero digest for an empty message. -/
example :
    (xorHashWordQueries 2 2 []).run (fun _ => pure []) = pure [false, false] := rfl

/-- A constant table produces a collision for distinct valid one-bit messages. -/
example :
    (xorHashWordCollisionReduction (fun _ => 2) (fun _ => 1) (fun _ => 1)
        (fun _ => pure ⟨[[true]], [[false]]⟩) 0 []).run (fun _ => pure [true]) =
      pure true := rfl

/-- A malformed block loses even when the constant table would give equal digests. -/
example :
    (xorHashWordCollisionReduction (fun _ => 2) (fun _ => 1) (fun _ => 1)
        (fun _ => pure ⟨[[true, false]], [[false]]⟩) 0 []).run (fun _ => pure [true]) =
      pure false := rfl

open Turing.MultiTapeTM in
/-- A two-block cap and `n`-bit blocks and digests instantiate the security result. -/
example {family : List Bool → List Bool → List Bool}
    (hPRF : PseudorandomFunctionOver (fun n => 2 + n) id family) :
    IsComputationalUHF encUnary (encList encBits) (fun n => pure n)
      (fun _ n => xorHashWordValid 2 n)
      (fun _ => xorHashWordFamily (fun _ => 2) id id family) :=
  isComputationalUHF_xorHashWordFamily hPRF (.const 2) .id' negligible_inv_two_pow

/-- Only a distinct valid message within the cap produces a collision under a constant table. -/
example :
    let A : ℕ × ℕ → ProbComp (List (List (List Bool))) :=
      fun _ => pure [[[false]], [[false]], [[true, true]], [[true]]]
    let B := xorHashWordMultiQueryReduction (fun _ => 2) (fun _ => 1) (fun _ => 1)
    (B (fun _ => 3) A 0 []).run (fun _ => pure [true]) = pure false ∧
      (B (fun _ => 4) A 0 []).run (fun _ => pure [true]) = pure true ∧
      (B (fun _ => 4) A 0 []).IsQueryBounded 8 :=
  ⟨rfl, rfl, isQueryBounded_xorHashWordMultiQueryReduction _ _ _ _ _ _ _⟩

/-- The direct bound applies to two valid one-block messages and three-bit digests. -/
example :
    let ℓ : ℕ → ℕ := fun _ => 2
    let blockWidth : ℕ → ℕ := fun _ => 1
    let width : ℕ → ℕ := fun _ => 3
    let Q : ℕ → ℕ := fun _ => 2
    let A : ℕ × ℕ → ProbComp (List (List (List Bool))) :=
      fun _ => pure [[[false]], [[true]]]
    let F : List Bool → List Bool → List Bool := fun _ _ => [false, false, false]
    let B := xorHashWordMultiQueryReduction ℓ blockWidth width Q A
    Game.succProbability
        (multiQueryGame (fun n => pure n) (fun _ n => xorHashWordValid (ℓ n) (blockWidth n))
          (fun _ => xorHashWordFamily ℓ blockWidth width F) A 0) ≤
      Game.advantage (ProbComp.eval (prfRealGame (fun n => ℓ n + blockWidth n) F B 0))
        (ProbComp.eval (prfIdealGame (fun n => ℓ n + blockWidth n) width B 0)) + 1 / 4 := by
  intro ℓ blockWidth width Q A F B
  have hquarter : ((Q 0 : ℝ≥0) ^ 2 / 2) * ((2 : ℝ≥0) ^ width 0)⁻¹ = 1 / 4 := by
    norm_num [Q, width]
  have hcap : ∀ ms ∈ (ProbComp.eval (A (0, 0))).support, ms.length ≤ Q 0 := by
    intro ms hms
    simp only [A, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hms
    subst ms
    decide
  simpa only [hquarter] using
    succProbability_multiQueryGame_xorHashWordFamily_le (ℓ := ℓ) (blockWidth := blockWidth)
      (width := width) F (fun _ _ _ => rfl) A 0 hcap

/-- For `Q = 1`, `eval_prfIdealGame_xorHashWordMultiQueryReduction_le` gives ideal-table loss `0`,
and `succProbability_multiQueryGame_xorHashWordFamily_choose_le` eliminates the `+ Q²/(2|Y|)` term
entirely. -/
example :
    let ℓ : ℕ → ℕ := fun _ => 2
    let blockWidth : ℕ → ℕ := fun _ => 1
    let width : ℕ → ℕ := fun _ => 3
    let Q : ℕ → ℕ := fun _ => 1
    let A : ℕ × ℕ → ProbComp (List (List (List Bool))) := fun _ => pure [[[false]]]
    let F : List Bool → List Bool → List Bool := fun _ _ => [false, false, false]
    let B := xorHashWordMultiQueryReduction ℓ blockWidth width Q A
    ProbComp.eval (prfIdealGame (fun k => ℓ k + blockWidth k) width B 0) true = 0 ∧
      Game.succProbability
          (multiQueryGame (fun n => pure n) (fun _ n => xorHashWordValid (ℓ n) (blockWidth n))
            (fun _ => xorHashWordFamily ℓ blockWidth width F) A 0) ≤
        Game.advantage (ProbComp.eval (prfRealGame (fun n => ℓ n + blockWidth n) F B 0))
          (ProbComp.eval (prfIdealGame (fun n => ℓ n + blockWidth n) width B 0)) := by
  intro ℓ blockWidth width Q A F B
  have hideal :
      ProbComp.eval (prfIdealGame (fun k => ℓ k + blockWidth k) width B 0) true = 0 := by
    refine le_antisymm ?_ zero_le
    simpa [Q] using eval_prfIdealGame_xorHashWordMultiQueryReduction_le ℓ blockWidth width Q A 0
  have hcap : ∀ ms ∈ (ProbComp.eval (A (0, 0))).support, ms.length ≤ Q 0 := by
    intro ms hms
    simp only [A, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hms
    subst ms
    decide
  refine ⟨hideal, ?_⟩
  simpa [Q] using succProbability_multiQueryGame_xorHashWordFamily_choose_le
    (ℓ := ℓ) (blockWidth := blockWidth) (width := width) F (fun _ _ _ => rfl) A 0 hcap

/-- For `Q = 2` and 3-bit digests, `succProbability_multiQueryGame_xorHashWordFamily_choose_le`
gives the sharper `1 / 8` unordered-pair ideal-table bound (half of `Q²/(2|Y|) = 1/4`). -/
example :
    let ℓ : ℕ → ℕ := fun _ => 2
    let blockWidth : ℕ → ℕ := fun _ => 1
    let width : ℕ → ℕ := fun _ => 3
    let Q : ℕ → ℕ := fun _ => 2
    let A : ℕ × ℕ → ProbComp (List (List (List Bool))) := fun _ => pure [[[false]], [[true]]]
    let F : List Bool → List Bool → List Bool := fun _ _ => [false, false, false]
    let B := xorHashWordMultiQueryReduction ℓ blockWidth width Q A
    Game.succProbability
        (multiQueryGame (fun n => pure n) (fun _ n => xorHashWordValid (ℓ n) (blockWidth n))
          (fun _ => xorHashWordFamily ℓ blockWidth width F) A 0) ≤
      Game.advantage (ProbComp.eval (prfRealGame (fun n => ℓ n + blockWidth n) F B 0))
        (ProbComp.eval (prfIdealGame (fun n => ℓ n + blockWidth n) width B 0)) + 1 / 8 := by
  intro ℓ blockWidth width Q A F B
  have heigth : ((Q 0).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ width 0)⁻¹ = 1 / 8 := by
    norm_num [Q, width]
  have hcap : ∀ ms ∈ (ProbComp.eval (A (0, 0))).support, ms.length ≤ Q 0 := by
    intro ms hms
    simp only [A, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hms
    subst ms
    decide
  simpa only [heigth] using succProbability_multiQueryGame_xorHashWordFamily_choose_le
    (ℓ := ℓ) (blockWidth := blockWidth) (width := width) F (fun _ _ _ => rfl) A 0 hcap

private def echoGuess (target : Bool) : PredictionAdversary Bool Bool Unit where
  choose _ := pure (false, ())
  guess _ digest := pure ⟨target, digest⟩

example : ProbComp.eval (predictionExperiment (fun k : Bool => fun _ => k) (echoGuess true))
    true = 1 := by
  simp [predictionExperiment, echoGuess, ProbComp.eval_uniform, ENNReal.mul_inv_cancel]

example : ProbComp.eval (predictionExperiment (fun k : Bool => fun _ => k) (echoGuess false))
    true = 0 := by
  simp [predictionExperiment, echoGuess, ProbComp.eval_uniform]

private theorem isDeltaUniversalHash_xpolyHash_nnreal {F : Type} [Field F] [Fintype F] (ℓ : ℕ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype F)
      (fun k (m : {m : List F // m.length ≤ ℓ}) => xpolyHash k m.val)
      ((((ℓ : ℝ≥0) + 1) / Fintype.card F : ℝ≥0) : ENNReal) := by
  simpa only [ENNReal.coe_div (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := F))),
    ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one] using
    isDeltaUniversalHash_xpolyHash (F := F) ℓ

/-- Masked `Hxpoly` gives a one-time MAC for bounded-length messages. -/
example {F σ : Type} [Field F] [Fintype F] [DecidableEq F] (ℓ : ℕ)
    (A : TwoStage Unit {m : List F // m.length ≤ ℓ} F
      ({m : List F // m.length ≤ ℓ} × F) σ) :
    let H (key : F × F) (m : {m : List F // m.length ≤ ℓ}) := xpolyHash key.1 m.val + key.2
    Pr[oneTimeForgeExperiment (ProbComp.uniform (F × F)) (fun k m => pure (H k m))
      (fun k m t => decide (H k m = t)) (A.choose ()) A.guess] ≤ (ℓ + 1) / Fintype.card F := by
  simpa only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
    oneTimeForgeExperiment_hash_le
      (isPairwiseUnpredictable_add_uniform (isDeltaUniversalHash_xpolyHash_nnreal (F := F) ℓ)) A

private def repeatWithWrongTag : TwoStage Unit Bool Bool (Bool × Bool) Unit where
  choose _ := pure (false, ())
  guess _ tag := pure (false, !tag)

/-- A fresh pair with the queried message and a different tag fails equality verification. -/
example : ProbComp.eval
    (oneTimeForgeExperiment (pure ()) (fun _ _ => pure true)
      (fun _ _ t => decide (true = t))
      (repeatWithWrongTag.choose ()) repeatWithWrongTag.guess) true = 0 := by
  simp [oneTimeForgeExperiment, repeatWithWrongTag]

/-- Over a nontrivial message space (`0 < ℓ`), `forgeExperiment_hash_freshPair_le` bounds arbitrary
`Signer.oneTime` oracle adversaries (including `0`-query and multi-query adversaries) on masked
`Hxpoly`. -/
example {F : Type} [Field F] [Fintype F] [DecidableEq F] [Inhabited F] {ℓ : ℕ} (hℓ : 0 < ℓ)
    (A : Unit → ProbOracleComp (fun _ : {m : List F // m.length ≤ ℓ} => F)
      ({m : List F // m.length ≤ ℓ} × F)) :
    let H (key : F × F) (m : {m : List F // m.length ≤ ℓ}) := xpolyHash key.1 m.val + key.2
    Pr[forgeExperiment (((), ·) <$> ProbComp.uniform (F × F))
        (Signer.ofSign (fun k m => pure (H k m))).oneTime
        (fun _ k m t => decide (H k m = t)) freshPair A] ≤ (ℓ + 1) / Fintype.card F := by
  have : Nontrivial {m : List F // m.length ≤ ℓ} :=
    ⟨⟨[], Nat.zero_le _⟩, ⟨[0], Nat.succ_le_of_lt hℓ⟩, by simp⟩
  simpa only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using
    forgeExperiment_hash_freshPair_le
      (isPairwiseUnpredictable_add_uniform (isDeltaUniversalHash_xpolyHash_nnreal (F := F) ℓ)) A

/-- **`[Nontrivial M]` necessity witness (`M = Unit`):** a constant hash `H : Unit → Unit → Bool`
satisfies `IsPairwiseUnpredictable H 0` vacuously (no two distinct messages exist), yet a `0`-query
forger in `forgeExperiment` outputs `((), false)` with empty log and wins with probability `1`. -/
theorem forgeExperiment_hash_unit_eq_one :
    let H : Unit → Unit → Bool := fun _ _ => false
    IsPairwiseUnpredictable H 0 ∧
      ProbComp.eval
        (forgeExperiment (((), ·) <$> ProbComp.uniform Unit)
          (Signer.ofSign (fun k m => pure (H k m))).oneTime
          (fun _ k m t => decide (H k m = t)) freshPair
          (fun _ => pure ((), false))) true = 1 := by
  refine ⟨fun σ B => ?_, ?_⟩
  · have hfalse : ProbComp.eval (predictionExperiment (fun _ _ : Unit => false) B) true = 0 := by
      simp [predictionExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
        PMF.uniformOfFintype_unit]
    rw [hfalse]
  · simp [forgeExperiment, ProbOracleComp.runLogWith, ProbOracleComp.runState, freshPair,
      ProbComp.eval_uniform, PMF.uniformOfFintype_unit]

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The single uniform strict PPT adversary `xpolyPredictionUniform` wins across varying prime
moduli (`p = 2, 5, 17`) and length caps, matching `eval_predictionExperiment_xpolyHash`. -/
example :
    TwoStage.IsPPT Turing.MultiTapeTM.encNat encXpolyMessage Turing.MultiTapeTM.encNat
      (encPredictionGuess encXpolyMessage Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat
      (fun _ => xpolyPredictionUniform) ∧
    ProbComp.eval (xpolyPredictionExperiment 2 1 xpolyPredictionUniform) true = 1 ∧
    ProbComp.eval (xpolyPredictionExperiment 5 1 xpolyPredictionUniform) true = 1 ∧
    ProbComp.eval (xpolyPredictionExperiment 17 3 xpolyPredictionUniform) true = 1 := by
  refine ⟨isPPT_xpolyPredictionUniform, ?_, ?_, ?_⟩
  · rw [eval_xpolyPredictionExperiment_xpolyPredictionUniform le_rfl,
      eval_predictionExperiment_xpolyHash le_rfl]
  · rw [eval_xpolyPredictionExperiment_xpolyPredictionUniform le_rfl,
      eval_predictionExperiment_xpolyHash le_rfl]
  · rw [eval_xpolyPredictionExperiment_xpolyPredictionUniform (by decide : 1 ≤ 3),
      eval_predictionExperiment_xpolyHash (by decide : 1 ≤ 3)]

/-- Refutation instantiated on an unbounded growing prime family `p n = Nat.minFac (n ! + 1)`. -/
example :
    ¬ Game.Indistinguishable
      (xpolyPredictionGame (fun n => pure (Nat.minFac (n.factorial + 1))) (fun n => n + 1)
        (σ := ℕ))
      (fun _ _ => PMF.pure false)
      (TwoStage.IsPPT Turing.MultiTapeTM.encNat encXpolyMessage Turing.MultiTapeTM.encNat
        (encPredictionGuess encXpolyMessage Turing.MultiTapeTM.encNat)
        Turing.MultiTapeTM.encNat) := by
  refine not_indistinguishable_xpolyPredictionGame _ _ (fun n p hp => ?_) (fun _ => by omega)
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hp
  subst hp
  exact Nat.minFac_prime (Nat.ne_of_gt (Nat.succ_lt_succ (Nat.factorial_pos n)))

private def expDigestPrediction : TwoStage ℕ (List ℕ) ℕ (PredictionGuess (List ℕ) ℕ) ℕ where
  choose p := pure ([], p)
  guess p _ := pure ⟨[0], 2 ^ p⟩

/-- Negative PPT witness: an adversary whose stage-2 digest has value `2 ^ p` (encoding length
`p + 1`, exponential in `|encNat p| = O(log p)`) is rejected by the uniform binary-modulus
`TwoStage.IsPPT` predicate. -/
theorem not_isPPT_expDigestPrediction :
    ¬ TwoStage.IsPPT Turing.MultiTapeTM.encNat encXpolyMessage Turing.MultiTapeTM.encNat
      (encPredictionGuess encXpolyMessage Turing.MultiTapeTM.encNat) Turing.MultiTapeTM.encNat
      (fun _ => expDigestPrediction) := by
  intro h
  obtain ⟨c, d, hlen⟩ := h.guess.length_le
  have hmem (p : ℕ) : (⟨[0], 2 ^ p⟩ : PredictionGuess (List ℕ) ℕ) ∈
      (ProbComp.eval (expDigestPrediction.guess p 0)).support := by
    simp [expDigestPrediction]
  have hbound (m : ℕ) : 2 ^ m + 1 ≤ c * (2 * m + 5) ^ d := by
    have h1 := hlen (0, 2 ^ m, 0) ⟨[0], 2 ^ (2 ^ m)⟩ (hmem (2 ^ m))
    have hdig : (Turing.MultiTapeTM.encNat (2 ^ (2 ^ m))).length ≤
        (encPredictionGuess encXpolyMessage Turing.MultiTapeTM.encNat ⟨[0], 2 ^ (2 ^ m)⟩).length :=
      encPredictionGuess_digest_length_le encXpolyMessage Turing.MultiTapeTM.encNat
        ⟨[0], 2 ^ (2 ^ m)⟩
    have hpow : (Turing.MultiTapeTM.encNat (2 ^ (2 ^ m))).length = 2 ^ m + 1 := by
      simp only [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len, Nat.size_pow]
    have hin : (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
        (0, 2 ^ m, 0)).length + 1 = 2 * m + 5 := by
      simp only [Turing.MultiTapeTM.length_encProd, Turing.MultiTapeTM.encUnary_apply,
        Turing.MultiTapeTM.encNat_apply, List.length_replicate, Nat.size_eq_bits_len,
        Nat.size_pow, Nat.size_zero]
      omega
    calc
      2 ^ m + 1 = (Turing.MultiTapeTM.encNat (2 ^ (2 ^ m))).length := hpow.symm
      _ ≤ (encPredictionGuess encXpolyMessage Turing.MultiTapeTM.encNat
            ⟨[0], 2 ^ (2 ^ m)⟩).length := hdig
      _ ≤ c * ((Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)
            (0, 2 ^ m, 0)).length + 1) ^ d := h1
      _ = c * (2 * m + 5) ^ d := by rw [hin]
  have hpoly : Cslib.PolynomiallyBounded (fun m => c * (2 * m + 5) ^ d) := by
    fun_prop
  have hnegl : Negligible (fun _ : ℕ => (1 : ℝ≥0)) := by
    refine negligible_of_le hpoly.negligible_div_two_pow fun m => ?_
    rw [one_le_div (by positivity)]
    exact_mod_cast Nat.le_of_succ_le (hbound m)
  exact not_negligible_const one_ne_zero hnegl

private def wrongDigestPrediction : TwoStage ℕ (List ℕ) ℕ (PredictionGuess (List ℕ) ℕ) ℕ where
  choose p := pure ([], p)
  guess p t := pure ⟨[0], (t * t + 1) % p⟩

private def unreducedDigestPrediction : TwoStage ℕ (List ℕ) ℕ (PredictionGuess (List ℕ) ℕ) ℕ where
  choose p := pure ([], p)
  guess _ t := pure ⟨[0], t * t⟩

private def nonCanonicalBlockPrediction :
    TwoStage ℕ (List ℕ) ℕ (PredictionGuess (List ℕ) ℕ) ℕ where
  choose p := pure ([0], p)
  guess p t := pure ⟨[p], t⟩

/-- Negative experiment witnesses: wrong digests, non-canonical blocks (`p ≥ p`), zero length cap,
and composite moduli fail `xpolyPredictionExperiment`; omitting `% p` also fails to win with
probability `1`. -/
example :
    ProbComp.eval (xpolyPredictionExperiment 5 1 wrongDigestPrediction) true = 0 ∧
    ProbComp.eval (xpolyPredictionExperiment 5 1 nonCanonicalBlockPrediction) true = 0 ∧
    ProbComp.eval (xpolyPredictionExperiment 5 0 xpolyPredictionUniform) true = 0 ∧
    ProbComp.eval (xpolyPredictionExperiment 4 1 xpolyPredictionUniform) true = 0 ∧
    ProbComp.eval (xpolyPredictionExperiment 5 1 unreducedDigestPrediction) true < 1 := by
  have h5 : Nat.Prime 5 := Fact.out
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hwrong (k : ZMod 5) : (k.val * k.val + 1) % 5 ≠ (k * k).val := by
      rw [ZMod.val_mul]
      omega
    simp [xpolyPredictionExperiment, h5, wrongDigestPrediction, xpolyHash, polyHash, hwrong]
  · simp [xpolyPredictionExperiment, h5, nonCanonicalBlockPrediction]
  · simp [xpolyPredictionExperiment, h5, xpolyPredictionUniform]
  · simp [xpolyPredictionExperiment, show ¬ Nat.Prime 4 by decide]
  · by_contra hge
    have heq : ProbComp.eval (xpolyPredictionExperiment 5 1 unreducedDigestPrediction) true = 1 :=
      le_antisymm (PMF.coe_le_one _ _) (not_lt.mp hge)
    have hsupp := (PMF.apply_eq_one_iff _ _).mp heq
    have hfalse : false ∈
        (ProbComp.eval (xpolyPredictionExperiment 5 1 unreducedDigestPrediction)).support := by
      simp only [xpolyPredictionExperiment, h5, ↓reduceDIte, unreducedDigestPrediction,
        ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
        PMF.mem_support_uniformOfFintype, true_and]
      refine ⟨(3 : ZMod 5), ?_⟩
      have h3 : (3 : ZMod 5).val = 3 := ZMod.val_natCast_of_lt (by decide : 3 < 5)
      have hne : (3 : ZMod 5).val * (3 : ZMod 5).val ≠ ((3 : ZMod 5) * 3).val := by
        rw [ZMod.val_mul, h3]
        decide
      simp [xpolyHash, polyHash, hne]
    rw [hsupp, Set.mem_singleton_iff] at hfalse
    exact Bool.false_ne_true hfalse

/-- External-module transparency witness for exposed `collisionPairToBatch`: preserves order
`[pair.first, pair.second]` rather than reversing `[0, 1]` to `[1, 0]`. -/
example {M : Type} (guess : ProbComp (CollisionGuess M)) :
    collisionPairToBatch guess = ((fun pair => [pair.first, pair.second]) <$> guess) ∧
      ProbComp.eval (collisionPairToBatch (pure (⟨0, 1⟩ : CollisionGuess ℕ))) =
        PMF.pure [0, 1] :=
  ⟨rfl, by simp [collisionPairToBatch, ProbComp.eval_pure]⟩

end Cslib.Crypto.UHF.Tests
