/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.PolynomialCommitment.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete tests for polynomial commitments, evaluation batching, and the Ligero matrix-code IOP

Exercises `PolyCommitScheme.direct`, strengthened `EvalComplete` (including a negative
counterexample where `Opening.value` is wrong while `verifyEval` accepts `eval p z`), game-based
commitment and evaluation binding (`commitmentBindingGame`, `evalBindingGame`,
`succProbability_evalBindingGame_le`, and broken-scheme refutations), random-linear-combination
evaluation batching (`toOuterMeasure_batchEval_eq`), and the Ligero matrix-code IOP checks
(`ligeroColumnCheck`, `ligeroEvalCheck`, `toOuterMeasure_ligeroRowComb_eq`, plus a cheating-prover
counterexample showing `LigeroMatrixIOP.columnReduction` accepts a dishonest response with
probability `1`) over `ZMod 5`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.PolynomialCommitment

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Interactive Cslib.Probability
open scoped BigOperators ENNReal NNReal Matrix

private instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- A concrete linear polynomial `2 * X + 1` over `ZMod 5` opens and verifies at `z = 3`, while
a wrong value `y = 4` is rejected. -/
example :
    let S := PolyCommitScheme.direct (ZMod 5) 2
    let p : Polynomial (ZMod 5) := Polynomial.C 2 * Polynomial.X + Polynomial.C 1
    (S.openEval p () 3).value = S.eval p 3 ∧
      S.verifyEval (S.commit p ()) 3 (S.openEval p () 3).value (S.openEval p () 3).proof = true ∧
      S.verifyEval (S.commit p ()) 3 4 () = false := by
  have hp : (PolyCommitScheme.direct (ZMod 5) 2).ValidPoly
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hcomp := PolyCommitScheme.direct_evalComplete (ZMod 5) 2 _ () 3 hp
  refine ⟨hcomp.1, hcomp.2, ?_⟩
  simp only [PolyCommitScheme.direct, decide_eq_false_iff_not, not_and, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  intro _
  decide

/-! ### Regression test: `EvalComplete` rejects wrong `Opening.value` -/

private def wrongValueDirect :
    PolyCommitScheme (Polynomial (ZMod 5)) Unit (ZMod 5) (ZMod 5) (Polynomial (ZMod 5)) Unit where
  eval p z := p.eval z
  ValidPoly p := p.natDegree ≤ 2
  commit p _ := p
  openEval p _ z := { value := p.eval z + 1, proof := () }
  verifyEval c z y _ := decide (c.natDegree ≤ 2 ∧ c.eval z = y)

/-- Even though `wrongValueDirect` passes `verifyEval` when fed the true value `eval p z` directly,
its honest `openEval` returns `eval p z + 1`, so strengthened `EvalComplete` rejects it. -/
example :
    (∀ p r z, wrongValueDirect.ValidPoly p →
      wrongValueDirect.verifyEval (wrongValueDirect.commit p r) z (wrongValueDirect.eval p z)
        (wrongValueDirect.openEval p r z).proof = true) ∧
    ¬ wrongValueDirect.EvalComplete := by
  refine ⟨fun p _ z hp => by simpa [wrongValueDirect] using hp, fun hcomp => ?_⟩
  have h0 : wrongValueDirect.ValidPoly 0 := by simp [wrongValueDirect]
  have hval := (hcomp 0 () 0 h0).1
  simp only [wrongValueDirect, Polynomial.eval_zero, zero_add] at hval
  exact absurd hval (by decide)

/-! ### Positive and negative game-based binding regression tests -/

/-- `PolyCommitScheme.direct` has zero success probability in both `commitmentBindingGame` and
`evalBindingGame` against any adversary. -/
example (advC : Unit → ProbComp (PolyCommitScheme.CommitmentCollision (Polynomial (ZMod 5)) Unit))
    (advE : Unit → ProbComp
      (PolyCommitScheme.EvalEquivocation (ZMod 5) (ZMod 5) (Polynomial (ZMod 5)) Unit)) :
    (PolyCommitScheme.commitmentBindingGame (PMF.pure ()) id
      (fun _ => PolyCommitScheme.direct (ZMod 5) 2) advC).succProbability = 0 ∧
    (PolyCommitScheme.evalBindingGame (PMF.pure ()) id
      (fun _ => PolyCommitScheme.direct (ZMod 5) 2) advE).succProbability = 0 := by
  refine ⟨?_, ?_⟩
  · exact PolyCommitScheme.succProbability_commitmentBindingGame_eq_zero (PMF.pure ()) id
      (fun _ => PolyCommitScheme.direct (ZMod 5) 2)
      (fun _ _ => PolyCommitScheme.direct_commitmentBinding (ZMod 5) 2) advC
  · exact PolyCommitScheme.succProbability_evalBindingGame_eq_zero (PMF.pure ()) id
      (fun _ => PolyCommitScheme.direct (ZMod 5) 2)
      (fun _ _ => PolyCommitScheme.direct_evaluationBinding (ZMod 5) 2) advE

private def brokenConstantPCS :
    PolyCommitScheme (Polynomial (ZMod 5)) Unit (ZMod 5) (ZMod 5) Unit Unit where
  eval p z := p.eval z
  ValidPoly _ := True
  commit _ _ := ()
  openEval p _ z := { value := p.eval z, proof := () }
  verifyEval _ _ _ _ := true

private instance : DecidablePred brokenConstantPCS.ValidPoly := fun _ => isTrue trivial

private noncomputable def brokenCommitCol :
    PolyCommitScheme.CommitmentCollision (Polynomial (ZMod 5)) Unit where
  poly₁ := 0
  rand₁ := ()
  poly₂ := 1
  rand₂ := ()

private def brokenEvalEqv : PolyCommitScheme.EvalEquivocation (ZMod 5) (ZMod 5) Unit Unit where
  commitment := ()
  point := 0
  value₁ := 0
  proof₁ := ()
  value₂ := 1
  proof₂ := ()

/-- `brokenConstantPCS` admits concrete collisions/equivocations, fails both perfect binding
notions, and is broken with probability `1` in both `commitmentBindingGame` and `evalBindingGame`,
refuting `Game.Indistinguishable` against any class containing the trivial attacker. -/
example :
    brokenConstantPCS.IsCommitmentCollision brokenCommitCol ∧
    brokenConstantPCS.IsEvalEquivocation brokenEvalEqv ∧
    ¬ brokenConstantPCS.CommitmentBinding ∧
    ¬ brokenConstantPCS.EvaluationBinding ∧
    (PolyCommitScheme.commitmentBindingGame (PMF.pure ()) id
      (fun _ => brokenConstantPCS) (fun _ => pure brokenCommitCol)).succProbability = 1 ∧
    (PolyCommitScheme.evalBindingGame (PMF.pure ()) id
      (fun _ => brokenConstantPCS) (fun _ => pure brokenEvalEqv)).succProbability = 1 ∧
    ¬ Game.Indistinguishable
      (fun (adv : ℕ → Unit →
            ProbComp (PolyCommitScheme.EvalEquivocation (ZMod 5) (ZMod 5) Unit Unit)) n =>
          PolyCommitScheme.evalBindingGame (PMF.pure ()) id
            (fun _ => brokenConstantPCS) (adv n))
      (fun _ _ => PMF.pure false) (fun _ => True) := by
  have hcol : brokenConstantPCS.IsCommitmentCollision brokenCommitCol := by
    refine ⟨trivial, trivial, ?_, rfl⟩
    exact zero_ne_one
  have heqv : brokenConstantPCS.IsEvalEquivocation brokenEvalEqv := by
    refine ⟨by decide, rfl, rfl⟩
  have hgameC :
      (PolyCommitScheme.commitmentBindingGame (PMF.pure ()) id
        (fun _ => brokenConstantPCS) (fun _ => pure brokenCommitCol)).succProbability = 1 := by
    have htrue : brokenConstantPCS.isCommitmentCollision brokenCommitCol = true :=
      (brokenConstantPCS.isCommitmentCollision_eq_true brokenCommitCol).mpr hcol
    simp [PolyCommitScheme.commitmentBindingGame, Game.witnessSearch, Game.succProbability, htrue]
  have hgameE : (PolyCommitScheme.evalBindingGame (PMF.pure ()) id
      (fun _ => brokenConstantPCS) (fun _ => pure brokenEvalEqv)).succProbability = 1 := by
    have htrue : brokenConstantPCS.isEvalEquivocation brokenEvalEqv = true :=
      (brokenConstantPCS.isEvalEquivocation_eq_true brokenEvalEqv).mpr heqv
    simp [PolyCommitScheme.evalBindingGame, Game.witnessSearch, Game.succProbability, htrue]
  refine ⟨hcol, heqv, fun h => hcol.2.2.1 (h _ _ _ _ hcol.1 hcol.2.1 hcol.2.2.2),
    fun h => heqv.1 (h _ _ _ _ _ _ heqv.2.1 heqv.2.2), hgameC, hgameE, fun hind => ?_⟩
  have hneg := hind.negligible_succProbability (fun _ _ => pure brokenEvalEqv) trivial
  have hconst : (fun _ : ℕ => (1 : ℝ≥0)) = fun _ =>
      (PolyCommitScheme.evalBindingGame (PMF.pure ()) id
        (fun _ => brokenConstantPCS) (fun _ => pure brokenEvalEqv)).succProbability := by
    funext _
    exact hgameE.symm
  exact not_negligible_const one_ne_zero (hconst ▸ hneg)

/-! ### Non-degenerate keyed evaluation-binding extraction test -/

private def keyedToyPCS (pk : ZMod 5) :
    PolyCommitScheme (Polynomial (ZMod 5)) Unit (ZMod 5) (ZMod 5) Unit (ZMod 5) where
  eval p z := p.eval z
  ValidPoly _ := True
  commit _ _ := ()
  openEval p _ z := { value := p.eval z, proof := 0 }
  verifyEval _ _ y π := decide (y = 0 ∨ 2 * π = pk)

private def keyedToyExtract :
    ZMod 5 → PolyCommitScheme.EvalEquivocation (ZMod 5) (ZMod 5) Unit (ZMod 5) → ZMod 5 :=
  fun _ eqv => if eqv.value₁ = 0 then eqv.proof₂ else eqv.proof₁

/-- Concrete keyed-family extraction witness over `ZMod 5`: any evaluation equivocation for
`keyedToyPCS (2 * k)` extracts the secret key `k` via `keyedToyExtract`, so
`succProbability_evalBindingGame_le` upper-bounds every adversary's binding advantage by the
witness-search game, and a concrete guessing adversary attains `1 / 5` on both sides. -/
example :
    (∀ adv : ZMod 5 →
      ProbComp (PolyCommitScheme.EvalEquivocation (ZMod 5) (ZMod 5) Unit (ZMod 5)),
      (PolyCommitScheme.evalBindingGame (PMF.uniformOfFintype (ZMod 5)) (fun k => 2 * k)
        keyedToyPCS adv).succProbability ≤
      (Game.witnessSearch (PMF.uniformOfFintype (ZMod 5)) (fun k => 2 * k)
        (fun k w => decide (w = k))
        (fun pk => keyedToyExtract pk <$> adv pk)).succProbability) ∧
    (PolyCommitScheme.evalBindingGame (PMF.uniformOfFintype (ZMod 5)) (fun k => 2 * k)
      keyedToyPCS (fun _ => pure ⟨(), 0, 0, 0, 1, 3⟩)).succProbability = 1 / 5 := by
  refine ⟨fun adv => ?_, ?_⟩
  · refine PolyCommitScheme.succProbability_evalBindingGame_le
      (PMF.uniformOfFintype (ZMod 5)) (fun k => 2 * k) keyedToyPCS
      (fun k w => decide (w = k)) keyedToyExtract (fun k _ eqv heqv => ?_) adv
    have hv1 : eqv.value₁ = 0 ∨ 2 * eqv.proof₁ = 2 * k := by
      simpa [keyedToyPCS] using heqv.2.1
    have hv2 : eqv.value₂ = 0 ∨ 2 * eqv.proof₂ = 2 * k := by
      simpa [keyedToyPCS] using heqv.2.2
    have h2 : (2 : ZMod 5) ≠ 0 := by decide
    simp only [keyedToyExtract]
    split_ifs with h1
    · have h2ne : eqv.value₂ ≠ 0 := fun h => heqv.1 (h1.trans h.symm)
      exact decide_eq_true (mul_left_cancel₀ h2 (hv2.resolve_left h2ne))
    · exact decide_eq_true (mul_left_cancel₀ h2 (hv1.resolve_left h1))
  · have happly :
        (PolyCommitScheme.evalBindingGame (PMF.uniformOfFintype (ZMod 5)) (fun k => 2 * k)
          keyedToyPCS (fun _ => pure ⟨(), 0, 0, 0, 1, 3⟩)) true = 1 / 5 := by
      simp only [PolyCommitScheme.evalBindingGame, Game.witnessSearch, Game.withSetup,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_apply,
        PMF.uniformOfFintype_apply, ZMod.card, tsum_fintype]
      rw [Finset.sum_eq_single (3 : ZMod 5)]
      · have htrue :
            (keyedToyPCS (2 * (3 : ZMod 5))).isEvalEquivocation ⟨(), 0, 0, 0, 1, 3⟩ = true := by
          decide
        simp [htrue]
      · intro k _ hk
        have hfalse : (keyedToyPCS (2 * k)).isEvalEquivocation ⟨(), 0, 0, 0, 1, 3⟩ = false := by
          revert k hk
          decide
        simp [hfalse]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp [Game.succProbability, happly, ENNReal.toNNReal_ofNat]

/-- Two evaluation functions `Fin 2 → ZMod 5 → ZMod 5` where the first claimed evaluation at `z = 2`
is wrong (`(2 : ZMod 5) ≠ 3`): a uniform linear combination `r : Fin 2 → ZMod 5` agrees with the
false claim with probability *exactly* `1 / 5`. -/
example :
    let eval : (ZMod 5 → ZMod 5) → ZMod 5 → ZMod 5 := fun f z => f z
    let p : Fin 2 → (ZMod 5 → ZMod 5) := ![fun z => z, fun z => z + 1]
    let y : Fin 2 → ZMod 5 := ![3, 3]
    (PMF.uniformOfFintype (Fin 2 → ZMod 5)).toOuterMeasure
        {r | ∑ i : Fin 2, r i * eval (p i) 2 = ∑ i : Fin 2, r i * y i} =
      1 / 5 := by
  intro eval p y
  have hne : eval (p 0) 2 ≠ y 0 := by decide
  have h := toOuterMeasure_batchEval_eq eval p 2 y hne
  simpa [ZMod.card] using h

/-! ### Concrete Ligero matrix-code IOP checks over `ZMod 5` -/

private def testU : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![1, 2; 3, 4]
private def testG : Matrix (Fin 2) (Fin 3) (ZMod 5) := !![1, 0, 1; 0, 1, 1]
private def testR : Fin 2 → ZMod 5 := ![2, 1]
private def testC : Fin 2 → ZMod 5 := ![1, 3]

example :
    (∀ j : Fin 3,
      ligeroColumnCheck testG (testU * testG) testR (ligeroRowComb testR testU) j = true) ∧
    (∀ j : Fin 3,
      ligeroEvalCheck testG (testU * testG) testR testC (ligeroEval testU testR testC)
        (ligeroRowComb testR testU) j = true) := by
  decide

private def badM : Matrix (Fin 2) (Fin 3) (ZMod 5) :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then (testU * testG) 0 0 + 1 else (testU * testG) i j

/-- Corrupting entry `(0, 0)` of `testU * testG` over `ZMod 5` is caught at column `0` by a uniform
challenge `r : Fin 2 → ZMod 5` except with probability *exactly* `1 / 5`. -/
example :
    (PMF.uniformOfFintype (Fin 2 → ZMod 5)).toOuterMeasure
        {r | (r ᵥ* badM) 0 = (ligeroRowComb r testU ᵥ* testG) 0} =
      1 / 5 := by
  have hne : badM 0 0 ≠ ((testU 0) ᵥ* testG) 0 := by decide
  have h := toOuterMeasure_ligeroRowComb_eq testG badM testU hne
  simpa [ZMod.card] using h

private def honestLigero : LigeroMatrixIOP (ZMod 5) 2 2 3 :=
  ⟨testG, testU, testU * testG⟩

private def badLigero : LigeroMatrixIOP (ZMod 5) 2 2 3 :=
  ⟨testG, testU, badM⟩

private noncomputable def cheatLigeroProver :
    ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (LigeroMatrixIOP.spec 2 2 (ZMod 5)) Unit) :=
  pure (show (Fin 2 → ZMod 5) → ProbOracleComp OracleSpec.empty
      (ProbOracleComp OracleSpec.empty ((Fin 2 → ZMod 5) × Unit)) from
    fun r => pure (pure (![(r ᵥ* badM) 0, 0], ())))

/-- Concrete `LigeroMatrixIOP` witness and cheating-prover counterexample over `ZMod 5`:
1. `honestLigero` is row-consistent at every column and satisfies `columnReduction_complete`;
2. `badLigero` is NOT row-consistent at column `0`, and `columnReduction_honestResponse_sound`
   bounds the probability of an accepted honest-response output in `language badLigero.relOut`
   by `1 / 5`;
3. Yet the cheating prover `cheatLigeroProver` (sending `v = ![(r ᵥ* badM) 0, 0]`) makes
   `badLigero.columnReduction.verifier` accept (`e.output.isSome`) with probability `1`, witnessing
   why `columnReduction_honestResponse_sound` is strictly an honest-response bound rather than full
   cheating-prover soundness. -/
example :
    (∀ j : Fin 3, honestLigero.RowConsistentAt j) ∧
    ¬ badLigero.RowConsistentAt 0 ∧
    (World.plain.eval
      (badLigero.columnReduction.verifier.execute 0 cheatLigeroProver)).toOuterMeasure
        {e | ∃ rv ∈ language badLigero.relOut, e.output = some rv} ≤ 1 / 5 ∧
    (World.plain.eval
      (badLigero.columnReduction.verifier.execute 0 cheatLigeroProver)).toOuterMeasure
        {e | e.output.isSome} = 1 := by
  have hcons : ∀ j : Fin 3, honestLigero.RowConsistentAt j := by
    intro j i
    revert j i
    change ∀ j : Fin 3, ∀ i : Fin 2, (testU * testG) i j = ((testU i) ᵥ* testG) j
    decide
  have hnot : ¬ badLigero.RowConsistentAt 0 := by
    intro h
    have h0 : badM 0 0 = ((testU 0) ᵥ* testG) 0 := h 0
    revert h0
    decide
  have hhonest : (World.plain.eval
      (badLigero.columnReduction.verifier.execute 0 cheatLigeroProver)).toOuterMeasure
      {e | ∃ rv ∈ language badLigero.relOut, e.output = some rv} ≤ 1 / 5 := by
    have hs := badLigero.columnReduction_honestResponse_sound 0 (fun ⟨_, h⟩ => hnot h) Unit
      cheatLigeroProver
    simpa [ZMod.card] using hs
  have hcheat : (World.plain.eval
      (badLigero.columnReduction.verifier.execute 0 cheatLigeroProver)).toOuterMeasure
      {e | e.output.isSome} = 1 := by
    rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply, badLigero.columnReduction_samplers]
    simp only [cheatLigeroProver, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
      PMF.pure_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
    have hchk (r : Fin 2 → ZMod 5) :
        ligeroColumnCheck badLigero.G badLigero.M r ![(r ᵥ* badM) 0, 0] 0 = true := by
      simp [ligeroColumnCheck, badLigero, testG, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have hterm (r : Fin 2 → ZMod 5) :
        (PMF.pure ((r, ![(r ᵥ* badM) 0, 0], ()), ())).toOuterMeasure
          ((fun p => Execution.mk (s := LigeroMatrixIOP.spec 2 2 (ZMod 5)) p.1
            (badLigero.columnReduction.verifier.outputOn 0 p.1) p.2) ⁻¹'
            {e | e.output.isSome}) = 1 := by
      rw [PMF.toOuterMeasure_pure_apply]
      have hmem : (badLigero.columnReduction.verifier.outputOn 0
          (r, ![(r ᵥ* badM) 0, 0], ())).isSome = true := by
        rw [badLigero.columnReduction_outputOn, hchk r]
        rfl
      exact ite_eq_left hmem
    simp only [hterm, mul_one, PMF.tsum_coe]
  exact ⟨hcons, hnot, hhonest, hcheat⟩

end CslibFrontierTests.Crypto.PolynomialCommitment
