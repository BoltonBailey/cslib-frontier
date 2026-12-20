/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.Groth16
import CslibFrontier.Crypto.Protocols.LogUp
import Mathlib.Tactic.NormNum.Prime
import CslibFrontier.Crypto.Protocols.PolynomialCommitment.LigeroEvalIOP
import Mathlib.Algebra.Field.ZMod

/-!
# Groth16, LogUp, and Ligero Evaluation IOP Tests

Consolidated concrete finite-field tests for Groth16 SNARKs, LogUp lookup arguments,
and Ligero evaluation IOPs.
-/

set_option linter.privateModule false

section

namespace CslibFrontierTests.Crypto.Groth16

open Cslib.Crypto.Protocols.Groth16 Cslib.Probability Polynomial
open scoped ENNReal

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Two-constraint quadratic R1CS `x * x = z`, `(1 + z) * (1 + x) = out` over `ZMod q` with public
wires `[1, out]` and private wires `[x, z]`. -/
def cubicR1CS (q : ℕ) : R1CS q 2 2 2 where
  matA
    | 0, 2 => 1
    | 1, 0 => 1
    | 1, 3 => 1
    | _, _ => 0
  matB
    | 0, 2 => 1
    | 1, 0 => 1
    | 1, 2 => 1
    | _, _ => 0
  matC
    | 0, 3 => 1
    | 1, 1 => 1
    | _, _ => 0

/-- Distinct constraint roots `0, 1 : ZMod q`. -/
def roots01 (q : ℕ) : Fin 2 → ZMod q
  | 0 => 0
  | 1 => 1

/-- Public input `[1, 1]` over `ZMod 7`. -/
def pub7 : Fin 2 → ZMod 7
  | 0 => 1
  | 1 => 1

/-- First valid private witness `(x = 2, z = 4)` for `out = 1` over `ZMod 7`. -/
def priv7a : Fin 2 → ZMod 7
  | 0 => 2
  | 1 => 4

/-- Second valid private witness `(x = 0, z = 0)` for `out = 1` over `ZMod 7`. -/
def priv7b : Fin 2 → ZMod 7
  | 0 => 0
  | 1 => 0

/-- Invalid private witness `(x = 2, z = 5)` over `ZMod 7`. -/
def priv7Bad : Fin 2 → ZMod 7
  | 0 => 2
  | 1 => 5

/-- Trapdoor `(α = 2, β = 3, γ = 5, δ = 4, τ = 3)` over `ZMod q`. -/
def tdSample (q : ℕ) : Trapdoor q :=
  ⟨2, 3, 5, 4, 3⟩

/-- Multiplication bilinear pairing on `ZMod q`. -/
def mulPair (q : ℕ) : ZMod q →ₗ[ZMod q] ZMod q →ₗ[ZMod q] ZMod q :=
  LinearMap.mul (ZMod q) (ZMod q)

/-- Proving key for `cubicR1CS 7` at `tdSample 7` (`g₁ = g₂ = 1`, `d = 2`), hand-evaluated from
`setupPK` (not machine-checked against it). -/
def pk7 : ProvingKey 2 2 2 (ZMod 7) (ZMod 7) where
  alphaG1 := 2
  betaG1 := 3
  betaG2 := 3
  deltaG1 := 4
  deltaG2 := 4
  uG1
    | 0 => 3
    | 1 => 0
    | 2 => 5
    | 3 => 3
  vG1
    | 0 => 3
    | 1 => 0
    | 2 => 1
    | 3 => 0
  vG2
    | 0 => 3
    | 1 => 0
    | 2 => 1
    | 3 => 0
  lG1
    | 0 => 6
    | 1 => 0
  hG1
    | 0 => 5
    | 1 => 1

/-- Verifying key for `cubicR1CS 7` at `tdSample 7`, hand-evaluated from `setupVK`. -/
def vk7 : VerifyingKey 2 (ZMod 7) (ZMod 7) (ZMod 7) where
  alphaBetaGT := 6
  gammaG2 := 5
  deltaG2 := 4
  icG1
    | 0 => 3
    | 1 => 2

/-- Degenerate verifying key with `deltaG2 = 0` over `ZMod 7`. -/
def vk7ZeroDelta : VerifyingKey 2 (ZMod 7) (ZMod 7) (ZMod 7) where
  alphaBetaGT := 6
  gammaG2 := 5
  deltaG2 := 0
  icG1
    | 0 => 3
    | 1 => 2

/-- Constant quotient coefficient vector `[c, 0]` of length `2`. -/
def constH {q : ℕ} (c : ZMod q) : Fin 2 → ZMod q
  | 0 => c
  | 1 => 0

/-- Computable unit `3 : (ZMod 7)ˣ` (inverse `5`, since `3 * 5 = 15 = 1`). -/
def unit3Mod7 : (ZMod 7)ˣ :=
  Units.mk 3 5 (by decide) (by decide)

/-- Executable `decide` tests over `ZMod 7`: both valid witnesses satisfy `cubicR1CS 7`,
`priv7Bad` fails, `prove pk7` equals `⟨2, 0, 1⟩` at `(r = 6, s = 5)` and passes `verify` across all
`49` blinding pairs for both witnesses, `rerand` preserves verification, tampered `elemC`/`elemA`
fail, and `vk7ZeroDelta` accepts `⟨3, 1, c'⟩` for every `c'`. -/
theorem groth16_zmod7_executable :
    (cubicR1CS 7).Satisfies pub7 priv7a ∧
    (cubicR1CS 7).Satisfies pub7 priv7b ∧
    ¬ (cubicR1CS 7).Satisfies pub7 priv7Bad ∧
    prove pk7 pub7 priv7a (constH 3) 6 5 = ⟨2, 0, 1⟩ ∧
    (∀ r s : ZMod 7, verify (mulPair 7) vk7 pub7 (prove pk7 pub7 priv7a (constH 3) r s)) ∧
    (∀ r s : ZMod 7, verify (mulPair 7) vk7 pub7 (prove pk7 pub7 priv7b (constH 1) r s)) ∧
    verify (mulPair 7) vk7 pub7 (rerand vk7 ⟨2, 0, 1⟩ unit3Mod7 4) ∧
    ¬ verify (mulPair 7) vk7 pub7 ⟨2, 0, 2⟩ ∧
    ¬ verify (mulPair 7) vk7 pub7 ⟨3, 1, 1⟩ ∧
    (∀ c' : ZMod 7, verify (mulPair 7) vk7ZeroDelta pub7 ⟨3, 1, c'⟩) := by
  decide

/-- R1CS ↔ QAP equivalence, negative unsatisfied-QAP witness, exact `PMF` perfect zero-knowledge
simulation `proveDist = simDist` for both distinct witnesses `priv7a` and `priv7b` over `ZMod 7`,
and exact point mass `(49 : ℝ≥0∞)⁻¹` on the simulated proof at `(aRand, bRand) = (2, 5)`. -/
theorem groth16_zmod7_qap_and_zk_pmf :
    ((cubicR1CS 7).toQAP (roots01 7)).Satisfies pub7 priv7a ∧
    ¬ ((cubicR1CS 7).toQAP (roots01 7)).Satisfies pub7 priv7Bad ∧
    (∃ h₁ h₂ : Polynomial (ZMod 7),
      proveDist ((cubicR1CS 7).toQAP (roots01 7)) 2 (1 : ZMod 7) (1 : ZMod 7) (tdSample 7)
        pub7 priv7a h₁ =
      simDist ((cubicR1CS 7).toQAP (roots01 7)) (1 : ZMod 7) (1 : ZMod 7) (tdSample 7) pub7 ∧
      proveDist ((cubicR1CS 7).toQAP (roots01 7)) 2 (1 : ZMod 7) (1 : ZMod 7) (tdSample 7)
        pub7 priv7a h₁ =
      proveDist ((cubicR1CS 7).toQAP (roots01 7)) 2 (1 : ZMod 7) (1 : ZMod 7) (tdSample 7)
        pub7 priv7b h₂) ∧
    simDist ((cubicR1CS 7).toQAP (roots01 7)) (1 : ZMod 7) (1 : ZMod 7) (tdSample 7) pub7
      (simProof ((cubicR1CS 7).toQAP (roots01 7)) (1 : ZMod 7) (1 : ZMod 7) (tdSample 7)
        pub7 2 5) = (49 : ℝ≥0∞)⁻¹ := by
  have hinj : Function.Injective (roots01 7) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
  have hsatA : ((cubicR1CS 7).toQAP (roots01 7)).Satisfies pub7 priv7a :=
    ((cubicR1CS 7).toQAP_satisfies_iff hinj pub7 priv7a).mpr (by decide)
  have hsatB : ((cubicR1CS 7).toQAP (roots01 7)).Satisfies pub7 priv7b :=
    ((cubicR1CS 7).toQAP_satisfies_iff hinj pub7 priv7b).mpr (by decide)
  have hbad : ¬ ((cubicR1CS 7).toQAP (roots01 7)).Satisfies pub7 priv7Bad := by
    rw [(cubicR1CS 7).toQAP_satisfies_iff hinj pub7 priv7Bad]
    decide
  rcases hsatA with ⟨h₁, hres₁⟩
  rcases hsatB with ⟨h₂, hres₂⟩
  have hdeg₁ := (cubicR1CS 7).toQAP_quotient_coeff_eq_zero hinj pub7 priv7a hres₁
  have hdeg₂ := (cubicR1CS 7).toQAP_quotient_coeff_eq_zero hinj pub7 priv7b hres₂
  have hδ : (tdSample 7).delta ≠ 0 := by decide
  refine ⟨⟨h₁, hres₁⟩, hbad, ⟨h₁, h₂,
    proveDist_eq_simDist _ 2 1 1 hδ pub7 priv7a hres₁ hdeg₁,
    proveDist_witnessIndistinguishable _ 2 1 1 hδ pub7 priv7a priv7b hres₁ hdeg₁ hres₂ hdeg₂⟩, ?_⟩
  rw [simDist, PMF.bind_apply, tsum_eq_single (2 : ZMod 7)]
  · rw [PMF.uniformOfFintype_apply, ZMod.card, PMF.map_apply, tsum_eq_single (5 : ZMod 7)]
    · simp only [PMF.uniformOfFintype_apply, ZMod.card, ↓reduceIte]
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (ENNReal.natCast_ne_top 7))]
      norm_num
    · intro b hb
      have hne : simProof ((cubicR1CS 7).toQAP (roots01 7)) (1 : ZMod 7) (1 : ZMod 7) (tdSample 7)
          pub7 2 5 ≠
        simProof ((cubicR1CS 7).toQAP (roots01 7)) (1 : ZMod 7) (1 : ZMod 7) (tdSample 7)
          pub7 2 b := fun h => by
        have hB := congrArg Proof.elemB h
        simp only [simProof, smul_eq_mul, mul_one] at hB
        exact hb hB.symm
      simp only [hne, ↓reduceIte]
  · intro a ha
    have hzero : ((PMF.uniformOfFintype (ZMod 7)).map fun bRand =>
        simProof ((cubicR1CS 7).toQAP (roots01 7)) (1 : ZMod 7) (1 : ZMod 7) (tdSample 7)
          pub7 a bRand)
        (simProof ((cubicR1CS 7).toQAP (roots01 7)) (1 : ZMod 7) (1 : ZMod 7) (tdSample 7)
          pub7 2 5) = 0 := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
      intro b _
      have hne : simProof ((cubicR1CS 7).toQAP (roots01 7)) (1 : ZMod 7) (1 : ZMod 7) (tdSample 7)
          pub7 2 5 ≠
        simProof ((cubicR1CS 7).toQAP (roots01 7)) (1 : ZMod 7) (1 : ZMod 7) (tdSample 7)
          pub7 a b := fun h => by
        have hA := congrArg Proof.elemA h
        simp only [simProof, smul_eq_mul, mul_one] at hA
        exact ha hA.symm
      simp only [hne, ↓reduceIte]
    rw [hzero, mul_zero]

end CslibFrontierTests.Crypto.Groth16

end

section

namespace CslibFrontierTests.Crypto.LogUp

open Cslib.Probability Cslib.Crypto.Protocols.LogUp

local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

theorem grandProd_perm_and_mismatch_zmod11 :
    let a : List (ZMod 11) := [1, 2, 2]
    let b : List (ZMod 11) := [1, 1, 2]
    grandProdPoly ([2, 5, 2, 7] : List (ZMod 11)) =
        grandProdPoly ([7, 2, 5, 2] : List (ZMod 11)) ∧
      grandProdPoly a ≠ grandProdPoly b ∧
      (PMF.uniformOfFintype (ZMod 11)).toOuterMeasure
          {γ | (a.map (fun x => γ + x)).prod = (b.map (fun x => γ + x)).prod} ≤
        (3 : ENNReal) / 11 := by
  have hne : Multiset.ofList ([1, 2, 2] : List (ZMod 11)) ≠ Multiset.ofList [1, 1, 2] := by
    decide
  refine ⟨(grandProdPoly_eq_iff _ _).mpr (by decide),
    (grandProdPoly_eq_iff _ _).not.mpr hne, ?_⟩
  simpa [ZMod.card] using toOuterMeasure_grandProd_eval_eq_le (F := ZMod 11) hne

theorem logUp_valid_zmod11 :
    let f : List (ZMod 11) := [2, 5, 2, 7]
    let t : List (ZMod 11) := [2, 5, 7]
    let m : Fin t.length → ℕ := ![2, 1, 1]
    logUpWitnessRat f = logUpTableRat t m ∧
      (∀ β : ZMod 11, logUpWitnessEval f β = logUpTableEval t m β) ∧
      logUpWitnessEval f 1 = (6 : ZMod 11) := by
  have ht : ([2, 5, 7] : List (ZMod 11)).Nodup := by decide
  have hmem : ∀ x ∈ ([2, 5, 2, 7] : List (ZMod 11)), x ∈ [2, 5, 7] := by decide
  have hm : ∀ j : Fin ([2, 5, 7] : List (ZMod 11)).length,
      (![2, 1, 1] : Fin 3 → ℕ) j = ([2, 5, 2, 7] : List (ZMod 11)).count ([2, 5, 7])[j] := by
    intro j
    fin_cases j <;> decide
  refine ⟨logUp_complete_ratFunc ht hmem hm, logUp_complete_eval ht hmem hm, ?_⟩
  have h3 : (3 : ZMod 11)⁻¹ = 4 := inv_eq_of_mul_eq_one_left (by decide)
  have h6 : (6 : ZMod 11)⁻¹ = 2 := inv_eq_of_mul_eq_one_left (by decide)
  have h8 : (8 : ZMod 11)⁻¹ = 7 := inv_eq_of_mul_eq_one_left (by decide)
  simp only [logUpWitnessEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [show (1 + 2 : ZMod 11) = 3 by decide, show (1 + 5 : ZMod 11) = 6 by decide,
    show (1 + 7 : ZMod 11) = 8 by decide, h3, h6, h8]
  decide

theorem logUp_invalid_outOfTable_zmod11 :
    let f : List (ZMod 11) := [2, 9]
    let t : List (ZMod 11) := [2, 5, 7]
    let m : Fin t.length → ℕ := ![1, 0, 0]
    logUpWitnessRat f ≠ logUpTableRat t m ∧
      logUpWitnessEval f 1 ≠ logUpTableEval t m 1 ∧
      (PMF.uniformOfFintype (ZMod 11)).toOuterMeasure
          {β : ZMod 11 | (∀ x ∈ f, β + x ≠ 0) ∧ (∀ y ∈ t, β + y ≠ 0) ∧
            logUpWitnessEval f β = logUpTableEval t m β} ≤
        (3 : ENNReal) / 11 := by
  have ht : ([2, 5, 7] : List (ZMod 11)).Nodup := by decide
  have hf : ([2, 9] : List (ZMod 11)).length < 11 := by decide
  have hm : ∀ j : Fin ([2, 5, 7] : List (ZMod 11)).length,
      (![1, 0, 0] : Fin 3 → ℕ) j < 11 := by
    intro j
    fin_cases j <;> decide
  have hnot : ¬ (∀ x ∈ ([2, 9] : List (ZMod 11)), x ∈ [2, 5, 7]) := by decide
  refine ⟨fun heq => hnot (logUp_sound_zmod ht hf hm heq).left, ?_, ?_⟩
  · have h3 : (3 : ZMod 11)⁻¹ = 4 := inv_eq_of_mul_eq_one_left (by decide)
    have h10 : (10 : ZMod 11)⁻¹ = 10 := inv_eq_of_mul_eq_one_left (by decide)
    dsimp only [logUpWitnessEval, logUpTableEval]
    simp only [List.length_cons, List.length_nil]
    rw [Fin.sum_univ_three]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Nat.cast_one, Nat.cast_zero, one_mul, zero_mul]
    change (1 + 2 : ZMod 11)⁻¹ + (1 + 9 : ZMod 11)⁻¹ ≠ (1 + 2 : ZMod 11)⁻¹
    rw [show (1 + 2 : ZMod 11) = 3 by decide,
      show (1 + 9 : ZMod 11) = 10 by decide, h3, h10]
    decide
  · have hbound := toOuterMeasure_logUp_eval_eq_le (q := 11) ht hf hm
      (Or.inl ⟨9, by decide, by decide⟩)
    have hcard : ([2, 9].toFinset ∪ [2, 5, 7].toFinset : Finset (ZMod 11)).card - 1 = 3 := by
      decide
    rw [hcard] at hbound
    exact hbound

theorem logUp_charWraparound_zmod3 :
    let f : List (ZMod 3) := [1, 1, 1]
    let t : List (ZMod 3) := []
    let m : Fin t.length → ℕ := Fin.elim0
    logUpWitnessRat f = logUpTableRat t m ∧
      (∀ β : ZMod 3, logUpWitnessEval f β = logUpTableEval t m β) ∧
      (∃ x ∈ f, x ∉ t) := by
  have hrat :
      logUpWitnessRat ([1, 1, 1] : List (ZMod 3)) =
        logUpTableRat ([] : List (ZMod 3)) Fin.elim0 := by
    unfold logUpWitnessRat logUpTableRat
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
    have hzero3 : ((3 : ℕ) : RatFunc (ZMod 3)) = 0 := by
      rw [← map_natCast (RatFunc.C (K := ZMod 3)) 3, ZMod.natCast_self, map_zero]
    have hsum3 :
        (RatFunc.X + RatFunc.C (1 : ZMod 3))⁻¹ +
            ((RatFunc.X + RatFunc.C (1 : ZMod 3))⁻¹ +
              (RatFunc.X + RatFunc.C (1 : ZMod 3))⁻¹) =
          ((3 : ℕ) : RatFunc (ZMod 3)) * (RatFunc.X + RatFunc.C (1 : ZMod 3))⁻¹ := by
      ring
    rw [hsum3, hzero3, zero_mul]
  refine ⟨hrat, ?_, ⟨1, by decide, by decide⟩⟩
  intro β
  unfold logUpWitnessEval logUpTableEval
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
  have h3 : ∀ x : ZMod 3, x + (x + x) = 0 := by decide
  exact h3 _

theorem logUp_poleAgreement_zmod3 :
    logUpWitnessEval ([1, 2] : List (ZMod 3)) (-2) =
        logUpTableEval ([1] : List (ZMod 3)) ![1] (-2) ∧
      (-2 : ZMod 3) + 2 = 0 ∧
      ∃ x ∈ ([1, 2] : List (ZMod 3)), x ∉ ([1] : List (ZMod 3)) := by
  refine ⟨?_, by decide, ⟨2, by decide, by decide⟩⟩
  unfold logUpWitnessEval logUpTableEval
  simp [show (-2 + 2 : ZMod 3) = 0 by decide]

end CslibFrontierTests.Crypto.LogUp

end

section

namespace CslibFrontierTests.Crypto.LigeroEvalIOP

open Cslib Cslib.Code Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.BCS
  Cslib.OracleComp Cslib.Probability
open scoped BigOperators ENNReal Matrix NNReal Polynomial

instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

def pts4_17 : Fin (2 ^ 2) → ZMod 17 := fun i => (i.val : ZMod 17)

lemma pts4_17_injective : Function.Injective pts4_17 := by
  decide

private def splitFalse : List Bool → List Bool × List Bool
  | [] => ([], [])
  | false :: rest => ([], rest)
  | true :: rest =>
      let p := splitFalse rest
      (true :: p.1, p.2)

private lemma splitFalse_replicate_true (a b : ℕ) :
    splitFalse (List.replicate a true ++ false :: List.replicate b true) =
      (List.replicate a true, List.replicate b true) := by
  induction a with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, splitFalse, ih]

private def encPair17 (a b : ZMod 17) : List Bool :=
  List.replicate a.val true ++ false :: List.replicate b.val true

private def decPair17 (bs : List Bool) : ZMod 17 × ZMod 17 :=
  let sp := splitFalse bs
  ((sp.1.length : ZMod 17), (sp.2.length : ZMod 17))

private lemma decPair17_encPair17 (a b : ZMod 17) : decPair17 (encPair17 a b) = (a, b) := by
  simp only [decPair17, encPair17, splitFalse_replicate_true, List.length_replicate,
    ZMod.natCast_zmod_val]

def encLigeroSym17 : LigeroOracleSym (ZMod 17) 2 → List Bool
  | Sum.inl col => false :: encPair17 (col 0) (col 1)
  | Sum.inr p => true :: encPair17 p.1 p.2

def decLigeroSym17 : List Bool → LigeroOracleSym (ZMod 17) 2
  | false :: rest =>
      let p := decPair17 rest
      Sum.inl ![p.1, p.2]
  | true :: rest => Sum.inr (decPair17 rest)
  | [] => Sum.inr (0, 0)

lemma leftInverse_decLigeroSym17 : Function.LeftInverse decLigeroSym17 encLigeroSym17 := by
  intro sym
  rcases sym with col | ⟨a, b⟩
  · simp only [encLigeroSym17, decLigeroSym17, decPair17_encPair17]
    congr 1
    funext i
    fin_cases i <;> rfl
  · simp only [encLigeroSym17, decLigeroSym17, decPair17_encPair17]

/- ### 1. Polynomial reshaping, query budget, and honest BCS ROM completeness -/

def testPolyU : Matrix (Fin 2) (Fin 2) (ZMod 17) := ![![3, 5], ![2, 7]]

noncomputable def testPoly : (ZMod 17)[X] := matrixToPoly testPolyU

theorem test_polyReshape_and_honestBCS :
    let hk : 2 ≤ 2 ^ 2 := by omega
    polyToMatrix 2 2 testPoly = testPolyU ∧
      testPoly.degree < (2 * 2 : ℕ) ∧
      testPoly.eval 4 = 10 ∧
      ligeroEval testPolyU (ligeroPolyRowWeights 2 2 4) (ligeroPolyColWeights 2 4) = 10 ∧
      (∀ chals, ((rsCurveLigeroPolyEvalIOP 2 hk pts4_17 3).queries (4, 10) chals).length = 5) ∧
      bcsHonestROMGame (rsCurveLigeroPolyEvalIOP 2 hk pts4_17 3) encLigeroSym17
        (4, 10) testPoly 128 = PMF.pure true := by
  intro hk
  have hdeg : testPoly.degree < (2 * 2 : ℕ) := degree_matrixToPoly_lt testPolyU
  have heval_mat :
      ligeroEval testPolyU (ligeroPolyRowWeights 2 2 4) (ligeroPolyColWeights 2 4) = 10 := by
    decide
  have heval : testPoly.eval 4 = 10 := by
    rw [testPoly, eval_matrixToPoly, heval_mat]
  refine ⟨polyToMatrix_matrixToPoly testPolyU, hdeg, heval, heval_mat,
    fun chals => length_rsLigeroPolyEvalIOP_queries 2 hk pts4_17 (ligeroPowWeights 2) (4, 10)
      chals,
    rsLigeroPolyEvalBCS_honestROMGame_eq_pure_true hk pts4_17 3 (ligeroPowWeights 2)
      encLigeroSym17 ⟨hdeg, heval⟩ 128⟩

/- ### 2. Straight-line extraction under `e = 1` corruption, false claim, and `e = 2` boundary -/

def corruptCol0Oracle : OracleTable 2 (LigeroOracleSym (ZMod 17) 2) :=
  fun j =>
    if j = 0 then Sum.inl ![0, 0]
    else Sum.inl fun i => (testPolyU * reedSolomonGenerator pts4_17 2) i j

theorem test_straightLineExtract_corruptCol0 :
    let hk : 2 ≤ 2 ^ 2 := by omega
    let dummyOracles : Fin 2 → OracleTable 2 (LigeroOracleSym (ZMod 17) 2) :=
      fun _ => corruptCol0Oracle
    rsLigeroPolyExtract pts4_17 1 2 (4, 10) dummyOracles = testPoly ∧
      (∀ chals,
        iopVerify (rsCurveLigeroPolyEvalIOP 2 hk pts4_17 3) (4, 11) chals
          (iopProverOracles (rsCurveLigeroPolyEvalIOP 2 hk pts4_17 3) (4, 10) testPoly chals) =
          false) := by
  intro hk dummyOracles
  refine ⟨?_, fun chals => ?_⟩
  · have hclaim :
        (⟨ligeroMatrixOfOracle corruptCol0Oracle,
          ligeroPolyRowWeights 2 2 4, ligeroPolyColWeights 2 4, 10⟩ :
          LigeroEvalClaim (ZMod 17) 2 2 4) ∈
        ligeroEvalProximityLang (reedSolomonGenerator pts4_17 2) 1 := by
      refine ⟨testPolyU, ?_, by decide⟩
      decide
    obtain ⟨P, hbw, _⟩ :=
      (mem_ligeroEvalProximityLang_reedSolomon_iff pts4_17_injective (by omega)).1 hclaim
    have hP_eq : Matrix.of (fun i (t : Fin 2) => (P i).coeff t.val) = testPolyU := by
      have hdeg := degree_lt_of_berlekampWelchInterleaved_eq_some hbw
      have hdist := hammingDist_le_of_berlekampWelchInterleaved_eq_some hbw
      have hdist_honest : hammingDist (Function.swap (ligeroMatrixOfOracle corruptCol0Oracle))
          (Function.swap (testPolyU * reedSolomonGenerator pts4_17 2)) ≤ 1 := by
        decide
      have hU_eq : Matrix.of (fun i (t : Fin 2) => (P i).coeff t.val) *
          reedSolomonGenerator pts4_17 2 = testPolyU * reedSolomonGenerator pts4_17 2 := by
        ext i j
        have hrow :
            (fun j' => (P i).eval (pts4_17 j')) =
              fun j' => (testPolyU * reedSolomonGenerator pts4_17 2) i j' := by
          refine eq_of_hammingDist_le_reedSolomon (e := 1) (f := fun j' => ligeroMatrixOfOracle
              corruptCol0Oracle i j') pts4_17_injective (by simp)
            (mem_reedSolomon.2 ⟨P i, hdeg i, rfl⟩)
            ((codeOfGenerator_reedSolomonGenerator pts4_17 2) ▸
              vecMul_mem_codeOfGenerator _ (testPolyU i)) ?_ ?_
          · exact le_trans (Finset.card_le_card fun j' hj' => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
              exact fun hEq => hj' (congrFun hEq i).symm) hdist
          · exact le_trans (Finset.card_le_card fun j' hj' => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
              exact fun hEq => hj' (congrFun hEq i)) hdist_honest
        have heval_i := congrFun hrow j
        have hp_coeff : (P i).eval (pts4_17 j) =
            ((fun t : Fin 2 => (P i).coeff t.val) ᵥ* reedSolomonGenerator pts4_17 2) j := by
          by_cases hp0 : P i = 0
          · simp [hp0, Matrix.vecMul, dotProduct]
          · have hlt : (P i).natDegree < 2 := (Polynomial.natDegree_lt_iff_degree_lt hp0).2 (hdeg i)
            rw [Polynomial.eval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range]
            simp only [Matrix.vecMul, dotProduct, reedSolomonGenerator_apply]
        simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.vecMul, dotProduct] using
          hp_coeff.symm.trans heval_i
      ext i t
      have hinj := vecMul_reedSolomonGenerator_injective (k := 2) pts4_17_injective (by omega)
      have hrow_eq : (fun t' : Fin 2 => (P i).coeff t'.val) ᵥ* reedSolomonGenerator pts4_17 2 =
          testPolyU i ᵥ* reedSolomonGenerator pts4_17 2 := funext fun j => by
        simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.vecMul, dotProduct] using
          congrFun (congrFun hU_eq i) j
      exact congrFun (hinj hrow_eq) t
    simp only [rsLigeroPolyExtract, rsLigeroEvalExtract, dummyOracles, hbw, hP_eq, testPoly]
  · rw [Bool.eq_false_iff]
    intro hver
    have hiff := (iopVerify_rsLigeroEvalIOP_eq_true_iff hk pts4_17 (ligeroPowWeights 2)
      (ligeroPolyEvalQuery 2 2 (4, 11)) chals
      (iopProverOracles (rsCurveLigeroPolyEvalIOP 2 hk pts4_17 3) (4, 10) testPoly chals)).1 hver
    simp only [ligeroBatchEvalVerify, Bool.and_eq_true, decide_eq_true_eq] at hiff
    have hrep :
        (ligeroReplyOfOracle hk
          (iopProverOracles (rsCurveLigeroPolyEvalIOP 2 hk pts4_17 3)
            (4, 10) testPoly chals 1)).evalComb =
        ligeroRowComb (ligeroPolyRowWeights 2 2 4) testPolyU := by
      ext t
      have ht : t.val ≤ 1 := by omega
      simp [ligeroReplyOfOracle, iopProverOracles, rsCurveLigeroPolyEvalIOP, rsLigeroPolyEvalIOP,
        rsLigeroEvalIOP, ligeroPairOfSym, ht, testPoly, polyToMatrix_matrixToPoly,
        ligeroPolyEvalQuery]
    have hdot :
        ligeroEval testPolyU (ligeroPolyRowWeights 2 2 4) (ligeroPolyColWeights 2 4) = 11 := by
      simpa only [ligeroEval, ligeroPolyEvalQuery, hrep] using hiff.1
    have hten :
        ligeroEval testPolyU (ligeroPolyRowWeights 2 2 4) (ligeroPolyColWeights 2 4) = 10 := by
      decide
    have : (10 : ZMod 17) = 11 := hten.symm.trans hdot
    exact (by decide : (10 : ZMod 17) ≠ 11) this

def farOracle_17 : OracleTable 2 (LigeroOracleSym (ZMod 17) 2) :=
  fun j =>
    if j.val = 0 then Sum.inl ![1, 0]
    else if j.val = 1 then Sum.inl ![0, 1]
    else Sum.inl ![0, 0]

/-- Beyond unique decoding (`2 > e = 1` corrupted columns on disjoint rows):
`berlekampWelchInterleaved` returns `none` and `rsLigeroPolyExtract` returns `0`. -/
theorem test_beyondUniqueDecoding_extract_zero :
    berlekampWelchInterleaved pts4_17 1 2
        (Function.swap (ligeroMatrixOfOracle farOracle_17)) = none ∧
      rsLigeroPolyExtract pts4_17 1 2 (4, 10) (fun _ => farOracle_17) = 0 := by
  have hnone :
      berlekampWelchInterleaved pts4_17 1 2 (Function.swap (ligeroMatrixOfOracle farOracle_17)) =
        none := by
    rw [berlekampWelchInterleaved_eq_none_iff pts4_17_injective (by simp)]
    intro V hV
    by_contra hle
    have hle1 : hammingDist (Function.swap (ligeroMatrixOfOracle farOracle_17)) V ≤ 1 :=
      Nat.le_of_not_lt hle
    have hV0 : V = 0 := by
      funext j i
      have hrow : hammingDist (fun j' => ligeroMatrixOfOracle farOracle_17 i j')
          (fun j' => V j' i) ≤ 1 :=
        le_trans (Finset.card_le_card fun j' hj' => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
          exact fun hEq => hj' (congrFun hEq i)) hle1
      have hrow0 : hammingDist (fun j' => ligeroMatrixOfOracle farOracle_17 i j') 0 ≤ 1 := by
        fin_cases i <;> decide
      exact congrFun (eq_of_hammingDist_le_reedSolomon
        (f := fun j' => ligeroMatrixOfOracle farOracle_17 i j') pts4_17_injective (by simp)
        (mem_interleavedLinear.1 hV i) (Submodule.zero_mem _) hrow hrow0) j
    rw [hV0] at hle1
    have h2 : hammingDist (Function.swap (ligeroMatrixOfOracle farOracle_17)) 0 = 2 := by decide
    omega
  refine ⟨hnone, ?_⟩
  unfold rsLigeroPolyExtract rsLigeroEvalExtract
  rw [hnone]
  simp [matrixToPoly]

/- ### 3. Non-vacuous (`< 1`) BCS ROM knowledge soundness -/

theorem test_rsCurveLigeroPolyEvalBCS_romKnowledgeSoundness_lt_one :
    let hk : 2 ≤ 2 ^ 2 := by omega
    let dummyPrf : BCSProof 2 (LigeroOracleSym (ZMod 17) 2) := ⟨fun _ => [], []⟩
    let P_cheat : OracleComp
        (BCSROMSpec (ZMod 17 × ZMod 17) (LigeroIOPChal (ZMod 17) 2 3))
        ((ZMod 17 × ZMod 17) × BCSProof 2 (LigeroOracleSym (ZMod 17) 2)) :=
      pure ((4, 11), dummyPrf)
    bcsKnowledgeSoundnessGame (rsCurveLigeroPolyEvalIOP 2 hk pts4_17 3) (ligeroPolyEvalRel 2 2)
        (rsLigeroPolyExtract pts4_17 1 2) encLigeroSym17 decLigeroSym17 (Sum.inr (0, 0))
        P_cheat 128 true ≤
      2 * (max (4 / 17) ((2 / 4) ^ 3) + 2 * (1 / (17 * 64 : ℕ))) ∧
    (2 * (max (4 / 17) ((2 / 4) ^ 3) + 2 * (1 / (17 * 64 : ℕ))) : ℝ≥0∞) < 1 := by
  intro hk dummyPrf P_cheat
  have hMT : IsCostBounded bcsMTCost P_cheat 0 := IsCostBounded.pure _ 0
  have hFS : IsCostBounded bcsFSCost P_cheat 0 := IsCostBounded.pure _ 0
  have hV : ∀ zy prf, (zy, prf) ∈ P_cheat.support →
      IsCostBounded bcsMTCost
        (bcsVerifyROM (rsCurveLigeroPolyEvalIOP 2 hk pts4_17 3) encLigeroSym17 zy prf) 0 := by
    intro zy prf hsupp
    change (zy, prf) = ((4, 11), dummyPrf) at hsupp
    rcases Prod.mk.inj hsupp with ⟨_, rfl⟩
    exact isCostBounded_bcsMTCost_bcsVerifyROM _ encLigeroSym17 zy dummyPrf
  have hb := rsCurveLigeroPolyEvalBCS_romKnowledgeSoundness 2 (q := 3) (e := 1) hk
    pts4_17_injective (by omega) leftInverse_decLigeroSym17 (Sum.inr (0, 0)) 128 hMT hFS hV
  have hcard : Fintype.card (ZMod 17) = 17 := ZMod.card 17
  rw [hcard] at hb
  refine ⟨by norm_num at hb ⊢; exact hb, ?_⟩
  have hnn : (2 * (max ((4 : ℝ≥0) / 17) (((2 : ℝ≥0) / 4) ^ 3) + 2 * (1 / (17 * 64 : ℕ)))) < 1 := by
    have hle : (((2 : ℝ≥0) / 4) ^ 3) ≤ (4 : ℝ≥0) / 17 :=
      NNReal.coe_le_coe.1 (by norm_num)
    rw [max_eq_left hle]
    exact NNReal.coe_lt_coe.1 (by norm_num)
  simpa [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_max,
    ENNReal.coe_div (by norm_num : (17 : ℝ≥0) ≠ 0),
    ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0),
    ENNReal.coe_div (by norm_num : ((17 * 64 : ℕ) : ℝ≥0) ≠ 0)] using ENNReal.coe_lt_coe.2 hnn

end CslibFrontierTests.Crypto.LigeroEvalIOP

end
