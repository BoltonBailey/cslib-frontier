/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import CslibFrontier.Computability.Complexity.FineGrained.MaxSAT.Histogram
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Logics.Propositional.CSP.MaxCSPSampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.PolyTime

/-!
# MAX-SAT / Max-CSP structures, subsampling specializations, and fixed-width SAT solver reductions

This module connects `MaxSAT` (`MaxSAT.Instance`, `MaxSAT.Query`, `MaxSAT.thresholdCircuit`,
`MaxSAT.optimum`) and general `Max-CSP` (`MaxCSPInstance`, `MaxCSPSampling`) to supplied
fixed-width `k`-SAT solvers (`3 ≤ k`). See `Cslib.Logic.PL.MaxSAT`
(`CslibFrontier.Logics.Propositional.MaxSAT`) for the propositional weighted partial MaxSAT
formulation bridged to `MaxSAT.optimum` and `ThresholdLanguage`.

1. **Structured encodings and bridges:** `enc_structure` encodes `StructSolution` and the
   parameterized `MaxCSPInstance Rel ℕ`, alongside `MaxSAT.encInstance` and `MaxSAT.encQuery`.
   They connect `MaxSAT.Instance`, `MaxCSPInstance.ofCNF`, and the
   `2 ^ (n + 1) * exp (-2 * s * δ ^ 2)` (and `1 - η` sample-size) subsampling concentration and
   `2 * δ * m` optimality-loss theorems.
2. **Threshold compilation (`thresholdToCNF`):** compiles a `MaxSAT.Query` in polynomial time via
   `MaxSAT.thresholdCircuit` and `Compiler.toSatCNF` to a 3-CNF formula (`KSAT k` for every `3 ≤ k`)
   with at most `thresholdVarBudget workSize = 957 * workSize + 957` variables, satisfiable iff
   `cutoff ≤ optimum`.
3. **Resource transfer from a supplied fixed-width SAT solver:**
   * *Decision transfer:* `DecidableInExpTime`, `DecidableInSubexpTime`, and `P` membership transfer
     from `KSAT k` (`3 ≤ k`) to `ThresholdLanguage` (measured by `workSize`, and by `numVars` on
     sparse fixed-width instances).
   * *Exact native optimization and witness recovery
     (`FixedWidthSATSolver.exists_optimum_algorithm`, `computableInPolyTime_optimum_of_KSAT`,
     `computableInPolyTime_optimizeWith`,
     `exists_computableInPolyTime_optimize_of_KSAT_mem_P`,
     `computableInPolyTime_maxCSPOptimizeBounded`):* any native `k`-SAT solver (`3 ≤ k`)
     with monotone variable-count factor `timeRate` and polynomial workspace (witnessed at
     `timeRate n = 2 ^ n` by `FixedWidthSATSolver.exists_bruteForce`) computes exact `MaxSAT`
     optima at `timeRate (thresholdVarBudget workSize) * poly(L)` in polynomial space, and any
     polynomial-time `k`-SAT decider (`KSAT k ∈ P encCNF`) computes both the exact optimum and an
     optimal `F.numVars`-bit assignment for `MaxSAT` and bounded-arity Boolean `Max-CSP` in native
     multi-tape polynomial time.
   * *Query-model binary search and witness recovery (`SATQuery`, `optimumByBinarySearchQ`,
     `optimizeByBinarySearchQ`, `optimumMaxCSPByBinarySearchQ`):* bisection via
     `Cslib.Query.lowerBoundBy` followed by unit-clause prefix pinning recovers both the exact
     optimum and an optimal assignment (`StructSolution`) in `FreeM SATQuery` using at most
     `⌊log₂ m⌋ + 1` SAT queries for the value and `⌊log₂ m⌋ + 1 + n` SAT queries (all 3-CNFs of at
     most `thresholdVarBudget (workSize + 2 * n)` variables) for witness recovery, and on an
     `s`-clause subsample of a width-`w` instance queries `k`-SAT only on formulas of at most
     `thresholdVarBudget ((w + 1) * s + 2 * n)` variables while returning an assignment with at most
     `2 * δ * m` optimality loss with probability at least `1 - 2 ^ (n + 1) * exp (-2 * s * δ ^ 2)`
     (and `≥ 1 - η` under the `η` sample-size bound).

## Main definitions

* `Cslib.Complexity.MaxSAT.StructSolution`: exact MAX-SAT / Max-CSP optimization output record.
* `Cslib.Complexity.MaxSAT.thresholdToCNF`, `thresholdVarBudget`: polynomial-time 3-CNF threshold
  compilation and variable-count bound.
* `Cslib.Complexity.MaxSAT.FixedWidthSATSolver`: supplied native `k`-SAT solver bundle.
* `Cslib.Complexity.MaxSAT.optimizeWith`, `maxCSPOptimizeBounded`: native value and witness
  optimization from a supplied SAT decider.
* `Cslib.Complexity.MaxSAT.SATQuery`, `optimumByBinarySearch`, `optimumByBinarySearchQ`,
  `optimizeByBinarySearch`, `optimizeByBinarySearchQ`, `optimumMaxCSPByBinarySearch`,
  `optimumMaxCSPByBinarySearchQ`: pure and `FreeM SATQuery` binary-search solvers.

## Main results

* `Cslib.Complexity.MaxSAT.computableInPolyTime_thresholdToCNF`,
  `polyTimeReducible_thresholdLanguage_KSAT`: polynomial-time reduction to `KSAT k` (`3 ≤ k`).
* `Cslib.Complexity.MaxSAT.FixedWidthSATSolver.exists_optimum_algorithm`,
  `computableInPolyTime_optimum_of_KSAT`: native value optimization from `k`-SAT solvers.
* `Cslib.Complexity.MaxSAT.optimizeWith_spec`, `computableInPolyTime_optimizeWith`,
  `exists_computableInPolyTime_optimize_of_KSAT_mem_P`, `maxCSPOptimizeBounded_spec`,
  `computableInPolyTime_maxCSPOptimizeBounded`: native multi-tape polynomial-time value and
  optimal assignment recovery.
* `Cslib.Complexity.MaxSAT.optimumByBinarySearch_eq_optimum`,
  `countQueries_optimumByBinarySearchQ_le`, `cost_optimumByBinarySearchQ_le`,
  `optimizeByBinarySearch_spec`, `countQueries_optimizeByBinarySearchQ_le`,
  `cost_optimizeByBinarySearchQ_le`, `sample_optimumByBinarySearch_spec`,
  `sample_optimizeByBinarySearch_spec`, `sample_optimizeByBinarySearch_spec_of_sample_size`,
  `optimumMaxCSPByBinarySearch_eq_optimum`, `countQueries_optimumMaxCSPByBinarySearchQ_le`,
  `cost_optimumMaxCSPByBinarySearchQ_le`:
  correctness, `FreeM` query-count/cost bounds, and subsampling transfer theorems.
* `Cslib.Complexity.MaxSAT.mem_thresholdLanguage_iff_toLogicMaxSAT`,
  `mem_thresholdLanguage_iff_logic`, `mem_thresholdLanguage_iff_hasCostAtMost`:
  bridges from `ThresholdLanguage` to propositional MaxSAT (`Cslib.Logic.PL.MaxSAT`).

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [R. Impagliazzo, R. Paturi, *On the complexity of k-SAT*][ImpagliazzoPaturi2001]
-/

public section

namespace Cslib.Complexity.MaxSAT

open Cslib.Algorithms.Lean Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Frontier
  Cslib.Logic.PL Cslib.Query Turing.MultiTapeTM ComputableInPolyTime
open scoped Cslib.Complexity.MaxSAT

/-! ### Exact optimization output record and `Max-CSP` bridges -/

/-- Exact optimization output for a `MaxSAT.Instance` or `MaxCSPInstance`: optimal objective value
paired with truth-value bits for variables `0, …, numVars - 1`. -/
@[ext]
structure StructSolution where
  /-- Optimal objective value. -/
  optValue : ℕ
  /-- Truth values for variables `0, …, numVars - 1`. -/
  assignmentBits : List Bool
  deriving DecidableEq, Repr

/-- Binary optimum value followed by raw assignment bits (`encProd encNat encBits`). -/
enc_structure encStructSolution : StructSolution where
  optValue : encNat, assignmentBits : encBits

attribute [fun_prop] encStructSolution_optValue_polyTime
  encStructSolution_assignmentBits_polyTime encStructSolution_mk_polyTime

namespace Instance

/-- View a `MaxSAT.Instance` as a Boolean `MaxCSPInstance (List Bool) ℕ`. -/
@[expose] def toMaxCSP (F : Instance) : MaxCSPInstance (List Bool) ℕ :=
  MaxCSPInstance.ofCNF F.numVars F.clauses

@[simp]
theorem score_toMaxCSP (F : Instance) (x : BitString F.numVars) :
    F.toMaxCSP.score MaxCSP.clauseSem x = score F x :=
  MaxCSPInstance.score_ofCNF F.numVars F.clauses x

@[simp]
theorem thresholdCount_toMaxCSP (F : Instance) (q : ℕ) :
    F.toMaxCSP.thresholdCount MaxCSP.clauseSem q = thresholdCount F q :=
  MaxCSPInstance.thresholdCount_ofCNF F.numVars F.clauses q

@[simp]
theorem optimum_toMaxCSP (F : Instance) :
    F.toMaxCSP.optimum MaxCSP.clauseSem = optimum F :=
  MaxCSPInstance.optimum_ofCNF F.numVars F.clauses

@[simp]
theorem workSize_toMaxCSP (F : Instance) :
    F.toMaxCSP.workSize = workSize F :=
  MaxCSPInstance.workSize_ofCNF F.numVars F.clauses

/-! #### Subsampling specializations for `Instance` -/

/-- Subsampled `s`-clause `Instance` indexed by `ω : Fin s → Fin F.clauses.length`. -/
@[expose] def sample (F : Instance) {s : ℕ} (ω : Fin s → Fin F.clauses.length) :
    Instance :=
  ⟨F.numVars, List.ofFn fun j => F.clauses[ω j]⟩

/-- Uniform distribution over `s`-clause subsamples of a nonempty `Instance`. -/
@[expose] noncomputable def samplePMF (F : Instance) (hm : 0 < F.clauses.length) (s : ℕ) :
    _root_.PMF (Fin s → Fin F.clauses.length) :=
  MaxCSP.uniformSamplePMF F.clauses.length hm s

private def castSampleIdx (F : Instance) {s : ℕ} (ω : Fin s → Fin F.clauses.length) :
    Fin s → Fin F.toMaxCSP.constraints.length :=
  fun j => ⟨(ω j).val, by simp only [toMaxCSP, MaxCSPInstance.length_constraints_ofCNF, (ω j).isLt]⟩

private theorem toMaxCSP_sample (F : Instance) {s : ℕ}
    (ω : Fin s → Fin F.clauses.length) :
    (F.sample ω).toMaxCSP = F.toMaxCSP.sample (F.castSampleIdx ω) := by
  refine MaxCSPInstance.ext rfl ?_
  simp only [MaxCSPInstance.sample, Fin.getElem_fin, castSampleIdx]
  simp only [toMaxCSP, sample, MaxCSPInstance.ofCNF, List.map_ofFn, Function.comp_def,
    Fin.getElem_fin, List.getElem_map]

private theorem score_toMaxCSP_sample (F : Instance) {s : ℕ}
    (ω : Fin s → Fin F.clauses.length) (x : BitString F.numVars) :
    (F.toMaxCSP.sample (F.castSampleIdx ω)).score MaxCSP.clauseSem x = score (F.sample ω) x := by
  have hcon : (F.toMaxCSP.sample (F.castSampleIdx ω)).constraints =
      (F.sample ω).toMaxCSP.constraints :=
    congrArg MaxCSPInstance.constraints (F.toMaxCSP_sample ω).symm
  rw [← (F.sample ω).score_toMaxCSP x]
  simp only [MaxCSPInstance.score, MaxCSPInstance.evalCount, hcon]
  rfl

private theorem optimum_toMaxCSP_sample (F : Instance) {s : ℕ}
    (ω : Fin s → Fin F.clauses.length) :
    (F.toMaxCSP.sample (F.castSampleIdx ω)).optimum MaxCSP.clauseSem = optimum (F.sample ω) :=
  Finset.sup_congr rfl fun x _ => F.score_toMaxCSP_sample ω x

theorem workSize_sample_le_of_width {w : ℕ} {F : Instance}
    (hw : ∀ c ∈ F.clauses, c.length ≤ w) {s : ℕ} (ω : Fin s → Fin F.clauses.length) :
    workSize (F.sample ω) ≤ (w + 1) * s := by
  rw [← workSize_toMaxCSP, toMaxCSP_sample]
  refine MaxCSPInstance.workSize_sample_le_of_width (fun c hc => ?_) _
  simp only [toMaxCSP, MaxCSPInstance.ofCNF, List.mem_map] at hc
  obtain ⟨cl, hcl, rfl⟩ := hc
  simpa only [Constraint.ofClause, List.length_map] using hw cl hcl

/-- **Uniform clause-subsampling concentration for MAX-SAT (`2 ^ (n + 1) * exp (-2 * s * δ ^ 2)`).**
-/
theorem exists_sample_score_abs_sub_ge_le (F : Instance) (hm : 0 < F.clauses.length)
    (s : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((F.samplePMF hm s).toOuterMeasure
      {ω | ∃ x : BitString F.numVars,
        δ * (F.clauses.length : ℝ) ≤
          |(F.clauses.length : ℝ) / (s : ℝ) * (score (F.sample ω) x : ℝ) -
            (score F x : ℝ)|}).toReal ≤
      2 ^ (F.numVars + 1) * Real.exp (-2 * (s : ℝ) * δ ^ 2) := by
  have hm' : 0 < F.toMaxCSP.constraints.length := by
    simpa only [toMaxCSP, MaxCSPInstance.length_constraints_ofCNF] using hm
  let e : (Fin s → Fin F.clauses.length) ≃ (Fin s → Fin F.toMaxCSP.constraints.length) :=
    Equiv.piCongrRight fun _ =>
      finCongr (MaxCSPInstance.length_constraints_ofCNF F.numVars F.clauses).symm
  have hpmf : (F.samplePMF hm s).map e = F.toMaxCSP.samplePMF hm' s := by
    have : Nonempty (Fin F.clauses.length) := ⟨⟨0, hm⟩⟩
    have : Nonempty (Fin F.toMaxCSP.constraints.length) := ⟨⟨0, hm'⟩⟩
    exact Cslib.Probability.PMF.uniformOfFintype_map_equiv e
  have h := F.toMaxCSP.boolean_exists_sample_score_abs_sub_ge_le MaxCSP.clauseSem hm' s hδ
  rw [← hpmf, _root_.PMF.toOuterMeasure_map_apply] at h
  refine (le_of_eq ?_).trans h
  congr 2; ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, toMaxCSP,
    MaxCSPInstance.length_constraints_ofCNF]
  exact exists_congr fun x => by
    have hsc : (F.toMaxCSP.sample (e ω)).score MaxCSP.clauseSem x = score (F.sample ω) x :=
      F.score_toMaxCSP_sample ω x
    have hfull : F.toMaxCSP.score MaxCSP.clauseSem x = score F x := F.score_toMaxCSP x
    change _ ↔ δ * (F.clauses.length : ℝ) ≤
      |(F.clauses.length : ℝ) / (s : ℝ) *
        (((F.toMaxCSP.sample (e ω)).score MaxCSP.clauseSem x : ℕ) : ℝ) -
        ((F.toMaxCSP.score MaxCSP.clauseSem x : ℕ) : ℝ)|
    rw [hsc, hfull]

private theorem hunif_toMaxCSP (F : Instance) {s : ℕ}
    (ω : Fin s → Fin F.clauses.length) {ε : ℝ}
    (hunif : ∀ x : BitString F.numVars,
      |(F.clauses.length : ℝ) / (s : ℝ) * (score (F.sample ω) x : ℝ) - (score F x : ℝ)| ≤ ε) :
    ∀ x : BitString F.toMaxCSP.numVars,
      |(F.toMaxCSP.constraints.length : ℝ) / (s : ℝ) *
          ((F.toMaxCSP.sample (F.castSampleIdx ω)).score MaxCSP.clauseSem x : ℝ) -
        (F.toMaxCSP.score MaxCSP.clauseSem x : ℝ)| ≤ ε := fun x => by
  let x' : BitString F.numVars := x
  change |(F.toMaxCSP.constraints.length : ℝ) / (s : ℝ) *
      (((F.toMaxCSP.sample (F.castSampleIdx ω)).score MaxCSP.clauseSem x' : ℕ) : ℝ) -
    ((F.toMaxCSP.score MaxCSP.clauseSem x' : ℕ) : ℝ)| ≤ ε
  rw [F.score_toMaxCSP_sample ω x', F.score_toMaxCSP x']
  simpa only [toMaxCSP, MaxCSPInstance.length_constraints_ofCNF] using hunif x'

/-- **The `2 * δ * m` optimality loss bound for MAX-SAT.** -/
theorem optimum_sub_score_le_two_mul (F : Instance) {s : ℕ}
    (ω : Fin s → Fin F.clauses.length) {δ : ℝ}
    (hunif : ∀ x : BitString F.numVars,
      |(F.clauses.length : ℝ) / (s : ℝ) * (score (F.sample ω) x : ℝ) - (score F x : ℝ)| ≤
        δ * (F.clauses.length : ℝ))
    {xHat : BitString F.numVars}
    (hmax : ∀ x : BitString F.numVars, score (F.sample ω) x ≤ score (F.sample ω) xHat) :
    (optimum F : ℝ) - (score F xHat : ℝ) ≤ 2 * δ * (F.clauses.length : ℝ) := by
  have h := F.toMaxCSP.optimum_sub_score_le_two_mul MaxCSP.clauseSem (F.castSampleIdx ω)
    (xHat := xHat)
    (by
      simpa only [toMaxCSP, MaxCSPInstance.length_constraints_ofCNF] using F.hunif_toMaxCSP ω hunif)
    (fun x => by
      let x' : BitString F.numVars := x
      change (F.toMaxCSP.sample (F.castSampleIdx ω)).score MaxCSP.clauseSem x' ≤
        (F.toMaxCSP.sample (F.castSampleIdx ω)).score MaxCSP.clauseSem xHat
      rw [F.score_toMaxCSP_sample ω x', F.score_toMaxCSP_sample ω xHat]
      exact hmax x')
  rw [F.optimum_toMaxCSP, F.score_toMaxCSP xHat] at h
  simpa only [toMaxCSP, MaxCSPInstance.length_constraints_ofCNF] using h

/-- **Deterministic rescaled sample optimum bound for MAX-SAT.** -/
theorem abs_rescaled_optimum_sub_le (F : Instance) {s : ℕ}
    (ω : Fin s → Fin F.clauses.length) {ε : ℝ}
    (hunif : ∀ x : BitString F.numVars,
      |(F.clauses.length : ℝ) / (s : ℝ) * (score (F.sample ω) x : ℝ) - (score F x : ℝ)| ≤ ε) :
    |(F.clauses.length : ℝ) / (s : ℝ) * (optimum (F.sample ω) : ℝ) - (optimum F : ℝ)| ≤ ε := by
  have h := F.toMaxCSP.abs_rescaled_optimum_sub_le MaxCSP.clauseSem (F.castSampleIdx ω)
    (F.hunif_toMaxCSP ω hunif)
  rw [F.optimum_toMaxCSP_sample ω, F.optimum_toMaxCSP] at h
  simpa only [toMaxCSP, MaxCSPInstance.length_constraints_ofCNF] using h

/-- **Success probability (`≥ 1 - 2 ^ (n + 1) * exp (-2 * s * δ ^ 2)`) for MAX-SAT subsampling.** -/
theorem one_sub_le_sample_good (F : Instance) (hm : 0 < F.clauses.length) (s : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - 2 ^ (F.numVars + 1) * Real.exp (-2 * (s : ℝ) * δ ^ 2) ≤
      ((F.samplePMF hm s).toOuterMeasure
        {ω | (∀ xHat : BitString F.numVars,
            (∀ x, score (F.sample ω) x ≤ score (F.sample ω) xHat) →
              (optimum F : ℝ) - (score F xHat : ℝ) ≤ 2 * δ * (F.clauses.length : ℝ)) ∧
          |(F.clauses.length : ℝ) / (s : ℝ) * (optimum (F.sample ω) : ℝ) -
            (optimum F : ℝ)| ≤ δ * (F.clauses.length : ℝ)}).toReal := by
  refine (sub_le_sub_left ?_ 1).trans_eq (eq_sub_of_add_eq
    (Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (F.samplePMF hm s) _)).symm
  exact (Cslib.Probability.PMF.toOuterMeasure_toReal_mono (F.samplePMF hm s) fun ω hω => by
    by_contra hnb
    simp only [Set.mem_ofPred_eq, not_exists, not_le] at hnb
    exact hω ⟨fun _ hmax => F.optimum_sub_score_le_two_mul ω (fun x => (hnb x).le) hmax,
      F.abs_rescaled_optimum_sub_le ω fun x => (hnb x).le⟩).trans
    (F.exists_sample_score_abs_sub_ge_le hm s hδ)

/-- **Success probability `≥ 1 - η` for MAX-SAT subsampling under
`(n + 1) * log 2 + log (1 / η) ≤ 2 * s * δ ^ 2`.** -/
theorem one_sub_le_sample_good_of_sample_size (F : Instance) (hm : 0 < F.clauses.length)
    {s : ℕ} {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η)
    (hs : (F.numVars + 1 : ℝ) * Real.log 2 + Real.log (1 / η) ≤ 2 * (s : ℝ) * δ ^ 2) :
    1 - η ≤
      ((F.samplePMF hm s).toOuterMeasure
        {ω | (∀ xHat : BitString F.numVars,
            (∀ x, score (F.sample ω) x ≤ score (F.sample ω) xHat) →
              (optimum F : ℝ) - (score F xHat : ℝ) ≤ 2 * δ * (F.clauses.length : ℝ)) ∧
          |(F.clauses.length : ℝ) / (s : ℝ) * (optimum (F.sample ω) : ℝ) -
            (optimum F : ℝ)| ≤ δ * (F.clauses.length : ℝ)}).toReal := by
  linarith [MaxCSP.two_pow_succ_mul_exp_le_eta hη hs, F.one_sub_le_sample_good hm s hδ]

end Instance

/-! ### Parameterized encoding for `MaxCSPInstance` -/

variable {Rel : Type} in
/-- The framed unary variable count followed by the constraints encoded by `encCSP`. -/
enc_structure encMaxCSPInstance (encRel : Rel ↪ List Bool) : MaxCSPInstance Rel ℕ where
  numVars : encUnary, constraints : (encCSP encRel encNat)

attribute [fun_prop] encMaxCSPInstance_numVars_polyTime encMaxCSPInstance_constraints_polyTime

/-- Width-guarded compilation of a Boolean `MaxCSPInstance Rel ℕ` to a `MaxSAT.Instance` via
forbidden-pattern `CSP.toCNFBounded`. -/
@[expose] def maxCSPToStruct {Rel : Type} (w : ℕ) (sem : Rel → List Bool → Bool)
    (F : MaxCSPInstance Rel ℕ) : Instance :=
  ⟨F.numVars, F.constraints.toCNFBounded w sem⟩

@[fun_prop]
theorem computableInPolyTime_maxCSPToStruct {Rel : Type} [Finite Rel] (encRel : Rel ↪ List Bool)
    (w : ℕ) (sem : Rel → List Bool → Bool) :
    ComputableInPolyTime (maxCSPToStruct w sem) (encMaxCSPInstance encRel) encInstance := by
  have := CSP.computableInPolyTime_toCNFBounded_of_finite encRel encNat w sem
  polytime [maxCSPToStruct]

theorem optimum_maxCSPToStruct_add_length {Rel : Type} {w : ℕ} (sem : Rel → List Bool → Bool)
    {F : MaxCSPInstance Rel ℕ} (hw : ∀ c ∈ F.constraints, c.scope.length ≤ w) :
    optimum (maxCSPToStruct w sem F) + F.constraints.length =
      (maxCSPToStruct w sem F).clauses.length + F.optimum sem := by
  rw [← Instance.optimum_toMaxCSP]
  dsimp only [maxCSPToStruct, Instance.toMaxCSP]
  rw [CSP.toCNFBounded_eq_toCNF hw]
  exact F.optimum_ofCNF_toCNF_add_length sem

theorem score_maxCSPToStruct_add_length {Rel : Type} {w : ℕ} (sem : Rel → List Bool → Bool)
    {F : MaxCSPInstance Rel ℕ} (hw : ∀ c ∈ F.constraints, c.scope.length ≤ w)
    (x : BitString F.numVars) :
    score (maxCSPToStruct w sem F) x + F.constraints.length =
      (maxCSPToStruct w sem F).clauses.length + F.score sem x := by
  dsimp only [maxCSPToStruct]
  rw [← Instance.score_toMaxCSP]
  dsimp only [Instance.toMaxCSP]
  rw [CSP.toCNFBounded_eq_toCNF hw]
  exact F.score_ofCNF_toCNF_add_length sem x

/-! ### Polynomial-time threshold reduction to fixed-width `k`-SAT (`3 ≤ k`) -/

/-- The MAX-SAT threshold decision language: queries `q` whose cutoff is achievable. -/
@[expose] def ThresholdLanguage : Set Query :=
  {q | q.cutoff ≤ optimum q.inst}

/-- Work-size parameter of a threshold query (`workSize` of its underlying instance). -/
@[expose] def Query.workSize (q : Query) : ℕ :=
  MaxSAT.workSize q.inst

/-- Compile a `Query` to a 3-CNF formula via `MaxSAT.thresholdCircuit` and `Compiler.toSatCNF`. -/
@[expose] def thresholdToCNF (q : Query) : CNF ℕ :=
  Compiler.toSatCNF (thresholdCircuit q.inst q.cutoff) Boolean.interpretation

/-- Every clause of `thresholdToCNF q` has length at most `3`. -/
theorem length_clause_mem_thresholdToCNF (q : Query) {cl : Clause ℕ}
    (hcl : cl ∈ thresholdToCNF q) : cl.length ≤ 3 :=
  Compiler.length_le_of_mem_toCNF Boolean.interpretation (fun _ b => b)
    (Circuit.fanInAtMost_of_arity_le Boolean.arity_le_two _) hcl

/-- `thresholdToCNF q` is satisfiable iff `q.cutoff ≤ optimum q.inst`. -/
theorem satisfiable_thresholdToCNF_iff (q : Query) :
    (thresholdToCNF q).Satisfiable ↔ q.cutoff ≤ optimum q.inst := by
  rw [thresholdToCNF, Compiler.satisfiable_toSatCNF_iff, mem_SignatureCircuitSAT]
  simp only [eval_thresholdCircuit, decide_eq_true_eq]
  rw [← thresholdCount_pos_iff, thresholdCount_pos_iff_le_optimum]

/-- For every fixed width `k ≥ 3`, `thresholdToCNF q` belongs to `KSAT k` iff `q` belongs to
`ThresholdLanguage`. -/
theorem thresholdToCNF_mem_KSAT_iff {k : ℕ} (hk : 3 ≤ k) (q : Query) :
    thresholdToCNF q ∈ KSAT k ↔ q ∈ ThresholdLanguage := by
  simp only [KSAT, ThresholdLanguage, Set.mem_ofPred_eq, satisfiable_thresholdToCNF_iff]
  exact ⟨fun h => h.2, fun h => ⟨fun _ hcl => (length_clause_mem_thresholdToCNF q hcl).trans hk, h⟩⟩

/-- The variable budget of `thresholdToCNF` on work size `w`: the compiled 3-CNF of a query of
work size `w` has at most `thresholdVarBudget w = 957 * w + 957` variables
(`numVars_thresholdToCNF_le`). -/
@[expose] def thresholdVarBudget (w : ℕ) : ℕ := 957 * w + 957

/-- A larger work size has a larger variable budget. -/
theorem thresholdVarBudget_mono : Monotone thresholdVarBudget := fun _ _ h => by
  unfold thresholdVarBudget
  omega

/-- `thresholdToCNF q` uses at most `thresholdVarBudget q.workSize` distinct variables. -/
theorem numVars_thresholdToCNF_le (q : Query) :
    (thresholdToCNF q).numVars ≤ thresholdVarBudget q.workSize := by
  have hnum := Compiler.numVars_toCNF_le (c := thresholdCircuit q.inst q.cutoff)
    Boolean.interpretation (fun _ b => b) (Circuit.fanInAtMost_of_arity_le Boolean.arity_le_two _)
  have hsize := size_thresholdCircuit_le q.inst q.cutoff
  dsimp only [thresholdToCNF, Compiler.toSatCNF, thresholdVarBudget, Query.workSize] at hnum ⊢
  omega

/-- On an instance whose clauses all have width at most `w`, `thresholdToCNF q` uses at most
`thresholdVarBudget ((w + 1) * m)` distinct variables (`m = q.inst.clauses.length`). -/
theorem numVars_thresholdToCNF_le_of_width {w : ℕ} (q : Query)
    (hw : ∀ c ∈ q.inst.clauses, c.length ≤ w) :
    (thresholdToCNF q).numVars ≤ thresholdVarBudget ((w + 1) * q.inst.clauses.length) :=
  (numVars_thresholdToCNF_le q).trans
    (thresholdVarBudget_mono (workSize_le_of_width w q.inst hw))

/-- `thresholdToCNF q` has at most `8 * (numVars + 1)` clauses. -/
theorem length_thresholdToCNF_le (q : Query) :
    (thresholdToCNF q).length ≤ 8 * ((thresholdToCNF q).numVars + 1) := by
  have h := Compiler.length_toCNF_le_numVars Boolean.interpretation (fun _ b => b)
    (Circuit.fanInAtMost_of_arity_le Boolean.arity_le_two (thresholdCircuit q.inst q.cutoff))
  simpa only [thresholdToCNF, Compiler.toSatCNF, Nat.reduceAdd, Nat.reducePow] using h

/-- `thresholdToCNF` is computable in native polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_thresholdToCNF :
    ComputableInPolyTime thresholdToCNF encQuery encCNF :=
  ((CircuitCounting.computableInPolyTime_toSatCNF (σ := Boolean.signature) Boolean.encOp
    Boolean.interpretation).comp computableInPolyTime_thresholdCircuit).of_enc_eq fun _ => rfl

/-- `ThresholdLanguage` reduces in polynomial time to `KSAT k` for every `k ≥ 3`. -/
theorem polyTimeReducible_thresholdLanguage_KSAT {k : ℕ} (hk : 3 ≤ k) :
    PolyTimeReducible encQuery encCNF ThresholdLanguage (KSAT k) :=
  ⟨thresholdToCNF, computableInPolyTime_thresholdToCNF,
    fun q => (thresholdToCNF_mem_KSAT_iff hk q).symm⟩

/-- `ThresholdLanguage` reduces in polynomial time to `ThreeSAT`. -/
theorem polyTimeReducible_thresholdLanguage_ThreeSAT :
    PolyTimeReducible encQuery encCNF ThresholdLanguage ThreeSAT :=
  polyTimeReducible_thresholdLanguage_KSAT le_rfl

/-! ### Resource transfer from a supplied fixed-width SAT solver -/

/-- **Exponential-time decision transfer:** a `2 ^ (δ * n)` decider for `KSAT k` (`3 ≤ k`) gives a
`2 ^ (957 * δ * workSize)` decider for `ThresholdLanguage`. -/
theorem decidableInExpTime_thresholdLanguage_of_KSAT {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ)
    (hKSAT : DecidableInExpTime (KSAT k) encCNF CNF.numVars δ) :
    DecidableInExpTime ThresholdLanguage encQuery Query.workSize (957 * δ) :=
  hKSAT.of_reduction computableInPolyTime_thresholdToCNF
    (fun q => (thresholdToCNF_mem_KSAT_iff hk q).symm) numVars_thresholdToCNF_le hδ

/-- **Subexponential-time decision transfer:** subexponential decidability of `KSAT k` (`3 ≤ k`) in
`CNF.numVars` transfers to `ThresholdLanguage` in `Query.workSize`. -/
theorem decidableInSubexpTime_thresholdLanguage_of_KSAT {k : ℕ} (hk : 3 ≤ k)
    (hKSAT : DecidableInSubexpTime (KSAT k) encCNF CNF.numVars) :
    DecidableInSubexpTime ThresholdLanguage encQuery Query.workSize :=
  hKSAT.of_reduction computableInPolyTime_thresholdToCNF
    (fun q => (thresholdToCNF_mem_KSAT_iff hk q).symm) numVars_thresholdToCNF_le

/-- **Polynomial-time decision transfer:** if `KSAT k ∈ P encCNF` (`3 ≤ k`), then
`ThresholdLanguage ∈ P encQuery`. -/
theorem mem_P_thresholdLanguage_of_KSAT {k : ℕ} (hk : 3 ≤ k) (hKSAT : KSAT k ∈ P encCNF) :
    ThresholdLanguage ∈ P encQuery :=
  (polyTimeReducible_thresholdLanguage_KSAT hk).mem_P hKSAT

/-- A supplied native deterministic solver for `k`-SAT with a monotone parameter time factor
`timeRate` in `CNF.numVars` and polynomial workspace in the encoded formula length. -/
structure FixedWidthSATSolver (k : ℕ) where
  /-- Boolean decision procedure on CNF formulas. -/
  solve : CNF ℕ → Bool
  /-- Monotone parameter factor as a function of `CNF.numVars`. -/
  timeRate : ℕ → ℕ
  /-- Polynomial exponent in the time bound. -/
  timeExp : ℕ
  /-- Polynomial exponent in the workspace bound. -/
  spaceExp : ℕ
  /-- Correctness on all formulas of clause width at most `k`. -/
  correct : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → (solve φ = true ↔ φ.Satisfiable)
  /-- Non-vanishing rate factor (`1 ≤ timeRate n`). -/
  one_le_timeRate : ∀ n, 1 ≤ timeRate n
  /-- Monotonicity of `timeRate` in `CNF.numVars`. -/
  mono_timeRate : Monotone timeRate
  /-- Native machine certificate for `solve`. -/
  computable : ComputableInOWithOutput solve encCNF encBool
    (fun φ => timeRate φ.numVars * ((encCNF φ).length + 1) ^ timeExp)
    (fun φ => ((encCNF φ).length + 1) ^ spaceExp)

/-- **Classical `2 ^ n` exhaustive-search `FixedWidthSATSolver k`:** `BruteForce.search` yields a
native polynomial-space `FixedWidthSATSolver k` with `timeRate n = 2 ^ n` for every `k`. -/
theorem FixedWidthSATSolver.exists_bruteForce (k : ℕ) :
    ∃ solver : FixedWidthSATSolver k,
      solver.solve = BruteForce.search ∧ solver.timeRate = fun n => 2 ^ n := by
  let BfState := (CNF ℕ × ℕ) × Bool
  let encBf : BfState ↪ List Bool := encProd (encProd encCNF encNat) encBool
  let bfInit (φ : CNF ℕ) : BfState := ((φ, 0), false)
  let bfStep (s : BfState) : BfState :=
    ((s.1.1, s.1.2 + 1), s.2 || s.1.1.eval (bitsAssignment s.1.1.distinctVars s.1.2))
  let bfRounds (φ : CNF ℕ) : ℕ := 2 ^ φ.numVars
  have hiter : ∀ (φ : CNF ℕ) (m : ℕ), bfStep^[m] (bfInit φ) =
      ((φ, m), (List.range m).any fun i => φ.eval (bitsAssignment φ.distinctVars i)) := by
    intro φ m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, List.range_succ, List.any_append, List.any_cons,
        List.any_nil, Bool.or_false]
  have hrounds_poly : ComputableInPolyTime bfRounds encCNF encNat := by polytime [bfRounds]
  have hinit_poly : ComputableInPolyTime bfInit encCNF encBf := by polytime [bfInit]
  have hstep_poly : ComputableInPolyTime bfStep encBf encBf := by
    have := computableInPolyTime_eval_bitsAssignment
    polytime [bfStep]
  obtain ⟨dn, _, hdn⟩ := hrounds_poly.exists_degree
  obtain ⟨di, _, hdi⟩ := hinit_poly.exists_degree
  obtain ⟨ds, _, hds⟩ := hstep_poly.exists_degree
  obtain ⟨cn, en, hnum_le⟩ := SAT.computableInPolyTime_numVars.polyBounded_length.exists_le
  have hrounds_len (φ : CNF ℕ) : (encNat (bfRounds φ)).length = φ.numVars + 1 := by
    dsimp only [bfRounds]; rw [length_encNat_two_pow]
  let B (φ : CNF ℕ) : ℕ :=
    2 * (2 * (encCNF φ).length + (cn * ((encCNF φ).length + 1) ^ en + 1) + 2) + 4
  have hstate (φ : CNF ℕ) (m : ℕ) (hm : m ≤ bfRounds φ) :
      (encBf (bfStep^[m] (bfInit φ))).length ≤ B φ := by
    have hm_len : (encNat m).length ≤ φ.numVars + 1 :=
      (length_encNat_mono hm).trans_eq (hrounds_len φ)
    have hnv : φ.numVars ≤ cn * ((encCNF φ).length + 1) ^ en := by
      simpa only [encUnary_apply, List.length_replicate] using hnum_le φ
    rw [hiter]
    dsimp only [encBf, B]
    rw [length_encProd, length_encProd, encBool_apply, List.length_singleton]
    dsimp only; omega
  have hloop := ComputableInOWithOutput.iterate hdn.inO hdi.inO hds.inO
    (R := fun φ => (B φ + 1) ^ ds) (Q := fun φ => (B φ + 1) ^ ds) (B := B)
    (fun φ m hm => by have := hstate φ m hm; gcongr)
    (fun φ m hm => by have := hstate φ m hm; gcongr) hstate
  have hnvP : PolyBounded (fun φ : CNF ℕ => (encCNF φ).length) CNF.numVars :=
    SAT.computableInPolyTime_numVars.polyBounded_length.mono fun φ => by
      simp only [encUnary_apply, List.length_replicate, le_rfl]
  have hB_poly : PolyBounded (fun φ : CNF ℕ => (encCNF φ).length) B := by growth_poly
  obtain ⟨cU, dU, hU⟩ := (by growth_poly : PolyBounded (fun φ : CNF ℕ => (encCNF φ).length)
    (fun φ => ((encCNF φ).length + 1) ^ dn + ((encCNF φ).length + 1) ^ di +
      2 * ((B φ + 1) ^ ds + B φ + (φ.numVars + 2) ^ 2))).exists_le
  obtain ⟨cV, dV, hV⟩ := (by growth_poly : PolyBounded (fun φ : CNF ℕ => (encCNF φ).length)
    (fun φ => ((encCNF φ).length + 1) ^ dn + ((encCNF φ).length + 1) ^ di +
      (B φ + 1) ^ ds + B φ + (φ.numVars + 1))).exists_le
  have hloop_std : ComputableInOWithOutput (fun φ => bfStep^[bfRounds φ] (bfInit φ)) encCNF encBf
      (fun φ => 2 ^ φ.numVars * ((encCNF φ).length + 1) ^ dU)
      (fun φ => ((encCNF φ).length + 1) ^ dV) := by
    refine hloop.mono (cU + cV + 1) (fun φ => ?_) (fun φ => ?_)
    · have hN1 : 1 ≤ 2 ^ φ.numVars := Nat.one_le_two_pow
      have h2N : bfRounds φ + 1 ≤ 2 * 2 ^ φ.numVars := by dsimp only [bfRounds]; omega
      rw [hrounds_len]
      have h1 : ((encCNF φ).length + 1) ^ dn + ((encCNF φ).length + 1) ^ di +
            (bfRounds φ + 1) * ((B φ + 1) ^ ds + B φ + (φ.numVars + 1 + 1) ^ 2) ≤
          cU * (2 ^ φ.numVars * ((encCNF φ).length + 1) ^ dU) :=
        (((Nat.add_le_add (Nat.le_mul_of_pos_left _ hN1)
          (Nat.mul_le_mul_right _ h2N)).trans_eq (by ring)).trans
          (Nat.mul_le_mul_left (2 ^ φ.numVars) (hU φ))).trans_eq (by ring)
      exact h1.trans (Nat.mul_le_mul (by omega) (Nat.le_succ _))
    · rw [hrounds_len]
      exact (hV φ).trans (Nat.mul_le_mul (by omega) (Nat.le_succ _))
  obtain ⟨d, hsearch_inO⟩ := hloop_std.polynomial_postprocessing
    (snd (encProd encCNF encNat) encBool) (fun _ => Nat.one_le_two_pow)
  have hsearch_eq : BruteForce.search =
      Prod.snd ∘ fun φ : CNF ℕ => bfStep^[bfRounds φ] (bfInit φ) := by
    funext φ
    simp only [Function.comp_apply, hiter, BruteForce.search, bfRounds, CNF.length_distinctVars]
  refine ⟨⟨BruteForce.search, fun n => 2 ^ n, d, d, fun φ _ => BruteForce.search_eq_true_iff φ,
    fun _ => Nat.one_le_two_pow, fun _ _ => Nat.pow_le_pow_right (by decide),
    hsearch_inO.of_enc_eq fun φ => by rw [hsearch_eq]⟩, rfl, rfl⟩

/-- Recover the optimum from the list of feasibility booleans at cutoffs `0, …, m + 1`. -/
@[expose] def optimumFromDecisions (decisions : List Bool) : ℕ :=
  decisions.countP id - 1

theorem optimumFromDecisions_threshold (F : Instance) :
    optimumFromDecisions
      ((List.range (F.clauses.length + 2)).map fun q => decide (q ≤ optimum F)) =
      optimum F := by
  have hopt : optimum F ≤ F.clauses.length := optimum_le F
  simp only [optimumFromDecisions, List.countP_map, Function.comp_def, id_eq]
  rw [countP_range_le, Nat.min_eq_right (by omega)]
  omega

@[fun_prop]
theorem computableInPolyTime_optimumFromDecisions :
    ComputableInPolyTime optimumFromDecisions (encList encBool) encNat := by
  polytime [optimumFromDecisions]

@[local fun_prop]
private theorem computableInPolyTime_workSize :
    ComputableInPolyTime workSize encInstance encUnary := by
  unfold workSize CNF.vars
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_thresholdQueries :
    ComputableInPolyTime
      (fun F : Instance =>
        (List.range (F.clauses.length + 2)).map fun q => thresholdToCNF ⟨F, q⟩)
      encInstance (encList encCNF) := by
  polytime

private theorem map_thresholdToCNF_eq {f : CNF ℕ → Bool} (F : Instance)
    (hf : ∀ q, f (thresholdToCNF ⟨F, q⟩) = true ↔ (thresholdToCNF ⟨F, q⟩).Satisfiable) :
    ((List.range (F.clauses.length + 2)).map fun q => thresholdToCNF ⟨F, q⟩).map f =
      (List.range (F.clauses.length + 2)).map fun q => decide (q ≤ optimum F) := by
  rw [List.map_map]
  exact List.map_congr_left fun q _ => by
    rw [Function.comp_apply, Bool.eq_iff_iff, hf q, satisfiable_thresholdToCNF_iff,
      decide_eq_true_eq]

/-- **Native MAX-SAT optimization from a supplied fixed-width SAT solver (`3 ≤ k`).** -/
theorem FixedWidthSATSolver.exists_optimum_algorithm {k : ℕ} (hk : 3 ≤ k)
    (solver : FixedWidthSATSolver k) :
    ∃ d : ℕ, ComputableInOWithOutput optimum encInstance encNat
      (fun F => solver.timeRate (thresholdVarBudget (workSize F)) *
        ((encInstance F).length + 1) ^ d)
      (fun F => ((encInstance F).length + 1) ^ d) := by
  let encP := encProd encInstance encCNF
  let guard (p : Instance × CNF ℕ) : Bool :=
    decide (p.2.numVars ≤ thresholdVarBudget (workSize p.1))
  have hguard : ComputableInPolyTime guard encP encBool := by
    polytime [guard, thresholdVarBudget]
  obtain ⟨dg, _, hguard_deg⟩ := hguard.exists_degree
  have hsolve_snd :=
    solver.computable.comp (ComputableInDegree.snd encInstance encCNF).inO_one
  have hite := hguard_deg.inO.ite hsolve_snd (ComputableInOWithOutput.const false)
  let eMax := max dg (max solver.timeExp 1)
  let bMax := max dg (max solver.spaceExp 1)
  have henc_pow (p : Instance × CNF ℕ) (exp : ℕ) (hexp : exp ≤ max exp 1) :
      ((encCNF p.2).length + 1) ^ exp ≤ ((encP p).length + 1) ^ max dg (max exp 1) :=
    (Nat.pow_le_pow_left (Nat.add_le_add_right (length_le_encProd_right _ _ p) 1) _).trans
      (Nat.pow_le_pow_right (Nat.le_add_left 1 _) (hexp.trans (le_max_right dg _)))
  have hle (p : Instance × CNF ℕ) (R exp : ℕ) (hR : 1 ≤ R) :
      ((encP p).length + 1) ^ dg ≤ R * ((encP p).length + 1) ^ max dg (max exp 1) ∧
        (encP p).length ≤ R * ((encP p).length + 1) ^ max dg (max exp 1) := by
    have hL1 : 1 ≤ (encP p).length + 1 := Nat.le_add_left 1 _
    refine ⟨(Nat.pow_le_pow_right hL1 (le_max_left _ _)).trans (Nat.le_mul_of_pos_left _ hR), ?_⟩
    have h2 := (Nat.pow_le_pow_right hL1 ((le_max_right exp 1).trans (le_max_right dg _))).trans
      (Nat.le_mul_of_pos_left _ hR)
    rw [pow_one] at h2; omega
  have hanswer : ComputableInOWithOutput
      (fun p : Instance × CNF ℕ => if guard p then solver.solve p.2 else false)
      encP encBool
      (fun p => solver.timeRate (thresholdVarBudget (workSize p.1)) * ((encP p).length + 1) ^ eMax)
      (fun p => ((encP p).length + 1) ^ bMax) := by
    refine hite.mono 3 (fun p => ?_) (fun p => ?_)
    · obtain ⟨hdg, hL⟩ := hle p (solver.timeRate (thresholdVarBudget (workSize p.1)))
        solver.timeExp (solver.one_le_timeRate _)
      dsimp only [encP, eMax] at hdg hL ⊢
      split_ifs with hg_true
      · have hmul := Nat.mul_le_mul (solver.mono_timeRate (of_decide_eq_true hg_true))
          (henc_pow p solver.timeExp (le_max_left _ 1))
        dsimp only [encP, eMax] at hmul
        omega
      · omega
    · obtain ⟨hdg, hL⟩ := hle p 1 solver.spaceExp le_rfl
      rw [one_mul] at hdg hL
      dsimp only [encP, bMax] at hdg hL ⊢
      split_ifs
      · have hpow := henc_pow p solver.spaceExp (le_max_left _ 1)
        dsimp only [encP, bMax] at hpow
        omega
      · omega
  obtain ⟨d₁, hlist⟩ := ComputableInOWithOutput.polynomial_queries
    (T := fun F : Instance => solver.timeRate (thresholdVarBudget (workSize F)))
    hanswer computableInPolyTime_thresholdQueries (fun _ => solver.one_le_timeRate _)
  obtain ⟨d₂, hpost⟩ := hlist.polynomial_postprocessing
    computableInPolyTime_optimumFromDecisions (fun _ => solver.one_le_timeRate _)
  refine ⟨d₂, hpost.of_enc_eq fun F => ?_⟩
  have hmap_eq :=
    map_thresholdToCNF_eq (f := fun φ => if guard (F, φ) then solver.solve φ else false)
      F fun q => by
      have hgq : guard (F, thresholdToCNF ⟨F, q⟩) = true :=
        decide_eq_true (numVars_thresholdToCNF_le ⟨F, q⟩)
      simp only [hgq, ↓reduceIte]
      exact solver.correct _ fun _ hcl => (length_clause_mem_thresholdToCNF ⟨F, q⟩ hcl).trans hk
  simp only [Function.comp_apply, hmap_eq, optimumFromDecisions_threshold]

/-- **Polynomial-time exact MAX-SAT optimization from a polynomial-time `k`-SAT decider (`3 ≤ k`).**
-/
theorem computableInPolyTime_optimum_of_KSAT {k : ℕ} (hk : 3 ≤ k) {solveKSAT : CNF ℕ → Bool}
    (hpoly : ComputableInPolyTime solveKSAT encCNF encBool)
    (hspec : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → (solveKSAT φ = true ↔ φ.Satisfiable)) :
    ComputableInPolyTime optimum encInstance encNat := by
  have hmap := (ComputableInPolyTime.map hpoly).comp computableInPolyTime_thresholdQueries
  refine (computableInPolyTime_optimumFromDecisions.comp hmap).of_enc_eq fun F => ?_
  have hdec := map_thresholdToCNF_eq (f := solveKSAT) F fun q =>
    hspec _ fun _ hcl => (length_clause_mem_thresholdToCNF ⟨F, q⟩ hcl).trans hk
  simp only [Function.comp_apply, hdec, optimumFromDecisions_threshold]

/-- **Class-level corollary:** if `KSAT k ∈ P encCNF` (`3 ≤ k`), then `MaxSAT.optimum` is
computable in polynomial time. -/
theorem computableInPolyTime_optimum_of_KSAT_mem_P {k : ℕ} (hk : 3 ≤ k)
    (hKSAT : KSAT k ∈ P encCNF) :
    ComputableInPolyTime optimum encInstance encNat := by
  obtain ⟨solveKSAT, hpoly, hmem⟩ := hKSAT
  exact computableInPolyTime_optimum_of_KSAT hk hpoly fun φ hcl =>
    (hmem φ).symm.trans ⟨fun h => h.2, fun h => ⟨hcl, h⟩⟩

/-! ### Witness recovery by unit-clause prefix pinning and native polynomial-time optimization -/

private theorem eval_unit_clause_iff {n : ℕ} (x : BitString n) {j : ℕ} (hj : j < n) (bit : Bool) :
    Clause.eval (assignment n x) [(j, bit)] = true ↔ x ⟨j, hj⟩ = bit := by
  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Literal.eval_mk, assignment,
    hj, ↓reduceDIte, beq_iff_eq]

private theorem le_optimum_append_iff (F : Instance) (acc : CNF ℕ) :
    acc.length + optimum F ≤ optimum ⟨F.numVars, acc ++ F.clauses⟩ ↔
      ∃ x : BitString F.numVars, score F x = optimum F ∧
        ∀ c ∈ acc, Clause.eval (assignment F.numVars x) c = true := by
  rw [← thresholdCount_pos_iff_le_optimum, thresholdCount_pos_iff]
  refine exists_congr fun x => ?_
  have hscore : score ⟨F.numVars, acc ++ F.clauses⟩ x =
      acc.countP (Clause.eval (assignment F.numVars x)) + score F x := by
    simp only [score, List.countP_append]
  have hle_acc : acc.countP (Clause.eval (assignment F.numVars x)) ≤ acc.length :=
    List.countP_le_length
  have hle_opt : score F x ≤ optimum F := score_le_optimum F x
  rw [hscore]
  exact ⟨fun h => ⟨by omega, List.countP_eq_length.mp (by omega)⟩,
    fun ⟨hopt, hall⟩ => by rw [List.countP_eq_length.mpr hall, hopt]⟩

/-- Unit-clause list pinning variables `0, …, bits.length - 1` to the entries of `bits`. -/
private def pinnedClauses (bits : List Bool) : CNF ℕ :=
  bits.zipIdx.map fun p => [(p.2, p.1)]

private theorem length_pinnedClauses (bits : List Bool) :
    (pinnedClauses bits).length = bits.length := by
  simp [pinnedClauses]

attribute [local simp] length_pinnedClauses

private theorem length_vars_pinnedClauses (bits : List Bool) :
    (pinnedClauses bits).vars.length = bits.length := by
  simp [pinnedClauses, CNF.vars, Function.comp_def]

private theorem eval_pinnedClauses_iff {n : ℕ} (x : BitString n) {bits : List Bool}
    (hbits : bits.length ≤ n) :
    (∀ c ∈ pinnedClauses bits, Clause.eval (assignment n x) c = true) ↔
      ∀ j (hj : j < bits.length), x ⟨j, hj.trans_le hbits⟩ = bits[j] := by
  constructor
  · intro hall j hj
    have heq : (pinnedClauses bits)[j]'(by simpa using hj) = [(j, bits[j])] := by
      simp [pinnedClauses]
    exact (eval_unit_clause_iff x (hj.trans_le hbits) bits[j]).mp
      (heq ▸ hall _ (List.getElem_mem _))
  · intro hx c hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hj' : j < bits.length := by simpa using hj
    rw [show (pinnedClauses bits)[j] = [(j, bits[j])] by simp [pinnedClauses]]
    exact (eval_unit_clause_iff x (hj'.trans_le hbits) bits[j]).mpr (hx j hj')

private theorem eval_pinnedClauses_append_singleton {n : ℕ} (x : BitString n)
    {bits : List Bool} (bit : Bool) (hbits : bits.length < n) :
    (∀ c ∈ pinnedClauses (bits ++ [bit]), Clause.eval (assignment n x) c = true) ↔
      (∀ c ∈ pinnedClauses bits, Clause.eval (assignment n x) c = true) ∧
        x ⟨bits.length, hbits⟩ = bit := by
  have hpin : pinnedClauses (bits ++ [bit]) = pinnedClauses bits ++ [[(bits.length, bit)]] := by
    simp [pinnedClauses, List.zipIdx_append]
  rw [hpin]
  simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq,
    eval_unit_clause_iff x hbits bit]

/-- Single step of unit-clause prefix pinning on `(F, opt)`: extend `bits` at variable
`bits.length` with `true` if `thresholdToCNF` remains satisfiable at cutoff
`(bits.length + 1) + opt`, and `false` otherwise. -/
private def Instance.recoverStep (F : Instance) (solve : CNF ℕ → Bool) (opt : ℕ)
    (bits : List Bool) : List Bool :=
  let cand := pinnedClauses (bits ++ [true])
  let b := solve (thresholdToCNF ⟨⟨F.numVars, cand ++ F.clauses⟩, cand.length + opt⟩)
  bits ++ [b]

/-- Recover `F.numVars` assignment bits at target optimum `opt` using `solve`. -/
private def Instance.recoverBits (F : Instance) (solve : CNF ℕ → Bool) (opt : ℕ) :
    List Bool :=
  (F.recoverStep solve opt)^[F.numVars] []

private theorem Instance.length_iterate_recoverStep (F : Instance)
    (solve : CNF ℕ → Bool) (opt i : ℕ) (bits : List Bool) :
    ((F.recoverStep solve opt)^[i] bits).length = bits.length + i := by
  induction i generalizing bits with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [Instance.recoverStep, List.length_append, List.length_singleton]
    omega

private theorem Instance.length_recoverBits (F : Instance) (solve : CNF ℕ → Bool)
    (opt : ℕ) :
    (F.recoverBits solve opt).length = F.numVars := by
  simp [Instance.recoverBits, Instance.length_iterate_recoverStep]

/-- Correctness of `Instance.recoverBits`: at `opt = optimum F`, `F.recoverBits solve opt`
returns an `F.numVars`-bit list achieving `score F (BitString.ofList F.numVars ...) = optimum F`
for any `k`-SAT decider (`3 ≤ k`). -/
private theorem Instance.recoverBits_score_eq_optimum {k : ℕ} (hk : 3 ≤ k)
    {solve : CNF ℕ → Bool}
    (hspec : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → (solve φ = true ↔ φ.Satisfiable))
    (F : Instance) :
    score F (BitString.ofList F.numVars (F.recoverBits solve (optimum F))) = optimum F := by
  have hstep_inv : ∀ (bits : List Bool), bits.length < F.numVars →
      (∃ x : BitString F.numVars, score F x = optimum F ∧
        ∀ c ∈ pinnedClauses bits, Clause.eval (assignment F.numVars x) c = true) →
      ∃ x : BitString F.numVars, score F x = optimum F ∧
        ∀ c ∈ pinnedClauses (F.recoverStep solve (optimum F) bits),
          Clause.eval (assignment F.numVars x) c = true := by
    intro bits hlt hinv
    let cand := pinnedClauses (bits ++ [true])
    have hprobe : solve (thresholdToCNF ⟨⟨F.numVars, cand ++ F.clauses⟩, cand.length + optimum F⟩) =
        true ↔ ∃ x : BitString F.numVars, score F x = optimum F ∧
          ∀ c ∈ cand, Clause.eval (assignment F.numVars x) c = true := by
      rw [hspec _ (fun _ hcl => (length_clause_mem_thresholdToCNF _ hcl).trans hk),
        satisfiable_thresholdToCNF_iff]
      exact le_optimum_append_iff F cand
    simp only [Instance.recoverStep]
    set b := solve (thresholdToCNF ⟨⟨F.numVars, cand ++ F.clauses⟩, cand.length + optimum F⟩)
    cases hb : b
    · obtain ⟨x, hx_opt, hx_bits⟩ := hinv
      have hfalse : x ⟨bits.length, hlt⟩ = false :=
        Bool.eq_false_iff.mpr fun hx_true =>
          Bool.noConfusion (hb.symm.trans (hprobe.mpr ⟨x, hx_opt,
            (eval_pinnedClauses_append_singleton x true hlt).mpr ⟨hx_bits, hx_true⟩⟩))
      exact ⟨x, hx_opt, (eval_pinnedClauses_append_singleton x false hlt).mpr ⟨hx_bits, hfalse⟩⟩
    · exact hprobe.mp hb
  have hiter_inv : ∀ i ≤ F.numVars,
      ∃ x : BitString F.numVars, score F x = optimum F ∧
        ∀ c ∈ pinnedClauses ((F.recoverStep solve (optimum F))^[i] []),
          Clause.eval (assignment F.numVars x) c = true := by
    intro i hi
    induction i with
    | zero =>
      obtain ⟨xStar, hxStar⟩ := exists_score_eq_optimum F
      exact ⟨xStar, hxStar, fun _ hc => by simp [pinnedClauses] at hc⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact hstep_inv _ (by simp [Instance.length_iterate_recoverStep]; omega) (ih (by omega))
  obtain ⟨x, hx_opt, hx_all⟩ := hiter_inv F.numVars le_rfl
  have hlen := F.length_recoverBits solve (optimum F)
  have hall := (eval_pinnedClauses_iff x hlen.le).mp hx_all
  have hxeq : BitString.ofList F.numVars (F.recoverBits solve (optimum F)) = x := funext fun j => by
    have hj : j.val < (F.recoverBits solve (optimum F)).length := by rw [hlen]; exact j.isLt
    simpa [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using
      (hall j.val hj).symm
  rw [hxeq, hx_opt]

/-- Native MAX-SAT optimization with witness recovery from a supplied SAT decider `solve`: computes
`opt` from the `m + 2` threshold queries and recovers `F.numVars` assignment bits by unit-clause
prefix pinning. -/
def optimizeWith (solve : CNF ℕ → Bool) (F : Instance) : StructSolution :=
  let opt := optimumFromDecisions
    (((List.range (F.clauses.length + 2)).map fun q => thresholdToCNF ⟨F, q⟩).map solve)
  ⟨opt, F.recoverBits solve opt⟩

/-- **Correctness of `optimizeWith`:** for any `k`-SAT decider (`3 ≤ k`), `optimizeWith solve F`
returns `optValue = optimum F` and an `F.numVars`-bit list scoring `optimum F`. -/
theorem optimizeWith_spec {k : ℕ} (hk : 3 ≤ k) {solve : CNF ℕ → Bool}
    (hspec : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → (solve φ = true ↔ φ.Satisfiable))
    (F : Instance) :
    (optimizeWith solve F).optValue = optimum F ∧
      (optimizeWith solve F).assignmentBits.length = F.numVars ∧
      score F (BitString.ofList F.numVars (optimizeWith solve F).assignmentBits) = optimum F := by
  have hdec := map_thresholdToCNF_eq (f := solve) F fun q =>
    hspec _ fun _ hcl => (length_clause_mem_thresholdToCNF ⟨F, q⟩ hcl).trans hk
  have hopt : optimumFromDecisions
      (((List.range (F.clauses.length + 2)).map fun q => thresholdToCNF ⟨F, q⟩).map solve) =
      optimum F := by
    rw [hdec, optimumFromDecisions_threshold]
  simp only [optimizeWith, hopt, Instance.length_recoverBits, true_and]
  exact F.recoverBits_score_eq_optimum hk hspec

@[fun_prop]
private theorem computableInPolyTime_pinnedClauses :
    ComputableInPolyTime pinnedClauses encBits encCNF := by
  have : ComputableInPolyTime (fun bits : List Bool => bits.zipIdx)
      encBits (encList (encProd encBool encUnary)) := (zipIdx encBool).comp bitsToList
  polytime [pinnedClauses]

private theorem computableInPolyTime_recoverStep {solve : CNF ℕ → Bool}
    (hpoly : ComputableInPolyTime solve encCNF encBool) :
    ComputableInPolyTime
      (fun p : (Instance × ℕ) × List Bool => p.1.1.recoverStep solve p.1.2 p.2)
      (encProd (encProd encInstance encUnary) encBits) encBits := by
  have : ComputableInPolyTime (fun bit : Bool => [bit]) encBool encBits := .of_finite _
  polytime [Instance.recoverStep]

/-- **Polynomial-time closure for `optimizeWith`:** for any polynomial-time procedure `solve`,
`optimizeWith solve` runs in polynomial time on multi-tape Turing machines (and when `solve`
decides `k`-SAT for `3 ≤ k`, `optimizeWith_spec` certifies exact optimality of both the returned
value and witness assignment). -/
theorem computableInPolyTime_optimizeWith {solve : CNF ℕ → Bool}
    (hpoly : ComputableInPolyTime solve encCNF encBool) :
    ComputableInPolyTime (optimizeWith solve) encInstance encStructSolution := by
  let optFn (F : Instance) : ℕ :=
    optimumFromDecisions
      (((List.range (F.clauses.length + 2)).map fun q => thresholdToCNF ⟨F, q⟩).map solve)
  have hoptU : ComputableInPolyTime optFn encInstance encUnary := by
    polytime [optFn, optimumFromDecisions]
  have hnv : ComputableInPolyTime Instance.numVars encInstance encUnary := by polytime
  have hrec : ComputableInPolyTime (fun F : Instance => F.recoverBits solve (optFn F))
      encInstance encBits :=
    iterateWith (par := fun F : Instance => (F, optFn F))
      (count := Instance.numVars) (init := fun _ => ([] : List Bool))
      (step := fun p bits => p.1.recoverStep solve p.2 bits)
      (by polytime) hnv (const []) (computableInPolyTime_recoverStep hpoly) hnv.polyBounded
      (fun F i hi => by simp [encBits_apply, Instance.length_iterate_recoverStep, hi])
  exact encStructSolution_mk_polyTime (unary_to_binary.comp hoptU) hrec

/-- **Class-level MAX-SAT witness optimization:** if `KSAT k ∈ P encCNF` (`3 ≤ k`), then both the
exact MAX-SAT optimum and an optimal `F.numVars`-bit assignment are computable in polynomial time
on multi-tape Turing machines. -/
theorem exists_computableInPolyTime_optimize_of_KSAT_mem_P {k : ℕ} (hk : 3 ≤ k)
    (hKSAT : KSAT k ∈ P encCNF) :
    ∃ solveOpt : Instance → StructSolution,
      ComputableInPolyTime solveOpt encInstance encStructSolution ∧
      ∀ F : Instance,
        (solveOpt F).optValue = optimum F ∧
        (solveOpt F).assignmentBits.length = F.numVars ∧
        score F (BitString.ofList F.numVars (solveOpt F).assignmentBits) = optimum F := by
  obtain ⟨solveKSAT, hpoly, hmem⟩ := hKSAT
  have hspec : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → (solveKSAT φ = true ↔ φ.Satisfiable) :=
    fun φ hcl => (hmem φ).symm.trans ⟨fun h => h.2, fun h => ⟨hcl, h⟩⟩
  exact ⟨optimizeWith solveKSAT, computableInPolyTime_optimizeWith hpoly,
    optimizeWith_spec hk hspec⟩

/-! ### `O(log m)`-query `FreeM SATQuery` binary search and sparse-subsampling transfer -/

/-- Query signature for a supplied propositional SAT oracle on `CNF ℕ`. -/
inductive SATQuery : Type → Type where
  /-- Test satisfiability of `φ : CNF ℕ`. -/
  | sat (φ : CNF ℕ) : SATQuery Bool

/-- Lift `SATQuery.sat φ` into `FreeM SATQuery Bool`. -/
abbrev SATQuery.ask (φ : CNF ℕ) : FreeM SATQuery Bool :=
  FreeM.lift (.sat φ)

@[simp]
theorem SATQuery.eval_ask (oracle : {ι : Type} → SATQuery ι → ι) (φ : CNF ℕ) :
    (SATQuery.ask φ).eval oracle = oracle (.sat φ) := rfl

/-- Build a `SATQuery` oracle from a pure solver `CNF ℕ → Bool`. -/
@[expose] def SATQuery.oracleOf (solve : CNF ℕ → Bool) :
    {ι : Type} → SATQuery ι → ι
  | _, .sat φ => solve φ

@[simp]
theorem SATQuery.oracleOf_sat (solve : CNF ℕ → Bool) (φ : CNF ℕ) :
    SATQuery.oracleOf solve (.sat φ) = solve φ := rfl

/-- Pure exact MAX-SAT optimization by binary search on `[1, m + 1)` using a supplied `k`-SAT
solver `solve : CNF ℕ → Bool`. -/
def optimumByBinarySearch (solve : CNF ℕ → Bool) (F : Instance) : ℕ :=
  lowerBound (fun q => solve (thresholdToCNF ⟨F, q⟩)) 1 (F.clauses.length + 1) - 1

/-- `FreeM SATQuery` binary-search program finding `optimum F` on `[1, m + 1)`. -/
def optimumByBinarySearchQ (F : Instance) : FreeM SATQuery ℕ := do
  let k ← lowerBoundBy (fun q => SATQuery.ask (thresholdToCNF ⟨F, q⟩)) 1 (F.clauses.length + 1)
  pure (k - 1)

@[simp]
theorem eval_optimumByBinarySearchQ (oracle : {ι : Type} → SATQuery ι → ι) (F : Instance) :
    (optimumByBinarySearchQ F).eval oracle =
      optimumByBinarySearch (fun φ => oracle (.sat φ)) F := by
  simp [optimumByBinarySearchQ, optimumByBinarySearch]

/-- **Correctness of binary-search optimization:** for any `k`-SAT solver (`3 ≤ k`),
`optimumByBinarySearch solve F = optimum F`. -/
theorem optimumByBinarySearch_eq_optimum {k : ℕ} (hk : 3 ≤ k) {solve : CNF ℕ → Bool}
    (hspec : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → (solve φ = true ↔ φ.Satisfiable))
    (F : Instance) :
    optimumByBinarySearch solve F = optimum F := by
  let probe (q : ℕ) : Bool := solve (thresholdToCNF ⟨F, q⟩)
  have hprobe (q : ℕ) : probe q = true ↔ q ≤ optimum F := by
    rw [hspec _ (fun _ hcl => (length_clause_mem_thresholdToCNF ⟨F, q⟩ hcl).trans hk),
      satisfiable_thresholdToCNF_iff]
  have hmono : ∀ m m', 1 ≤ m → m ≤ m' → m' < F.clauses.length + 1 →
      probe m' = true → probe m = true := fun m m' _ hmm' _ hm' =>
    (hprobe m).mpr (hmm'.trans ((hprobe m').mp hm'))
  obtain ⟨hlo, hhi, htrue, hfalse⟩ :=
    lowerBound_spec probe (lo := 1) (hi := F.clauses.length + 1) hmono
  have hopt_le := optimum_le F
  dsimp only [optimumByBinarySearch]
  set r := lowerBound probe 1 (F.clauses.length + 1)
  have hnot {q : ℕ} (hqr : r ≤ q) (hqm : q < F.clauses.length + 1) : ¬ q ≤ optimum F := fun h =>
    Bool.noConfusion (((hprobe q).mpr h).symm.trans (hfalse q hqr hqm))
  by_cases hr1 : r = 1
  · rcases Nat.eq_zero_or_pos F.clauses.length with hm0 | hmpos
    · omega
    · have := hnot (q := 1) (by omega) (by omega); omega
  · have hge : r - 1 ≤ optimum F := (hprobe (r - 1)).mp (htrue (r - 1) (by omega) (by omega))
    by_cases hrm : r = F.clauses.length + 1
    · omega
    · have := hnot (q := r) le_rfl (by omega); omega

/-- **Weighted query-cost bound for `optimumByBinarySearchQ`:** if every 3-CNF of at most
`thresholdVarBudget (workSize F)` variables has weight at most `C`, then `optimumByBinarySearchQ F`
incurs cost at most `C * (Nat.log 2 F.clauses.length + 1)`. -/
theorem cost_optimumByBinarySearchQ_le (oracle : {ι : Type} → SATQuery ι → ι)
    (weight : {ι : Type} → SATQuery ι → ℕ) (F : Instance) {C : ℕ}
    (hcost : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ 3) → φ.numVars ≤ thresholdVarBudget (workSize F) →
      weight (.sat φ) ≤ C) :
    (optimumByBinarySearchQ F).cost oracle weight ≤ C * (Nat.log 2 F.clauses.length + 1) := by
  simp only [optimumByBinarySearchQ, FreeM.cost_bind, FreeM.cost_pure, add_zero]
  have h := cost_lowerBoundBy_le oracle weight (fun q => SATQuery.ask (thresholdToCNF ⟨F, q⟩))
    (c := C) (lo := 1) (hi := F.clauses.length + 1) fun q _ _ => by
      simpa only [FreeM.cost_lift] using
        hcost _ (fun _ hcl => length_clause_mem_thresholdToCNF ⟨F, q⟩ hcl)
          (numVars_thresholdToCNF_le ⟨F, q⟩)
  simpa only [Nat.add_sub_cancel_right] using h

/-- **Query-count bound for `optimumByBinarySearchQ`:** makes at most
`Nat.log 2 F.clauses.length + 1` SAT queries against any oracle (`0` when `F.clauses = []`). -/
theorem countQueries_optimumByBinarySearchQ_le (oracle : {ι : Type} → SATQuery ι → ι)
    (F : Instance) :
    (optimumByBinarySearchQ F).countQueries oracle ≤ Nat.log 2 F.clauses.length + 1 := by
  simpa only [FreeM.countQueries_eq_cost_one, one_mul] using
    cost_optimumByBinarySearchQ_le oracle (fun _ => 1) F (C := 1) fun _ _ _ => le_rfl

/-- On an instance with no clauses, `optimumByBinarySearchQ` makes zero SAT queries. -/
theorem countQueries_optimumByBinarySearchQ_of_clauses_eq_nil
    (oracle : {ι : Type} → SATQuery ι → ι) {F : Instance} (hF : F.clauses = []) :
    (optimumByBinarySearchQ F).countQueries oracle = 0 := by
  simp only [optimumByBinarySearchQ, hF, List.length_nil, FreeM.countQueries_eq_cost_one,
    FreeM.cost_bind, FreeM.cost_pure, add_zero]
  exact cost_lowerBoundBy_of_le oracle (fun _ => 1) _ le_rfl

/-- **End-to-end subsampled sparse MAX-`w`-SAT optimization via a supplied fixed-width SAT oracle.**
Drawing `s` clauses uniformly from `F` (`0 < F.clauses.length`, clause width `≤ w`) and running
`optimumByBinarySearchQ (F.sample ω)` against `SATQuery.oracleOf solve` (`3 ≤ k`):
1. queries `solve` only on 3-CNFs of at most `thresholdVarBudget ((w + 1) * s)` variables, within
   weighted query cost `C * (Nat.log 2 s + 1)` whenever `weight (.sat φ) ≤ C` on such formulas; and
2. with probability at least `1 - 2 ^ (F.numVars + 1) * exp (-2 * s * δ ^ 2)`, estimates `optimum F`
   within `δ * m` after `(m / s)` rescaling and certifies `2 * δ * m` optimality loss for every
   sampled maximizer. -/
theorem sample_optimumByBinarySearch_spec {k w : ℕ} (hk : 3 ≤ k)
    {solve : CNF ℕ → Bool}
    (hspec : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → (solve φ = true ↔ φ.Satisfiable))
    {F : Instance} (hm : 0 < F.clauses.length) (hw : ∀ c ∈ F.clauses, c.length ≤ w)
    (s : ℕ) {weight : {ι : Type} → SATQuery ι → ℕ} {C : ℕ}
    (hcost : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ 3) →
      φ.numVars ≤ thresholdVarBudget ((w + 1) * s) → weight (.sat φ) ≤ C)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (∀ ω : Fin s → Fin F.clauses.length,
      (optimumByBinarySearchQ (F.sample ω)).cost (SATQuery.oracleOf solve) weight ≤
        C * (Nat.log 2 s + 1)) ∧
    1 - 2 ^ (F.numVars + 1) * Real.exp (-2 * (s : ℝ) * δ ^ 2) ≤
      ((F.samplePMF hm s).toOuterMeasure
        {ω | (∀ xHat : BitString F.numVars,
            (∀ x, score (F.sample ω) x ≤ score (F.sample ω) xHat) →
              (optimum F : ℝ) - (score F xHat : ℝ) ≤ 2 * δ * (F.clauses.length : ℝ)) ∧
          |(F.clauses.length : ℝ) / (s : ℝ) *
              (optimumByBinarySearch solve (F.sample ω) : ℝ) -
            (optimum F : ℝ)| ≤ δ * (F.clauses.length : ℝ)}).toReal := by
  refine ⟨fun ω => ?_, ?_⟩
  · simpa only [Instance.sample, List.length_ofFn] using
      cost_optimumByBinarySearchQ_le (SATQuery.oracleOf solve) weight (F.sample ω) (C := C)
        fun φ h3 hvars =>
          hcost φ h3 (hvars.trans (thresholdVarBudget_mono (F.workSize_sample_le_of_width hw ω)))
  · simp_rw [fun ω : Fin s → Fin F.clauses.length =>
      optimumByBinarySearch_eq_optimum hk hspec (F.sample ω)]
    exact F.one_sub_le_sample_good hm s hδ

/-- `FreeM SATQuery` loop executing `rem` steps of unit-clause prefix pinning from `bits`. -/
private def recoverLoopQ (F : Instance) (opt : ℕ) :
    ℕ → List Bool → FreeM SATQuery (List Bool)
  | 0, bits => pure bits
  | rem + 1, bits => do
    let cand := pinnedClauses (bits ++ [true])
    let b ← SATQuery.ask (thresholdToCNF ⟨⟨F.numVars, cand ++ F.clauses⟩, cand.length + opt⟩)
    recoverLoopQ F opt rem (bits ++ [b])

private theorem eval_recoverLoopQ (oracle : {ι : Type} → SATQuery ι → ι) (F : Instance)
    (opt rem : ℕ) (bits : List Bool) :
    (recoverLoopQ F opt rem bits).eval oracle =
      (F.recoverStep (fun φ => oracle (.sat φ)) opt)^[rem] bits := by
  induction rem generalizing bits with
  | zero => rfl
  | succ rem ih =>
    simp only [recoverLoopQ, FreeM.eval_bind, SATQuery.eval_ask, ih,
      Function.iterate_succ_apply, Instance.recoverStep]

private theorem cost_recoverLoopQ_le (oracle : {ι : Type} → SATQuery ι → ι)
    (weight : {ι : Type} → SATQuery ι → ℕ) (F : Instance) (opt : ℕ) {C : ℕ}
    (hcost : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ 3) →
      φ.numVars ≤ thresholdVarBudget (workSize F + 2 * F.numVars) → weight (.sat φ) ≤ C)
    {rem : ℕ} (bits : List Bool) (hrem : bits.length + rem ≤ F.numVars) :
    (recoverLoopQ F opt rem bits).cost oracle weight ≤ C * rem := by
  induction rem generalizing bits with
  | zero => simp [recoverLoopQ]
  | succ rem ih =>
    let cand := pinnedClauses (bits ++ [true])
    let q : Query := ⟨⟨F.numVars, cand ++ F.clauses⟩, cand.length + opt⟩
    have hws_q : q.workSize ≤ workSize F + 2 * F.numVars := by
      have h1 : cand.length = bits.length + 1 := by simp [cand]
      have h2 : cand.vars.length = bits.length + 1 := by
        simpa [cand] using length_vars_pinnedClauses (bits ++ [true])
      simp only [Query.workSize, MaxSAT.workSize, CNF.vars, List.flatten_append,
        List.map_append, List.length_append, q] at h1 h2 ⊢
      omega
    have hstep : weight (.sat (thresholdToCNF q)) ≤ C :=
      hcost _ (fun _ hcl => length_clause_mem_thresholdToCNF q hcl)
        ((numVars_thresholdToCNF_le q).trans (thresholdVarBudget_mono hws_q))
    dsimp only [q, cand] at hstep
    simp only [recoverLoopQ, FreeM.cost_bind, FreeM.cost_lift, SATQuery.eval_ask]
    exact (Nat.add_le_add hstep (ih _ (by simp; omega))).trans_eq
      ((Nat.add_comm _ _).trans (Nat.mul_succ C rem).symm)

/-- Pure exact MAX-SAT optimization with witness recovery: finds `opt = optimum F` by bisection and
constructs an `F.numVars`-bit assignment achieving `score F ... = optimum F` by unit-clause prefix
pinning. -/
def optimizeByBinarySearch (solve : CNF ℕ → Bool) (F : Instance) : StructSolution :=
  let opt := optimumByBinarySearch solve F
  ⟨opt, F.recoverBits solve opt⟩

/-- `FreeM SATQuery` program finding `optimum F` and an optimal `F.numVars`-bit assignment
(`StructSolution`) using at most `⌊log₂ m⌋ + 1 + n` SAT queries. -/
def optimizeByBinarySearchQ (F : Instance) : FreeM SATQuery StructSolution := do
  let opt ← optimumByBinarySearchQ F
  let bits ← recoverLoopQ F opt F.numVars []
  pure ⟨opt, bits⟩

@[simp]
theorem eval_optimizeByBinarySearchQ (oracle : {ι : Type} → SATQuery ι → ι) (F : Instance) :
    (optimizeByBinarySearchQ F).eval oracle =
      optimizeByBinarySearch (fun φ => oracle (.sat φ)) F := by
  simp [optimizeByBinarySearchQ, optimizeByBinarySearch, eval_recoverLoopQ, Instance.recoverBits]

/-- **Correctness of `optimizeByBinarySearch`:** returns `optValue = optimum F` and an
`F.numVars`-bit list scoring `optimum F` (`3 ≤ k`). -/
theorem optimizeByBinarySearch_spec {k : ℕ} (hk : 3 ≤ k) {solve : CNF ℕ → Bool}
    (hspec : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → (solve φ = true ↔ φ.Satisfiable))
    (F : Instance) :
    (optimizeByBinarySearch solve F).optValue = optimum F ∧
      (optimizeByBinarySearch solve F).assignmentBits.length = F.numVars ∧
      score F (BitString.ofList F.numVars (optimizeByBinarySearch solve F).assignmentBits) =
        optimum F := by
  simp only [optimizeByBinarySearch, optimumByBinarySearch_eq_optimum hk hspec F,
    Instance.length_recoverBits, true_and]
  exact F.recoverBits_score_eq_optimum hk hspec

/-- **Weighted query-cost bound for `optimizeByBinarySearchQ`:** at most
`C * (Nat.log 2 F.clauses.length + 1 + F.numVars)` cost when every 3-CNF of at most
`thresholdVarBudget (workSize F + 2 * F.numVars)` variables has weight at most `C`. -/
theorem cost_optimizeByBinarySearchQ_le (oracle : {ι : Type} → SATQuery ι → ι)
    (weight : {ι : Type} → SATQuery ι → ℕ) (F : Instance) {C : ℕ}
    (hcost : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ 3) →
      φ.numVars ≤ thresholdVarBudget (workSize F + 2 * F.numVars) → weight (.sat φ) ≤ C) :
    (optimizeByBinarySearchQ F).cost oracle weight ≤
      C * (Nat.log 2 F.clauses.length + 1 + F.numVars) := by
  simp only [optimizeByBinarySearchQ, FreeM.cost_bind, FreeM.cost_pure, add_zero]
  have ht1 := cost_optimumByBinarySearchQ_le oracle weight F (C := C) fun φ h3 hnv =>
    hcost φ h3 (hnv.trans (thresholdVarBudget_mono (Nat.le_add_right _ _)))
  have ht2 := cost_recoverLoopQ_le oracle weight F ((optimumByBinarySearchQ F).eval oracle) hcost
    (rem := F.numVars) [] (by simp)
  rw [Nat.mul_add]
  omega

/-- **Query-count bound for `optimizeByBinarySearchQ`:** makes at most
`Nat.log 2 F.clauses.length + 1 + F.numVars` SAT queries against any oracle. -/
theorem countQueries_optimizeByBinarySearchQ_le (oracle : {ι : Type} → SATQuery ι → ι)
    (F : Instance) :
    (optimizeByBinarySearchQ F).countQueries oracle ≤
      Nat.log 2 F.clauses.length + 1 + F.numVars := by
  simpa only [FreeM.countQueries_eq_cost_one, one_mul] using
    cost_optimizeByBinarySearchQ_le oracle (fun _ => 1) F (C := 1) fun _ _ _ => le_rfl

/-- **Sample-optimization reduction with witness recovery (`3 ≤ k`):** on an `s`-clause subsample of
a width-`w` instance `F`, `optimizeByBinarySearchQ (F.sample ω)` queries `solve` only on 3-CNFs of
at most `thresholdVarBudget ((w + 1) * s + 2 * F.numVars)` variables within weighted cost
`C * (Nat.log 2 s + 1 + F.numVars)` (and `≤ Nat.log 2 s + 1 + F.numVars` queries), and with
probability at least `1 - 2 ^ (F.numVars + 1) * exp (-2 * s * δ ^ 2)` the returned witness
`sol := optimizeByBinarySearch solve (F.sample ω)` estimates `optimum F` within `δ * m` (after
`(m / s)` rescaling) and satisfies
`(optimum F : ℝ) - (score F (BitString.ofList F.numVars sol.assignmentBits) : ℝ) ≤ 2 * δ * m`. -/
theorem sample_optimizeByBinarySearch_spec {k w : ℕ} (hk : 3 ≤ k)
    {solve : CNF ℕ → Bool}
    (hspec : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → (solve φ = true ↔ φ.Satisfiable))
    {F : Instance} (hm : 0 < F.clauses.length) (hw : ∀ c ∈ F.clauses, c.length ≤ w)
    (s : ℕ) {weight : {ι : Type} → SATQuery ι → ℕ} {C : ℕ}
    (hcost : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ 3) →
      φ.numVars ≤ thresholdVarBudget ((w + 1) * s + 2 * F.numVars) → weight (.sat φ) ≤ C)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (∀ ω : Fin s → Fin F.clauses.length,
      (optimizeByBinarySearchQ (F.sample ω)).cost (SATQuery.oracleOf solve) weight ≤
        C * (Nat.log 2 s + 1 + F.numVars)) ∧
    1 - 2 ^ (F.numVars + 1) * Real.exp (-2 * (s : ℝ) * δ ^ 2) ≤
      ((F.samplePMF hm s).toOuterMeasure
        {ω | (optimum F : ℝ) -
              (score F (BitString.ofList F.numVars
                (optimizeByBinarySearch solve (F.sample ω)).assignmentBits) : ℝ) ≤
              2 * δ * (F.clauses.length : ℝ) ∧
          |(F.clauses.length : ℝ) / (s : ℝ) *
              ((optimizeByBinarySearch solve (F.sample ω)).optValue : ℝ) -
            (optimum F : ℝ)| ≤ δ * (F.clauses.length : ℝ)}).toReal := by
  refine ⟨fun ω => ?_, (F.one_sub_le_sample_good hm s hδ).trans
    (Cslib.Probability.PMF.toOuterMeasure_toReal_mono (F.samplePMF hm s) fun ω hω => ?_)⟩
  · simpa only [Instance.sample, List.length_ofFn] using
      cost_optimizeByBinarySearchQ_le (SATQuery.oracleOf solve) weight (F.sample ω) (C := C)
        fun φ h3 hnv => hcost φ h3 <| hnv.trans
          (thresholdVarBudget_mono (Nat.add_le_add_right (F.workSize_sample_le_of_width hw ω) _))
  · obtain ⟨hopt_ret, _, hscore_ret⟩ := optimizeByBinarySearch_spec hk hspec (F.sample ω)
    refine ⟨hω.1 _ fun x => ?_, ?_⟩
    · change score (F.sample ω) x ≤
        score (F.sample ω)
          (BitString.ofList (F.sample ω).numVars
            (optimizeByBinarySearch solve (F.sample ω)).assignmentBits)
      rw [hscore_ret]; exact score_le_optimum (F.sample ω) x
    · rw [hopt_ret]; exact hω.2

/-- **Sample-optimization reduction with witness recovery under the `η` sample-size condition:**
when `0 < η` and `(F.numVars + 1) * log 2 + log (1 / η) ≤ 2 * s * δ ^ 2`,
`optimizeByBinarySearch solve (F.sample ω)` succeeds with probability at least `1 - η`. -/
theorem sample_optimizeByBinarySearch_spec_of_sample_size {k w : ℕ} (hk : 3 ≤ k)
    {solve : CNF ℕ → Bool}
    (hspec : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → (solve φ = true ↔ φ.Satisfiable))
    {F : Instance} (hm : 0 < F.clauses.length) (hw : ∀ c ∈ F.clauses, c.length ≤ w)
    {s : ℕ} {weight : {ι : Type} → SATQuery ι → ℕ} {C : ℕ}
    (hcost : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ 3) →
      φ.numVars ≤ thresholdVarBudget ((w + 1) * s + 2 * F.numVars) → weight (.sat φ) ≤ C)
    {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η)
    (hs : (F.numVars + 1 : ℝ) * Real.log 2 + Real.log (1 / η) ≤ 2 * (s : ℝ) * δ ^ 2) :
    (∀ ω : Fin s → Fin F.clauses.length,
      (optimizeByBinarySearchQ (F.sample ω)).cost (SATQuery.oracleOf solve) weight ≤
        C * (Nat.log 2 s + 1 + F.numVars)) ∧
    1 - η ≤
      ((F.samplePMF hm s).toOuterMeasure
        {ω | (optimum F : ℝ) -
              (score F (BitString.ofList F.numVars
                (optimizeByBinarySearch solve (F.sample ω)).assignmentBits) : ℝ) ≤
              2 * δ * (F.clauses.length : ℝ) ∧
          |(F.clauses.length : ℝ) / (s : ℝ) *
              ((optimizeByBinarySearch solve (F.sample ω)).optValue : ℝ) -
            (optimum F : ℝ)| ≤ δ * (F.clauses.length : ℝ)}).toReal := by
  obtain ⟨ht, hprob⟩ := sample_optimizeByBinarySearch_spec hk hspec hm hw s hcost hδ
  have heta := MaxCSP.two_pow_succ_mul_exp_le_eta hη hs
  exact ⟨ht, by linarith⟩

/-! ### Bounded-arity Boolean `Max-CSP` optimization and witness recovery -/

/-- Width-guarded exact Boolean `Max-CSP` optimum recovered via `maxCSPToStruct`. -/
@[expose] def maxCSPOptimumBounded {Rel : Type} (w : ℕ) (sem : Rel → List Bool → Bool)
    (F : MaxCSPInstance Rel ℕ) : ℕ :=
  optimum (maxCSPToStruct w sem F) + F.constraints.length - (maxCSPToStruct w sem F).clauses.length

/-- When every constraint has scope length at most `w`, `maxCSPOptimumBounded w sem F` equals
`F.optimum sem`. -/
theorem maxCSPOptimumBounded_eq_optimum {Rel : Type} {w : ℕ} (sem : Rel → List Bool → Bool)
    {F : MaxCSPInstance Rel ℕ} (hw : ∀ c ∈ F.constraints, c.scope.length ≤ w) :
    maxCSPOptimumBounded w sem F = F.optimum sem := by
  have h := optimum_maxCSPToStruct_add_length sem hw
  dsimp only [maxCSPOptimumBounded]
  omega

/-- **Polynomial-time exact bounded-arity Boolean `Max-CSP` optimization from a polynomial-time
`k`-SAT decider (`3 ≤ k`).** -/
theorem computableInPolyTime_maxCSPOptimumBounded_of_KSAT {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (w : ℕ) (sem : Rel → List Bool → Bool) {k : ℕ} (hk : 3 ≤ k)
    {solveKSAT : CNF ℕ → Bool} (hpoly : ComputableInPolyTime solveKSAT encCNF encBool)
    (hspec : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → (solveKSAT φ = true ↔ φ.Satisfiable)) :
    ComputableInPolyTime (maxCSPOptimumBounded w sem) (encMaxCSPInstance encRel) encNat := by
  have := computableInPolyTime_optimum_of_KSAT hk hpoly hspec
  polytime [maxCSPOptimumBounded]

/-- Width-guarded exact Boolean `Max-CSP` value and witness optimization via `maxCSPToStruct` and
`optimizeWith`. -/
def maxCSPOptimizeBounded {Rel : Type} (w : ℕ) (sem : Rel → List Bool → Bool)
    (solve : CNF ℕ → Bool) (F : MaxCSPInstance Rel ℕ) : StructSolution :=
  let sol := optimizeWith solve (maxCSPToStruct w sem F)
  ⟨sol.optValue + F.constraints.length - (maxCSPToStruct w sem F).clauses.length,
    sol.assignmentBits⟩

/-- **Correctness of `maxCSPOptimizeBounded`:** on any width-`≤ w` Boolean `MaxCSPInstance`, returns
`F.optimum sem` and an `F.numVars`-bit assignment achieving `F.score sem ... = F.optimum sem`
(`3 ≤ k`). -/
theorem maxCSPOptimizeBounded_spec {Rel : Type} {w k : ℕ} (hk : 3 ≤ k)
    (sem : Rel → List Bool → Bool) {solve : CNF ℕ → Bool}
    (hspec : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → (solve φ = true ↔ φ.Satisfiable))
    {F : MaxCSPInstance Rel ℕ} (hw : ∀ c ∈ F.constraints, c.scope.length ≤ w) :
    (maxCSPOptimizeBounded w sem solve F).optValue = F.optimum sem ∧
      (maxCSPOptimizeBounded w sem solve F).assignmentBits.length = F.numVars ∧
      F.score sem
        (BitString.ofList F.numVars (maxCSPOptimizeBounded w sem solve F).assignmentBits) =
        F.optimum sem := by
  obtain ⟨hopt, hlen, hsc⟩ := optimizeWith_spec hk hspec (maxCSPToStruct w sem F)
  have hopt_shift := optimum_maxCSPToStruct_add_length sem hw
  have hsc_shift := score_maxCSPToStruct_add_length sem hw
    (BitString.ofList F.numVars (optimizeWith solve (maxCSPToStruct w sem F)).assignmentBits)
  change score (maxCSPToStruct w sem F)
    (BitString.ofList F.numVars (optimizeWith solve (maxCSPToStruct w sem F)).assignmentBits) =
    optimum (maxCSPToStruct w sem F) at hsc
  dsimp only [maxCSPOptimizeBounded]
  exact ⟨by omega, hlen, by omega⟩

/-- **Polynomial-time closure for `maxCSPOptimizeBounded`:** for any polynomial-time procedure
`solve`, `maxCSPOptimizeBounded w sem solve` runs in polynomial time on multi-tape Turing machines
(and when `solve` decides `k`-SAT for `3 ≤ k`, `maxCSPOptimizeBounded_spec` certifies exact
optimality of both the returned value and witness assignment on width-`≤ w` instances). -/
theorem computableInPolyTime_maxCSPOptimizeBounded {Rel : Type} [Finite Rel]
    (encRel : Rel ↪ List Bool) (w : ℕ) (sem : Rel → List Bool → Bool) {solve : CNF ℕ → Bool}
    (hpoly : ComputableInPolyTime solve encCNF encBool) :
    ComputableInPolyTime (maxCSPOptimizeBounded w sem solve)
      (encMaxCSPInstance encRel) encStructSolution := by
  have := computableInPolyTime_optimizeWith hpoly
  polytime [maxCSPOptimizeBounded]

/-- Pure exact bounded-arity Boolean `Max-CSP` optimization by binary search via `maxCSPToStruct`.
-/
def optimumMaxCSPByBinarySearch {Rel : Type} (w : ℕ) (sem : Rel → List Bool → Bool)
    (solve : CNF ℕ → Bool) (F : MaxCSPInstance Rel ℕ) : ℕ :=
  optimumByBinarySearch solve (maxCSPToStruct w sem F) + F.constraints.length -
    (maxCSPToStruct w sem F).clauses.length

/-- `FreeM SATQuery` binary-search program computing the bounded-arity Boolean `Max-CSP` optimum via
`maxCSPToStruct`. -/
def optimumMaxCSPByBinarySearchQ {Rel : Type} (w : ℕ) (sem : Rel → List Bool → Bool)
    (F : MaxCSPInstance Rel ℕ) : FreeM SATQuery ℕ := do
  let optCNF ← optimumByBinarySearchQ (maxCSPToStruct w sem F)
  pure (optCNF + F.constraints.length - (maxCSPToStruct w sem F).clauses.length)

@[simp]
theorem eval_optimumMaxCSPByBinarySearchQ {Rel : Type} (oracle : {ι : Type} → SATQuery ι → ι)
    (w : ℕ) (sem : Rel → List Bool → Bool) (F : MaxCSPInstance Rel ℕ) :
    (optimumMaxCSPByBinarySearchQ w sem F).eval oracle =
      optimumMaxCSPByBinarySearch w sem (fun φ => oracle (.sat φ)) F := by
  simp [optimumMaxCSPByBinarySearchQ, optimumMaxCSPByBinarySearch]

/-- **Correctness of `Max-CSP` binary-search optimization:** on any width-`≤ w` Boolean
`MaxCSPInstance`, `optimumMaxCSPByBinarySearch` returns `F.optimum sem` (`3 ≤ k`). -/
theorem optimumMaxCSPByBinarySearch_eq_optimum {Rel : Type} {w k : ℕ} (hk : 3 ≤ k)
    (sem : Rel → List Bool → Bool) {solve : CNF ℕ → Bool}
    (hspec : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → (solve φ = true ↔ φ.Satisfiable))
    {F : MaxCSPInstance Rel ℕ} (hw : ∀ c ∈ F.constraints, c.scope.length ≤ w) :
    optimumMaxCSPByBinarySearch w sem solve F = F.optimum sem := by
  simp only [optimumMaxCSPByBinarySearch, optimumByBinarySearch_eq_optimum hk hspec]
  exact maxCSPOptimumBounded_eq_optimum sem hw

/-- **Weighted query-cost bound for `optimumMaxCSPByBinarySearchQ`.** -/
theorem cost_optimumMaxCSPByBinarySearchQ_le {Rel : Type} (oracle : {ι : Type} → SATQuery ι → ι)
    (weight : {ι : Type} → SATQuery ι → ℕ) (w : ℕ) (sem : Rel → List Bool → Bool)
    (F : MaxCSPInstance Rel ℕ) {C : ℕ}
    (hcost : ∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ 3) →
      φ.numVars ≤ thresholdVarBudget (workSize (maxCSPToStruct w sem F)) → weight (.sat φ) ≤ C) :
    (optimumMaxCSPByBinarySearchQ w sem F).cost oracle weight ≤
      C * (Nat.log 2 (maxCSPToStruct w sem F).clauses.length + 1) := by
  simp only [optimumMaxCSPByBinarySearchQ, FreeM.cost_bind, FreeM.cost_pure, add_zero]
  exact cost_optimumByBinarySearchQ_le oracle weight (maxCSPToStruct w sem F) hcost

/-- **Query-count bound for `optimumMaxCSPByBinarySearchQ`.** -/
theorem countQueries_optimumMaxCSPByBinarySearchQ_le {Rel : Type}
    (oracle : {ι : Type} → SATQuery ι → ι) (w : ℕ) (sem : Rel → List Bool → Bool)
    (F : MaxCSPInstance Rel ℕ) :
    (optimumMaxCSPByBinarySearchQ w sem F).countQueries oracle ≤
      Nat.log 2 (maxCSPToStruct w sem F).clauses.length + 1 := by
  simpa only [FreeM.countQueries_eq_cost_one, one_mul] using
    cost_optimumMaxCSPByBinarySearchQ_le oracle (fun _ => 1) w sem F (C := 1) fun _ _ _ => le_rfl

/-! ### Bridge to propositional MaxSAT -/

/-- `ThresholdLanguage` coincides with the satisfied-weight decision problem for
`toLogicMaxSAT q.inst`. -/
theorem mem_thresholdLanguage_iff_toLogicMaxSAT (q : Query) :
    q ∈ ThresholdLanguage ↔
      (toLogicMaxSAT q.inst).HasSatisfiedWeightAtLeast q.cutoff := by
  rw [← Cslib.Logic.PL.MaxSAT.le_maxSatisfiedWeight_iff,
    ← optimum_eq_toLogicMaxSAT_maxSatisfiedWeight]
  exact (WithBot.coe_le_coe (a := q.cutoff) (b := optimum q.inst)).symm

/-- For well-formed threshold queries, `ThresholdLanguage` coincides with the satisfied-weight
decision problem for `Cslib.Logic.PL.MaxSAT.unweighted q.inst.clauses`. -/
theorem mem_thresholdLanguage_iff_logic (q : Query)
    (hq : ∀ v ∈ q.inst.clauses.vars, v < q.inst.numVars) :
    q ∈ ThresholdLanguage ↔
      (Cslib.Logic.PL.MaxSAT.unweighted q.inst.clauses).HasSatisfiedWeightAtLeast q.cutoff := by
  rw [mem_thresholdLanguage_iff_toLogicMaxSAT, toLogicMaxSAT_eq_unweighted q.inst hq]

/-- For well-formed threshold queries, `ThresholdLanguage` expressed in cost-threshold form. -/
theorem mem_thresholdLanguage_iff_hasCostAtMost (q : Query)
    (hq : ∀ v ∈ q.inst.clauses.vars, v < q.inst.numVars) :
    q ∈ ThresholdLanguage ↔
      q.cutoff ≤ q.inst.clauses.length ∧
        (Cslib.Logic.PL.MaxSAT.unweighted q.inst.clauses).HasCostAtMost
          (q.inst.clauses.length - q.cutoff) := by
  rw [mem_thresholdLanguage_iff_logic q hq,
    Cslib.Logic.PL.MaxSAT.hasSatisfiedWeightAtLeast_iff,
    Cslib.Logic.PL.MaxSAT.totalWeight_unweighted]

end Cslib.Complexity.MaxSAT
