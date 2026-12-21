/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann.Algebra
public import CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann.Interface
public import CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann.ProjectedStep

import CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann.AdaptiveRound
import CslibFrontier.Computability.WordRAM.Notation -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Tactic.FinsetCard

/-!
# Sparse Linear Algebra on Word-RAM: Projected-Krylov Step and Adaptive Solver

This module presents finite-field sparse linear algebra on the canonical `Cslib.WordRAM` machine
model (`Basis.standard`) using compressed-sparse-row (`Cslib.Algorithms.WordRAM.CSR`) matrix
encodings across all prime characteristics `p ≥ 2` (including
`p = 2`). It re-exports the algebraic primitives (`Algebra`), Word-RAM encodings/decoders
(`Interface`), and deterministic single-projection step (`ProjectedStep`), and establishes:

1. Exact algebraic Krylov minimal-polynomial theorems over arbitrary fields `K`
   (`krylov_solvable_iff`, `exists_isKrylovSeparating`,
   `exists_invertible_krylov_blind_of_card_lt`).
2. A **deterministic single-projection step** (`projectedKrylovStepCode`,
   `projectedKrylovStepProgram`, re-exported from `ProjectedStep`) modeled after the scalar
   coordinate-recurrence pass of [Wiedemann1986], using Berlekamp–Massey recurrence synthesis
   ([Massey1969]; [Berlekamp1968]). This is a deterministic step taking a caller-supplied
   projection vector `u` and checking the candidate before reporting success.
   Wiedemann's randomized solver remains open (random
   projection sampling, probabilistic success analysis over general `GF(q)`, and
   singular/nonsquare preconditioners are not formalized here; tracked in #13029).
3. An unconditional deterministic coordinate-adaptive Krylov solver (`adaptiveKrylovCode`,
   `adaptiveKrylovProgram`) over prime fields `ZMod p` in
   `O((d + 1) n (n + m) + (d + 1) log p)` time, where `d = (minpolyVec A b).natDegree ≤ n`.

## Main definitions

* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.SparseModPSystem`,
  `SparseModPSystem.IsCanonical`, `PrimeSparseSystem`, `ProjectedSparseSystem`: CSR sparse square
  linear system `A *ᵥ x = b` modulo `p`, with decoded `toMatrix` and `toRhs` (and an explicit
  caller-supplied projection vector `proj` in `ProjectedSparseSystem`).
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.minpolyVec`,
  `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.krylovSubspace`,
  `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.IsKrylovSeparating`: monic vector minimal
  polynomial, Krylov subspace, and scalar projection separation predicate.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.encodeProjectedKrylovInput`,
  `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.encodeAdaptiveInput`: contiguous `List ℕ` input
  encodings for `State.init`.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.projectedKrylovStepVec`,
  `projectedKrylovStepStatus`,
  `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.projectedKrylovStepOutput`,
  `decodeProjectedKrylovStatus`, `decodeProjectedKrylovVec`,
  `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.adaptiveKrylovVec`,
  `adaptiveKrylovStatus`, `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.adaptiveKrylovOutput`,
  `decodeAdaptiveStatus`, `decodeAdaptiveDeg`, `decodeAdaptiveVec`, `decodeAdaptivePoly`:
  output lists with canonical residues in the vector and polynomial fields, and their decoders.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.spmvTime`, `projectedKrylovStepTime`,
  `adaptiveKrylovTime`: closed-form upper `WordRAM` instruction bounds.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.projectedKrylovStepProgram`,
  `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.adaptiveKrylovProgram`: compiled
  `Program .standard 32` machines (deterministic single-projection step and unconditional
  coordinate-adaptive Krylov solver).

## Main results

* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.krylov_solvable_iff`: exact algebraic dichotomy
  characterizing solvability of `A *ᵥ x = b` inside `krylovSubspace A b` via
  `(minpolyVec A b).coeff 0 ≠ 0`, with explicit nonzero kernel extraction when `coeff 0 = 0`.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.exists_isKrylovSeparating`: universal existence of
  a Krylov-separating linear functional over every field `K` (non-vacuity of `IsKrylovSeparating`).
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.exists_invertible_krylov_blind_of_card_lt`:
  all-field oblivious projection lower bound showing that fewer than `n` fixed functionals cannot
  separate degree-2 sparse invertible systems over any field (including `ZMod 2`).
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.decodeAdaptiveStatus_adaptiveKrylovOutput`,
  `decodeAdaptiveVec_adaptiveKrylovOutput`,
  `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.decodeAdaptiveDeg_adaptiveKrylovOutput`,
  `decodeAdaptivePoly_adaptiveKrylovOutput`,
  `decodeAdaptiveStatus_adaptiveKrylovOutput_eq_one_iff`,
  `decodeAdaptiveStatus_adaptiveKrylovOutput_eq_two_iff`,
  `adaptiveKrylovOutput_sol_of_status_eq_one`, `adaptiveKrylovOutput_kernel_of_status_eq_two`:
  exact `minpolyVec` recovery and solvability dichotomy for `adaptiveKrylovOutput`.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.adaptiveKrylovCode_exec`,
  `adaptiveKrylovProgram_executesList`, `adaptiveKrylovProgram_computesListInTime`: unconditional
  deterministic coordinate-adaptive Krylov solver from `State.init` computing `minpolyVec` and
  solving every nonsingular system (or certifying a nonzero kernel vector) in
  `O((d + 1) n (n + m) + (d + 1) log p)` instructions.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.not_readsWidth_adaptiveKrylovProgram`,
  `isRandFree_adaptiveKrylovProgram`, `not_readsWidth_projectedKrylovStepProgram`,
  `isRandFree_projectedKrylovStepProgram`: width-independence and determinism certificates.

## Intermediate deterministic step (not a Wiedemann headline; #13029)

* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.projectedKrylovStepOutput_sol_of_status_eq_one`,
  `decodeProjectedKrylovStatus_projectedKrylovStepOutput`,
  `decodeProjectedKrylovVec_projectedKrylovStepOutput`,
  `projectedKrylovStepOutput_kernel_of_status_eq_two`,
  `projectedKrylovStepOutput_status_eq_one_of_isKrylovSeparating`,
  `projectedKrylovStepOutput_status_eq_two_of_isKrylovSeparating`,
  `projectedKrylovStepCode_exec`, `projectedKrylovStepProgram_executesList`,
  `projectedKrylovStepProgram_computesListInTime`: deterministic single-projection step (modeled
  after the scalar-recurrence pass of [Wiedemann1986], not Wiedemann's randomized solver;
  randomized projection sampling is tracked in #13029) running from `State.init` in
  `O((n + 1)(n + m) + (n + 1) log p)` instructions, taking a
  caller-supplied projection vector `u`. Status `1` certifies a solution, `2` a nonzero kernel
  vector, and `0` gives no certificate.

## Implementation notes

* The supporting development is split along natural mathematical and machine-realization seams
  under `KrylovWiedemann/`:
  * `Algebra`: CSR domain records, `minpolyVec`, `krylovSubspace`, `IsKrylovSeparating`, and
    shared polynomial-action lemmas over arbitrary fields.
  * `Interface`: input encodings, output decoders, public register constants, and closed-form
    instruction bounds.
  * `Subroutines`, `BerlekampMassey`, `PolyEval`, `AdaptiveRound` (internal only, imported
    privately): Word-RAM memory predicates, core linear-algebra subroutines, degree-adaptive
    Berlekamp–Massey, polynomial multiplication and reversed Horner evaluation, and one
    coordinate-adaptive factor-extraction round.
  * `ProjectedStep`: the deterministic single-projection `Program .standard 32` step and its
    execution/complexity certificates.
* All six registered headline theorems (`krylov_solvable_iff`, `exists_isKrylovSeparating`,
  `exists_invertible_krylov_blind_of_card_lt`, `adaptiveKrylovCode_exec`,
  `adaptiveKrylovProgram_executesList`, `adaptiveKrylovProgram_computesListInTime`) live directly
  in this top-level module while internal subroutine modules remain private imports.

## References

* [D. H. Wiedemann, *Solving sparse linear equations over finite fields*][Wiedemann1986]
* [J. L. Massey, *Shift-register synthesis and BCH decoding*][Massey1969]
* [E. R. Berlekamp, *Algebraic Coding Theory*][Berlekamp1968]
-/

public section

namespace Cslib.Algorithms.WordRAM.SparseLinearAlgebra

open Cslib.WordRAM Matrix Polynomial
open Cslib.LinearRecurringSeq (revPoly_pred_revPoly)
open Cslib.Algorithms.WordRAM.SparseLinearAlgebra.Internal

/-! ## Algebraic Krylov headlines -/

section AlgebraicHeadlines

variable {K : Type*} [Field K] {n : ℕ}

/-- **Exact Krylov Solvability Dichotomy.** `A *ᵥ x = b` admits a solution inside
`krylovSubspace A b` iff `(minpolyVec A b).coeff 0 ≠ 0` (which holds unconditionally whenever
`IsUnit A.det`). When `(minpolyVec A b).coeff 0 = 0`,
`((minpolyVec A b).divX.aeval A).mulVec b` is a nonzero vector in `ker A`. -/
theorem krylov_solvable_iff (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) :
    ((minpolyVec A b).coeff 0 ≠ 0 ↔ ∃ x ∈ krylovSubspace A b, A *ᵥ x = b) ∧
      ((minpolyVec A b).coeff 0 = 0 →
        (Polynomial.aeval A (Polynomial.divX (minpolyVec A b))).mulVec b ≠ 0 ∧
          A *ᵥ (Polynomial.aeval A (Polynomial.divX (minpolyVec A b))).mulVec b = 0) := by
  set f := minpolyVec A b
  refine ⟨⟨fun hc0 => ⟨(-f.coeff 0)⁻¹ • (Polynomial.aeval A f.divX).mulVec b,
      Submodule.smul_mem _ _ ((mem_krylovSubspace_iff_exists_aeval A b _).mpr ⟨f.divX, rfl⟩),
      aeval_divX_sol A b hc0⟩,
    fun ⟨x, hx, hAx⟩ hc0 => ?_⟩, aeval_divX_kernel_of_coeff_zero A b⟩
  obtain ⟨g, rfl⟩ := (mem_krylovSubspace_iff_exists_aeval A b x).mp hx
  obtain ⟨q, hq⟩ := (aeval_mulVec_eq_zero_iff A b (X * g - 1)).mp <| by
    simp [sub_mulVec, ← mulVec_mulVec, hAx]
  have := congr_arg (fun p : K[X] => p.coeff 0) hq
  simp [f, hc0] at this

/-- **Universal Existence of a Krylov-Separating Functional.** Over every field `K` (including
`ZMod 2`) and for every `A` and `b`, there exists a linear functional `u : Fin n → K` such that
`IsKrylovSeparating A b u`. In particular, the caller-supplied separation precondition of the
deterministic single-projection step (`projectedKrylovStepCode_exec` /
`projectedKrylovStepProgram_executesList`) is universally non-vacuous. -/
theorem exists_isKrylovSeparating (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) :
    ∃ u : Fin n → K, IsKrylovSeparating A b u := by
  classical
  set f := minpolyVec A b
  set d := f.natDegree
  have hf_mon : f.Monic := minpolyVec_monic A b
  by_cases hd0 : d = 0
  · have hb0 : b = 0 := by
      simpa [show minpolyVec A b = 1 from
          Polynomial.eq_one_of_monic_natDegree_zero hf_mon hd0] using
        aeval_minpolyVec_mulVec A b
    exact ⟨0, fun _ _ => by simp [hb0]⟩
  · let T := Fintype.linearCombination K fun j : Fin d => (A ^ j.val) *ᵥ b
    obtain ⟨g, hg⟩ := T.exists_leftInverse_of_injective <| LinearMap.ker_eq_bot.mpr
      (linearIndependent_krylovIterates A b).fintypeLinearCombination_injective
    let u : Fin n → K := LinearMap.toMatrix' g ⟨d - 1, by omega⟩
    have hu_v (j : ℕ) (hj : j < d) : u ⬝ᵥ ((A ^ j) *ᵥ b) = if j = d - 1 then 1 else 0 := by
      change (LinearMap.toMatrix' g *ᵥ ((A ^ j) *ᵥ b)) ⟨d - 1, by omega⟩ = _
      rw [LinearMap.toMatrix'_mulVec]
      simpa [T, Pi.single_apply, Fin.ext_iff, eq_comm] using
        (congr_fun (LinearMap.congr_fun hg (Pi.single ⟨j, hj⟩ 1)) ⟨d - 1, by omega⟩).symm
    refine ⟨u, fun p hp => ?_⟩
    set r := p %ₘ f
    have hmod : (Polynomial.aeval A p).mulVec b = (Polynomial.aeval A r).mulVec b :=
      (aeval_modByMonic_mulVec_of_ann A b (aeval_minpolyVec_mulVec A b) p).symm
    rw [hmod]
    suffices r = 0 by simp [this]
    by_contra hr
    have hdeg : r.natDegree < d :=
      Polynomial.natDegree_modByMonic_lt p hf_mon fun h1 => hd0 (by simp [d, h1])
    have : d ≤ n := natDegree_minpolyVec_le A b
    have h0 := hp (d - 1 - r.natDegree) (by omega)
    rw [annihilatesSeq_of_mul_vec, hmod, ← annihilatesSeq_of_mul_vec, Finset.sum_range_succ,
      Finset.sum_eq_zero fun j hj => by
        have := Finset.mem_range.mp hj
        rw [hu_v _ (by omega)]
        simp [show d - 1 - r.natDegree + j ≠ d - 1 by omega],
      zero_add, hu_v _ (by omega)] at h0
    exact Polynomial.leadingCoeff_ne_zero.mpr hr
      (by simpa [show d - 1 - r.natDegree + r.natDegree = d - 1 by omega] using h0)

end AlgebraicHeadlines

/-- **All-Field Oblivious Projection Lower Bound.** Over every field `K` (including `ZMod 2`) and
every `n ≥ 2`, for any finite set `U : Finset (Fin n → K)` of `U.card < n` oblivious functionals,
there exist an invertible matrix `A` (`IsUnit A.det`) with at most `3 * n` nonzero entries and a
vector `b` such that every `u ∈ U` observes a constant Krylov sequence while
`(minpolyVec A b).natDegree = 2`. -/
theorem exists_invertible_krylov_blind_of_card_lt {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    (hn : 2 ≤ n) (U : Finset (Fin n → K)) (hU : U.card < n) :
    ∃ (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K),
      IsUnit A.det ∧
      (Finset.univ.filter fun ij : Fin n × Fin n => A ij.fst ij.snd ≠ 0).card ≤ 3 * n ∧
      (minpolyVec A b).natDegree = 2 ∧
      ∀ u ∈ U, ∀ k : ℕ, u ⬝ᵥ ((A ^ k) *ᵥ b) = u ⬝ᵥ b := by
  have hker : LinearMap.ker (Matrix.mulVecLin fun u : U => u.val) ≠ ⊥ := fun hbot => by
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    simp only [Module.finrank_pi, Fintype.card_coe, Fintype.card_fin] at hle
    omega
  obtain ⟨w₁, hw₁_ker, hw₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hw₁_orth : ∀ u ∈ U, u ⬝ᵥ w₁ = 0 := fun u hu =>
    congr_fun (LinearMap.mem_ker.mp hw₁_ker) ⟨u, hu⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw₁_ne
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨i₁, hi₁⟩ := exists_ne i₀
  let v : Fin n → K := Pi.single i₁ (1 : K) - Pi.single i₀ (w₁ i₁ / w₁ i₀)
  let b : Fin n → K := Pi.single i₁ (1 : K)
  let N : Matrix (Fin n) (Fin n) K := Matrix.vecMulVec w₁ v
  let A : Matrix (Fin n) (Fin n) K := 1 + N
  have hv_w₁ : v ⬝ᵥ w₁ = 0 := by simp [v, sub_dotProduct, single_dotProduct, div_mul_cancel₀ _ hi₀]
  have hv_b : v ⬝ᵥ b = 1 := by simp [v, b, dotProduct_single, hi₁]
  have hN2 : N * N = 0 := by simp [N, Matrix.vecMulVec_mul_vecMulVec, hv_w₁]
  have hAb : ∀ k : ℕ, (A ^ k) *ᵥ b = b + (k : K) • w₁ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_add, mulVec_smul]
      simp only [A, N, add_mulVec, one_mulVec, Matrix.vecMulVec_mulVec, hv_b, hv_w₁,
        MulOpposite.op_zero, MulOpposite.op_one, zero_smul, one_smul, add_zero,
        Nat.cast_add, Nat.cast_one, add_smul]
      abel
  refine ⟨A, b, (Matrix.isUnit_iff_isUnit_det A).mp ⟨⟨A, 1 - N,
      by simp [A, mul_sub, add_mul, hN2], by simp [A, sub_mul, mul_add, hN2]⟩, rfl⟩, ?_, ?_,
    fun u hu k => by
      rw [hAb k, dotProduct_add, dotProduct_smul, hw₁_orth u hu, smul_zero, add_zero]⟩
  · refine ((Finset.card_le_card fun ⟨i, j⟩ h => ?_).trans
      (Finset.card_biUnion_le (s := Finset.univ)
        (t := fun i : Fin n => ({(i, i), (i, i₀), (i, i₁)} : Finset _)))).trans
      ((Finset.sum_le_sum (g := fun _ => 3) fun _ _ => by finset_card).trans (by simp [mul_comm]))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
    refine ⟨i, ?_⟩
    by_contra hnot
    simp only [not_or, not_and, true_implies] at hnot
    exact h (by simp [A, N, Matrix.vecMulVec_apply, v, Ne.symm hnot.1, hnot.2.1, hnot.2.2])
  · set f := minpolyVec A b
    have hdeg_le : f.natDegree ≤ 2 := by
      simpa only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] using
        Polynomial.natDegree_le_of_dvd
          ((aeval_mulVec_eq_zero_iff A b ((X - C 1) ^ 2)).mp (by simp [A, sq, hN2]))
          (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 1))
    have hf_mon : f.Monic := minpolyVec_monic A b
    have hf_ann : (Polynomial.aeval A f).mulVec b = 0 := aeval_minpolyVec_mulVec A b
    interval_cases hfd : f.natDegree
    · exact absurd
        (by simpa [Polynomial.eq_one_of_monic_natDegree_zero hf_mon hfd, b] using
          congr_fun hf_ann i₁)
        (one_ne_zero : (1 : K) ≠ 0)
    · have hf_eq : f = X + C (f.coeff 0) := by
        simpa [(congrArg f.coeff hfd.symm).trans hf_mon.leadingCoeff] using
          Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le hfd.le)
      rw [hf_eq] at hf_ann
      exact absurd (by
        simpa [add_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, A, N,
          Matrix.vecMulVec_apply, v, b, hi₁.symm] using congr_fun hf_ann i₀) hi₀
    · rfl

/-! ## Output specification and decoding theorems -/

/-- Canonical solution or kernel witness vector produced by `adaptiveKrylovOutput`. -/
@[expose] noncomputable def adaptiveKrylovVec (S : SparseModPSystem) [Fact S.modulus.Prime] :
    Fin S.dim → ZMod S.modulus :=
  let f := minpolyVec S.toMatrix S.toRhs
  let z := (Polynomial.aeval S.toMatrix f.divX).mulVec S.toRhs
  if f.coeff 0 = 0 then z else (-f.coeff 0)⁻¹ • z

/-- Status code (`1` = solved, `2` = nonzero kernel witness) produced by `adaptiveKrylovOutput`. -/
@[expose] noncomputable def adaptiveKrylovStatus (S : SparseModPSystem) [Fact S.modulus.Prime] :
    ℕ :=
  if (minpolyVec S.toMatrix S.toRhs).coeff 0 = 0 then 2 else 1

/-- Canonical output word list `[status, deg, x_0, …, x_{n-1}, c_0, …, c_deg]` returned by
`adaptiveKrylovProgram` under `Cslib.WordRAM.ExecutesList`, with every vector entry and every
minimal-polynomial coefficient canonical `< S.modulus`. -/
@[expose] noncomputable def adaptiveKrylovOutput (S : SparseModPSystem) [Fact S.modulus.Prime] :
    List ℕ :=
  let f := minpolyVec S.toMatrix S.toRhs
  adaptiveKrylovStatus S :: f.natDegree ::
    ((List.finRange S.dim).map (fun i => (adaptiveKrylovVec S i).val) ++
      (List.range (f.natDegree + 1)).map (fun j => (f.coeff j).val))

/-- Every vector entry and every polynomial coefficient in `adaptiveKrylovOutput S` is a canonical
residue `< S.modulus`. -/
theorem adaptiveKrylovOutput_entries_lt (S : SparseModPSystem) [Fact S.modulus.Prime] :
    (∀ i : Fin S.dim,
      (adaptiveKrylovOutput S)[i.val + 2]'(by simp [adaptiveKrylovOutput]; omega) < S.modulus) ∧
    (∀ (j : ℕ) (hj : j ≤ (minpolyVec S.toMatrix S.toRhs).natDegree),
      (adaptiveKrylovOutput S)[S.dim + j + 2]'(by simp [adaptiveKrylovOutput]; omega) <
        S.modulus) := by
  exact ⟨fun i => by
      simp only [adaptiveKrylovOutput, List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp)]
      simp only [List.getElem_map, List.getElem_finRange]
      exact ZMod.val_lt _,
    fun j hj => by
      simp only [adaptiveKrylovOutput, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_map, List.length_finRange, Nat.add_sub_cancel_left,
        List.getElem_map, List.getElem_range]
      exact ZMod.val_lt _⟩

/-- The output word list `adaptiveKrylovOutput S` has exact length
`S.dim + (minpolyVec S.toMatrix S.toRhs).natDegree + 3`. -/
theorem adaptiveKrylovOutput_length (S : SparseModPSystem) [Fact S.modulus.Prime] :
    (adaptiveKrylovOutput S).length =
      S.dim + (minpolyVec S.toMatrix S.toRhs).natDegree + 3 := by
  simp only [adaptiveKrylovOutput, List.length_cons, List.length_append, List.length_map,
    List.length_finRange, List.length_range]; omega

/-- Decoding the status word of `adaptiveKrylovOutput S` recovers `adaptiveKrylovStatus S`. -/
theorem decodeAdaptiveStatus_adaptiveKrylovOutput (S : SparseModPSystem)
    [Fact S.modulus.Prime] :
    decodeAdaptiveStatus (adaptiveKrylovOutput S) = adaptiveKrylovStatus S := by
  simp [decodeAdaptiveStatus, adaptiveKrylovOutput]

/-- Decoding the vector slice of `adaptiveKrylovOutput S` recovers `adaptiveKrylovVec S`. -/
theorem decodeAdaptiveVec_adaptiveKrylovOutput (S : SparseModPSystem)
    [Fact S.modulus.Prime] :
    decodeAdaptiveVec S (adaptiveKrylovOutput S) = adaptiveKrylovVec S := funext fun i => by
  dsimp only [decodeAdaptiveVec, adaptiveKrylovOutput]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left]

/-- Decoding the degree word of `adaptiveKrylovOutput S` recovers
`(minpolyVec S.toMatrix S.toRhs).natDegree` exactly. -/
theorem decodeAdaptiveDeg_adaptiveKrylovOutput (S : SparseModPSystem) [Fact S.modulus.Prime] :
    decodeAdaptiveDeg (adaptiveKrylovOutput S) =
      (minpolyVec S.toMatrix S.toRhs).natDegree := by
  simp [decodeAdaptiveDeg, adaptiveKrylovOutput]

/-- For every `j ≤ (minpolyVec S.toMatrix S.toRhs).natDegree`, word `S.dim + j + 2` of
`adaptiveKrylovOutput S` decodes to `(minpolyVec S.toMatrix S.toRhs).coeff j`. -/
theorem adaptiveKrylovOutput_coeff (S : SparseModPSystem) [Fact S.modulus.Prime]
    (j : ℕ) (hj : j ≤ (minpolyVec S.toMatrix S.toRhs).natDegree) :
    ((adaptiveKrylovOutput S).getD (S.dim + j + 2) 0 : ZMod S.modulus) =
      (minpolyVec S.toMatrix S.toRhs).coeff j := by
  dsimp only [adaptiveKrylovOutput]
  simp [List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hj]

/-- Decoding the polynomial slice of `adaptiveKrylovOutput S` recovers
`minpolyVec S.toMatrix S.toRhs` exactly (degree and all coefficients). -/
theorem decodeAdaptivePoly_adaptiveKrylovOutput (S : SparseModPSystem) [Fact S.modulus.Prime] :
    decodeAdaptivePoly S (adaptiveKrylovOutput S) = minpolyVec S.toMatrix S.toRhs := by
  rw [decodeAdaptivePoly, decodeAdaptiveDeg_adaptiveKrylovOutput]
  conv_rhs => rw [(minpolyVec S.toMatrix S.toRhs).as_sum_range]
  exact Finset.sum_congr rfl fun k hk => by
    rw [adaptiveKrylovOutput_coeff S k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- The decoded status word of `adaptiveKrylovOutput S` is always `1` (solved) or `2` (nonzero
kernel witness). -/
theorem decodeAdaptiveStatus_adaptiveKrylovOutput_cases (S : SparseModPSystem)
    [Fact S.modulus.Prime] :
    decodeAdaptiveStatus (adaptiveKrylovOutput S) = 1 ∨
      decodeAdaptiveStatus (adaptiveKrylovOutput S) = 2 := by
  rw [decodeAdaptiveStatus_adaptiveKrylovOutput, adaptiveKrylovStatus]
  split_ifs <;> simp

/-- `adaptiveKrylovOutput S` reports status `1` if and only if
`(minpolyVec S.toMatrix S.toRhs).coeff 0 ≠ 0`. -/
theorem decodeAdaptiveStatus_adaptiveKrylovOutput_eq_one_iff (S : SparseModPSystem)
    [Fact S.modulus.Prime] :
    decodeAdaptiveStatus (adaptiveKrylovOutput S) = 1 ↔
      (minpolyVec S.toMatrix S.toRhs).coeff 0 ≠ 0 := by
  rw [decodeAdaptiveStatus_adaptiveKrylovOutput, adaptiveKrylovStatus]
  split_ifs <;> simp [*]

/-- `adaptiveKrylovOutput S` reports status `2` if and only if
`(minpolyVec S.toMatrix S.toRhs).coeff 0 = 0`. -/
theorem decodeAdaptiveStatus_adaptiveKrylovOutput_eq_two_iff (S : SparseModPSystem)
    [Fact S.modulus.Prime] :
    decodeAdaptiveStatus (adaptiveKrylovOutput S) = 2 ↔
      (minpolyVec S.toMatrix S.toRhs).coeff 0 = 0 := by
  rw [decodeAdaptiveStatus_adaptiveKrylovOutput, adaptiveKrylovStatus]
  split_ifs <;> simp [*]

/-- Whenever `adaptiveKrylovOutput S` reports status `1`, its decoded vector solves
`S.toMatrix *ᵥ x = S.toRhs`. -/
theorem adaptiveKrylovOutput_sol_of_status_eq_one (S : SparseModPSystem)
    [Fact S.modulus.Prime]
    (h1 : decodeAdaptiveStatus (adaptiveKrylovOutput S) = 1) :
    S.toMatrix *ᵥ decodeAdaptiveVec S (adaptiveKrylovOutput S) = S.toRhs := by
  have hc0 := (decodeAdaptiveStatus_adaptiveKrylovOutput_eq_one_iff S).mp h1
  rw [decodeAdaptiveVec_adaptiveKrylovOutput]
  simpa [adaptiveKrylovVec, hc0] using aeval_divX_sol S.toMatrix S.toRhs hc0

/-- Whenever `adaptiveKrylovOutput S` reports status `2`, its decoded vector is a nonzero kernel
witness of `S.toMatrix`. -/
theorem adaptiveKrylovOutput_kernel_of_status_eq_two (S : SparseModPSystem)
    [Fact S.modulus.Prime]
    (h2 : decodeAdaptiveStatus (adaptiveKrylovOutput S) = 2) :
    decodeAdaptiveVec S (adaptiveKrylovOutput S) ≠ 0 ∧
      S.toMatrix *ᵥ decodeAdaptiveVec S (adaptiveKrylovOutput S) = 0 := by
  have hc0 := (decodeAdaptiveStatus_adaptiveKrylovOutput_eq_two_iff S).mp h2
  rw [decodeAdaptiveVec_adaptiveKrylovOutput]
  simpa [adaptiveKrylovVec, hc0] using (krylov_solvable_iff S.toMatrix S.toRhs).2 hc0

/-- Whenever `S.toMatrix` is invertible, `adaptiveKrylovOutput S` unconditionally reports status
`1`. -/
theorem decodeAdaptiveStatus_adaptiveKrylovOutput_eq_one_of_isUnit_det
    (S : SparseModPSystem) [Fact S.modulus.Prime] (hdet : IsUnit S.toMatrix.det) :
    decodeAdaptiveStatus (adaptiveKrylovOutput S) = 1 :=
  (decodeAdaptiveStatus_adaptiveKrylovOutput_eq_one_iff S).mpr
    (minpolyVec_coeff_zero_ne_zero_of_isUnit_det S.toMatrix S.toRhs hdet)

/-! ## Word-RAM program construction -/

private abbrev rMod : Fin 32 := 2

private def adaptivePostLoop : Code .standard 32 :=
  let rN : Fin 32 := 3
  let rDbase : Fin 32 := 4
  let rY : Fin 32 := 5
  let rX : Fin 32 := 6
  let rV : Fin 32 := 7
  let rSeq : Fin 32 := 8
  let rF : Fin 32 := 10
  let rS0 : Fin 32 := 11
  let rS1 : Fin 32 := 12
  let rS2 : Fin 32 := 13
  let rS3 : Fin 32 := 14
  ram[
    rS0 ← #0;
    if rDeg = rS0 then [
      rS0 ← rN; rS1 ← rX; ⟪vecZeroCode.rename (embed11 (by decide))⟫; rStatus ← #1
    ] else [
      -- Reverse `F[0 .. d]` into `C[0 .. d]` (`C = F + n + 1`)
      rS0 ← rDeg; rS1 ← rF; rS2 ← rF + rN; rS3 ← #1; rS2 ← rS2 + rS3;
      ⟪revCopyCode.rename (embed11 (by decide))⟫;
      -- Evaluate `x ← (f.divX)(A) *ᵥ b` via `hornerRevCode` (`4=b, 5=x, 6=v, 7=C, 8=d-1`)
      rY ← rX; rX ← rV; rV ← rF + rN; rS0 ← #1; rV ← rV + rS0; rSeq ← rDeg - rS0;
      ⟪hornerRevCode⟫;
      -- Restore `rX = dbase + 2n`, `rF = dbase + 6n`, load `f0 = F[0]`
      rX ← rDbase + rN; rX ← rX + rN; rF ← rX + rN; rF ← rF + rN; rF ← rF + rN; rF ← rF + rN;
      rS0 ← *rF; rS1 ← #0;
      if rS0 = rS1 then [
        rStatus ← #2
      ] else [
        ⟪scaleByNegInvCode⟫; rStatus ← #1
      ]
    ]
  ]

private def packAdaptiveOutput : Code .standard 32 :=
  let rN : Fin 32 := 4
  let rDbase : Fin 32 := 5
  let rX : Fin 32 := 6
  let rF : Fin 32 := 7
  let rDst : Fin 32 := 8
  let rS0 : Fin 32 := 11
  let rS1 : Fin 32 := 12
  let rS2 : Fin 32 := 13
  ram[
    rS0 ← #1; rN ← *rS0;
    rS1 ← #3; rS1 ← rN + rS1; rS2 ← *rS1;
    rDbase ← rS2 + rS2; rDbase ← rDbase + rN; rS1 ← #4; rDbase ← rDbase + rS1;
    rX ← rDbase + rN; rX ← rX + rN;
    rF ← rX + rN; rF ← rF + rN; rF ← rF + rN; rF ← rF + rN;
    rOut ← rF + rN; rS0 ← #1; rOut ← rOut + rS0;
    rS1 ← rN + rDeg; rS2 ← #3; rS1 ← rS1 + rS2; *rOut ← rS1;
    rDst ← rOut + rS0; *rDst ← rStatus;
    rDst ← rDst + rS0; *rDst ← rDeg;
    rDst ← rDst + rS0;
    rS0 ← rN; rS1 ← rX; rS2 ← rDst;
    ⟪vecCopyCode.rename (embed11 (by decide))⟫;
    rS0 ← #1; rS0 ← rDeg + rS0; rS1 ← rF; rS2 ← rDst + rN;
    ⟪vecCopyCode.rename (embed11 (by decide))⟫
  ]

private def adaptiveKrylovCore : Code .standard 32 :=
  let rN : Fin 32 := 3
  let rDbase : Fin 32 := 4
  let rY : Fin 32 := 5
  let rX : Fin 32 := 6
  let rV : Fin 32 := 7
  let rSeq : Fin 32 := 8
  let rI0 : Fin 32 := 9
  let rF : Fin 32 := 10
  let rS0 : Fin 32 := 11
  let rS1 : Fin 32 := 12
  let rS2 : Fin 32 := 13
  let rS3 : Fin 32 := 14
  ram[
    rS0 ← #2; rMod ← *rS0;
    rStatus ← #0; rDeg ← #0; rS0 ← #1; rN ← *rS0; rS1 ← #0;
    if rN = rS1 then [
      rS2 ← #3; rS3 ← *rS2; rDbase ← rS3 + rS3; rS2 ← #4; rDbase ← rDbase + rS2;
      rS0 ← #1; *rDbase ← rS0; rStatus ← #1
    ] else [
      rS2 ← #3; rS2 ← rN + rS2; rS3 ← *rS2;
      rDbase ← rS3 + rS3; rDbase ← rDbase + rN; rS2 ← #4; rDbase ← rDbase + rS2;
      rY ← rDbase + rN; rX ← rY + rN; rV ← rX + rN; rSeq ← rV + rN; rF ← rSeq + rN; rF ← rF + rN;
      -- Initialize `F[0] ← 1` (`f = 1`, `d = 0`), `y ← b`
      rS0 ← #1; *rF ← rS0;
      rS0 ← rN; rS1 ← rDbase; rS2 ← rY; ⟪vecCopyCode.rename (embed11 (by decide))⟫;
      rS0 ← rN; rS1 ← rY; ⟪findNonzeroCode.rename (embed11 (by decide))⟫; rI0 ← rS2;
      while rI0 < rN do [ ⟪adaptiveRoundBody⟫ ];
      ⟪adaptivePostLoop⟫
    ]
  ]

/-- Unconditional deterministic coordinate-adaptive Krylov solver on `WordRAM` (`Basis.standard`),
decoding `n`, `p`, CSR, and `rhs` from `Data.init (encodeAdaptiveInput S)` and packing the
length-prefixed output list `[status, deg, x_0, …, x_{n-1}, c_0, …, c_deg]` at `rOut`. -/
def adaptiveKrylovCode : Code .standard 32 :=
  Code.seq adaptiveKrylovCore packAdaptiveOutput

/-- Compiled flat `WordRAM` program for unconditional deterministic coordinate-adaptive Krylov
solving, halting with the base address of the length-prefixed output list in `rOut`. -/
@[expose] def adaptiveKrylovProgram : Program .standard 32 :=
  adaptiveKrylovCode.program rOut

/-! ## Instruction-count arithmetic and execution proofs -/

private theorem adaptive_time_arith {n m d p : ℕ} (hn : 1 ≤ n) (hd : d ≤ n)
    (hlg : 1 ≤ Nat.log 2 p) :
    (d - 1) * (13 * m + 21 * n + 27) + 8 * d + 13 * n + 9 * Nat.log 2 p + 75 +
      (d * (2 * n * (13 * m + 10 * n + 24) + 13 * m + 101 * n + 9 * Nat.log 2 p + 284) + 2) +
      1 + (7 * n + 6) + 1 + 1 + (6 * n + 4) +
      1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 +
      1 + 1 + 1 + 1 + 1 + 1 + 1 ≤
      adaptiveKrylovTime n m d p - (6 * n + 6 * d + 48) := by
  unfold adaptiveKrylovTime spmvTime
  generalize Nat.log 2 p = lg at *
  refine Nat.le_sub_of_add_le ?_
  rcases d with _ | _ | _ | d
  · simp only [Nat.zero_sub, zero_mul, Nat.max_eq_left (by decide : 0 ≤ 1)]
    nlinarith
  · simp only [Nat.max_eq_right (by decide : 1 ≤ 1), Nat.sub_self, zero_mul]
    nlinarith [Nat.mul_le_mul_right m (show 1 ≤ n by omega)]
  · simp only [Nat.max_eq_right (by decide : 1 ≤ 2)]
    nlinarith [Nat.mul_le_mul_right m (show 2 ≤ n by omega)]
  · rw [Nat.max_eq_right (by omega : 1 ≤ d + 3), Nat.add_sub_cancel]
    nlinarith [Nat.mul_le_mul_right m (show 26 * (d + 2) * n + 26 * n + 26 * (d + 2) + 13 ≤
        57 * (d + 2) * n + 95 * n by nlinarith),
      Nat.mul_le_mul_left (d + 2) (show 3 * n ≤ n ^ 2 by nlinarith),
      Nat.le_mul_of_pos_right (9 * (d + 2) + 18) hlg]

private theorem adaptivePostLoop_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    (hn_pos : 0 < S.dim) (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hb : HoldsVec (CSR.dbase S.dim S.rows) S.dim S.modulus x.mem S.toRhs)
    (hF : HoldsPoly (CSR.dbase S.dim S.rows + 6 * S.dim)
      (minpolyVec S.toMatrix S.toRhs).natDegree S.modulus x.mem (minpolyVec S.toMatrix S.toRhs))
    (h1 : x.regs 1 = (minpolyVec S.toMatrix S.toRhs).natDegree)
    (h2 : x.regs 2 = S.modulus) (h3 : x.regs 3 = S.dim) (h4 : x.regs 4 = CSR.dbase S.dim S.rows)
    (h6 : x.regs 6 = CSR.dbase S.dim S.rows + 2 * S.dim)
    (h7 : x.regs 7 = CSR.dbase S.dim S.rows + 3 * S.dim)
    (h10 : x.regs 10 = CSR.dbase S.dim S.rows + 6 * S.dim) :
    ∃ y, ExecWithin w adaptivePostLoop x y
        (((minpolyVec S.toMatrix S.toRhs).natDegree - 1) *
            (13 * CSR.m S.dim S.rows + 21 * S.dim + 27) +
          8 * (minpolyVec S.toMatrix S.toRhs).natDegree + 13 * S.dim +
          9 * Nat.log 2 S.modulus + 75) ∧
      Modifies ((Block.mk (CSR.dbase S.dim S.rows + 2 * S.dim) (2 * S.dim)).footprint ∪
        (Block.mk (CSR.dbase S.dim S.rows + 7 * S.dim + 1) (S.dim + 1)).footprint) x.mem y.mem ∧
      y.regs rDeg = (minpolyVec S.toMatrix S.toRhs).natDegree ∧
      y.regs rStatus = adaptiveKrylovStatus S ∧
      HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus y.mem (adaptiveKrylovVec S) ∧
      HoldsPoly (CSR.dbase S.dim S.rows + 6 * S.dim) (minpolyVec S.toMatrix S.toRhs).natDegree
        S.modulus y.mem (minpolyVec S.toMatrix S.toRhs) := by
  set dbase := CSR.dbase S.dim S.rows
  set f := minpolyVec S.toMatrix S.toRhs
  have hf_mon : f.Monic := minpolyVec_monic S.toMatrix S.toRhs
  have hd_le : f.natDegree ≤ S.dim := natDegree_minpolyVec_le S.toMatrix S.toRhs
  by_cases hd0 : f.natDegree = 0
  · have hf1 : minpolyVec S.toMatrix S.toRhs = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero hf_mon hd0
    wram_exec * [adaptivePostLoop, h1.trans hd0]
    wram_call (callVecZero (len := S.dim) (dstBase := dbase + 2 * S.dim)) with
      z1 ⟨hz1_z, hmod1, hfr1⟩
    wram_simp at hz1_z hmod1
    wram_exec *
    exact ⟨by mem_frame, by regs_frame, by simp [adaptiveKrylovStatus, hf1],
      fun i => by simpa [adaptiveKrylovVec, hf1, Polynomial.divX_one] using hz1_z i.val i.isLt,
      by struct_frame hF⟩
  · have hd_pos : 1 ≤ f.natDegree := by omega
    have h2n_eq : dbase + S.dim + S.dim = dbase + 2 * S.dim := by omega
    have h6n_eq : dbase + 2 * S.dim + S.dim + S.dim + S.dim + S.dim = dbase + 6 * S.dim := by omega
    have h7n1_eq : dbase + 6 * S.dim + S.dim + 1 = dbase + 7 * S.dim + 1 := by omega
    wram_exec * [adaptivePostLoop, h1.trans_ne hd0, h7n1_eq]
    wram_call (call11 (by decide : 7 ≤ 21) (revCopyCode_exec (d := f.natDegree)
      (srcBase := dbase + 6 * S.dim) (dstBase := dbase + 7 * S.dim + 1)
      (by fits) (by fits) (Or.inr (by omega)) hF
      (c11 11 (by wram_simp)) (c11 12 (by wram_simp)) (c11 13 (by wram_simp))))
      with z1 ⟨⟨h1_C, hmod1⟩, hfr1⟩
    wram_simp at h1_C hmod1
    wram_exec * [h7n1_eq]
    wram_call (hornerRevCode_exec S (v₀ := S.toRhs)
      (C := Cslib.LinearRecurringSeq.revPoly f.natDegree f) (by simp [hf_mon.leadingCoeff]))
      with z2 ⟨hz2_x, hmod2, -, h2_1, h2_2, h2_3, h2_4⟩
    · wram_simp at h2_1 h2_4 hmod2
      rw [revPoly_pred_revPoly hd_pos] at hz2_x
      have hF_z2 : HoldsPoly (dbase + 6 * S.dim) f.natDegree S.modulus z2.mem f := by
        struct_frame hF
      have hf0_val : z2.mem (dbase + 6 * S.dim) = (f.coeff 0).val := by
        simpa using hF_z2.coeff_mem 0 (Nat.zero_le _)
      by_cases hc0 : f.coeff 0 = 0
      · wram_exec * [h2n_eq, h6n_eq,
          show z2.mem (dbase + 6 * S.dim) = 0 by simpa [hc0] using hf0_val]
        exact ⟨by mem_frame, by regs_frame, by wram_simp [adaptiveKrylovStatus, hc0, f],
          by simpa [adaptiveKrylovVec, hc0, f] using hz2_x, by simpa using hF_z2⟩
      · wram_exec * [h2n_eq, h6n_eq, hf0_val, (ZMod.val_ne_zero _).mpr hc0]
        wram_call (scaleByNegInvCode_exec S hc0 hmod) with z4 ⟨h4_x, hmod4, hfr4⟩
        wram_simp at h4_x hmod4
        wram_exec *
        exact ⟨by mem_frame, by regs_frame, by wram_simp [adaptiveKrylovStatus, hc0, f],
          by simpa [adaptiveKrylovVec, hc0, f] using h4_x, by struct_frame hF_z2⟩
    · exact holdsCSR_frame hcsr (Block.le_of_mem_footprint (by omega)) hmod1
    · mem_frame [HoldsVec]

private theorem packAdaptiveOutput_exec {w status : ℕ} (S : SparseModPSystem)
    [Fact S.modulus.Prime] {xVec : Fin S.dim → ZMod S.modulus}
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32))
    {x : Data 32} (hcsr : HoldsCSR S x.mem)
    (hx : HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus x.mem xVec)
    (hF : HoldsPoly (CSR.dbase S.dim S.rows + 6 * S.dim)
      (minpolyVec S.toMatrix S.toRhs).natDegree S.modulus x.mem (minpolyVec S.toMatrix S.toRhs))
    (hst : x.regs rStatus = status)
    (hdeg : x.regs rDeg = (minpolyVec S.toMatrix S.toRhs).natDegree) :
    ∃ y, ExecWithin w packAdaptiveOutput x y
        (6 * S.dim + 6 * (minpolyVec S.toMatrix S.toRhs).natDegree + 48) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows + 7 * S.dim + 1)
        (S.dim + (minpolyVec S.toMatrix S.toRhs).natDegree + 4)).footprint x.mem y.mem ∧
      y.regs rStatus = status ∧ y.regs rDeg = (minpolyVec S.toMatrix S.toRhs).natDegree ∧
      y.regs rOut = CSR.dbase S.dim S.rows + 7 * S.dim + 1 ∧
      HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus y.mem xVec ∧
      HoldsPoly (CSR.dbase S.dim S.rows + 6 * S.dim) (minpolyVec S.toMatrix S.toRhs).natDegree
        S.modulus y.mem (minpolyVec S.toMatrix S.toRhs) ∧
      outputList y.mem (y.regs rOut) =
        status :: (minpolyVec S.toMatrix S.toRhs).natDegree ::
          ((List.finRange S.dim).map (fun i => (xVec i).val) ++
            (List.range ((minpolyVec S.toMatrix S.toRhs).natDegree + 1)).map
              (fun j => ((minpolyVec S.toMatrix S.toRhs).coeff j).val)) := by
  obtain ⟨-, -, -, -, hmem1, hmem_m, hdbase_eq, -, -, -, -⟩ :=
    csr_dbase_layout (w := w) S hcsr (by fits)
  set dbase := CSR.dbase S.dim S.rows
  set f := minpolyVec S.toMatrix S.toRhs
  set outBase := dbase + 7 * S.dim + 1
  have hd_le : f.natDegree ≤ S.dim := natDegree_minpolyVec_le S.toMatrix S.toRhs
  wram_exec * [packAdaptiveOutput, hmem1, hmem_m, hdbase_eq,
    show dbase + S.dim + S.dim = dbase + 2 * S.dim by omega,
    show dbase + 2 * S.dim + S.dim + S.dim + S.dim + S.dim = dbase + 6 * S.dim by omega,
    show dbase + 6 * S.dim + S.dim + 1 = outBase by omega,
    show outBase + 1 + 1 = outBase + 2 by omega,
    show outBase + 2 + 1 = outBase + 3 by omega]
  wram_call callVecCopy with z1 ⟨hcop1, hmod1, hfr1⟩
  wram_simp at hcop1 hmod1
  wram_exec *
  wram_call callVecCopy with y ⟨hcop2, hmod2, hfr2⟩
  wram_simp at hcop2 hmod2
  have hy_out : y.regs rOut = outBase := by regs_frame
  refine ⟨by wram_simp; omega, by mem_frame, by regs_frame, by regs_frame, hy_out,
    by mem_frame [HoldsVec], by struct_frame, ?_⟩
  rw [hy_out, outputList_eq_iff]
  refine ⟨by simp only [show y.mem outBase = S.dim + f.natDegree + 3 by mem_frame, f,
      List.length_cons, List.length_append, List.length_map, List.length_finRange,
      List.length_range]; omega,
    fun ⟨idx, hidx⟩ => ?_⟩
  dsimp only at hidx
  simp only [List.length_cons, List.length_append, List.length_map, List.length_finRange,
    List.length_range] at hidx
  match idx with
  | 0 => simpa [Block.read] using (show y.mem (outBase + 1) = status by mem_frame)
  | 1 => simpa [Block.read] using (show y.mem (outBase + 2) = f.natDegree by mem_frame)
  | k + 2 =>
    simp only [Block.read, Fin.getElem_fin, List.getElem_cons_succ, List.getElem_append,
      List.length_map, List.length_finRange]
    split_ifs with hkn
    · have := hcop1 k hkn
      have := hx ⟨k, hkn⟩
      simp only [List.getElem_map, List.getElem_finRange,
        show outBase + 1 + (k + 2) = outBase + 3 + k by omega]
      mem_frame
    · have := hcop2 (k - S.dim) (by omega)
      have := hF.coeff_mem (k - S.dim) (by omega)
      simp only [List.getElem_map, List.getElem_range,
        show outBase + 1 + (k + 2) = outBase + 3 + S.dim + (k - S.dim) by omega]
      mem_frame

private theorem adaptiveKrylovCore_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    (hcan : S.IsCanonical) (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32)) :
    ∃ y, ExecWithin w adaptiveKrylovCore (Data.init (encodeAdaptiveInput S)) y
      (adaptiveKrylovTime S.dim (CSR.m S.dim S.rows)
          (minpolyVec S.toMatrix S.toRhs).natDegree S.modulus -
        (6 * S.dim + 6 * (minpolyVec S.toMatrix S.toRhs).natDegree + 48)) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows) (10 * S.dim + 32)).footprint
        (Data.init (encodeAdaptiveInput S) : Data 32).mem y.mem ∧
      HoldsCSR S y.mem ∧
      y.regs rDeg = (minpolyVec S.toMatrix S.toRhs).natDegree ∧
      y.regs rStatus = adaptiveKrylovStatus S ∧
      HoldsVec (CSR.dbase S.dim S.rows + 2 * S.dim) S.dim S.modulus y.mem (adaptiveKrylovVec S) ∧
      HoldsPoly (CSR.dbase S.dim S.rows + 6 * S.dim) (minpolyVec S.toMatrix S.toRhs).natDegree
        S.modulus y.mem (minpolyVec S.toMatrix S.toRhs) := by
  have hcsr0 := holdsCSR_init_adaptive S hcan
  have hb0 := holdsVec_rhs_init_adaptive S hcan
  obtain ⟨-, -, -, -, hmem1, hmem_m, hdbase_eq, -, -, -, -⟩ :=
    csr_dbase_layout (w := w) S hcsr0 (by fits)
  set dbase := CSR.dbase S.dim S.rows
  set x₀ : Data 32 := Data.init (encodeAdaptiveInput S)
  set f := minpolyVec S.toMatrix S.toRhs
  by_cases hn0 : S.dim = 0
  · have hmv1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero (minpolyVec_monic _ _)
      (Nat.le_zero.mp (hn0 ▸ natDegree_minpolyVec_le S.toMatrix S.toRhs))
    wram_exec * [adaptiveKrylovCore, mem_two_init_adaptive S, hmem1, hn0,
      show x₀.mem 3 = CSR.m S.dim S.rows by simpa only [hn0, zero_add] using hmem_m,
      show CSR.m S.dim S.rows + CSR.m S.dim S.rows + 4 = dbase by simpa [hn0] using hdbase_eq]
    have hw : Modifies (Block.mk dbase (10 * S.dim + 32)).footprint x₀.mem
        (Function.update x₀.mem dbase 1) := by mem_frame
    exact ⟨by simp only [hmv1, Polynomial.natDegree_one, adaptiveKrylovTime, spmvTime]; omega,
      by simpa using hw,
      holdsCSR_frame hcsr0 (Block.le_of_mem_footprint le_rfl) (by simpa using hw),
      by simp [rDeg, hmv1], by simp [adaptiveKrylovStatus, show minpolyVec _ _ = 1 from hmv1],
      fun i => Fin.elim0 (hn0 ▸ i),
      ⟨le_rfl, fun j hj => by
        simpa [Nat.le_zero.mp (by simpa [hmv1] using hj), hn0, hmv1] using (ZMod.val_one _).symm⟩⟩
  · wram_exec * [adaptiveKrylovCore, mem_two_init_adaptive S, hmem1, hn0, hmem_m, hdbase_eq,
      show dbase + S.dim + S.dim = dbase + 2 * S.dim by omega,
      show dbase + 2 * S.dim + S.dim = dbase + 3 * S.dim by omega,
      show dbase + 3 * S.dim + S.dim = dbase + 4 * S.dim by omega,
      show dbase + 4 * S.dim + S.dim + S.dim = dbase + 6 * S.dim by omega]
    wram_call callVecCopy with z1 ⟨hcop1, hmod1, hfr1⟩
    wram_simp at hcop1 hmod1
    wram_exec *
    wram_call callFindNonzero with z2 ⟨h2_le, h2_z, h2_nz, h2_mem, hfr2⟩
    wram_simp at h2_z h2_nz h2_mem
    wram_exec *
    let Bunit : ℕ := 2 * S.dim * (13 * CSR.m S.dim S.rows + 10 * S.dim + 24) +
      13 * CSR.m S.dim S.rows + 101 * S.dim + 9 * Nat.log 2 S.modulus + 284
    let I (g : Polynomial (ZMod S.modulus)) (z : Data 32) : Prop :=
      g.Monic ∧ g ∣ f ∧
      HoldsVec (dbase + S.dim) S.dim S.modulus z.mem
        ((Polynomial.aeval S.toMatrix g).mulVec S.toRhs) ∧
      HoldsPoly (dbase + 6 * S.dim) g.natDegree S.modulus z.mem g ∧
      Modifies (Block.mk (dbase + S.dim) (9 * S.dim + 4)).footprint x₀.mem z.mem ∧
      AdaptiveState S g.natDegree z
    refine WP.of_loop_potential_state I (fun g => (f.natDegree - g.natDegree) * Bunit)
      ?_ (s := 1) ?_ ?_
    · rintro g z ⟨hg_mon, hg_dvd, hzy, hzF, hzm, hst⟩ hc
      have hi0_lt : z.regs 9 < S.dim := by simpa only [Cond.holds_lt, hst.regN] using hc
      obtain ⟨h, z', hh_mon, hh_pos, hgh_dvd, he, hmod_r, hy', hF', hrest⟩ :=
        adaptiveRound_exec S (i₀ := ⟨z.regs 9, hi0_lt⟩) hg_mon hg_dvd
          (fun h0 => hst.nonzero_at hi0_lt (by simpa [h0, dbase] using hzy ⟨z.regs 9, hi0_lt⟩))
          hmod hspace (holdsCSR_frame hcsr0 (Block.le_of_mem_footprint (by omega)) hzm)
          hzy hzF hst.regDeg hst.regMod hst.regN hst.regDbase hst.regY
          hst.regX hst.regV hst.regSeq rfl
      have := Polynomial.natDegree_mul hg_mon.ne_zero hh_mon.ne_zero
      have : (g * h).natDegree ≤ f.natDegree :=
        Polynomial.natDegree_le_of_dvd hgh_dvd (minpolyVec_monic _ _).ne_zero
      refine ⟨g * h, z', _, he, ⟨hg_mon.mul hh_mon, hgh_dvd, hy', hF', by mem_frame, hrest⟩, ?_⟩
      simp only [
        show f.natDegree - g.natDegree = h.natDegree + (f.natDegree - (g * h).natDegree) by omega,
        Bunit, Nat.add_mul, Nat.mul_add]
      omega
    · refine ⟨Polynomial.monic_one, one_dvd _, fun i => by
          simpa [h2_mem, hcop1 i.val i.isLt, Function.update_of_ne
            (show dbase + i.val ≠ dbase + 6 * S.dim by omega)] using hb0 i,
        ⟨by simp, fun j hj => by
          simpa [Nat.le_zero.mp (by simpa using hj), h2_mem, hmod1 (dbase + 6 * S.dim)
            (Block.notMem_footprint (by omega))] using (ZMod.val_one _).symm⟩,
        by mem_frame,
        ⟨by wram_simp * [Polynomial.natDegree_one], by regs_frame, by regs_frame,
          by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
          by wram_simp [h2_le], by simpa [h2_mem] using h2_z, by simpa [h2_mem] using h2_nz⟩⟩
    · rintro g z ⟨hg_mon, hg_dvd, hzy, hzF, hzm, h1, h2, h3, h4, -, h6, h7, -, h10, -, hzb, -⟩ hstop
      obtain rfl : g = f := Polynomial.eq_of_monic_of_associated hg_mon (minpolyVec_monic _ _)
        (associated_of_dvd_dvd hg_dvd <| (aeval_mulVec_eq_zero_iff S.toMatrix S.toRhs g).mp <|
          funext fun i => (ZMod.val_eq_zero _).mp <| hzy i ▸ hzb i.val
            (i.isLt.trans_le (not_lt.mp (by simpa only [Cond.holds_lt, h3] using hstop))))
      wram_call (adaptivePostLoop_exec S (Nat.pos_of_ne_zero hn0) hmod hspace
        (holdsCSR_frame hcsr0 (Block.le_of_mem_footprint (Nat.le_add_right _ _)) hzm))
        with y ⟨hmod_p, hy_deg, hy_st, hy_vec, hy_F⟩
      · have hmod_all : Modifies (Block.mk dbase (10 * S.dim + 32)).footprint x₀.mem y.mem := by
          mem_frame
        refine ⟨?_, hmod_all, holdsCSR_frame hcsr0 (Block.le_of_mem_footprint le_rfl) hmod_all,
          hy_deg, hy_st, hy_vec, hy_F⟩
        simpa only [Bunit, Polynomial.natDegree_one, Nat.sub_zero] using adaptive_time_arith
          (Nat.pos_of_ne_zero hn0) (natDegree_minpolyVec_le _ _) prime_one_le_log2
      · mem_frame [HoldsVec]

attribute [local wram_arith] adaptiveKrylovTime spmvTime

/-- **Unconditional Deterministic Coordinate-Adaptive Krylov Solver
(`O((d + 1) n (n + m) + (d + 1) log p)` Time, Zero Randomness).** Starts from standard
`Data.init (encodeAdaptiveInput S)` (all registers initially `0`, `mem 0 = input.length`) under
word-width bounds `Fits w (p^2 + p + 4)` and `Fits w (CSR.dbase n rows + 10 * n + 32)`, computes
`minpolyVec S.toMatrix S.toRhs` (with exact degree `y.regs rDeg` and canonical `< p` coefficients
and solution/kernel vector entries) across all prime characteristics `p ≥ 2` (including `p = 2`),
packs the length-prefixed output list `adaptiveKrylovOutput S` at `rOut`, and solves
every nonsingular sparse system (or returns a certified nonzero kernel vector when
`(minpolyVec).coeff 0 = 0`) within `adaptiveKrylovTime` instructions
(`O((n + 1) n (n + m) + (n + 1) log p)` worst-case at `d = n`). Initial and final memories agree
outside the `10 * n + 32` cells starting at `CSR.dbase`. This does not bound intermediate writes. -/
theorem adaptiveKrylovCode_exec {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    (hcan : S.IsCanonical) (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32)) :
    ∃ y, ExecWithin w adaptiveKrylovCode (Data.init (encodeAdaptiveInput S)) y
      (adaptiveKrylovTime S.dim (CSR.m S.dim S.rows)
        (minpolyVec S.toMatrix S.toRhs).natDegree S.modulus) ∧
      Modifies (Block.mk (CSR.dbase S.dim S.rows) (10 * S.dim + 32)).footprint
        (Data.init (encodeAdaptiveInput S) : Data 32).mem y.mem ∧
      y.regs rOut = CSR.dbase S.dim S.rows + 7 * S.dim + 1 ∧
      outputList y.mem (y.regs rOut) = adaptiveKrylovOutput S ∧
      y.regs rDeg = (minpolyVec S.toMatrix S.toRhs).natDegree ∧
      decodePoly S y = minpolyVec S.toMatrix S.toRhs ∧
      (∀ i : Fin S.dim, y.mem (CSR.dbase S.dim S.rows + 2 * S.dim + i.val) < S.modulus) ∧
      (∀ j ≤ (minpolyVec S.toMatrix S.toRhs).natDegree,
        y.mem (CSR.dbase S.dim S.rows + 6 * S.dim + j) < S.modulus) ∧
      ((minpolyVec S.toMatrix S.toRhs).coeff 0 ≠ 0 →
        y.regs rStatus = 1 ∧ S.toMatrix *ᵥ decodeVec S y = S.toRhs) ∧
      ((minpolyVec S.toMatrix S.toRhs).coeff 0 = 0 →
        y.regs rStatus = 2 ∧ decodeVec S y ≠ 0 ∧ S.toMatrix *ᵥ decodeVec S y = 0) := by
  obtain ⟨z, he1, hmod1, hcsr1, hdeg1, hst1, hx1, hF1⟩ :=
    adaptiveKrylovCore_exec S hcan hmod hspace
  obtain ⟨y, he2, hmod2, hy_st, hy_deg, hy_out, hy_x, hy_F, hy_list⟩ :=
    packAdaptiveOutput_exec S hspace hcsr1 hx1 hF1 hst1 hdeg1
  have hd_le := natDegree_minpolyVec_le S.toMatrix S.toRhs
  exact ⟨y, (he1.seq he2).mono (by wram_omega),
    by mem_frame, hy_out, hy_list, hy_deg, decodePoly_eq_of_holdsPoly hy_deg hy_F,
    fun i => hy_x i ▸ ZMod.val_lt _,
    fun j hj => hy_F.coeff_mem j hj ▸ ZMod.val_lt _,
    fun hc0 => ⟨by simpa [adaptiveKrylovStatus, hc0] using hy_st,
      by simpa [decodeVec_eq_of_holdsVec hy_x, adaptiveKrylovVec, hc0] using
        aeval_divX_sol S.toMatrix S.toRhs hc0⟩,
    fun hc0 => ⟨by simpa [adaptiveKrylovStatus, hc0] using hy_st,
      by simpa [decodeVec_eq_of_holdsVec hy_x, adaptiveKrylovVec, hc0] using
        (krylov_solvable_iff S.toMatrix S.toRhs).2 hc0⟩⟩

/-- **Compiled Coordinate-Adaptive Krylov Solver (`ExecutesList` from `State.init`).**
Halts within `adaptiveKrylovTime n m d p + 1 = O((d + 1) n (n + m) + (d + 1) log p)` instructions
(including the final `halt`) returning `adaptiveKrylovOutput S` as a length-prefixed list.
The vector entries and coefficients are below `p`. Status and degree are natural numbers. -/
theorem adaptiveKrylovProgram_executesList {w : ℕ} (S : SparseModPSystem) [Fact S.modulus.Prime]
    (hcan : S.IsCanonical) (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32)) :
    ∃ steps ≤ adaptiveKrylovTime S.dim (CSR.m S.dim S.rows)
        (minpolyVec S.toMatrix S.toRhs).natDegree S.modulus + 1,
      ExecutesList w adaptiveKrylovProgram (State.init (encodeAdaptiveInput S))
        (adaptiveKrylovOutput S) steps := by
  have hd_le := natDegree_minpolyVec_le S.toMatrix S.toRhs
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, -, hy_out, hy_list, -, -, -, -, -, -⟩ :=
    adaptiveKrylovCode_exec S hcan hmod hspace
  refine ⟨steps + 1, Nat.add_le_add_right hsteps 1, hy_list ▸ hexec.executesList rOut ?_⟩
  rw [hy_list, hy_out, adaptiveKrylovOutput_length]
  fits

/-- Fixed-program `Program.ComputesListInTime` certificate for unconditional deterministic
coordinate-adaptive Krylov solving (`O((d + 1) n (n + m) + (d + 1) log p)` time).
-/
theorem adaptiveKrylovProgram_computesListInTime :
    adaptiveKrylovProgram.ComputesListInTime
      (fun _ (inst : PrimeSparseSystem) => encodeAdaptiveInput inst.system)
      (fun inst _ =>
        haveI : Fact inst.system.modulus.Prime := ⟨inst.modulusPrime⟩
        adaptiveKrylovTime inst.system.dim (CSR.m inst.system.dim inst.system.rows)
          (minpolyVec inst.system.toMatrix inst.system.toRhs).natDegree inst.system.modulus + 1)
      (fun inst w =>
        inst.system.IsCanonical ∧
        Fits w (inst.system.modulus * inst.system.modulus + inst.system.modulus + 4) ∧
        Fits w (CSR.dbase inst.system.dim inst.system.rows + 10 * inst.system.dim + 32))
      (fun inst =>
        haveI : Fact inst.system.modulus.Prime := ⟨inst.modulusPrime⟩
        adaptiveKrylovOutput inst.system) := by
  rintro inst w ⟨hcan, hmod, hspace⟩ _
  have : Fact inst.system.modulus.Prime := ⟨inst.modulusPrime⟩
  obtain ⟨steps, hle, hex⟩ := adaptiveKrylovProgram_executesList inst.system hcan hmod hspace
  exact ⟨steps, hex, hle⟩

/-- `adaptiveKrylovProgram` does not read the machine word width (`width%`). -/
theorem not_readsWidth_adaptiveKrylovProgram : ¬ adaptiveKrylovProgram.ReadsWidth := by
  apply Code.not_readsWidth_program
  decide +kernel

/-- `adaptiveKrylovProgram` is deterministic (`rand`-free). -/
theorem isRandFree_adaptiveKrylovProgram : adaptiveKrylovProgram.IsRandFree := by
  rw [adaptiveKrylovProgram, Code.isRandFree_program]
  decide +kernel

end Cslib.Algorithms.WordRAM.SparseLinearAlgebra
