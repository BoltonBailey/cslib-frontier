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
import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.Notation -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Ring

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
  refine ⟨⟨fun hc0 => ?_, fun ⟨x, hx, hAx⟩ => ?_⟩, aeval_divX_kernel_of_coeff_zero A b⟩
  -- Forward direction: `f.coeff 0 ≠ 0` yields an explicit solution in `krylovSubspace A b`.
  · refine ⟨(-f.coeff 0)⁻¹ • (Polynomial.aeval A f.divX).mulVec b,
      Submodule.smul_mem _ _ ((mem_krylovSubspace_iff_exists_aeval A b _).mpr ⟨f.divX, rfl⟩),
      aeval_divX_sol A b hc0⟩
  -- Converse direction: a Krylov solution gives `f ∣ X * g - 1`, forcing `f.coeff 0 ≠ 0`.
  · obtain ⟨g, rfl⟩ := (mem_krylovSubspace_iff_exists_aeval A b x).mp hx
    obtain ⟨q, hq⟩ := (aeval_mulVec_eq_zero_iff A b (X * g - 1)).mp <| by
      rw [map_sub, map_mul, map_one, Polynomial.aeval_X, sub_mulVec, ← mulVec_mulVec, one_mulVec,
        hAx, sub_self]
    have hc := congr_arg (fun p : K[X] => p.coeff 0) hq
    simp only [Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero,
      zero_mul, AddMonoidAlgebra.coeff_one_zero, zero_sub] at hc
    intro hc0
    rw [hc0, zero_mul] at hc
    exact neg_ne_zero.mpr one_ne_zero hc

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
  have hd_le : d ≤ n := natDegree_minpolyVec_le A b
  by_cases hd0 : d = 0
  · refine ⟨0, fun g _ => ?_⟩
    have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf_mon hd0
    have hb0 : b = 0 := by
      have h0 : (Polynomial.aeval A f).mulVec b = 0 := aeval_minpolyVec_mulVec A b
      rwa [hf1, map_one, one_mulVec] at h0
    rw [hb0, mulVec_zero]
  · -- Phase 1: construct a linear functional picking out the `(d - 1)`-th Krylov basis vector.
    let v : Fin d → (Fin n → K) := fun j => (A ^ j.val) *ᵥ b
    have hli : LinearIndependent K v := linearIndependent_krylovIterates A b
    let S : Submodule K (Fin n → K) := Submodule.span K (Set.range v)
    let B : Module.Basis (Fin d) K S := Module.Basis.span hli
    let ψ : S →ₗ[K] K := B.constr K (fun j : Fin d => if j.val = d - 1 then (1 : K) else 0)
    obtain ⟨T, hcompl⟩ := Submodule.exists_isCompl S
    let φ : (Fin n → K) →ₗ[K] K := ψ.comp (S.projectionOnto T hcompl)
    let u : Fin n → K := fun i => φ (Pi.single i (1 : K))
    have hu_dot : ∀ w : Fin n → K, u ⬝ᵥ w = φ w := fun w => by
      have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : K) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hw]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, u]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hu_v : ∀ j : ℕ, j < d → u ⬝ᵥ ((A ^ j) *ᵥ b) = if j = d - 1 then 1 else 0 :=
      fun j hj => by
        rw [hu_dot]
        change ψ (S.projectionOnto T hcompl
          (⟨v ⟨j, hj⟩, Submodule.subset_span (Set.mem_range_self _)⟩ : S)) = _
        rw [Submodule.projectionOnto_apply_left hcompl, ← Module.Basis.span_apply hli,
          Module.Basis.constr_basis]
    -- Phase 2: show any polynomial annihilating the first `2 * n` shifted projections reduces to
    -- `0` modulo `f`.
    refine ⟨u, fun g hg => ?_⟩
    set r := g %ₘ f
    have hmod : (Polynomial.aeval A g).mulVec b = (Polynomial.aeval A r).mulVec b :=
      (aeval_modByMonic_mulVec_of_ann A b (aeval_minpolyVec_mulVec A b) g).symm
    rw [hmod]
    suffices hr0 : r = 0 by rw [hr0, map_zero, zero_mulVec]
    by_contra hr
    have hdeg_lt : r.natDegree < d := by
      have hlt := Polynomial.degree_modByMonic_lt g hf_mon
      rw [Polynomial.degree_eq_natDegree hr,
        Polynomial.degree_eq_natDegree hf_mon.ne_zero] at hlt
      exact WithBot.coe_lt_coe.mp hlt
    set e := r.natDegree
    set k := d - 1 - e
    have h0 := hg k (by omega)
    rw [annihilatesSeq_of_mul_vec, hmod, ← annihilatesSeq_of_mul_vec, Finset.sum_range_succ] at h0
    have hprefix : ∑ j ∈ Finset.range e, r.coeff j * (u ⬝ᵥ ((A ^ (k + j)) *ᵥ b)) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hj' := Finset.mem_range.mp hj
        rw [hu_v (k + j) (by omega)]
        simp [show k + j ≠ d - 1 by omega]
    rw [hprefix, zero_add, hu_v (k + e) (by omega)] at h0
    simp only [show k + e = d - 1 by omega, ↓reduceIte, mul_one] at h0
    exact Polynomial.leadingCoeff_ne_zero.mpr hr h0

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
  -- Phase 1: find a nonzero vector `w₁` orthogonal to every functional in `U`.
  let L : (Fin n → K) →ₗ[K] (U → K) :=
    { toFun := fun w u => u.val ⬝ᵥ w
      map_add' := fun w₁ w₂ => funext fun u => dotProduct_add u.val w₁ w₂
      map_smul' := fun c w => funext fun u => dotProduct_smul c u.val w }
  have hker : LinearMap.ker L ≠ ⊥ := fun hbot => by
    have hfin : Module.finrank K (U → K) < Module.finrank K (Fin n → K) := by simp [hU]
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    omega
  obtain ⟨w₁, hw₁_ker, hw₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hw₁_orth : ∀ u ∈ U, u ⬝ᵥ w₁ = 0 := fun u hu =>
    congr_fun (LinearMap.mem_ker.mp hw₁_ker) ⟨u, hu⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, w₁ i₀ ≠ 0 := Function.ne_iff.mp hw₁_ne
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin n, i₁ ≠ i₀ :=
    if h0 : i₀ = ⟨0, by omega⟩ then ⟨⟨1, by omega⟩, by simp [h0, Fin.ext_iff]⟩
    else ⟨⟨0, by omega⟩, Ne.symm h0⟩
  -- Phase 2: build the rank-1 unipotent matrix `A = I + w₁ vᵀ` with `v ⬝ᵥ w₁ = 0` and `v ⬝ᵥ b = 1`.
  let v : Fin n → K := Pi.single i₁ (1 : K) - Pi.single i₀ (w₁ i₁ / w₁ i₀)
  let b : Fin n → K := Pi.single i₁ (1 : K)
  let N : Matrix (Fin n) (Fin n) K := Matrix.vecMulVec w₁ v
  let A : Matrix (Fin n) (Fin n) K := 1 + N
  have hv_w₁ : v ⬝ᵥ w₁ = 0 := by
    simp [v, sub_dotProduct, single_dotProduct, div_mul_cancel₀ _ hi₀]
  have hv_b : v ⬝ᵥ b = 1 := by
    simp [v, b, dotProduct_single, hi₁]
  have hN2 : N * N = 0 := by
    ext i j
    simp only [N, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    have hfact : ∑ k : Fin n, w₁ i * v k * (w₁ k * v j) = w₁ i * (v ⬝ᵥ w₁) * v j := by
      simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hfact, hv_w₁, mul_zero, zero_mul]
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    ⟨⟨A, 1 - N,
      by
        simp only [A, mul_sub, add_mul, one_mul, mul_one, hN2]
        abel,
      by
        simp only [A, sub_mul, mul_add, one_mul, mul_one, hN2]
        abel⟩, rfl⟩
  have hApow : ∀ k : ℕ, A ^ k = 1 + (k : K) • N := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        A ^ (k + 1) = (1 + (k : K) • N) * (1 + N) := by rw [pow_succ, ih]
        _ = 1 + N + (k : K) • N + (k : K) • (N * N) := by
          simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc]
          abel
        _ = 1 + ((k + 1 : ℕ) : K) • N := by
          rw [hN2, smul_zero, add_zero, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
          abel
  have hNb : N *ᵥ b = w₁ := funext fun i => by
    simpa only [N, mulVec, dotProduct, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum,
      mul_one] using congr_arg (w₁ i * ·) hv_b
  have hAb : ∀ k : ℕ, (A ^ k) *ᵥ b = b + (k : K) • w₁ := fun k => by
    rw [hApow k, add_mulVec, one_mulVec, smul_mulVec, hNb]
  have hblind : ∀ u ∈ U, ∀ k : ℕ, u ⬝ᵥ ((A ^ k) *ᵥ b) = u ⬝ᵥ b := fun u hu k => by
    rw [hAb k, dotProduct_add, dotProduct_smul, hw₁_orth u hu, smul_zero, add_zero]
  -- Phase 3: bound the sparsity of `A` by `3 * n` and certify `(minpolyVec A b).natDegree = 2`.
  have hnnz : (Finset.univ.filter fun ij : Fin n × Fin n => A ij.fst ij.snd ≠ 0).card ≤ 3 * n := by
    let S (g : Fin n → Fin n) := Finset.univ.image fun i : Fin n => (i, g i)
    have hsub : (Finset.univ.filter fun ij : Fin n × Fin n => A ij.fst ij.snd ≠ 0) ⊆
        S id ∪ (S (fun _ => i₀) ∪ S (fun _ => i₁)) := by
      rintro ⟨i, j⟩ hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
      by_contra hnot
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, S, id,
        Prod.mk.injEq] at hnot
      push Not at hnot
      obtain ⟨hnot_diag, hnot_i0, hnot_i1⟩ := hnot
      have hne_diag : i ≠ j := hnot_diag i rfl
      have hne_i0 : j ≠ i₀ := (hnot_i0 i rfl).symm
      have hne_i1 : j ≠ i₁ := (hnot_i1 i rfl).symm
      exact hij (by simp [A, N, Matrix.vecMulVec_apply, v, hne_diag, hne_i0, hne_i1])
    have hcard (g : Fin n → Fin n) : (S g).card ≤ n := Finset.card_image_le.trans (by simp)
    have h1 := hcard id
    have h2 := hcard (fun _ => i₀)
    have h3 := hcard (fun _ => i₁)
    finset_card
  have hdeg2 : (minpolyVec A b).natDegree = 2 := by
    set f := minpolyVec A b
    have haeval_sub : Polynomial.aeval A (X - C 1 : K[X]) = N := by simp [A]
    have hann2 : (Polynomial.aeval A ((X - C 1 : K[X]) ^ 2)).mulVec b = 0 := by
      rw [map_pow, haeval_sub, sq, hN2, zero_mulVec]
    have hdeg_le : f.natDegree ≤ 2 := by
      simpa only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] using
        Polynomial.natDegree_le_of_dvd ((aeval_mulVec_eq_zero_iff A b _).mp hann2)
          (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero 1))
    have hf_monic : f.Monic := minpolyVec_monic A b
    have hf_ann : (Polynomial.aeval A f).mulVec b = 0 := aeval_minpolyVec_mulVec A b
    interval_cases hfd : f.natDegree
    · rw [Polynomial.eq_one_of_monic_natDegree_zero hf_monic hfd, map_one, one_mulVec] at hf_ann
      exact absurd (hf_ann ▸ (by simp [b] : b i₁ = 1)) zero_ne_one
    · have hlc : f.coeff 1 = 1 := hfd ▸ hf_monic.leadingCoeff
      have hf_eq : f = X + C (f.coeff 0) := by
        simpa [hlc] using
          Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le hfd.le)
      have hAb1 : A *ᵥ b = b + w₁ := by simpa using hAb 1
      have hbi0 : b i₀ = 0 := by simp [b, Ne.symm hi₁]
      rw [hf_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C, add_mulVec,
        Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, hAb1] at hf_ann
      have heval := congr_fun hf_ann i₀
      exact absurd (by simpa [hbi0] using heval) hi₀
    · rfl
  exact ⟨A, b, hdet, hnnz, hdeg2, hblind⟩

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
  constructor
  · intro i
    simp only [adaptiveKrylovOutput, List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp)]
    simp only [List.getElem_map, List.getElem_finRange]
    exact ZMod.val_lt _
  · intro j hj
    simp only [adaptiveKrylovOutput, List.getElem_cons_succ]
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_map, List.length_finRange, Nat.add_sub_cancel_left,
      List.getElem_map, List.getElem_range]
    exact ZMod.val_lt _

/-- The output word list `adaptiveKrylovOutput S` has exact length
`S.dim + (minpolyVec S.toMatrix S.toRhs).natDegree + 3`. -/
theorem adaptiveKrylovOutput_length (S : SparseModPSystem) [Fact S.modulus.Prime] :
    (adaptiveKrylovOutput S).length =
      S.dim + (minpolyVec S.toMatrix S.toRhs).natDegree + 3 := by
  simp [adaptiveKrylovOutput]
  omega

/-- Decoding the status word of `adaptiveKrylovOutput S` recovers `adaptiveKrylovStatus S`. -/
theorem decodeAdaptiveStatus_adaptiveKrylovOutput (S : SparseModPSystem)
    [Fact S.modulus.Prime] :
    decodeAdaptiveStatus (adaptiveKrylovOutput S) = adaptiveKrylovStatus S := by
  simp [decodeAdaptiveStatus, adaptiveKrylovOutput]

/-- Decoding the vector slice of `adaptiveKrylovOutput S` recovers `adaptiveKrylovVec S`. -/
theorem decodeAdaptiveVec_adaptiveKrylovOutput (S : SparseModPSystem)
    [Fact S.modulus.Prime] :
    decodeAdaptiveVec S (adaptiveKrylovOutput S) = adaptiveKrylovVec S := by
  funext i
  have hi : i.val < ((List.finRange S.dim).map fun j => (adaptiveKrylovVec S j).val).length := by
    simp
  simp only [decodeAdaptiveVec, adaptiveKrylovOutput, List.getD_eq_getElem?_getD,
    List.getElem?_cons_succ]
  rw [List.getElem?_append_left hi, List.getElem?_map,
    List.getElem?_eq_getElem (by simp : i.val < (List.finRange S.dim).length),
    List.getElem_finRange]
  simp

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
  set f := minpolyVec S.toMatrix S.toRhs
  have hlen : ((List.finRange S.dim).map fun i => (adaptiveKrylovVec S i).val).length = S.dim := by
    simp
  simp only [adaptiveKrylovOutput, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left,
    List.getElem?_map, List.getElem?_eq_getElem (by simp; omega), List.getElem_range]
  simp [f]

/-- Decoding the polynomial slice of `adaptiveKrylovOutput S` recovers
`minpolyVec S.toMatrix S.toRhs` exactly (degree and all coefficients). -/
theorem decodeAdaptivePoly_adaptiveKrylovOutput (S : SparseModPSystem) [Fact S.modulus.Prime] :
    decodeAdaptivePoly S (adaptiveKrylovOutput S) = minpolyVec S.toMatrix S.toRhs := by
  set f := minpolyVec S.toMatrix S.toRhs
  unfold decodeAdaptivePoly
  rw [decodeAdaptiveDeg_adaptiveKrylovOutput S]
  conv_rhs => rw [f.as_sum_range]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [adaptiveKrylovOutput_coeff S k hk_le]

/-- The decoded status word of `adaptiveKrylovOutput S` is always `1` (solved) or `2` (nonzero
kernel witness). -/
theorem decodeAdaptiveStatus_adaptiveKrylovOutput_cases (S : SparseModPSystem)
    [Fact S.modulus.Prime] :
    decodeAdaptiveStatus (adaptiveKrylovOutput S) = 1 ∨
      decodeAdaptiveStatus (adaptiveKrylovOutput S) = 2 := by
  rw [decodeAdaptiveStatus_adaptiveKrylovOutput]
  unfold adaptiveKrylovStatus
  split_ifs <;> simp

/-- `adaptiveKrylovOutput S` reports status `1` if and only if
`(minpolyVec S.toMatrix S.toRhs).coeff 0 ≠ 0`. -/
theorem decodeAdaptiveStatus_adaptiveKrylovOutput_eq_one_iff (S : SparseModPSystem)
    [Fact S.modulus.Prime] :
    decodeAdaptiveStatus (adaptiveKrylovOutput S) = 1 ↔
      (minpolyVec S.toMatrix S.toRhs).coeff 0 ≠ 0 := by
  rw [decodeAdaptiveStatus_adaptiveKrylovOutput]
  unfold adaptiveKrylovStatus
  split_ifs with h <;> simp [h]

/-- `adaptiveKrylovOutput S` reports status `2` if and only if
`(minpolyVec S.toMatrix S.toRhs).coeff 0 = 0`. -/
theorem decodeAdaptiveStatus_adaptiveKrylovOutput_eq_two_iff (S : SparseModPSystem)
    [Fact S.modulus.Prime] :
    decodeAdaptiveStatus (adaptiveKrylovOutput S) = 2 ↔
      (minpolyVec S.toMatrix S.toRhs).coeff 0 = 0 := by
  rw [decodeAdaptiveStatus_adaptiveKrylovOutput]
  unfold adaptiveKrylovStatus
  split_ifs with h <;> simp [h]

/-- Whenever `adaptiveKrylovOutput S` reports status `1`, its decoded vector solves
`S.toMatrix *ᵥ x = S.toRhs`. -/
theorem adaptiveKrylovOutput_sol_of_status_eq_one (S : SparseModPSystem)
    [Fact S.modulus.Prime]
    (h1 : decodeAdaptiveStatus (adaptiveKrylovOutput S) = 1) :
    S.toMatrix *ᵥ decodeAdaptiveVec S (adaptiveKrylovOutput S) = S.toRhs := by
  have hc0 : (minpolyVec S.toMatrix S.toRhs).coeff 0 ≠ 0 :=
    (decodeAdaptiveStatus_adaptiveKrylovOutput_eq_one_iff S).mp h1
  rw [decodeAdaptiveVec_adaptiveKrylovOutput]
  unfold adaptiveKrylovVec
  dsimp only
  simp only [hc0, ↓reduceIte]
  exact aeval_divX_sol S.toMatrix S.toRhs hc0

/-- Whenever `adaptiveKrylovOutput S` reports status `2`, its decoded vector is a nonzero kernel
witness of `S.toMatrix`. -/
theorem adaptiveKrylovOutput_kernel_of_status_eq_two (S : SparseModPSystem)
    [Fact S.modulus.Prime]
    (h2 : decodeAdaptiveStatus (adaptiveKrylovOutput S) = 2) :
    decodeAdaptiveVec S (adaptiveKrylovOutput S) ≠ 0 ∧
      S.toMatrix *ᵥ decodeAdaptiveVec S (adaptiveKrylovOutput S) = 0 := by
  have hc0 : (minpolyVec S.toMatrix S.toRhs).coeff 0 = 0 :=
    (decodeAdaptiveStatus_adaptiveKrylovOutput_eq_two_iff S).mp h2
  rw [decodeAdaptiveVec_adaptiveKrylovOutput]
  unfold adaptiveKrylovVec
  dsimp only
  simp only [hc0, ↓reduceIte]
  exact (krylov_solvable_iff S.toMatrix S.toRhs).2 hc0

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
  refine Nat.le_sub_of_add_le (le_trans (show _ ≤
      d * (2 * n * (13 * m + 10 * n + 24) + 13 * m + 101 * n + 9 * lg + 284) +
        (d - 1) * (13 * m + 21 * n + 27) + 14 * d + 32 * n + 9 * lg + 180 by omega) ?_)
  cases d with
  | zero =>
    simp only [Nat.zero_sub, zero_mul, Nat.max_eq_left (by decide : 0 ≤ 1)]
    have h2n : 0 ≤ 2 * n * (19 * m + 14 * n + 12) := Nat.zero_le _
    omega
  | succ d' =>
    have hmax : max 1 (d' + 1) = d' + 1 := by omega
    have hsub : d' + 1 - 1 = d' := Nat.add_sub_cancel d' 1
    rw [hmax, hsub]
    have hrhs : (3 * (d' + 1) + 2) * n * (19 * m + 14 * n + 12) + 64 * n * (d' + 1) +
        24 * n ^ 2 + (d' + 1 + 1) * (18 * lg + 29) + 96 * n + 380 =
        (57 * d' * n + 95 * n) * m + 42 * d' * n ^ 2 + 94 * n ^ 2 + 100 * d' * n +
        220 * n + 29 * d' + (18 * d' + 36) * lg + 438 := by ring
    have hlhs : (d' + 1) * (2 * n * (13 * m + 10 * n + 24) + 13 * m + 101 * n + 9 * lg + 284) +
        d' * (13 * m + 21 * n + 27) + 14 * (d' + 1) + 32 * n + 9 * lg + 180 =
        (26 * d' * n + 26 * n + 26 * d' + 13) * m + 20 * d' * n ^ 2 + 20 * n ^ 2 +
        170 * d' * n + 181 * n + 325 * d' + (9 * d' + 18) * lg + 478 := by ring
    rw [hrhs, hlhs]
    have hm1 : (26 * d' * n + 26 * n + 26 * d' + 13) * m ≤ (57 * d' * n + 95 * n) * m := by
      refine Nat.mul_le_mul_right m ?_
      have hd_dn : 26 * d' ≤ 26 * (d' * n) := Nat.mul_le_mul_left 26 (Nat.le_mul_of_pos_right d' hn)
      have ha1 : 26 * d' * n = 26 * (d' * n) := Nat.mul_assoc ..
      have ha2 : 57 * d' * n = 57 * (d' * n) := Nat.mul_assoc ..
      omega
    have hlg_ge : 9 * d' + 18 ≤ (9 * d' + 18) * lg := Nat.le_mul_of_pos_right _ hlg
    have hlg_sp : (18 * d' + 36) * lg = (9 * d' + 18) * lg + (9 * d' + 18) * lg := by ring
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd
    have hpoly : 20 * d' * n ^ 2 + 20 * n ^ 2 + 170 * d' * n + 181 * n + 325 * d' + 478 ≤
        42 * d' * n ^ 2 + 94 * n ^ 2 + 100 * d' * n + 220 * n + 29 * d' +
          (9 * d' + 18) + 438 := by
      subst hk
      rcases d' with _ | _ | d''
      · exact Nat.le_of_add_right_le (le_of_eq (show _ + (74 * k ^ 2 + 187 * k + 91) = _ by ring))
      · exact Nat.le_of_add_right_le (le_of_eq (show _ + (96 * k ^ 2 + 353 * k + 13) = _ by ring))
      · exact Nat.le_of_add_right_le (le_of_eq (show _ +
          (22 * d'' ^ 3 + 180 * d'' ^ 2 + 308 * d'' + 163 +
            (22 * d'' + 118) * k ^ 2 + (44 * d'' ^ 2 + 298 * d'' + 607) * k) = _ by ring))
    omega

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
        S.modulus y.mem (minpolyVec S.toMatrix S.toRhs) ∧
      decodePoly S y = minpolyVec S.toMatrix S.toRhs ∧
      ((minpolyVec S.toMatrix S.toRhs).coeff 0 ≠ 0 →
        y.regs rStatus = 1 ∧ S.toMatrix *ᵥ decodeVec S y = S.toRhs) ∧
      ((minpolyVec S.toMatrix S.toRhs).coeff 0 = 0 →
        y.regs rStatus = 2 ∧ decodeVec S y ≠ 0 ∧ S.toMatrix *ᵥ decodeVec S y = 0) := by
  set dbase := CSR.dbase S.dim S.rows
  set f := minpolyVec S.toMatrix S.toRhs
  let Fpost := (Block.mk (dbase + 2 * S.dim) (2 * S.dim)).footprint ∪
    (Block.mk (dbase + 7 * S.dim + 1) (S.dim + 1)).footprint
  have hf_mon : f.Monic := minpolyVec_monic S.toMatrix S.toRhs
  have hd_le : f.natDegree ≤ S.dim := natDegree_minpolyVec_le S.toMatrix S.toRhs
  by_cases hd0 : f.natDegree = 0
  -- Case 1: `f = 1` (`b = 0`) — zero the solution buffer and return `status = 1`.
  · have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf_mon hd0
    have hb0 : S.toRhs = 0 := by
      simpa only [show minpolyVec S.toMatrix S.toRhs = 1 from hf1, map_one, one_mulVec] using
        aeval_minpolyVec_mulVec S.toMatrix S.toRhs
    wram_exec * [adaptivePostLoop, h1.trans hd0]
    wram_call (callVecZero (len := S.dim) (dstBase := dbase + 2 * S.dim) (hmod.of_le (by omega))
      (hspace.of_le (by omega)) (by wram_simp) (by wram_simp)) with z1 ⟨hz1_z, hmod1, hfr1⟩
    wram_simp at hz1_z hmod1
    wram_exec *
    have hF1 := holdsPoly_frame hF (Block.disj_left (by omega)) hmod1
    have hx0 : HoldsVec (dbase + 2 * S.dim) S.dim S.modulus z1.mem 0 :=
      fun i => by simpa using hz1_z i.val i.isLt
    exact ⟨by simpa using Modifies.mono (Finset.subset_union_left.trans'
        (Block.footprint_subset le_rfl (by omega))) hmod1,
      by regs_frame,
      by simp [adaptiveKrylovStatus, show minpolyVec S.toMatrix S.toRhs = 1 from hf1],
      by simpa [adaptiveKrylovVec, show minpolyVec S.toMatrix S.toRhs = 1 from hf1,
        Polynomial.divX_one] using hx0, by simpa using hF1,
      decodePoly_eq_of_holdsPoly (by regs_frame) (by simpa using hF1),
      fun _ => ⟨by wram_simp, by
        rw [decodeVec_set, decodeVec_eq_of_holdsVec hx0, mulVec_zero, hb0]⟩,
      fun hc0 => by simp [hf1] at hc0⟩
  -- Case 2: `1 ≤ f.natDegree` — reverse `f`, evaluate `(aeval A f.divX) *ᵥ b`, and branch on
  -- `f.coeff 0`.
  · have hd_pos : 1 ≤ f.natDegree := by omega
    obtain ⟨hf_1n, hf_2n, -, -, -, -, hf_7n, hf_7n1, -, -, -, -, h2n_eq, -, -, -, h7n1_eq, -, -⟩ :=
      layout_fits_10n dbase S.dim (hspace.of_le (by omega))
    obtain ⟨hf_3n, hf_4n, hf_5n, hf_6n, h6n_eq⟩ :=
      layout_fits_6n_chain dbase S.dim (hspace.of_le (by omega))
    have h1_ne : x.regs 1 ≠ 0 := by
      rw [h1]
      exact hd0
    wram_exec * [adaptivePostLoop, h1_ne, h7n1_eq]
    wram_call (call11 (by decide : 7 ≤ 21) (revCopyCode_exec (d := f.natDegree)
      (srcBase := dbase + 6 * S.dim) (dstBase := dbase + 7 * S.dim + 1)
      (hspace.of_le (by omega)) (hspace.of_le (by omega)) (Or.inr (by omega)) hF
      (c11 11 (by wram_simp)) (c11 12 (by wram_simp)) (c11 13 (by wram_simp))))
      with z1 ⟨⟨h1_C, hmod1⟩, hfr1⟩
    wram_simp at h1_C hmod1
    have hF_z1 := holdsPoly_frame hF (Block.disj_right (by omega)) hmod1
    wram_exec * [h7n1_eq]
    wram_call (hornerRevCode_exec S (inBase := dbase) (outBase := dbase + 2 * S.dim)
      (tmpBase := dbase + 3 * S.dim) (cBase := dbase + 7 * S.dim + 1) (K := f.natDegree - 1)
      (by simp [hf_mon.leadingCoeff]) hmod
      (hspace.of_le (by omega)) (hspace.of_le (by omega)) (hspace.of_le (by omega))
      (hspace.of_le (by omega)) (by omega) (by omega)
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (holdsCSR_frame hcsr (Block.le_of_mem_footprint (by omega)) hmod1)
      (holdsVec_frame hb (Block.disj_right (by omega)) hmod1) (fun j hj => h1_C j (by omega))
      (by regs_frame) (by regs_frame) (by regs_frame) (by wram_simp) (by wram_simp)
      (by wram_simp) (by wram_simp)) with z2 ⟨hz2_x, hmod2, -, h2_1, h2_2, h2_3, h2_4⟩
    wram_simp at h2_1 h2_4 hmod2
    rw [revPoly_pred_revPoly hd_pos] at hz2_x
    have hmod2_b := Modifies.of_union_block_subset (b := dbase + 2 * S.dim) (l := 2 * S.dim)
      le_rfl (by omega) (by omega) (by omega) hmod2
    have hF_z2 := holdsPoly_frame hF_z1 (Block.disj_left (by omega)) hmod2_b
    have hmod_12 : Modifies Fpost x.mem z2.mem :=
      Modifies.trans_self (Modifies.mono (Finset.subset_union_right.trans'
        (Block.footprint_subset le_rfl (by omega))) hmod1)
        (Modifies.mono Finset.subset_union_left hmod2_b)
    have hf0_val : z2.mem (dbase + 6 * S.dim) = (f.coeff 0).val := by
      simpa using hF_z2.coeff_mem 0 (Nat.zero_le _)
    by_cases hc0 : f.coeff 0 = 0
    · wram_exec * [h2n_eq, h6n_eq, show z2.mem (dbase + 6 * S.dim) = 0 by simpa [hc0] using hf0_val]
      refine ⟨by simpa using hmod_12, by regs_frame,
        by wram_simp [adaptiveKrylovStatus, hc0, f],
        by simpa [adaptiveKrylovVec, hc0, f] using hz2_x, by simpa using hF_z2,
        decodePoly_eq_of_holdsPoly (by regs_frame) (by simpa using hF_z2),
        fun hne => absurd hc0 hne, fun _ => ?_⟩
      obtain ⟨hz_ne, hAz⟩ := (krylov_solvable_iff S.toMatrix S.toRhs).2 hc0
      exact ⟨by wram_simp, decodeVec_eq_of_holdsVec hz2_x ▸ hz_ne,
        decodeVec_eq_of_holdsVec hz2_x ▸ hAz⟩
    · wram_exec * [h2n_eq, h6n_eq, hf0_val, (ZMod.val_ne_zero _).mpr hc0]
      wram_call (scaleByNegInvCode_exec S hc0 hmod (hspace.of_le (by omega)) hz2_x
        (by wram_simp [h2_2]) (by wram_simp [h2_3]) (by wram_simp; rfl) (by wram_simp [hf0_val]))
        with z4 ⟨h4_x, hmod4, hfr4⟩
      wram_simp at h4_x hmod4
      have hF_z4 := holdsPoly_frame hF_z2 (Block.disj_left (by omega)) hmod4
      wram_exec *
      refine ⟨by simpa using Modifies.trans_self hmod_12 (Modifies.mono
          (Finset.subset_union_left.trans' (Block.footprint_subset le_rfl (by omega))) hmod4),
        by regs_frame, by wram_simp [adaptiveKrylovStatus, hc0, f],
        by simpa [adaptiveKrylovVec, hc0, f] using h4_x, by simpa using hF_z4,
        decodePoly_eq_of_holdsPoly (by regs_frame) (by simpa using hF_z4),
        fun _ => ⟨by wram_simp, ?_⟩, fun h0 => absurd h0 hc0⟩
      rw [decodeVec_set, decodeVec_eq_of_holdsVec h4_x]
      exact aeval_divX_sol S.toMatrix S.toRhs hc0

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
  obtain ⟨hfit_1, -, hfit_3, hfit_4, hmem1, hmem_m, hdbase_eq, hfit_n3, hfit_2m, hfit_2mn,
    hfit_db⟩ := csr_dbase_layout S hcsr (hspace.of_le (by omega))
  set dbase := CSR.dbase S.dim S.rows
  set f := minpolyVec S.toMatrix S.toRhs
  set outBase := dbase + 7 * S.dim + 1
  have hd_le : f.natDegree ≤ S.dim := natDegree_minpolyVec_le S.toMatrix S.toRhs
  obtain ⟨hf_1n, hf_2n, -, -, -, -, hf_7n, hf_7n1, -, -, -, -, h2n_eq, -, -, -, h7n1_eq, -, -⟩ :=
    layout_fits_10n dbase S.dim (hspace.of_le (by omega))
  obtain ⟨hfit_6n_3, hfit_6n_4, hfit_6n_5, hfit_6n_6, h6n_chain⟩ :=
    layout_fits_6n_chain dbase S.dim (hspace.of_le (by omega))
  -- Phase 1: write `[len, status, deg]` header and copy solution vector and polynomial coeffs.
  wram_exec * [packAdaptiveOutput, hmem1, hmem_m, hdbase_eq, h2n_eq, h6n_chain, h7n1_eq,
    show dbase + 7 * S.dim + 1 = outBase from rfl, show outBase + 1 + 1 = outBase + 2 by omega,
    show outBase + 2 + 1 = outBase + 3 by omega]
  set m0 := Function.update x.mem outBase (S.dim + f.natDegree + 3)
  set m1 := Function.update m0 (outBase + 1) status
  set m2 := Function.update m1 (outBase + 2) f.natDegree
  have hw012 : Modifies (Block.mk outBase (S.dim + f.natDegree + 4)).footprint x.mem m2 :=
    Modifies.trans_self (Modifies.trans_self (Modifies.write_of_owns ⟨by omega, by omega⟩ _)
      (Modifies.write_of_owns ⟨by omega, by omega⟩ _))
      (Modifies.write_of_owns ⟨by omega, by omega⟩ _)
  wram_call (callVecCopy (len := S.dim) (srcBase := dbase + 2 * S.dim) (dstBase := outBase + 3)
    hfit_1 (hspace.of_le (by omega)) (hspace.of_le (by dsimp only [outBase]; omega))
    (Or.inr (by dsimp only [outBase]; omega)) (by wram_simp) (by wram_simp) (by wram_simp))
    with z1 ⟨hcop1, hmod1, hfr1⟩
  wram_simp at hcop1 hmod1
  wram_exec *
  wram_call (callVecCopy (len := f.natDegree + 1) (srcBase := dbase + 6 * S.dim)
    (dstBase := outBase + 3 + S.dim) hfit_1 (hspace.of_le (by omega))
    (hspace.of_le (by dsimp only [outBase]; omega)) (Or.inr (by dsimp only [outBase]; omega))
    (by wram_simp) (by wram_simp) (by wram_simp)) with y ⟨hcop2, hmod2, hfr2⟩
  wram_simp at hcop2 hmod2
  have hmod01 : Modifies (Block.mk outBase (S.dim + f.natDegree + 4)).footprint x.mem z1.mem :=
    Modifies.trans_self hw012 (Modifies.of_block_subset (by omega) (by omega) hmod1)
  have hmod_all : Modifies (Block.mk outBase (S.dim + f.natDegree + 4)).footprint x.mem y.mem :=
    Modifies.trans_self hmod01 (Modifies.of_block_subset (by omega) (by omega) hmod2)
  have hy_out : y.regs rOut = outBase := by regs_frame
  -- Phase 2: certify the packed `outputList` word-by-word.
  refine ⟨by wram_simp; omega, hmod_all, by regs_frame, by regs_frame, hy_out,
    holdsVec_frame hx (Block.disj_right (by dsimp only [outBase]; omega)) hmod_all,
    holdsPoly_frame hF (Block.disj_right (by dsimp only [outBase]; omega)) hmod_all, ?_⟩
  rw [hy_out, outputList_eq_iff]
  refine ⟨?_, fun ⟨idx, hidx⟩ => ?_⟩
  · rw [hmod2 _ (Block.notMem_footprint (by omega)), hmod1 _ (Block.notMem_footprint (by omega)),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
    simp only [List.length_cons, List.length_append, List.length_map,
      List.length_finRange, List.length_range]
    dsimp only [f]
    omega
  · cases idx with
    | zero =>
      dsimp only [Block.read]
      rw [hmod2 _ (Block.notMem_footprint (by omega)), hmod1 _ (Block.notMem_footprint (by omega)),
        Nat.add_zero, Function.update_of_ne (by omega), Function.update_self]
      rfl
    | succ i1 =>
      cases i1 with
      | zero =>
        dsimp only [Block.read]
        rw [hmod2 _ (Block.notMem_footprint (by omega)),
          hmod1 _ (Block.notMem_footprint (by omega)),
          Nat.add_assoc outBase 1 1, Function.update_self]
        rfl
      | succ k =>
        have hk_lt : k < S.dim + (f.natDegree + 1) := by
          simp only [List.length_cons, List.length_append, List.length_map,
            List.length_finRange, List.length_range] at hidx
          omega
        dsimp only [Block.read]
        change y.mem (outBase + 1 + (k + 2)) =
          ((List.finRange S.dim).map (fun i => (xVec i).val) ++
            (List.range (f.natDegree + 1)).map (fun j => (f.coeff j).val))[k]'(by simp; omega)
        by_cases hkn : k < S.dim
        · rw [List.getElem_append_left (by simp [hkn])]
          simp only [List.getElem_map, List.getElem_finRange]
          have haddr : outBase + 1 + (k + 2) = outBase + 3 + k := by omega
          rw [haddr, hmod2 _ (Block.notMem_footprint (by omega)), hcop1 k hkn]
          wram_simp
          exact hx ⟨k, hkn⟩
        · have hj : k - S.dim < f.natDegree + 1 := by omega
          rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_range]
          have haddr : outBase + 1 + (k + 2) = outBase + 3 + S.dim + (k - S.dim) := by omega
          rw [haddr, hcop2 (k - S.dim) hj,
            hmod01 _ (Block.notMem_footprint (by dsimp only [outBase]; omega)),
            hF.coeff_mem (k - S.dim) (Nat.lt_succ_iff.mp hj)]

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
        S.modulus y.mem (minpolyVec S.toMatrix S.toRhs) ∧
      decodePoly S y = minpolyVec S.toMatrix S.toRhs ∧
      ((minpolyVec S.toMatrix S.toRhs).coeff 0 ≠ 0 →
        y.regs rStatus = 1 ∧ S.toMatrix *ᵥ decodeVec S y = S.toRhs) ∧
      ((minpolyVec S.toMatrix S.toRhs).coeff 0 = 0 →
        y.regs rStatus = 2 ∧ decodeVec S y ≠ 0 ∧ S.toMatrix *ᵥ decodeVec S y = 0) := by
  have hcsr0 := holdsCSR_init_adaptive S hcan
  have hb0 := holdsVec_rhs_init_adaptive S hcan
  obtain ⟨hfit_1, hfit_2, hfit_3, hfit_4, hmem1, hmem_m, hdbase_eq, hf_n3, hf_2m, hf_2mn,
    hf_db⟩ := csr_dbase_layout S hcsr0 (hspace.of_le (by omega))
  set dbase := CSR.dbase S.dim S.rows
  set x₀ : Data 32 := Data.init (encodeAdaptiveInput S)
  set f := minpolyVec S.toMatrix S.toRhs
  by_cases hn0 : S.dim = 0
  -- Trivial `n = 0` case: `f = 1`, store `F[0] = 1` and return `status = 1`.
  · have hmv1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero (minpolyVec_monic _ _)
      (Nat.le_zero.mp (hn0 ▸ natDegree_minpolyVec_le S.toMatrix S.toRhs))
    wram_exec * [adaptiveKrylovCore, mem_two_init_adaptive S, hmem1, hn0,
      show x₀.mem 3 = CSR.m S.dim S.rows by simpa only [hn0, zero_add] using hmem_m,
      show CSR.m S.dim S.rows + CSR.m S.dim S.rows + 4 = dbase by simpa [hn0] using hdbase_eq]
    have hw : Modifies (Block.mk dbase (10 * S.dim + 32)).footprint x₀.mem
        (Function.update x₀.mem dbase 1) := Modifies.write_of_owns ⟨by omega, by omega⟩ _
    have hF0 : HoldsPoly (dbase + 6 * S.dim) f.natDegree S.modulus (Function.update x₀.mem dbase 1)
        f := ⟨le_rfl, fun j hj => by
      simpa [Nat.le_zero.mp (by simpa [hmv1] using hj), hn0, hmv1] using (ZMod.val_one _).symm⟩
    exact ⟨by simp only [hmv1, Polynomial.natDegree_one, adaptiveKrylovTime, spmvTime]; omega,
      by simpa, holdsCSR_frame hcsr0 (Block.le_of_mem_footprint le_rfl) (by simpa),
      by simp [rDeg, hmv1], by simp [adaptiveKrylovStatus, show minpolyVec _ _ = 1 from hmv1],
      fun i => Fin.elim0 (hn0 ▸ i), by simpa using hF0, decodePoly_eq_of_holdsPoly
        (by simp [rDeg, hmv1]) (by simpa using hF0),
      fun _ => ⟨by wram_simp, funext fun i => Fin.elim0 (hn0 ▸ i)⟩, fun h => by simp [hmv1] at h⟩
  -- Phase 1: initialize `F = 1`, `y = b`, and find the first nonzero entry `i₀` of `y`.
  · obtain ⟨hf_1n, hf_2n, hf_3n, hf_4n, hf_5n, hf_6n, -, -, -, -, -, -, h2n_eq, h3n_eq, h4n_eq,
      h6n_eq, -, -, -⟩ := layout_fits_10n dbase S.dim (hspace.of_le (by omega))
    wram_exec * [adaptiveKrylovCore, mem_two_init_adaptive S, hmem1, hn0, hmem_m, hdbase_eq,
      h2n_eq, h3n_eq, h4n_eq, h6n_eq]
    wram_call (callVecCopy (len := S.dim) (srcBase := dbase) (dstBase := dbase + S.dim) hfit_1 hf_1n
      (hspace.of_le (by omega)) (Or.inr (by omega)) (by wram_simp) (by wram_simp) (by wram_simp))
      with z1 ⟨hcop1, hmod1, hfr1⟩
    wram_simp at hcop1 hmod1
    wram_exec *
    wram_call (callFindNonzero (n := S.dim) (aBase := dbase + S.dim) hfit_1 (hspace.of_le
      (by omega)) (by wram_simp) (by wram_simp)) with z2 ⟨h2_le, h2_z, h2_nz, h2_mem, hfr2⟩
    wram_simp at h2_z h2_nz h2_mem
    wram_exec *
    -- Phase 2: run the coordinate-adaptive factor-accumulation loop under potential
    -- `(deg f - deg g) * Bunit`.
    let Bunit : ℕ := 2 * S.dim * (13 * CSR.m S.dim S.rows + 10 * S.dim + 24) +
      13 * CSR.m S.dim S.rows + 101 * S.dim + 9 * Nat.log 2 S.modulus + 284
    let I (g : Polynomial (ZMod S.modulus)) (z : Data 32) : Prop :=
      g.Monic ∧ g ∣ f ∧ HoldsCSR S z.mem ∧ HoldsVec dbase S.dim S.modulus z.mem S.toRhs ∧
      HoldsVec (dbase + S.dim) S.dim S.modulus z.mem
        ((Polynomial.aeval S.toMatrix g).mulVec S.toRhs) ∧
      HoldsPoly (dbase + 6 * S.dim) g.natDegree S.modulus z.mem g ∧
      Modifies (Block.mk (dbase + S.dim) (9 * S.dim + 4)).footprint x₀.mem z.mem ∧
      AdaptiveState S g.natDegree z
    refine WP.of_loop_potential_state I (fun g => (f.natDegree - g.natDegree) * Bunit)
      ?_ (s := 1) ?_ ?_
    · rintro g z ⟨hg_mon, hg_dvd, hzcsr, hzb, hzy, hzF, hzm, hst⟩ hc
      have hr3 := hst.regN
      have hi0_lt : z.regs 9 < S.dim := by simpa only [Cond.holds_lt, hr3] using hc
      obtain ⟨h, z', hh_mon, hh_pos, hgh_dvd, he, hmod_r, hy', hF', hrest⟩ :=
        adaptiveRound_exec S (i₀ := ⟨z.regs 9, hi0_lt⟩) hg_mon hg_dvd
          (fun h0 => hst.nonzero_at hi0_lt (by simpa [h0, dbase] using hzy ⟨z.regs 9, hi0_lt⟩))
          hmod hspace hzcsr hzy hzF hst.regDeg hst.regMod hst.regN hst.regDbase hst.regY
          hst.regX hst.regV hst.regSeq rfl
      have := Polynomial.natDegree_mul hg_mon.ne_zero hh_mon.ne_zero
      have : (g * h).natDegree ≤ f.natDegree :=
        Polynomial.natDegree_le_of_dvd hgh_dvd (minpolyVec_monic _ _).ne_zero
      refine ⟨g * h, z', _, he, ⟨hg_mon.mul hh_mon, hgh_dvd,
        holdsCSR_frame hzcsr (Block.le_of_mem_footprint (by omega)) hmod_r,
        holdsVec_frame hzb (Block.disj_right (by omega)) hmod_r,
        hy', hF', Modifies.trans_self hzm hmod_r, hrest⟩, ?_⟩
      have hdeg_diff : f.natDegree - g.natDegree =
          h.natDegree + (f.natDegree - (g * h).natDegree) := by omega
      rw [hdeg_diff, Nat.add_mul]
      exact Nat.add_le_add_right (by simp only [Bunit, Nat.mul_add]; omega) _
    · have hm0 : Modifies (Block.mk (dbase + S.dim) (9 * S.dim + 4)).footprint x₀.mem z2.mem :=
        h2_mem.symm ▸ Modifies.trans_self (Modifies.write_of_owns ⟨by omega, by omega⟩ _)
          (Modifies.of_block_subset le_rfl (by omega) hmod1)
      refine ⟨Polynomial.monic_one, one_dvd _,
        holdsCSR_frame hcsr0 (Block.le_of_mem_footprint (by omega)) hm0,
        holdsVec_frame hb0 (Block.disj_right (by omega)) hm0, fun i => by
          simpa [h2_mem, hcop1 i.val i.isLt, Function.update_of_ne
            (show dbase + i.val ≠ dbase + 6 * S.dim by omega)] using hb0 i,
        ⟨by simp, fun j hj => by
          simpa [Nat.le_zero.mp (by simpa using hj), h2_mem, hmod1 (dbase + 6 * S.dim)
            (Block.notMem_footprint (by omega))] using (ZMod.val_one _).symm⟩,
        by simpa using hm0,
        ⟨by wram_simp * [Polynomial.natDegree_one], by regs_frame, by regs_frame,
          by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
          by wram_simp [h2_le], by simpa [h2_mem] using h2_z, by simpa [h2_mem] using h2_nz⟩⟩
    -- Phase 3: on loop exit `g = f`; run `adaptivePostLoop` to compute the solution or kernel
    -- vector.
    · rintro g z ⟨hg_mon, hg_dvd, hzcsr, hzb, hzy, hzF, hzm, hst⟩ hstop
      have hr3 := hst.regN
      obtain rfl : g = f := Polynomial.eq_of_monic_of_associated hg_mon (minpolyVec_monic _ _)
        (associated_of_dvd_dvd hg_dvd <| (aeval_mulVec_eq_zero_iff S.toMatrix S.toRhs g).mp <|
          funext fun i => (ZMod.val_eq_zero _).mp <| hzy i ▸ hst.zero_before i.val
            (i.isLt.trans_le (not_lt.mp (by simpa only [Cond.holds_lt, hr3] using hstop))))
      wram_call (adaptivePostLoop_exec S (Nat.pos_of_ne_zero hn0) hmod hspace hzcsr hzb hzF
        hst.regDeg hst.regMod hst.regN hst.regDbase hst.regX hst.regV hst.regF)
        with y ⟨hmod_p, hy_deg, hy_st, hy_vec, hy_F, hdec_p, hnz_c0, hz_c0⟩
      have hmod_all := Modifies.trans_self
        (Modifies.of_block_subset (b₂ := dbase) (l₂ := 10 * S.dim + 32) (by omega) (by omega) hzm)
        (Modifies.of_union_block_subset (by omega) (by omega) (by omega) (by omega) hmod_p)
      refine ⟨?_, hmod_all, holdsCSR_frame hcsr0 (Block.le_of_mem_footprint le_rfl) hmod_all,
        hy_deg, hy_st, hy_vec, hy_F, hdec_p, hnz_c0, hz_c0⟩
      simpa only [Bunit, Polynomial.natDegree_one, Nat.sub_zero] using adaptive_time_arith
        (Nat.pos_of_ne_zero hn0) (natDegree_minpolyVec_le _ _) prime_one_le_log2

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
  obtain ⟨z, he1, hmod1, hcsr1, hdeg1, hst1, hx1, hF1, -, hnz1, hz1⟩ :=
    adaptiveKrylovCore_exec S hcan hmod hspace
  obtain ⟨y, he2, hmod2, hy_st, hy_deg, hy_out, hy_x, hy_F, hy_list⟩ :=
    packAdaptiveOutput_exec S hspace hcsr1 hx1 hF1 hst1 hdeg1
  set f := minpolyVec S.toMatrix S.toRhs
  have hd_le : f.natDegree ≤ S.dim := natDegree_minpolyVec_le S.toMatrix S.toRhs
  have hge : 6 * S.dim + 6 * f.natDegree + 48 ≤
      adaptiveKrylovTime S.dim (CSR.m S.dim S.rows) f.natDegree S.modulus := by
    unfold adaptiveKrylovTime spmvTime
    have h1 : 6 * S.dim + 6 * f.natDegree + 48 ≤ 96 * S.dim + 380 := by omega
    omega
  have hdec_eq : decodeVec S y = decodeVec S z := by
    rw [decodeVec_eq_of_holdsVec hy_x, decodeVec_eq_of_holdsVec hx1]
  refine ⟨y, (he1.seq he2).mono (by omega),
    Modifies.trans_self hmod1
      (Modifies.of_block_subset (by omega) (by omega) hmod2),
    hy_out, hy_list, hy_deg, decodePoly_eq_of_holdsPoly hy_deg hy_F,
    fun i => by rw [hy_x i]; exact ZMod.val_lt _,
    fun j hj => by rw [hy_F.coeff_mem j hj]; exact ZMod.val_lt _,
    fun hc0 => by
      obtain ⟨hs1, hsol⟩ := hnz1 hc0
      exact ⟨by omega, hdec_eq ▸ hsol⟩,
    fun hc0 => by
      obtain ⟨hs2, hne, hker⟩ := hz1 hc0
      exact ⟨by omega, hdec_eq ▸ hne, hdec_eq ▸ hker⟩⟩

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
  have hd_le : (minpolyVec S.toMatrix S.toRhs).natDegree ≤ S.dim :=
    natDegree_minpolyVec_le S.toMatrix S.toRhs
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, -, hy_out, hy_list, -, -, -, -, -, -⟩ :=
    adaptiveKrylovCode_exec S hcan hmod hspace
  have hfit_out : Fits w (y.regs rOut + (outputList y.mem (y.regs rOut)).length) := by
    rw [hy_list, hy_out]
    simp only [adaptiveKrylovOutput, List.length_cons, List.length_append, List.length_map,
      List.length_finRange, List.length_range]
    exact hspace.of_le (by omega)
  refine ⟨steps + 1, Nat.add_le_add_right hsteps 1, ?_⟩
  have hex := hexec.executesList rOut hfit_out
  rwa [hy_list] at hex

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
