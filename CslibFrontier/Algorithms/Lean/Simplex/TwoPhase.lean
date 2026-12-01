/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Simplex.LinearProgram
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two-phase simplex method

This module formalizes the two-phase simplex method ([Chvatal1983], Chapter 3) for linear programs
`max c ⬝ᵥ x` subject to `x ≥ 0`, `A *ᵥ x ≤ b` over a linearly ordered field `K`, with no sign
restriction on `b`.

## Algorithm

Given `A : Matrix (Fin m) (Fin n) K`, `b : Fin m → K` and `c : Fin n → K`:

1. **Phase I.** Form the auxiliary program `max -x₀` subject to `A *ᵥ x - x₀ • 1 ≤ b`, `x ≥ 0`,
   `x₀ ≥ 0`, whose slack dictionary is `auxDictionary A b` on `Fin (n + 1 + m)` (with `x₀` at
   `Fin.castAdd m (Fin.last n)`). If some `b i < 0`, `phaseOneDict A b` performs the special first
   pivot entering `x₀` and leaving the slack of the smallest row minimizing `b i`, producing a
   feasible dictionary. Otherwise `auxDictionary A b` is already feasible.
2. **Phase I solve.** Run Bland's rule (`Dictionary.simplex`) on `phaseOneDict A b`. Because the
   auxiliary objective `-x₀` is bounded above by `0`, the unbounded and out-of-fuel branches are
   unreachable.
   * If the optimal auxiliary value is `< 0`, the original program is infeasible, and `D.slackDual`
     is a Farkas certificate (`0 ≤ y`, `0 ≤ y ᵥ* A`, `y ⬝ᵥ b < 0`).
   * Otherwise the optimal auxiliary value is `0`. If `x₀` is still basic, `forcePivotX₀ D`
     performs a degenerate pivot removing `x₀` from the basis (a nonzero row coefficient always
     exists because `x₀` can vary freely in the affine solution space of `auxDictionary A b`).
     Then `dropX₀` deletes column `x₀` and installs the original objective `c`, producing a
     feasible dictionary equivalent to `slackDictionary A b c`.
3. **Phase II.** Run Bland's rule on the resulting Phase II dictionary. The out-of-fuel branch is
   unreachable by `Dictionary.simplex_ne_outOfFuel`; an optimal dictionary yields a primal–dual
   optimal pair `(x, y)` with `c ⬝ᵥ x = y ⬝ᵥ b`, and an unbounded dictionary yields a feasible
   point `x` and recession ray `d` with `0 ≤ d`, `A *ᵥ d ≤ 0`, `0 < c ⬝ᵥ d`.

## Main definitions

* `Cslib.Algorithms.Lean.Simplex.TwoPhaseResult`: the three certified outcomes (`infeasible`,
  `unbounded`, `optimal`) of the two-phase simplex method.
* `Cslib.Algorithms.Lean.Simplex.auxDictionary`: the slack dictionary of the Phase I auxiliary
  program `max -x₀` subject to `A *ᵥ x - x₀ • 1 ≤ b`, `x, x₀ ≥ 0`.
* `Cslib.Algorithms.Lean.Simplex.phaseOneDict`: the initial feasible Phase I dictionary after the
  special first pivot when some `b i < 0`.
* `Cslib.Algorithms.Lean.Simplex.forcePivotX₀`: degenerate pivot removing `x₀` from the basis when
  Phase I terminates at `0` with `x₀` still basic.
* `Cslib.Algorithms.Lean.Simplex.dropX₀`: drops column `x₀` from a dictionary with `x₀ ∉ basis`
  and installs the original objective `c`.
* `Cslib.Algorithms.Lean.Simplex.twoPhase`: the total, terminating two-phase simplex solver.

## Main results

* `Cslib.Algorithms.Lean.Simplex.phaseOneDict_feasible`,
  `Cslib.Algorithms.Lean.Simplex.phaseOneDict_equivalent`: `phaseOneDict A b` is always feasible
  and equivalent to `auxDictionary A b`.
* `Cslib.Algorithms.Lean.Simplex.twoPhase_spec`: every output of `twoPhase A b c` is a valid
  infeasibility, unboundedness or primal–dual optimality certificate, with no hypothesis on `b`.
* `Cslib.Algorithms.Lean.Simplex.feasibleSet_eq_empty_of_twoPhase_eq_infeasible`: an `infeasible`
  output certifies that the feasible set is empty.
* `Cslib.Algorithms.Lean.Simplex.not_bddAbove_of_twoPhase_eq_unbounded`: an `unbounded` output
  certifies that the objective is not bounded above on the feasible set.
* `Cslib.Algorithms.Lean.Simplex.isGreatest_isLeast_of_twoPhase_eq_optimal`: an `optimal` output
  certifies both primal `IsGreatest` and dual `IsLeast`.

## Limitations

The method is a pure Lean function over an exact linearly ordered field; no machine-level running
time or bit complexity is certified.

## References

* [R. G. Bland, *New finite pivoting rules for the simplex method*][Bland1977]
* [V. Chvátal, *Linear Programming*][Chvatal1983]
-/

public section

namespace Cslib.Algorithms.Lean.Simplex

open Matrix Dictionary

/-- The certified outcome of the two-phase simplex method on a linear program with `m` constraints
and `n` variables over `K`. -/
inductive TwoPhaseResult (K : Type*) (m n : ℕ)
  /-- Infeasible, certified by a Farkas vector `y` with `0 ≤ y`, `0 ≤ y ᵥ* A`, `y ⬝ᵥ b < 0`. -/
  | infeasible (y : Fin m → K)
  /-- Unbounded, certified by a feasible point `x` and ray `d` with `0 ≤ d`, `A *ᵥ d ≤ 0`,
  `0 < c ⬝ᵥ d`. -/
  | unbounded (x d : Fin n → K)
  /-- Optimal, certified by a primal optimum `x` and a dual optimum `y` with `c ⬝ᵥ x = y ⬝ᵥ b`. -/
  | optimal (x : Fin n → K) (y : Fin m → K)

section TwoPhase

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m n : ℕ}

/-- The slack dictionary of the Phase I auxiliary program `max -x₀` subject to
`A *ᵥ x - x₀ • 1 ≤ b`, `x ≥ 0`, `x₀ ≥ 0` ([Chvatal1983], Chapter 3), with `x₀` at
`Fin.castAdd m (Fin.last n)`. Exposed so `twoPhase` reduces in the kernel. -/
@[expose] def auxDictionary (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    Dictionary (Fin (n + 1 + m)) K :=
  slackDictionary (Matrix.of fun i => Fin.snoc (A i) (-1)) b (Fin.snoc (0 : Fin n → K) (-1))

/-- The initial feasible Phase I dictionary ([Chvatal1983], Chapter 3): if some `b i < 0`, pivot
`x₀` into the basis and the slack of the smallest row minimizing `b i` out; otherwise
`auxDictionary A b` is already feasible. Exposed so `twoPhase` reduces in the kernel. -/
@[expose] def phaseOneDict (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    Dictionary (Fin (n + 1 + m)) K :=
  match minOpt (Finset.univ.filter fun i : Fin m => b i < 0 ∧ ∀ k : Fin m, b i ≤ b k) with
  | some r => (auxDictionary A b).pivot (Fin.natAdd (n + 1) r) (Fin.castAdd m (Fin.last n))
  | none => auxDictionary A b

/-- If the auxiliary variable `x₀` is still basic at the end of Phase I, pivot it out using the
smallest nonbasic variable with a nonzero coefficient in its row ([Chvatal1983], Chapter 3).
Exposed so `twoPhase` reduces in the kernel. -/
@[expose] def forcePivotX₀ (D : Dictionary (Fin (n + 1 + m)) K) :
    Dictionary (Fin (n + 1 + m)) K :=
  let x₀ : Fin (n + 1 + m) := Fin.castAdd m (Fin.last n)
  if x₀ ∈ D.basis then
    match minOpt (D.basisᶜ.filter fun j => D.coeff x₀ j ≠ 0) with
    | some j => D.pivot x₀ j
    | none => D
  else D

/-- Drop the auxiliary variable `x₀` from a Phase I dictionary (with `x₀ ∉ D.basis`) and install
the original objective `c ⬝ᵥ x` expressed in terms of the nonbasic variables ([Chvatal1983],
Chapter 3). Exposed so `twoPhase` reduces in the kernel. -/
@[expose] def dropX₀ (D : Dictionary (Fin (n + 1 + m)) K) (c : Fin n → K) :
    Dictionary (Fin (n + m)) K :=
  let emb : Fin (n + m) → Fin (n + 1 + m) :=
    Fin.addCases (fun j => Fin.castAdd m j.castSucc) (Fin.natAdd (n + 1))
  { basis := Finset.univ.filter fun i => emb i ∈ D.basis
    rhs := fun i => D.rhs (emb i)
    coeff := fun i j => D.coeff (emb i) (emb j)
    objConst := ∑ j : Fin n,
      if Fin.castAdd m j.castSucc ∈ D.basis then c j * D.rhs (Fin.castAdd m j.castSucc) else 0
    objCoeff := fun k => Fin.append c (0 : Fin m → K) k + ∑ j : Fin n,
      if Fin.castAdd m j.castSucc ∈ D.basis then
        c j * D.coeff (Fin.castAdd m j.castSucc) (emb k)
      else 0 }

/-- **The two-phase simplex method with Bland's rule** ([Chvatal1983], Chapter 3; [Bland1977])
for `max c ⬝ᵥ x` subject to `x ≥ 0`, `A *ᵥ x ≤ b` with arbitrary `b`. It is total and
terminating, returning an infeasibility, unboundedness or primal–dual optimality certificate
(`twoPhase_spec`); the Phase I unbounded and out-of-fuel branches are unreachable. -/
@[expose] def twoPhase (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (c : Fin n → K) :
    TwoPhaseResult K m n :=
  match (phaseOneDict A b).simplex with
  | .optimal D =>
    if D.objConst < 0 then
      .infeasible D.slackDual
    else
      match (dropX₀ (forcePivotX₀ D) c).simplex with
      | .optimal D' =>
        .optimal (fun j => D'.basicSolution (Fin.castAdd m j)) D'.slackDual
      | .unbounded D' s =>
        .unbounded (fun j => D'.basicSolution (Fin.castAdd m j))
          (fun j => D'.ray s (Fin.castAdd m j))
      | .outOfFuel _ => .infeasible 0
  | .unbounded _ _ => .infeasible 0
  | .outOfFuel _ => .infeasible 0

/-! ### Phase I invariants -/

private abbrev auxMatrix (A : Matrix (Fin m) (Fin n) K) : Matrix (Fin m) (Fin (n + 1)) K :=
  Matrix.of fun i => Fin.snoc (A i) (-1)

private abbrev auxObj (K : Type*) [Field K] (n : ℕ) : Fin (n + 1) → K :=
  Fin.snoc (0 : Fin n → K) (-1)

private abbrev x₀Index (m n : ℕ) : Fin (n + 1 + m) :=
  Fin.castAdd m (Fin.last n)

private abbrev embedIndex {m n : ℕ} : Fin (n + m) → Fin (n + 1 + m) :=
  Fin.addCases (fun j => Fin.castAdd m j.castSucc) (Fin.natAdd (n + 1))

private abbrev liftVec {m n : ℕ} (x : Fin (n + m) → K) : Fin (n + 1 + m) → K :=
  Fin.addCases (Fin.snoc (fun j => x (Fin.castAdd m j)) 0) (fun i => x (Fin.natAdd n i))

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem auxDictionary_rhs (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (k : Fin m) :
    (auxDictionary A b).rhs (Fin.natAdd (n + 1) k) = b k := by
  simp only [auxDictionary, slackDictionary, Fin.append_right]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem auxDictionary_coeff_x₀ (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (k : Fin m) :
    (auxDictionary A b).coeff (Fin.natAdd (n + 1) k) (x₀Index m n) = 1 := by
  simp only [auxDictionary, slackDictionary, x₀Index, Fin.append_right, Fin.append_left,
    Matrix.of_apply, Fin.snoc_last, neg_neg]

/-- **Phase I initialization is always feasible** ([Chvatal1983], Chapter 3): for arbitrary `b`,
`phaseOneDict A b` is a feasible dictionary. -/
theorem phaseOneDict_feasible (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    (phaseOneDict A b).Feasible := by
  unfold phaseOneDict
  cases hmin :
      minOpt (Finset.univ.filter fun i : Fin m => b i < 0 ∧ ∀ k : Fin m, b i ≤ b k) with
  | none =>
    have hb : 0 ≤ b := fun i => by
      by_contra hlt
      push Not at hlt
      obtain ⟨r, -, hr⟩ := Finset.univ.exists_min_image b ⟨i, Finset.mem_univ i⟩
      have hmem : r ∈ Finset.univ.filter fun i : Fin m => b i < 0 ∧ ∀ k : Fin m, b i ≤ b k :=
        Finset.mem_filter.2 ⟨Finset.mem_univ r, (hr i (Finset.mem_univ i)).trans_lt hlt,
          fun k => hr k (Finset.mem_univ k)⟩
      rw [minOpt_eq_none_iff.1 hmin] at hmem
      exact Finset.notMem_empty _ hmem
    exact (feasible_slackDictionary_iff (auxMatrix A) b (auxObj K n)).2 hb
  | some r =>
    obtain ⟨hmem, -⟩ := minOpt_eq_some_iff.1 hmin
    obtain ⟨-, hr_neg, hr_min⟩ := Finset.mem_filter.1 hmem
    intro i hi
    rcases ((auxDictionary A b).mem_pivot_basis).1 hi with rfl | ⟨hi_mem, hi_ne⟩
    · simp only [Dictionary.pivot, ↓reduceIte, auxDictionary_rhs, auxDictionary_coeff_x₀, div_one]
      linarith
    · induction i using Fin.addCases with
      | left j =>
        exact absurd hi_mem (castAdd_notMem_slackDictionary_basis (auxMatrix A) b (auxObj K n) j)
      | right k =>
        have hne_x₀ : Fin.natAdd (n + 1) k ≠ x₀Index m n := fun h => by
          rw [h] at hi_mem
          exact castAdd_notMem_slackDictionary_basis (auxMatrix A) b (auxObj K n) (Fin.last n)
            hi_mem
        simp only [Dictionary.pivot, hne_x₀, hi_mem, hi_ne, ne_eq, not_false_eq_true, and_self,
          ite_false, ite_true, auxDictionary_rhs, auxDictionary_coeff_x₀, one_mul, div_one]
        exact sub_nonneg.2 (hr_min k)

/-- `phaseOneDict A b` is equivalent to `auxDictionary A b`. -/
theorem phaseOneDict_equivalent (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    (phaseOneDict A b).Equivalent (auxDictionary A b) := by
  unfold phaseOneDict
  cases minOpt (Finset.univ.filter fun i : Fin m => b i < 0 ∧ ∀ k : Fin m, b i ≤ b k) with
  | none => exact .refl _
  | some r =>
    refine ((auxDictionary A b).equivalent_pivot
      (natAdd_mem_slackDictionary_basis (auxMatrix A) b (auxObj K n) r)
      (castAdd_notMem_slackDictionary_basis (auxMatrix A) b (auxObj K n) (Fin.last n)) ?_).symm
    rw [auxDictionary_coeff_x₀]
    exact one_ne_zero

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem value_auxDictionary (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (z : Fin (n + 1 + m) → K) :
    (auxDictionary A b).value z = -z (x₀Index m n) := by
  rw [Dictionary.value]
  simp only [auxDictionary, slackDictionary, zero_add]
  rw [Finset.sum_eq_single (x₀Index m n)]
  · simp only [x₀Index, Fin.append_left, Fin.snoc_last, neg_mul, one_mul]
  · intro j hj hne
    induction j using Fin.addCases with
    | left k =>
      induction k using Fin.lastCases with
      | last => exact absurd rfl hne
      | cast j => simp only [Fin.append_left, Fin.snoc_castSucc, Pi.zero_apply, zero_mul]
    | right i =>
      exact absurd (natAdd_mem_slackDictionary_basis (auxMatrix A) b (auxObj K n) i)
        (Finset.mem_compl.1 hj)
  · intro hnot
    exact absurd (Finset.mem_compl.2
      (castAdd_notMem_slackDictionary_basis (auxMatrix A) b (auxObj K n) (Fin.last n))) hnot

private theorem phaseOne_unbounded_unreachable (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    {D' : Dictionary (Fin (n + 1 + m)) K} {s : Fin (n + 1 + m)}
    (hsim : (phaseOneDict A b).simplex = .unbounded D' s) : False := by
  have hbdd : BddAbove ((auxDictionary A b).value '' (auxDictionary A b).feasibleSet) :=
    ⟨0, by
      rintro _ ⟨z, hz, rfl⟩
      rw [value_auxDictionary]
      exact neg_nonpos.2 (((Dictionary.mem_feasibleSet _).1 hz).2 _)⟩
  rcases (phaseOneDict A b).simplex_spec (phaseOneDict_feasible A b) with
    ⟨D, hD, -⟩ | ⟨-, hunb⟩
  · rw [hsim] at hD
    cases hD
  · exact hunb (((phaseOneDict A b).image_value_feasibleSet_eq (phaseOneDict_equivalent A b)) ▸
      hbdd)

private theorem extractInfeasible_spec (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    {D : Dictionary (Fin (n + 1 + m)) K}
    (hopt : (phaseOneDict A b).simplex = .optimal D) (hneg : D.objConst < 0) :
    0 ≤ D.slackDual ∧ 0 ≤ D.slackDual ᵥ* A ∧ D.slackDual ⬝ᵥ b < 0 := by
  obtain ⟨hequiv, -, -, hopt_cond⟩ :=
    (phaseOneDict A b).run_eq_optimal (phaseOneDict_feasible A b) hopt
  have hequiv_aux : (auxDictionary A b).Equivalent D :=
    (phaseOneDict_equivalent A b).symm.trans hequiv
  obtain ⟨hy1, hy2, hy3⟩ :=
    slackDual_spec_of_equivalent (auxMatrix A) b (auxObj K n) hequiv_aux hopt_cond
  refine ⟨hy1, fun j => ?_, hy3.trans_lt hneg⟩
  have hj := hy2 j.castSucc
  have hobj : auxObj K n j.castSucc = 0 := Fin.snoc_castSucc _ _ j
  have hmat : (D.slackDual ᵥ* auxMatrix A) j.castSucc = (D.slackDual ᵥ* A) j := by
    simp only [vecMul, dotProduct, auxMatrix, Matrix.of_apply, Fin.snoc_castSucc]
  rwa [hobj, hmat] at hj

/-! ### Phase I → Phase II transition -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem rhs_x₀_eq_zero (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    {D : Dictionary (Fin (n + 1 + m)) K}
    (hequiv : (auxDictionary A b).Equivalent D) (hzero : D.objConst = 0)
    (hx0 : x₀Index m n ∈ D.basis) : D.rhs (x₀Index m n) = 0 := by
  have hv := hequiv.symm.value_eq D.basicSolution D.isSolution_basicSolution
  rw [D.value_basicSolution, hzero, value_auxDictionary, D.basicSolution_of_mem hx0] at hv
  exact neg_eq_zero.1 hv.symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem exists_coeff_ne_zero (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    {D : Dictionary (Fin (n + 1 + m)) K}
    (hequiv : (auxDictionary A b).Equivalent D) (hzero : D.objConst = 0)
    (hx0 : x₀Index m n ∈ D.basis) :
    ∃ j ∈ D.basisᶜ, D.coeff (x₀Index m n) j ≠ 0 := by
  by_contra h
  push Not at h
  have hrhs := rhs_x₀_eq_zero A b hequiv hzero hx0
  have hsol : (auxDictionary A b).IsSolution D.basicSolution :=
    (hequiv.isSolution_iff _).2 D.isSolution_basicSolution
  have hy_aux : (auxDictionary A b).IsSolution
      (D.basicSolution + (1 : K) • (auxDictionary A b).ray (x₀Index m n)) :=
    (auxDictionary A b).isSolution_add_smul_ray
      (castAdd_notMem_slackDictionary_basis (auxMatrix A) b (auxObj K n) (Fin.last n)) hsol 1
  have hyD := ((hequiv.isSolution_iff _).1 hy_aux) (x₀Index m n) hx0
  rw [Finset.sum_eq_zero fun j hj => by rw [h j hj, zero_mul], add_zero, hrhs, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, one_mul, D.basicSolution_of_mem hx0, hrhs, zero_add,
    Dictionary.ray_self] at hyD
  exact one_ne_zero hyD

omit [IsStrictOrderedRing K] in
private theorem forcePivotX₀_spec (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    {D : Dictionary (Fin (n + 1 + m)) K}
    (hequiv : (auxDictionary A b).Equivalent D) (hfeas : D.Feasible) (hzero : D.objConst = 0) :
    x₀Index m n ∉ (forcePivotX₀ D).basis ∧
      (auxDictionary A b).Equivalent (forcePivotX₀ D) ∧
      (forcePivotX₀ D).Feasible := by
  unfold forcePivotX₀
  dsimp only
  split_ifs with hx0
  · cases hopt : minOpt (D.basisᶜ.filter fun j => D.coeff (x₀Index m n) j ≠ 0) with
    | none =>
      obtain ⟨j, hj, hne⟩ := exists_coeff_ne_zero A b hequiv hzero hx0
      have hmem : j ∈ D.basisᶜ.filter fun j => D.coeff (x₀Index m n) j ≠ 0 :=
        Finset.mem_filter.2 ⟨hj, hne⟩
      rw [minOpt_eq_none_iff.1 hopt] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    | some j =>
      obtain ⟨hmem, -⟩ := minOpt_eq_some_iff.1 hopt
      obtain ⟨hj, hne⟩ := Finset.mem_filter.1 hmem
      have hj' : j ∉ D.basis := Finset.mem_compl.1 hj
      have hne_idx : x₀Index m n ≠ j := fun heq => hj' (heq ▸ hx0)
      refine ⟨?_, hequiv.trans (D.equivalent_pivot hx0 hj' hne), ?_⟩
      · rw [mem_pivot_basis]
        simp only [hne_idx, ne_eq, not_true_eq_false, and_false, or_self, not_false_eq_true]
      · rw [feasible_iff_nonneg_basicSolution, D.basicSolution_pivot hx0 hj' hne, ratio,
          rhs_x₀_eq_zero A b hequiv hzero hx0, zero_div, zero_smul, add_zero]
        exact D.feasible_iff_nonneg_basicSolution.1 hfeas
  · exact ⟨hx0, hequiv, hfeas⟩

private theorem embedIndex_castAdd (j : Fin n) :
    embedIndex (Fin.castAdd m j) = Fin.castAdd m j.castSucc :=
  Fin.addCases_left j

private theorem embedIndex_natAdd (i : Fin m) :
    embedIndex (Fin.natAdd n i) = Fin.natAdd (n + 1) i :=
  Fin.addCases_right i

private theorem embedIndex_ne_x₀ (k : Fin (n + m)) : embedIndex k ≠ x₀Index m n := by
  induction k using Fin.addCases with
  | left j =>
    rw [embedIndex_castAdd]
    exact fun h => Fin.castSucc_ne_last j (Fin.castAdd_injective (n + 1) m h)
  | right i =>
    rw [embedIndex_natAdd]
    intro h
    have hval := congrArg Fin.val h
    simp only [x₀Index, Fin.val_natAdd, Fin.val_castAdd, Fin.val_last] at hval
    omega

private theorem embedIndex_injective : Function.Injective (@embedIndex m n) := by
  intro a b hab
  induction a using Fin.addCases with
  | left j₁ =>
    induction b using Fin.addCases with
    | left j₂ =>
      rw [embedIndex_castAdd, embedIndex_castAdd] at hab
      exact congrArg (Fin.castAdd m)
        (Fin.castSucc_injective n (Fin.castAdd_injective (n + 1) m hab))
    | right i₂ =>
      rw [embedIndex_castAdd, embedIndex_natAdd] at hab
      have hval := congrArg Fin.val hab
      simp only [Fin.val_castAdd, Fin.val_castSucc, Fin.val_natAdd] at hval
      omega
  | right i₁ =>
    induction b using Fin.addCases with
    | left j₂ =>
      rw [embedIndex_natAdd, embedIndex_castAdd] at hab
      have hval := congrArg Fin.val hab
      simp only [Fin.val_castAdd, Fin.val_castSucc, Fin.val_natAdd] at hval
      omega
    | right i₂ =>
      rw [embedIndex_natAdd, embedIndex_natAdd] at hab
      exact congrArg (Fin.natAdd n) (Fin.natAdd_injective m (n + 1) hab)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem liftVec_embedIndex (x : Fin (n + m) → K) (k : Fin (n + m)) :
    liftVec x (embedIndex k) = x k := by
  induction k using Fin.addCases with
  | left j =>
    rw [embedIndex_castAdd, liftVec, Fin.addCases_left, Fin.snoc_castSucc]
  | right i =>
    rw [embedIndex_natAdd, liftVec, Fin.addCases_right]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem liftVec_x₀ (x : Fin (n + m) → K) : liftVec x (x₀Index m n) = 0 := by
  rw [x₀Index, liftVec, Fin.addCases_left, Fin.snoc_last]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem mem_dropX₀_basis {D : Dictionary (Fin (n + 1 + m)) K} {c : Fin n → K}
    {i : Fin (n + m)} : i ∈ (dropX₀ D c).basis ↔ embedIndex i ∈ D.basis := by
  simp only [dropX₀, Finset.mem_filter, Finset.mem_univ, true_and]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem compl_erase_x₀ (D : Dictionary (Fin (n + 1 + m)) K) (c : Fin n → K) :
    D.basisᶜ.erase (x₀Index m n) = (dropX₀ D c).basisᶜ.image embedIndex := by
  ext j
  simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_image, mem_dropX₀_basis]
  induction j using Fin.addCases with
  | left k =>
    induction k using Fin.lastCases with
    | last =>
      refine ⟨fun ⟨hne, _⟩ => absurd rfl hne, ?_⟩
      rintro ⟨a, -, ha⟩
      exact absurd ha (embedIndex_ne_x₀ a)
    | cast j =>
      refine ⟨fun ⟨_, hnot⟩ => ⟨Fin.castAdd m j, by rwa [embedIndex_castAdd], embedIndex_castAdd j⟩,
        ?_⟩
      rintro ⟨a, ha, hfa⟩
      rw [← hfa]
      exact ⟨embedIndex_ne_x₀ a, ha⟩
  | right i =>
    refine ⟨fun ⟨_, hnot⟩ => ⟨Fin.natAdd n i, by rwa [embedIndex_natAdd], embedIndex_natAdd i⟩, ?_⟩
    rintro ⟨a, ha, hfa⟩
    rw [← hfa]
    exact ⟨embedIndex_ne_x₀ a, ha⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem isSolution_auxDictionary_liftVec_iff (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (c : Fin n → K) (x : Fin (n + m) → K) :
    (auxDictionary A b).IsSolution (liftVec x) ↔ (slackDictionary A b c).IsSolution x := by
  rw [auxDictionary, isSolution_slackDictionary_iff, isSolution_slackDictionary_iff]
  refine forall_congr' fun i => ?_
  have hnat : liftVec x (Fin.natAdd (n + 1) i) = x (Fin.natAdd n i) := Fin.addCases_right i
  have hsum : ∑ j : Fin (n + 1), auxMatrix A i j * liftVec x (Fin.castAdd m j) =
      ∑ j : Fin n, A i j * x (Fin.castAdd m j) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : auxMatrix A i (Fin.last n) * liftVec x (Fin.castAdd m (Fin.last n)) = 0 := by
      rw [show Fin.castAdd m (Fin.last n) = x₀Index m n from rfl, liftVec_x₀, mul_zero]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Fin.castAdd m j.castSucc = embedIndex (Fin.castAdd m j) from
      (embedIndex_castAdd j).symm, liftVec_embedIndex]
    simp only [auxMatrix, Matrix.of_apply, Fin.snoc_castSucc]
  rw [hnat, hsum]

omit [IsStrictOrderedRing K] in
private theorem dropX₀_spec (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (c : Fin n → K)
    {D : Dictionary (Fin (n + 1 + m)) K}
    (hequiv : (auxDictionary A b).Equivalent D) (hfeas : D.Feasible)
    (hx0 : x₀Index m n ∉ D.basis) :
    (dropX₀ D c).Feasible ∧ (dropX₀ D c).Equivalent (slackDictionary A b c) := by
  have hsol_iff (x : Fin (n + m) → K) :
      (dropX₀ D c).IsSolution x ↔ (slackDictionary A b c).IsSolution x := by
    have hsum (i : Fin (n + m)) :
        ∑ j ∈ (dropX₀ D c).basisᶜ, (dropX₀ D c).coeff i j * x j =
        ∑ j ∈ D.basisᶜ, D.coeff (embedIndex i) j * liftVec x j := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_compl.2 hx0), liftVec_x₀, mul_zero, add_zero,
        compl_erase_x₀ D c, Finset.sum_image fun _ _ _ _ h => embedIndex_injective h]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [liftVec_embedIndex]
      rfl
    have hdrop : (dropX₀ D c).IsSolution x ↔ D.IsSolution (liftVec x) := by
      constructor
      · intro hx i hi
        induction i using Fin.addCases with
        | left k =>
          induction k using Fin.lastCases with
          | last => exact absurd hi hx0
          | cast j =>
            have h := hx (Fin.castAdd m j) (mem_dropX₀_basis.2 (by rwa [embedIndex_castAdd]))
            rw [hsum, embedIndex_castAdd] at h
            simpa only [liftVec, Fin.addCases_left, Fin.snoc_castSucc, dropX₀, embedIndex_castAdd]
              using h
        | right i =>
          have h := hx (Fin.natAdd n i) (mem_dropX₀_basis.2 (by rwa [embedIndex_natAdd]))
          rw [hsum, embedIndex_natAdd] at h
          simpa only [liftVec, Fin.addCases_right, dropX₀, embedIndex_natAdd] using h
      · intro hy i hi
        have h := hy (embedIndex i) (mem_dropX₀_basis.1 hi)
        rw [liftVec_embedIndex, ← hsum i] at h
        exact h
    exact hdrop.trans ((hequiv.isSolution_iff _).symm.trans
      (isSolution_auxDictionary_liftVec_iff A b c x))
  refine ⟨fun i hi => hfeas (embedIndex i) (mem_dropX₀_basis.1 hi), hsol_iff, fun x hx => ?_⟩
  have hsolS : (slackDictionary A b c).IsSolution x := (hsol_iff x).1 hx
  have hSval : (slackDictionary A b c).value x = ∑ j : Fin n, c j * x (Fin.castAdd m j) := by
    conv_lhs => rw [eq_withSlack_of_isSolution A b c hsolS]
    exact value_withSlack A b c _
  rw [hSval, Dictionary.value]
  change (∑ j : Fin n, if Fin.castAdd m j.castSucc ∈ D.basis then
      c j * D.rhs (Fin.castAdd m j.castSucc) else 0) +
    ∑ k ∈ (dropX₀ D c).basisᶜ, (Fin.append c (0 : Fin m → K) k + ∑ j : Fin n,
      if Fin.castAdd m j.castSucc ∈ D.basis then
        c j * D.coeff (Fin.castAdd m j.castSucc) (embedIndex k)
      else 0) * x k =
    ∑ j : Fin n, c j * x (Fin.castAdd m j)
  have hsplit : ∑ k ∈ (dropX₀ D c).basisᶜ, (Fin.append c (0 : Fin m → K) k + ∑ j : Fin n,
        if Fin.castAdd m j.castSucc ∈ D.basis then
          c j * D.coeff (Fin.castAdd m j.castSucc) (embedIndex k)
        else 0) * x k =
      (∑ k ∈ (dropX₀ D c).basisᶜ, Fin.append c (0 : Fin m → K) k * x k) +
      ∑ j : Fin n, if Fin.castAdd m j.castSucc ∈ D.basis then
        c j * ∑ k ∈ (dropX₀ D c).basisᶜ,
          D.coeff (Fin.castAdd m j.castSucc) (embedIndex k) * x k
      else 0 := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    · simp only [zero_mul, Finset.sum_const_zero]
  rw [hsplit, add_left_comm, ← Finset.sum_add_distrib]
  have hnonbasic : ∑ k ∈ (dropX₀ D c).basisᶜ, Fin.append c (0 : Fin m → K) k * x k =
      ∑ j : Fin n,
        if Fin.castAdd m j.castSucc ∈ D.basis then 0 else c j * x (Fin.castAdd m j) := by
    rw [← Finset.univ_inter (dropX₀ D c).basisᶜ, ← Finset.sum_ite_mem, Fin.sum_univ_add]
    have hright : ∑ i : Fin m, (if Fin.natAdd n i ∈ (dropX₀ D c).basisᶜ then
        Fin.append c (0 : Fin m → K) (Fin.natAdd n i) * x (Fin.natAdd n i) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        simp only [Fin.append_right, Pi.zero_apply, zero_mul, ite_self]
    rw [hright, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.append_left, Finset.mem_compl, mem_dropX₀_basis, embedIndex_castAdd, ite_not]
  rw [hnonbasic, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rw [zero_add, ← mul_add]
    congr 1
    have hj_sol := hx (Fin.castAdd m j) (mem_dropX₀_basis.2 (by rwa [embedIndex_castAdd]))
    simpa only [dropX₀, embedIndex_castAdd] using hj_sol.symm
  · simp only [add_zero]

/-! ### Phase II unboundedness certificate -/

private theorem unbounded_spec_of_equiv (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (c : Fin n → K) {D D' : Dictionary (Fin (n + m)) K} {s : Fin (n + m)}
    (hequiv : D.Equivalent (slackDictionary A b c)) (hfeas : D.Feasible)
    (hunb : D.simplex = .unbounded D' s) :
    let x := fun j => D'.basicSolution (Fin.castAdd m j)
    let d := fun j => D'.ray s (Fin.castAdd m j)
    0 ≤ x ∧ A *ᵥ x ≤ b ∧ 0 ≤ d ∧ A *ᵥ d ≤ 0 ∧ 0 < c ⬝ᵥ d := by
  obtain ⟨hequiv2, hfeas2, hs, hcs, hcoeff⟩ := D.run_eq_unbounded hfeas hunb
  have hequivS : (slackDictionary A b c).Equivalent D' := hequiv.symm.trans hequiv2
  obtain ⟨hx0, hAx, hval_z⟩ := basicSolution_spec_of_equivalent A b c hequivS hfeas2
  set z := D'.basicSolution
  set r := D'.ray s
  have hz_sol : (slackDictionary A b c).IsSolution z :=
    (hequivS.isSolution_iff _).2 D'.isSolution_basicSolution
  have hr0 : 0 ≤ r := D'.ray_nonneg hs hcoeff
  have hzr_D : D'.IsSolution (z + (1 : K) • r) :=
    D'.isSolution_add_smul_ray hs D'.isSolution_basicSolution 1
  have hzr_sol : (slackDictionary A b c).IsSolution (z + (1 : K) • r) :=
    (hequivS.isSolution_iff _).2 hzr_D
  have hzr_eq := eq_withSlack_of_isSolution A b c hzr_sol
  refine ⟨hx0, hAx, fun j => hr0 _, fun i => ?_, ?_⟩
  · have h1 := (isSolution_slackDictionary_iff A b c).1 hz_sol i
    have h2 := (isSolution_slackDictionary_iff A b c).1 hzr_sol i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, mul_add,
      Finset.sum_add_distrib] at h2
    have hri : 0 ≤ r (Fin.natAdd n i) := hr0 _
    change (∑ j, A i j * r (Fin.castAdd m j)) ≤ 0
    linarith
  · have hv := D'.value_add_smul_ray hs z 1
    have hval_zr : (slackDictionary A b c).value (z + (1 : K) • r) =
        c ⬝ᵥ (fun j => (z + (1 : K) • r) (Fin.castAdd m j)) := by
      conv_lhs => rw [hzr_eq]
      exact value_withSlack A b c _
    rw [← hequivS.value_eq _ hzr_sol, hval_zr, D'.value_basicSolution, ← hval_z] at hv
    have hadd : c ⬝ᵥ (fun j => (z + (1 : K) • r) (Fin.castAdd m j)) =
        c ⬝ᵥ (fun j => z (Fin.castAdd m j)) + c ⬝ᵥ (fun j => r (Fin.castAdd m j)) := by
      simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, mul_add,
        Finset.sum_add_distrib]
    rw [hadd] at hv
    linarith

/-! ### Main specification and corollaries -/

/-- **Correctness and termination of the two-phase simplex method** ([Chvatal1983], Chapter 3):
for arbitrary `A`, `b` and `c` over a linearly ordered field, `twoPhase A b c` returns a valid
Farkas infeasibility certificate, an unboundedness ray certificate, or an optimal primal–dual
pair with equal objective values. -/
theorem twoPhase_spec (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) (c : Fin n → K) :
    match twoPhase A b c with
    | .infeasible y => 0 ≤ y ∧ 0 ≤ y ᵥ* A ∧ y ⬝ᵥ b < 0
    | .unbounded x d => 0 ≤ x ∧ A *ᵥ x ≤ b ∧ 0 ≤ d ∧ A *ᵥ d ≤ 0 ∧ 0 < c ⬝ᵥ d
    | .optimal x y => 0 ≤ x ∧ A *ᵥ x ≤ b ∧ 0 ≤ y ∧ c ≤ y ᵥ* A ∧ c ⬝ᵥ x = y ⬝ᵥ b := by
  unfold twoPhase
  cases hsim : (phaseOneDict A b).simplex with
  | unbounded D s => exact absurd hsim (phaseOne_unbounded_unreachable A b)
  | outOfFuel D => exact absurd hsim ((phaseOneDict A b).simplex_ne_outOfFuel
      (phaseOneDict_feasible A b) D)
  | optimal D =>
    dsimp only
    split_ifs with hneg
    · exact extractInfeasible_spec A b hsim hneg
    · obtain ⟨hequiv1, hfeas1, -, -⟩ :=
        (phaseOneDict A b).run_eq_optimal (phaseOneDict_feasible A b) hsim
      have hequiv_aux : (auxDictionary A b).Equivalent D :=
        (phaseOneDict_equivalent A b).symm.trans hequiv1
      have hzero : D.objConst = 0 := by
        have hle : D.objConst ≤ 0 := by
          rw [← D.value_basicSolution,
            hequiv_aux.symm.value_eq _ D.isSolution_basicSolution, value_auxDictionary]
          exact neg_nonpos.2 (D.feasible_iff_nonneg_basicSolution.1 hfeas1 _)
        linarith
      obtain ⟨hx0, hequiv_f, hfeas_f⟩ := forcePivotX₀_spec A b hequiv_aux hfeas1 hzero
      obtain ⟨hfeas_p2, hequiv_p2⟩ := dropX₀_spec A b c hequiv_f hfeas_f hx0
      set Dp := dropX₀ (forcePivotX₀ D) c
      cases hsim2 : Dp.simplex with
      | outOfFuel D' => exact absurd hsim2 (Dp.simplex_ne_outOfFuel hfeas_p2 D')
      | unbounded D' s => exact unbounded_spec_of_equiv A b c hequiv_p2 hfeas_p2 hsim2
      | optimal D' =>
        obtain ⟨hequiv2, hfeas2, -, hopt2⟩ := Dp.run_eq_optimal hfeas_p2 hsim2
        have hequivS : (slackDictionary A b c).Equivalent D' := hequiv_p2.symm.trans hequiv2
        obtain ⟨hx0, hAx, hval⟩ := basicSolution_spec_of_equivalent A b c hequivS hfeas2
        obtain ⟨hy0, hcy, hyb⟩ := slackDual_spec_of_equivalent A b c hequivS hopt2
        exact ⟨hx0, hAx, hy0, hcy, hval.trans hyb.symm⟩

/-- An `infeasible` result of `twoPhase` certifies that the primal feasible set is empty. -/
theorem feasibleSet_eq_empty_of_twoPhase_eq_infeasible {A : Matrix (Fin m) (Fin n) K}
    {b : Fin m → K} {c : Fin n → K} {y : Fin m → K}
    (h : twoPhase A b c = .infeasible y) :
    {x | 0 ≤ x ∧ A *ᵥ x ≤ b} = ∅ := by
  have hspec := twoPhase_spec A b c
  rw [h] at hspec
  obtain ⟨hy, hyA, hyb⟩ := hspec
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx, hAx⟩
  have hle := dotProduct_le_dotProduct_of_nonneg_of_mulVec_le hx hAx hy hyA
  rw [zero_dotProduct] at hle
  exact hyb.not_ge hle

/-- An `unbounded` result of `twoPhase` certifies that the objective is not bounded above on the
primal feasible set. -/
theorem not_bddAbove_of_twoPhase_eq_unbounded {A : Matrix (Fin m) (Fin n) K}
    {b : Fin m → K} {c : Fin n → K} {x d : Fin n → K}
    (h : twoPhase A b c = .unbounded x d) :
    ¬BddAbove ((c ⬝ᵥ ·) '' {x | 0 ≤ x ∧ A *ᵥ x ≤ b}) := by
  have hspec := twoPhase_spec A b c
  rw [h] at hspec
  obtain ⟨hx, hAx, hd, hAd, hcd⟩ := hspec
  rintro ⟨M, hM⟩
  set t := (|M - c ⬝ᵥ x| + 1) / (c ⬝ᵥ d)
  have ht : 0 ≤ t := div_nonneg (by positivity) hcd.le
  have hmem : x + t • d ∈ {x | 0 ≤ x ∧ A *ᵥ x ≤ b} := by
    refine ⟨fun j => add_nonneg (hx j) (mul_nonneg ht (hd j)), fun i => ?_⟩
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hAx i, mul_nonpos_of_nonneg_of_nonpos ht (hAd i)]
  have hle := hM ⟨x + t • d, hmem, rfl⟩
  dsimp only at hle
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hcd.ne'] at hle
  linarith [le_abs_self (M - c ⬝ᵥ x)]

/-- An `optimal` result of `twoPhase` certifies both that `c ⬝ᵥ x` is the primal maximum
(`IsGreatest`) and that `y ⬝ᵥ b` is the dual minimum (`IsLeast`). -/
theorem isGreatest_isLeast_of_twoPhase_eq_optimal {A : Matrix (Fin m) (Fin n) K}
    {b : Fin m → K} {c : Fin n → K} {x : Fin n → K} {y : Fin m → K}
    (h : twoPhase A b c = .optimal x y) :
    IsGreatest ((c ⬝ᵥ ·) '' {x | 0 ≤ x ∧ A *ᵥ x ≤ b}) (c ⬝ᵥ x) ∧
      IsLeast ((· ⬝ᵥ b) '' {y | 0 ≤ y ∧ c ≤ y ᵥ* A}) (y ⬝ᵥ b) := by
  have hspec := twoPhase_spec A b c
  rw [h] at hspec
  obtain ⟨hx, hAx, hy, hcy, heq⟩ := hspec
  refine ⟨⟨⟨x, ⟨hx, hAx⟩, rfl⟩, ?_⟩, ⟨⟨y, ⟨hy, hcy⟩, rfl⟩, ?_⟩⟩
  · rintro _ ⟨x', ⟨hx', hAx'⟩, rfl⟩
    exact heq ▸ dotProduct_le_dotProduct_of_nonneg_of_mulVec_le hx' hAx' hy hcy
  · rintro _ ⟨y', ⟨hy', hcy'⟩, rfl⟩
    exact heq ▸ dotProduct_le_dotProduct_of_nonneg_of_mulVec_le hx hAx hy' hcy'

end TwoPhase

end Cslib.Algorithms.Lean.Simplex
