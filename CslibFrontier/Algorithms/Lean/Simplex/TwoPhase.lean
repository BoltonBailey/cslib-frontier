/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Simplex.LinearProgram
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import CslibFrontier.Tactic.FinIndex
import Mathlib.Tactic.Linarith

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
    refine (feasible_slackDictionary_iff (auxMatrix A) b (auxObj K n)).2 fun i =>
      le_of_not_gt fun hlt => ?_
    obtain ⟨r, -, hr⟩ := Finset.univ.exists_min_image b ⟨i, Finset.mem_univ i⟩
    exact Finset.notMem_empty r (minOpt_eq_none_iff.1 hmin ▸
      Finset.mem_filter.2 ⟨Finset.mem_univ r, (hr i (Finset.mem_univ i)).trans_lt hlt,
        fun k => hr k (Finset.mem_univ k)⟩)
  | some r =>
    obtain ⟨-, hr_neg, hr_min⟩ := Finset.mem_filter.1 (minOpt_eq_some_iff.1 hmin).1
    intro i hi
    rcases ((auxDictionary A b).mem_pivot_basis).1 hi with rfl | ⟨hi_mem, hi_ne⟩
    · simpa [Dictionary.pivot, auxDictionary_rhs, auxDictionary_coeff_x₀] using hr_neg.le
    · induction i using Fin.addCases with
      | left j =>
        exact absurd hi_mem (castAdd_notMem_slackDictionary_basis (auxMatrix A) b (auxObj K n) j)
      | right k =>
        simp [Dictionary.pivot, show Fin.natAdd (n + 1) k ≠ x₀Index m n by fin_index [x₀Index],
          hi_mem, hi_ne, auxDictionary_rhs, auxDictionary_coeff_x₀, sub_nonneg, hr_min k]

/-- `phaseOneDict A b` is equivalent to `auxDictionary A b`. -/
theorem phaseOneDict_equivalent (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    (phaseOneDict A b).Equivalent (auxDictionary A b) := by
  unfold phaseOneDict
  cases minOpt (Finset.univ.filter fun i : Fin m => b i < 0 ∧ ∀ k : Fin m, b i ≤ b k) with
  | none => exact .refl _
  | some r =>
    exact ((auxDictionary A b).equivalent_pivot
      (natAdd_mem_slackDictionary_basis (auxMatrix A) b (auxObj K n) r)
      (castAdd_notMem_slackDictionary_basis (auxMatrix A) b (auxObj K n) (Fin.last n))
      ((auxDictionary_coeff_x₀ A b r).symm ▸ one_ne_zero)).symm

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem value_auxDictionary (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (z : Fin (n + 1 + m) → K) :
    (auxDictionary A b).value z = -z (x₀Index m n) := by
  rw [Dictionary.value, ← Finset.univ_inter (auxDictionary A b).basisᶜ, ← Finset.sum_ite_mem,
    Fin.sum_univ_add, Fin.sum_univ_castSucc]
  simp [auxDictionary, slackDictionary, x₀Index]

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
  have hy_aux := (auxDictionary A b).isSolution_add_smul_ray
    (castAdd_notMem_slackDictionary_basis (auxMatrix A) b (auxObj K n) (Fin.last n))
    ((hequiv.isSolution_iff _).2 D.isSolution_basicSolution) 1
  have hyD := ((hequiv.isSolution_iff _).1 hy_aux) (x₀Index m n) hx0
  rw [Finset.sum_eq_zero fun j hj => by rw [h j hj, zero_mul]] at hyD
  simp [D.basicSolution_of_mem hx0, rhs_x₀_eq_zero A b hequiv hzero hx0, Dictionary.ray_self] at hyD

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
      exact absurd (minOpt_eq_none_iff.1 hopt ▸ Finset.mem_filter.2 ⟨hj, hne⟩)
        (Finset.notMem_empty _)
    | some j =>
      obtain ⟨hj, hne⟩ := Finset.mem_filter.1 (minOpt_eq_some_iff.1 hopt).1
      have hj' : j ∉ D.basis := Finset.mem_compl.1 hj
      refine ⟨by simp [mem_pivot_basis, show x₀Index m n ≠ j from fun e => hj' (e ▸ hx0)],
        hequiv.trans (D.equivalent_pivot hx0 hj' hne), ?_⟩
      simpa [feasible_iff_nonneg_basicSolution, D.basicSolution_pivot hx0 hj' hne, ratio,
        rhs_x₀_eq_zero A b hequiv hzero hx0] using D.feasible_iff_nonneg_basicSolution.1 hfeas
  · exact ⟨hx0, hequiv, hfeas⟩

private theorem embedIndex_ne_x₀ (k : Fin (n + m)) : embedIndex k ≠ x₀Index m n := by
  induction k using Fin.addCases <;>
    fin_index [embedIndex, Fin.addCases_left, Fin.addCases_right, x₀Index]

private theorem embedIndex_injective : Function.Injective (@embedIndex m n) := by
  intro a b hab
  induction a using Fin.addCases <;> induction b using Fin.addCases <;>
    fin_index [embedIndex, Fin.addCases_left, Fin.addCases_right]

private theorem exists_embedIndex_of_ne {j : Fin (n + 1 + m)} (hj : j ≠ x₀Index m n) :
    ∃ k, embedIndex k = j := by
  induction j using Fin.addCases with
  | left k =>
    induction k using Fin.lastCases with
    | last => exact absurd rfl hj
    | cast j => exact ⟨Fin.castAdd m j, Fin.addCases_left j⟩
  | right i => exact ⟨Fin.natAdd n i, Fin.addCases_right i⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem liftVec_embedIndex (x : Fin (n + m) → K) (k : Fin (n + m)) :
    liftVec x (embedIndex k) = x k := by
  induction k using Fin.addCases <;> simp [embedIndex, liftVec]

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
  exact ⟨fun ⟨hne, hnot⟩ => (exists_embedIndex_of_ne hne).elim fun a ha => ⟨a, ha.symm ▸ hnot, ha⟩,
    fun ⟨a, ha, hfa⟩ => hfa ▸ ⟨embedIndex_ne_x₀ a, ha⟩⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem isSolution_auxDictionary_liftVec_iff (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (c : Fin n → K) (x : Fin (n + m) → K) :
    (auxDictionary A b).IsSolution (liftVec x) ↔ (slackDictionary A b c).IsSolution x := by
  rw [auxDictionary, isSolution_slackDictionary_iff, isSolution_slackDictionary_iff]
  refine forall_congr' fun i => ?_
  simp [Fin.sum_univ_castSucc, liftVec, Fin.addCases_left, Fin.addCases_right]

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
      exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (liftVec_embedIndex x j).symm
    have hdrop : (dropX₀ D c).IsSolution x ↔ D.IsSolution (liftVec x) :=
      ⟨fun hx i hi => (exists_embedIndex_of_ne fun h => hx0 (h ▸ hi)).elim fun k hk => hk ▸ by
          simpa only [liftVec_embedIndex, ← hsum k, dropX₀] using
            hx k (mem_dropX₀_basis.2 (hk ▸ hi)),
       fun hy i hi => by
          simpa only [liftVec_embedIndex, ← hsum i, dropX₀] using
            hy (embedIndex i) (mem_dropX₀_basis.1 hi)⟩
    exact hdrop.trans ((hequiv.isSolution_iff _).symm.trans
      (isSolution_auxDictionary_liftVec_iff A b c x))
  refine ⟨fun i hi => hfeas (embedIndex i) (mem_dropX₀_basis.1 hi), hsol_iff, fun x hx => ?_⟩
  rw [(slackDictionary_represents A b c).value_eq x
      (((slackDictionary_represents A b c).isSolution_iff x).1 ((hsol_iff x).1 hx)),
    dotProduct, Fin.sum_univ_add, Dictionary.value]
  dsimp only [dropX₀]
  simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm, add_left_comm, ← Finset.sum_add_distrib, ← Finset.univ_inter _ᶜ,
    ← Finset.sum_ite_mem, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, zero_mul, ite_self,
    Finset.sum_const_zero, add_zero, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
    true_and, Fin.addCases_left, ite_not]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rw [hx (Fin.castAdd m j) (mem_dropX₀_basis.2 (by simpa [Fin.addCases_left] using hj))]
    simp [dropX₀, mul_add, Finset.mul_sum, mul_assoc]
  · simp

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
  have hrep := (slackDictionary_represents A b c).of_equivalent hequivS
  obtain ⟨hx0, hAx, -⟩ := basicSolution_spec_of_equivalent A b c hequivS hfeas2
  have hr0 := D'.ray_nonneg hs hcoeff
  have h1 := hrep.mulVec_basicSolution
  have h2 := (hrep.isSolution_iff _).1 (D'.isSolution_add_smul_ray hs D'.isSolution_basicSolution 1)
  refine ⟨hx0, hAx, fun j => hr0 _, fun i => ?_, ?_⟩
  · have hi := congrFun h2 i
    rw [mulVec_add, one_smul, Pi.add_apply, h1, slackMatrix_mulVec] at hi
    have : 0 ≤ D'.ray s (Fin.natAdd n i) := hr0 _
    change ∑ j, A i j * D'.ray s (Fin.castAdd m j) ≤ 0
    linarith
  · have hv := D'.value_add_smul_ray hs D'.basicSolution 1
    rw [hrep.value_eq _ h2, hrep.value_eq _ h1, one_smul, dotProduct_add,
      show Fin.append c 0 ⬝ᵥ D'.ray s = c ⬝ᵥ fun j => D'.ray s (Fin.castAdd m j) by
        simp [dotProduct, Fin.sum_univ_add]] at hv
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
  | unbounded D s =>
    rcases (phaseOneDict A b).simplex_spec (phaseOneDict_feasible A b) with ⟨_, hD, -⟩ | ⟨-, hunb⟩
    · exact absurd (hsim.symm.trans hD) (by simp)
    · refine False.elim <| hunb <|
        (phaseOneDict A b).image_value_feasibleSet_eq (phaseOneDict_equivalent A b) ▸ ⟨0, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      rw [value_auxDictionary]
      exact neg_nonpos.2 (((Dictionary.mem_feasibleSet _).1 hz).2 _)
  | outOfFuel D => exact absurd hsim ((phaseOneDict A b).simplex_ne_outOfFuel
      (phaseOneDict_feasible A b) D)
  | optimal D =>
    dsimp only
    obtain ⟨hequiv1, hfeas1, -, hopt1⟩ :=
      (phaseOneDict A b).run_eq_optimal (phaseOneDict_feasible A b) hsim
    have hequiv_aux : (auxDictionary A b).Equivalent D :=
      (phaseOneDict_equivalent A b).symm.trans hequiv1
    split_ifs with hneg
    · obtain ⟨hy1, hy2, hy3⟩ :=
        slackDual_spec_of_equivalent (auxMatrix A) b (auxObj K n) hequiv_aux hopt1
      exact ⟨hy1, fun j => by simpa [vecMul, dotProduct, auxMatrix, auxObj] using hy2 j.castSucc,
        hy3.trans_lt hneg⟩
    · have hzero : D.objConst = 0 := le_antisymm (by
        rw [← D.value_basicSolution,
          hequiv_aux.symm.value_eq _ D.isSolution_basicSolution, value_auxDictionary]
        exact neg_nonpos.2 (D.feasible_iff_nonneg_basicSolution.1 hfeas1 _)) (not_lt.1 hneg)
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
  obtain ⟨hy, hyA, hyb⟩ := h ▸ twoPhase_spec A b c
  refine Set.eq_empty_iff_forall_notMem.2 fun x ⟨hx, hAx⟩ => hyb.not_ge ?_
  simpa [zero_dotProduct] using dotProduct_le_dotProduct_of_nonneg_of_mulVec_le hx hAx hy hyA

/-- An `unbounded` result of `twoPhase` certifies that the objective is not bounded above on the
primal feasible set. -/
theorem not_bddAbove_of_twoPhase_eq_unbounded {A : Matrix (Fin m) (Fin n) K}
    {b : Fin m → K} {c : Fin n → K} {x d : Fin n → K}
    (h : twoPhase A b c = .unbounded x d) :
    ¬BddAbove ((c ⬝ᵥ ·) '' {x | 0 ≤ x ∧ A *ᵥ x ≤ b}) := by
  obtain ⟨hx, hAx, hd, hAd, hcd⟩ := h ▸ twoPhase_spec A b c
  rintro ⟨M, hM⟩
  set t := (|M - c ⬝ᵥ x| + 1) / (c ⬝ᵥ d)
  have ht : 0 ≤ t := div_nonneg (add_nonneg (abs_nonneg _) zero_le_one) hcd.le
  have hle := hM ⟨x + t • d, ⟨fun j => add_nonneg (hx j) (mul_nonneg ht (hd j)), fun i => by
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hAx i, mul_nonpos_of_nonneg_of_nonpos ht (hAd i)]⟩, rfl⟩
  simp only [t, dotProduct_add, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hcd.ne'] at hle
  linarith [le_abs_self (M - c ⬝ᵥ x)]

/-- An `optimal` result of `twoPhase` certifies both that `c ⬝ᵥ x` is the primal maximum
(`IsGreatest`) and that `y ⬝ᵥ b` is the dual minimum (`IsLeast`). -/
theorem isGreatest_isLeast_of_twoPhase_eq_optimal {A : Matrix (Fin m) (Fin n) K}
    {b : Fin m → K} {c : Fin n → K} {x : Fin n → K} {y : Fin m → K}
    (h : twoPhase A b c = .optimal x y) :
    IsGreatest ((c ⬝ᵥ ·) '' {x | 0 ≤ x ∧ A *ᵥ x ≤ b}) (c ⬝ᵥ x) ∧
      IsLeast ((· ⬝ᵥ b) '' {y | 0 ≤ y ∧ c ≤ y ᵥ* A}) (y ⬝ᵥ b) := by
  obtain ⟨hx, hAx, hy, hcy, heq⟩ := h ▸ twoPhase_spec A b c
  exact ⟨⟨⟨x, ⟨hx, hAx⟩, rfl⟩, fun _ ⟨_, ⟨hx', hAx'⟩, h'⟩ =>
      h' ▸ heq ▸ dotProduct_le_dotProduct_of_nonneg_of_mulVec_le hx' hAx' hy hcy⟩,
    ⟨⟨y, ⟨hy, hcy⟩, rfl⟩, fun _ ⟨_, ⟨hy', hcy'⟩, h'⟩ =>
      h' ▸ heq ▸ dotProduct_le_dotProduct_of_nonneg_of_mulVec_le hx hAx hy' hcy'⟩⟩

end TwoPhase

end Cslib.Algorithms.Lean.Simplex
