/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.Farkas
public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Sum
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Feasibility-Query Primal–Dual Reduction for Linear Programming

This module formalizes the exact two-call reduction from linear-programming optimization
`max {c ⬝ᵥ x | A *ᵥ x ≤ b}` to linear-programming feasibility over any linearly ordered field `K`
([OpenAI2026StronglyPolynomialLP], Section 2 / Corollary 1.2).

The first feasibility call tests `A *ᵥ x ≤ b`, yielding either a sparse Farkas certificate or a
feasible base point `x₀`. The second call tests the joint primal–dual optimality system
`jointMatrix A b c *ᵥ (x, y) ≤ jointRhs b c` (`2 |I| + 2 |J| + 1` rows); feasibility yields a
primal–dual optimal pair of equal value, while infeasibility yields an improving ray `v` with
`A *ᵥ v ≤ 0` and `c ⬝ᵥ v = 1`. Weak duality is reused directly from
`Matrix.dotProduct_le_dotProduct_of_mulVec_le` in
`CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`.

## Main definitions

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.JointRow`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.jointMatrix`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.jointRhs`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.equationMultiplier`: joint primal–dual
  optimality feasibility system.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.FeasibilityReply`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.OptimizationReply`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.FeasibilityTree`: verified replies and
  adaptive feasibility-query trees.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.finish`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.optimize`: the adaptive two-call
  optimization reduction.

## Main results

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.joint_feasible_iff`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.joint_certificate`: primal–dual
  characterization of the joint system and its Farkas certificates.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.negative_ray_denominator`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.ray_of_multipliers`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.ray_exceeds`: extraction and
  unboundedness of a unit-gain improving ray.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.optimize_calls_le_two`: optimization
  uses at most two adaptive feasibility oracle calls.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP],
  Section 2 and Corollary 1.2
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.PrimalDual.{Basic,Matrix,Ray}`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial

open Matrix
open scoped BigOperators

section JointSystem

variable {I J K : Type*} [Fintype I] [Fintype J]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Five row blocks of the joint primal–dual system: primal constraints `A x ≤ b`, dual
nonnegativity `-y ≤ 0`, upper/lower bounds on `Aᵀ y = c`, and the zero-gap inequality
`b ⬝ᵥ y - c ⬝ᵥ x ≤ 0`. -/
abbrev JointRow (I J : Type*) := I ⊕ I ⊕ J ⊕ J ⊕ Unit

/-- Constraint matrix of the joint primal–dual optimality system on variables `(x, y)`. -/
@[expose] def jointMatrix [DecidableEq I] (A : Matrix I J K) (b : I → K) (c : J → K) :
    Matrix (JointRow I J) (J ⊕ I) K
  | .inl i => Sum.elim (A i) (fun _ => 0)
  | .inr (.inl i) => Sum.elim (fun _ => 0) (fun k => if k = i then -1 else 0)
  | .inr (.inr (.inl j)) => Sum.elim (fun _ => 0) (fun i => A i j)
  | .inr (.inr (.inr (.inl j))) => Sum.elim (fun _ => 0) (fun i => -A i j)
  | .inr (.inr (.inr (.inr _))) => Sum.elim (fun j => -c j) b

/-- Right-hand side of the joint primal–dual optimality system. -/
@[expose] def jointRhs (b : I → K) (c : J → K) : JointRow I J → K :=
  Sum.elim b (Sum.elim (fun _ => 0) (Sum.elim c (Sum.elim (-c) (fun _ => 0))))

/-- Row count `2 |I| + 2 |J| + 1` of the joint primal–dual system. -/
@[scoped grind =]
theorem card_joint_rows :
    Fintype.card (JointRow I J) = 2 * Fintype.card I + 2 * Fintype.card J + 1 := by
  simp [JointRow]
  omega

/-- Feasibility of the joint system is equivalent to primal feasibility, dual feasibility, and
nonpositive duality gap `b ⬝ᵥ y ≤ c ⬝ᵥ x`. -/
theorem joint_feasible_iff [DecidableEq I] (A : Matrix I J K) (b : I → K) (c : J → K)
    (z : J ⊕ I → K) :
    jointMatrix A b c *ᵥ z ≤ jointRhs b c ↔
      A *ᵥ (z ∘ Sum.inl) ≤ b ∧ 0 ≤ z ∘ Sum.inr ∧ Aᵀ *ᵥ (z ∘ Sum.inr) = c ∧
      b ⬝ᵥ (z ∘ Sum.inr) ≤ c ⬝ᵥ (z ∘ Sum.inl) := by
  simp only [Pi.le_def, Sum.forall, jointMatrix, jointRhs, Matrix.mulVec,
    dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    Pi.zero_apply, Pi.neg_apply, Matrix.transpose_apply, funext_iff, ite_mul, one_mul,
    zero_mul, neg_mul, Finset.sum_const_zero, Finset.sum_neg_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, add_zero, zero_add,
    neg_nonpos, neg_le_neg_iff]
  constructor
  · rintro ⟨hp, hn, hupper, hlower, hgap⟩
    exact ⟨hp, hn, fun j => le_antisymm (hupper j) (hlower j), by linarith [hgap ()]⟩
  · rintro ⟨hp, hn, heq, hgap⟩
    exact ⟨hp, hn, fun j => (heq j).le, fun j => (heq j).ge, fun _ => by linarith⟩

/-- Signed multiplier combining the upper and lower dual-equation blocks of a joint certificate. -/
@[expose] def equationMultiplier (s : JointRow I J → K) (j : J) : K :=
  s (.inr (.inr (.inl j))) - s (.inr (.inr (.inr (.inl j))))

/-- Column annihilation and negative right-hand-side inner product for a joint Farkas multiplier
yield the three primal–dual ray identities. -/
theorem joint_certificate [DecidableEq I] (A : Matrix I J K) (b : I → K) (c : J → K)
    (s : JointRow I J → K) (hz : (jointMatrix A b c)ᵀ *ᵥ s = 0)
    (hneg : jointRhs b c ⬝ᵥ s < 0) :
    let θ := s (.inr (.inr (.inr (.inr ()))))
    Aᵀ *ᵥ (s ∘ Sum.inl) = θ • c ∧
    A *ᵥ equationMultiplier s + θ • b = s ∘ Sum.inr ∘ Sum.inl ∧
    b ⬝ᵥ (s ∘ Sum.inl) + c ⬝ᵥ equationMultiplier s < 0 := by
  dsimp only
  have h := congrFun hz
  constructor
  · funext j
    have h' : (∑ i, A i j * s (.inl i)) + -(c j * s (.inr (.inr (.inr (.inr ()))))) = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, jointMatrix] using h (.inl j)
    change (∑ i, A i j * s (.inl i)) = _
    simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using eq_of_sub_eq_zero (show
      (∑ i, A i j * s (.inl i)) - c j * s (.inr (.inr (.inr (.inr ())))) = 0 by linarith)
  constructor
  · funext i
    have h' : -s (.inr (.inl i)) + ((∑ j, A i j * s (.inr (.inr (.inl j)))) +
        ((∑ j, -(A i j * s (.inr (.inr (.inr (.inl j)))))) +
          b i * s (.inr (.inr (.inr (.inr ())))))) = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, jointMatrix, ite_mul] using
        h (.inr i)
    simp only [Matrix.mulVec, dotProduct, equationMultiplier, mul_sub, Finset.sum_sub_distrib,
      Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_neg_distrib] at h' ⊢
    linarith
  · simpa [jointRhs, dotProduct, Fintype.sum_sum_type, equationMultiplier, mul_sub,
      mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, Function.comp_apply,
      sub_eq_add_neg, add_assoc] using hneg

/-- Weak duality in transpose form `Aᵀ *ᵥ y = c`, derived directly from
`Matrix.dotProduct_le_dotProduct_of_mulVec_le`. -/
theorem weak_duality_transpose {A : Matrix I J K} {b y : I → K} {c x : J → K}
    (hx : A *ᵥ x ≤ b) (hy : 0 ≤ y) (hdual : Aᵀ *ᵥ y = c) : c ⬝ᵥ x ≤ b ⬝ᵥ y := by
  rw [Matrix.mulVec_transpose] at hdual
  simpa only [dotProduct_comm b y] using Matrix.dotProduct_le_dotProduct_of_mulVec_le hx hy hdual

/-- Given a primal feasible point `x₀`, any Farkas certificate of the joint system has `θ = 0`
and strictly negative objective denominator `c ⬝ᵥ f < 0`. -/
theorem negative_ray_denominator {A : Matrix I J K} {x₀ f c : J → K} {l μ b : I → K} {θ : K}
    (hfeas : A *ᵥ x₀ ≤ b) (hl : 0 ≤ l) (hμ : 0 ≤ μ) (hθ : 0 ≤ θ)
    (hdual : Aᵀ *ᵥ l = θ • c) (hprimal : A *ᵥ f + θ • b = μ)
    (hneg : b ⬝ᵥ l + c ⬝ᵥ f < 0) :
    A *ᵥ f = μ ∧ c ⬝ᵥ f < 0 := by
  have hprod : l ⬝ᵥ μ = θ * (b ⬝ᵥ l + c ⬝ᵥ f) := by
    rw [← hprimal, dotProduct_add, dotProduct_mulVec, ← mulVec_transpose, hdual,
      smul_dotProduct, dotProduct_smul, dotProduct_comm l b, smul_eq_mul, smul_eq_mul]
    ring
  have hzero : θ = 0 := by
    by_contra hn
    have hlt := mul_neg_of_pos_of_neg (lt_of_le_of_ne hθ (Ne.symm hn)) hneg
    exact (not_lt_of_ge (dotProduct_nonneg_of_nonneg hl hμ)) (hprod.trans_lt hlt)
  subst θ
  simp only [zero_smul, add_zero] at hdual hprimal
  have hlb : 0 ≤ b ⬝ᵥ l := by
    simpa only [zero_dotProduct] using weak_duality_transpose hfeas hl hdual
  exact ⟨hprimal, by linarith⟩

/-- Normalizing a joint Farkas certificate produces an improving recession ray `v` with
`A *ᵥ v ≤ 0` and unit objective gain `c ⬝ᵥ v = 1`. -/
theorem ray_of_multipliers {A : Matrix I J K} {x₀ f c : J → K} {l μ b : I → K} {θ : K}
    (hfeas : A *ᵥ x₀ ≤ b) (hl : 0 ≤ l) (hμ : 0 ≤ μ) (hθ : 0 ≤ θ)
    (hdual : Aᵀ *ᵥ l = θ • c) (hprimal : A *ᵥ f + θ • b = μ)
    (hneg : b ⬝ᵥ l + c ⬝ᵥ f < 0) :
    A *ᵥ ((c ⬝ᵥ f)⁻¹ • f) ≤ 0 ∧ c ⬝ᵥ ((c ⬝ᵥ f)⁻¹ • f) = 1 := by
  obtain ⟨hprimal, hcf⟩ := negative_ray_denominator hfeas hl hμ hθ hdual hprimal hneg
  constructor
  · rw [mulVec_smul, hprimal]
    intro i
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hcf.le) (hμ i)
  · rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hcf.ne]

end JointSystem

section TwoCallReduction

universe u v

section Replies

variable {K : Type u} [Field K] [LinearOrder K]
variable {I J : Type} [Fintype I] [Fintype J]

/-- A sparse Farkas certificate rules out every primal feasible point. -/
theorem SparseCertificate.excludes [IsStrictOrderedRing K] {A : Matrix I J K} {b y : I → K}
    (h : SparseCertificate A b y) (x : J → K) : ¬ A *ᵥ x ≤ b := by
  intro hx
  have hbound := weak_duality_transpose hx h.nonnegative h.annihilates
  rw [zero_dotProduct] at hbound
  exact (not_le_of_gt h.negative) hbound

/-- Verified outcome of a feasibility solver on `A *ᵥ x ≤ b`. -/
inductive FeasibilityReply (A : Matrix I J K) (b : I → K)
  /-- A verified primal feasible point `x`. -/
  | feasible (x : J → K) (hx : A *ᵥ x ≤ b)
  /-- A verified sparse Farkas certificate `y`. -/
  | infeasible (y : I → K) (hy : SparseCertificate A b y)

/-- Verified outcome of an optimization solver for `max {c ⬝ᵥ x | A *ᵥ x ≤ b}`. -/
inductive OptimizationReply (A : Matrix I J K) (b : I → K) (c : J → K)
  /-- The primal system is infeasible, certified by `y`. -/
  | infeasible (y : I → K) (hy : SparseCertificate A b y)
  /-- Finite attained optimum with primal `x`, dual `y`, and shared objective `value`. -/
  | optimal (x : J → K) (y : I → K) (value : K)
      (primal : A *ᵥ x ≤ b) (nonnegative : 0 ≤ y) (dual : Aᵀ *ᵥ y = c)
      (primalValue : c ⬝ᵥ x = value) (dualValue : b ⬝ᵥ y = value)
      (maximal : ∀ x', A *ᵥ x' ≤ b → c ⬝ᵥ x' ≤ value)
      (minimal : ∀ y', 0 ≤ y' → Aᵀ *ᵥ y' = c → value ≤ b ⬝ᵥ y')
  /-- Unbounded objective with feasible base point `x₀` and unit-gain recession ray `v`. -/
  | unbounded (x₀ v : J → K) (base : A *ᵥ x₀ ≤ b)
      (ray : A *ᵥ v ≤ 0) (unitGain : c ⬝ᵥ v = 1)

/-- Adaptive decision tree making at most `n` feasibility queries over the ordered field `K`. -/
inductive FeasibilityTree (K : Type u) [Field K] [LinearOrder K]
    (α : Type v) : ℕ → Type (max 1 u v)
  /-- Terminal answer using zero additional queries. -/
  | done {n : ℕ} (a : α) : FeasibilityTree K α n
  /-- Issue one feasibility query `(A, b)` and branch on its verified reply. -/
  | query {n : ℕ} {R C : Type} [Fintype R] [Fintype C] (A : Matrix R C K) (b : R → K)
      (next : FeasibilityReply A b → FeasibilityTree K α n) : FeasibilityTree K α (n + 1)

variable {α : Type v}

/-- Execute a feasibility query tree with a uniform feasibility solver, returning the answer and
the exact number of queries made along the execution path. -/
@[expose] def FeasibilityTree.run
    (solver : ∀ {R C : Type} [Fintype R] [Fintype C] (A : Matrix R C K) (b : R → K),
      FeasibilityReply A b) :
    {n : ℕ} → FeasibilityTree K α n → α × ℕ
  | _, .done a => (a, 0)
  | _, @FeasibilityTree.query _ _ _ _ _ R C iR iC A b next =>
      let answer := (next (@solver R C iR iC A b)).run solver
      (answer.1, answer.2 + 1)

/-- The executed query count never exceeds the tree's depth index `n`. -/
theorem FeasibilityTree.run_calls_le
    (solver : ∀ {R C : Type} [Fintype R] [Fintype C] (A : Matrix R C K) (b : R → K),
      FeasibilityReply A b) {n : ℕ} (p : FeasibilityTree K α n) : (p.run solver).2 ≤ n := by
  induction p with
  | done => exact Nat.zero_le _
  | query A b next ih => exact Nat.succ_le_succ (ih (solver A b))

end Replies

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I J : Type} [Fintype I] [Fintype J]

/-- Decode the second feasibility reply (on the joint system) using the feasible base point `x₀`
from the first call. -/
@[expose] def finish [DecidableEq I] (A : Matrix I J K) (b : I → K) (c x₀ : J → K)
    (hx₀ : A *ᵥ x₀ ≤ b) :
    FeasibilityReply (jointMatrix A b c) (jointRhs b c) → OptimizationReply A b c
  | .feasible z hz =>
    let ⟨hx, hy, hdual, hgap⟩ := (joint_feasible_iff A b c z).1 hz
    let heq := le_antisymm hgap (weak_duality_transpose hx hy hdual)
    .optimal _ _ _ hx hy hdual rfl heq
      (fun _ hx' => (weak_duality_transpose hx' hy hdual).trans_eq heq)
      (fun _ hy' hd' => weak_duality_transpose hx hy' hd')
  | .infeasible s hs =>
    let ⟨hdual, hprimal, hneg⟩ := joint_certificate A b c s hs.annihilates hs.negative
    let ⟨hray, hgain⟩ := ray_of_multipliers hx₀
      (fun i => hs.nonnegative (.inl i)) (fun i => hs.nonnegative (.inr (.inl i)))
      (hs.nonnegative (.inr (.inr (.inr (.inr ()))))) hdual hprimal hneg
    .unbounded x₀ _ hx₀ hray hgain

/-- Two-query adaptive optimization algorithm: test primal feasibility first, and if feasible,
solve the joint primal–dual feasibility system. -/
@[expose] def optimize [DecidableEq I] (A : Matrix I J K) (b : I → K) (c : J → K) :
    FeasibilityTree K (OptimizationReply A b c) 2 :=
  .query A b fun
    | .infeasible y hy => .done (.infeasible y hy)
    | .feasible x₀ hx₀ => .query (jointMatrix A b c) (jointRhs b c)
        (fun answer => .done (finish A b c x₀ hx₀ answer))

/-- Exact two-call reduction bound: LP optimization requires at most `2` feasibility queries. -/
theorem optimize_calls_le_two [DecidableEq I] (A : Matrix I J K) (b : I → K) (c : J → K)
    (solver : ∀ {R C : Type} [Fintype R] [Fintype C] (M : Matrix R C K) (r : R → K),
      FeasibilityReply M r) :
    ((optimize A b c).run solver).2 ≤ 2 :=
  (optimize A b c).run_calls_le solver

omit [Fintype I] in
/-- A feasible base point together with a unit-gain recession ray achieves arbitrarily large
feasible objective values. -/
theorem ray_exceeds (A : Matrix I J K) (b : I → K) (c x₀ v : J → K)
    (hx : A *ᵥ x₀ ≤ b) (hv : A *ᵥ v ≤ 0) (hg : c ⬝ᵥ v = 1) (target : K) :
    ∃ x, A *ᵥ x ≤ b ∧ target < c ⬝ᵥ x := by
  let t := max 0 (target - c ⬝ᵥ x₀) + 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  refine ⟨x₀ + t • v, ?_, ?_⟩
  · rw [mulVec_add, mulVec_smul]
    intro i
    change (A *ᵥ x₀) i + t * (A *ᵥ v) i ≤ b i
    have := mul_nonpos_of_nonneg_of_nonpos ht (hv i)
    linarith [hx i]
  · rw [dotProduct_add, dotProduct_smul, hg, smul_eq_mul, mul_one]
    dsimp [t]
    linarith [le_max_right (0 : K) (target - c ⬝ᵥ x₀)]

end TwoCallReduction

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial
