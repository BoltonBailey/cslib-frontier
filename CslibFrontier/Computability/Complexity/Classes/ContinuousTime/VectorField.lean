/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import CslibFrontier.Computability.Circuit.Boolean.UniformFanIn
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Uniform elementary vector fields for continuous-time computation

This module formalizes the syntax, polynomial semantics, syntactic elementary-formula
restrictions, binary serialization, and Boolean circuit uniformity machinery for the
continuous-time ODE model of
[Ben-Hur, Siegelmann, and Fishman, §§4 and 7][BenHurSiegelmannFishman2002].

## Vector fields and permitted operations

A `VectorFieldExpr d p` represents one coordinate of an autonomous polynomial vector field on `d`
real state variables `x : Fin d → ℝ` and `p` binary-encoded rational input parameters
`u : Fin p → ℚ`, built from variables, parameters, rational constants, negation, binary addition,
binary multiplication, and finite unbounded-arity sums `sum k es`. Every `VectorFieldFormula`
evaluates to a `C¹` function (`contDiff_evalField`), giving uniqueness of forward integral curves.

Two formula depth measures resolve the uniformity conventions for `CLOG`:

* `VectorFieldExpr.depth` counts an unbounded fan-in `sum` as one level, matching the
  constant-depth `AC⁰`-style operations suggested in
  [Ben-Hur, Siegelmann, and Fishman, §7][BenHurSiegelmannFishman2002].
* `VectorFieldExpr.binaryDepth` counts `sum k es` by the balanced binary tree depth `⌈log₂ k⌉`,
  matching the fan-in-two `NC¹`-formula description in the
  [Complexity Zoo](https://complexityzoo.net/Complexity_Zoo:C#clog).

`binaryDepth_le_depth_mul_clog_size` shows that any constant-depth, polynomial-size expression
family automatically has `O(log k)` binary depth (`hasFormulaDepth_nc1_of_ac0`).

## Syntactic elementary-formula restriction

`IsElementaryFamily` enforces four uniform algebraic constraints on
`toMvPolynomial (F k i) ∈ ℚ[x, u]`:

1. every rational constant in `F k i` belongs to one fixed finite set `constSet : Finset ℚ`;
2. `totalDegree ≤ degBound` uniformly in `k` (ruling out repeated-squaring towers);
3. every monomial coefficient satisfies `|coeff m| ≤ coeffBound` uniformly in `k` (ruling out
   growing constants and duplicated sums);
4. `NoParamMultiplier`: no non-constant parameter-only polynomial `q ∈ ℚ[u]` divides
   `toMvPolynomial (F k i)` in `ℚ[x, u]` (ruling out direct parameter multipliers `q(u) * G(x; u)`).

Syntactic conditions on `F` alone do not rule out fast clocks smuggled through unbounded
parameters, auxiliary state amplitudes, zero-trajectory perturbations `u₀ * G + y`, gated
state-sum multipliers `(w + δ) * G(K(x) z)`, or high-gain feedforward readouts
`r' = (∑ x_j) * z - r`; those dynamical fast-clock attacks are excluded by the uniform parameter,
state, speed, trajectory Jacobian `ℓ₁` operator-norm, spectral, and precision lower bounds in
`ContinuousTimeSystem`.

## Circuit uniformity

`BitComputableIn 𝒞 encIn encOut f` lifts any Boolean language class `𝒞 : Set (Language Bool)` to
polynomially length-bounded functions via their output-bit and output-length languages over
`encProd encUnary encIn`. This reuses `Cslib.Circuits.Boolean.LogspaceUniformAC 0`,
`LogspaceUniformNC 1`, and `LogspaceUniformNCAll` directly: `ac0Discipline` captures §7's `AC⁰`
operations and `AC⁰` initialization, `nc1Discipline` captures the Complexity Zoo's `NC¹` formula
discipline with `NC¹` initialization (tightening Def. 4.3's `NC` initialization per §7 so `init`
cannot precompute `NC` problems at `t = 0`), and `cpDiscipline` captures the §4 `CP` uniformity
with `NC` initialization.

## Main definitions

* `Cslib.Complexity.ContinuousTime.VectorFieldExpr`,
  `Cslib.Complexity.ContinuousTime.VectorFieldFormula`: syntactic vector fields with rational
  constants and binary-encoded rational parameters.
* `Cslib.Complexity.ContinuousTime.VectorFieldExpr.eval`,
  `Cslib.Complexity.ContinuousTime.evalField`,
  `Cslib.Complexity.ContinuousTime.VectorFieldExpr.toMvPolynomial`: real and polynomial semantics.
* `Cslib.Complexity.ContinuousTime.VectorFieldExpr.depth`,
  `Cslib.Complexity.ContinuousTime.VectorFieldExpr.binaryDepth`: `AC⁰`-style and `NC¹`-style
  depths.
* `Cslib.Complexity.ContinuousTime.NoParamMultiplier`,
  `Cslib.Complexity.ContinuousTime.IsElementaryFamily`: syntactic elementary-formula restriction.
* `Cslib.Complexity.ContinuousTime.encFieldSpec`: binary serialization of vector field formulas.
* `Cslib.Complexity.ContinuousTime.BitComputableIn`,
  `Cslib.Complexity.ContinuousTime.UniformityDiscipline`, `ac0Discipline`, `nc1Discipline`,
  `cpDiscipline`: uniformity predicates tied to the library's Boolean circuit classes.

## Main results

* `Cslib.Complexity.ContinuousTime.contDiff_evalField`: every vector field formula evaluates to a
  `C¹` map on `Fin d → ℝ`.
* `Cslib.Complexity.ContinuousTime.VectorFieldExpr.binaryDepth_le_depth_mul_clog_size`:
  `AC⁰`-depth polynomial-size expressions have `O(log)` fan-in-two depth.
* `Cslib.Complexity.ContinuousTime.not_noParamMultiplier_mul_nonconst`,
  `Cslib.Complexity.ContinuousTime.not_isElementaryFamily_of_unbounded_coeff`: direct parameter
  and coefficient-growth fast-clock attacks violate `IsElementaryFamily`.
* `Cslib.Complexity.ContinuousTime.countable_setOf_bitComputableIn`: countable circuit classes
  yield only countably many bit-computable functions.
* `Cslib.Complexity.ContinuousTime.hasFormulaDepth_nc1_of_ac0`: §7 `AC⁰` polynomial-size depth
  embeds into `NC¹` logarithmic binary depth.

## References

* [A. Ben-Hur, H. T. Siegelmann, S. Fishman, *A Theory of Complexity for Continuous Time Systems*,
  §§4 and 7][BenHurSiegelmannFishman2002]
-/

public section

namespace Cslib.Complexity.ContinuousTime

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Vector field expression syntax and semantics -/

/-- An elementary algebraic expression for one coordinate of a vector field on `d` real state
variables and `p` rational input parameters, with rational constants and finite sums. -/
inductive VectorFieldExpr (d p : ℕ) : Type where
  /-- State variable `x_i`. -/
  | var (i : Fin d)
  /-- Input parameter `u_j` (binary-encoded rational or integer). -/
  | param (j : Fin p)
  /-- Rational constant `q`. -/
  | const (q : ℚ)
  /-- Unary negation `-e`. -/
  | neg (e : VectorFieldExpr d p)
  /-- Binary addition `e₁ + e₂`. -/
  | add (e₁ e₂ : VectorFieldExpr d p)
  /-- Binary multiplication `e₁ * e₂`. -/
  | mul (e₁ e₂ : VectorFieldExpr d p)
  /-- Unbounded-arity finite sum `∑ j : Fin k, es j`. -/
  | sum (k : ℕ) (es : Fin k → VectorFieldExpr d p)

/-- A vector field formula on `d` state coordinates and `p` rational input parameters gives one
`VectorFieldExpr d p` per coordinate. -/
abbrev VectorFieldFormula (d p : ℕ) : Type := Fin d → VectorFieldExpr d p

namespace VectorFieldExpr

variable {d p : ℕ}

/-- Subtraction `e₁ - e₂` as `e₁ + (-e₂)`. -/
@[expose] def sub (e₁ e₂ : VectorFieldExpr d p) : VectorFieldExpr d p :=
  .add e₁ (.neg e₂)

/-- Real-valued evaluation of a `VectorFieldExpr d p` at rational parameters `u` and state `x`. -/
@[expose] def eval (u : Fin p → ℚ) (x : Fin d → ℝ) : VectorFieldExpr d p → ℝ
  | .var i => x i
  | .param j => (u j : ℝ)
  | .const q => (q : ℝ)
  | .neg e => -eval u x e
  | .add e₁ e₂ => eval u x e₁ + eval u x e₂
  | .mul e₁ e₂ => eval u x e₁ * eval u x e₂
  | .sum _ es => ∑ j, eval u x (es j)

/-- Evaluation of `sub` is subtraction. -/
@[simp] theorem eval_sub (u : Fin p → ℚ) (x : Fin d → ℝ) (e₁ e₂ : VectorFieldExpr d p) :
    (e₁.sub e₂).eval u x = e₁.eval u x - e₂.eval u x := by
  simp [sub, eval, sub_eq_add_neg]

/-- Exact multivariate polynomial in `ℚ[x_0, ..., x_{d-1}, u_0, ..., u_{p-1}]` denoted by an
expression, with state variables on `Sum.inl` and input parameters on `Sum.inr`. -/
@[expose] noncomputable def toMvPolynomial :
    VectorFieldExpr d p → MvPolynomial (Fin d ⊕ Fin p) ℚ
  | .var i => MvPolynomial.X (.inl i)
  | .param j => MvPolynomial.X (.inr j)
  | .const q => MvPolynomial.C q
  | .neg e => -toMvPolynomial e
  | .add e₁ e₂ => toMvPolynomial e₁ + toMvPolynomial e₂
  | .mul e₁ e₂ => toMvPolynomial e₁ * toMvPolynomial e₂
  | .sum _ es => ∑ j, toMvPolynomial (es j)

/-- Polynomial of `sub` is subtraction. -/
@[simp] theorem toMvPolynomial_sub (e₁ e₂ : VectorFieldExpr d p) :
    (e₁.sub e₂).toMvPolynomial = e₁.toMvPolynomial - e₂.toMvPolynomial := by
  simp [sub, toMvPolynomial, sub_eq_add_neg]

private theorem contDiff_eval (u : Fin p → ℚ) :
    ∀ e : VectorFieldExpr d p, ContDiff ℝ 1 (fun y => e.eval u y)
  | .var i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).contDiff
  | .param _ => contDiff_const
  | .const _ => contDiff_const
  | .neg e => (contDiff_eval u e).neg
  | .add e₁ e₂ => (contDiff_eval u e₁).add (contDiff_eval u e₂)
  | .mul e₁ e₂ => (contDiff_eval u e₁).mul (contDiff_eval u e₂)
  | .sum _ es => ContDiff.sum fun j _ => contDiff_eval u (es j)

/-! ### Size, depth, and binary depth -/

/-- Total node count of an expression. -/
@[expose] def size : VectorFieldExpr d p → ℕ
  | .var _ => 1
  | .param _ => 1
  | .const _ => 1
  | .neg e => e.size + 1
  | .add e₁ e₂ => e₁.size + e₂.size + 1
  | .mul e₁ e₂ => e₁.size + e₂.size + 1
  | .sum _ es => (∑ j, (es j).size) + 1

/-- Every expression has size at least `1`. -/
theorem one_le_size : ∀ e : VectorFieldExpr d p, 1 ≤ e.size
  | .var _ | .param _ | .const _ => le_rfl
  | .neg _ | .add _ _ | .mul _ _ | .sum _ _ => Nat.le_add_left 1 _

/-- Algebraic depth counting each unbounded-arity `sum` as one level (`AC⁰`-style depth). -/
@[expose] def depth : VectorFieldExpr d p → ℕ
  | .var _ => 0
  | .param _ => 0
  | .const _ => 0
  | .neg e => e.depth + 1
  | .add e₁ e₂ => max e₁.depth e₂.depth + 1
  | .mul e₁ e₂ => max e₁.depth e₂.depth + 1
  | .sum _ es => Finset.univ.sup (fun j => (es j).depth) + 1

/-- Fan-in-two formula depth where `sum k es` is charged its balanced binary addition-tree depth
`⌈log₂ k⌉ + 1` (`NC¹`-style formula depth). -/
@[expose] def binaryDepth : VectorFieldExpr d p → ℕ
  | .var _ => 0
  | .param _ => 0
  | .const _ => 0
  | .neg e => e.binaryDepth + 1
  | .add e₁ e₂ => max e₁.binaryDepth e₂.binaryDepth + 1
  | .mul e₁ e₂ => max e₁.binaryDepth e₂.binaryDepth + 1
  | .sum k es => Finset.univ.sup (fun j => (es j).binaryDepth) + Nat.clog 2 k + 1

/-- Every expression's binary formula depth is bounded by its unbounded-sum depth times
`⌈log₂ (size + 1)⌉ + 1`. Thus constant-depth polynomial-size `AC⁰` formulas automatically have
logarithmic `NC¹` binary depth. -/
theorem binaryDepth_le_depth_mul_clog_size (e : VectorFieldExpr d p) :
    e.binaryDepth ≤ e.depth * (Nat.clog 2 (e.size + 1) + 1) := by
  have hgen : ∀ (e : VectorFieldExpr d p) (S : ℕ), e.size ≤ S →
      e.binaryDepth ≤ e.depth * (Nat.clog 2 (S + 1) + 1) := by
    intro e
    induction e with
    | var _ | param _ | const _ => intro _ _; simp [binaryDepth, depth]
    | neg e ih =>
      intro S hS
      have hsub := ih S ((Nat.le_succ _).trans hS)
      simp only [binaryDepth, depth, Nat.add_mul, one_mul]
      omega
    | add e₁ e₂ ih₁ ih₂ | mul e₁ e₂ ih₁ ih₂ =>
      intro S hS
      simp only [size] at hS
      have h₁ := ih₁ S (by omega)
      have h₂ := ih₂ S (by omega)
      have hmax : max e₁.binaryDepth e₂.binaryDepth ≤
          max e₁.depth e₂.depth * (Nat.clog 2 (S + 1) + 1) :=
        max_le (h₁.trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
          (h₂.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
      simp only [binaryDepth, depth, Nat.add_mul, one_mul]
      omega
    | sum k es ih =>
      intro S hS
      simp only [size] at hS
      have hlen : k ≤ S + 1 := by
        have hk : k ≤ ∑ j : Fin k, (es j).size := by
          calc
            k = ∑ _j : Fin k, (1 : ℕ) := by simp
            _ ≤ ∑ j : Fin k, (es j).size := Finset.sum_le_sum fun j _ => one_le_size (es j)
        omega
      have hclog : Nat.clog 2 k ≤ Nat.clog 2 (S + 1) := Nat.clog_mono_right 2 hlen
      have hchildren : Finset.univ.sup (fun j => (es j).binaryDepth) ≤
          Finset.univ.sup (fun j => (es j).depth) * (Nat.clog 2 (S + 1) + 1) := by
        refine Finset.sup_le fun j _ => ?_
        have hsum_le : (es j).size ≤ ∑ i : Fin k, (es i).size :=
          Finset.single_le_sum (f := fun i : Fin k => (es i).size)
            (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
        exact (ih j S (by omega)).trans (Nat.mul_le_mul_right _
          (Finset.le_sup (f := fun i => (es i).depth) (Finset.mem_univ j)))
      simp only [binaryDepth, depth, Nat.add_mul, one_mul]
      omega
  exact hgen e e.size le_rfl

/-! ### Constants -/

/-- The finite set of rational constants occurring syntactically in an expression. -/
@[expose] def consts : VectorFieldExpr d p → Finset ℚ
  | .var _ => ∅
  | .param _ => ∅
  | .const q => {q}
  | .neg e => e.consts
  | .add e₁ e₂ => e₁.consts ∪ e₂.consts
  | .mul e₁ e₂ => e₁.consts ∪ e₂.consts
  | .sum _ es => Finset.univ.biUnion fun j => (es j).consts

/-- `consts` of `sub` is the union of the operands' constants. -/
@[simp] theorem consts_sub (e₁ e₂ : VectorFieldExpr d p) :
    (e₁.sub e₂).consts = e₁.consts ∪ e₂.consts := rfl

end VectorFieldExpr

/-- Evaluate a `VectorFieldFormula d p` at rational parameters `u` and real state `x`. -/
@[expose] def evalField {d p : ℕ} (F : VectorFieldFormula d p) (u : Fin p → ℚ)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => (F i).eval u x

/-- Every `VectorFieldFormula d p` evaluates to a `C¹` function on `Fin d → ℝ`. -/
theorem contDiff_evalField {d p : ℕ} (F : VectorFieldFormula d p) (u : Fin p → ℚ) :
    ContDiff ℝ 1 (evalField F u) :=
  contDiff_pi.mpr fun i => VectorFieldExpr.contDiff_eval u (F i)

/-! ### Elementary-formula restriction -/

/-- A vector-field polynomial `P ∈ ℚ[x, u]` has no direct parameter-only factor when every
parameter-only polynomial `q ∈ ℚ[u]` dividing `P` in `ℚ[x, u]` is constant
(`q.totalDegree = 0`). -/
@[expose] def NoParamMultiplier {d p : ℕ} (P : MvPolynomial (Fin d ⊕ Fin p) ℚ) : Prop :=
  ∀ q : MvPolynomial (Fin p) ℚ, MvPolynomial.rename Sum.inr q ∣ P → q.totalDegree = 0

/-- Multiplying any polynomial by a non-constant parameter polynomial `q(u)` (`0 < q.totalDegree`)
always violates `NoParamMultiplier`. -/
theorem not_noParamMultiplier_mul_nonconst {d p : ℕ} (q : MvPolynomial (Fin p) ℚ)
    (hq : 0 < q.totalDegree) (G : MvPolynomial (Fin d ⊕ Fin p) ℚ) :
    ¬ NoParamMultiplier (MvPolynomial.rename Sum.inr q * G) := by
  intro h
  have hzero := h q (dvd_mul_right _ _)
  omega

private theorem rename_inr_dvd_evalState {d p : ℕ} {q : MvPolynomial (Fin p) ℚ}
    {P : MvPolynomial (Fin d ⊕ Fin p) ℚ} (hdvd : MvPolynomial.rename Sum.inr q ∣ P)
    (v : Fin d → ℚ) :
    q ∣ MvPolynomial.eval₂ MvPolynomial.C
      (Sum.elim (fun i => MvPolynomial.C (v i)) MvPolynomial.X) P := by
  obtain ⟨r, rfl⟩ := hdvd
  let φ : MvPolynomial (Fin d ⊕ Fin p) ℚ →+* MvPolynomial (Fin p) ℚ :=
    MvPolynomial.eval₂Hom MvPolynomial.C
      (Sum.elim (fun i => MvPolynomial.C (v i)) MvPolynomial.X)
  have hq : φ (MvPolynomial.rename Sum.inr q) = q := by
    change MvPolynomial.eval₂ MvPolynomial.C
      (Sum.elim (fun i => MvPolynomial.C (v i)) MvPolynomial.X)
      (MvPolynomial.rename Sum.inr q) = q
    rw [MvPolynomial.eval₂_rename]
    simpa only [Function.comp_def, Sum.elim_inr] using MvPolynomial.eval₂_eta q
  exact ⟨φ r, by rw [MvPolynomial.eval₂_mul]; exact congrArg (· * φ r) hq⟩

/-- If substituting `x ↦ v` into `P` produces a nonzero rational constant `c ≠ 0`, then
`NoParamMultiplier P` holds. -/
theorem noParamMultiplier_of_eval_state_eq_C {d p : ℕ} {P : MvPolynomial (Fin d ⊕ Fin p) ℚ}
    (v : Fin d → ℚ) {c : ℚ} (hc : c ≠ 0)
    (heval : MvPolynomial.eval₂ MvPolynomial.C
      (Sum.elim (fun i => MvPolynomial.C (v i)) MvPolynomial.X) P = MvPolynomial.C c) :
    NoParamMultiplier P := by
  intro q hdvd
  obtain ⟨r, hr⟩ := rename_inr_dvd_evalState hdvd v
  rw [heval] at hr
  have hq0 : q ≠ 0 := by rintro rfl; simp [hc] at hr
  have hr0 : r ≠ 0 := by rintro rfl; simp [hc] at hr
  have hdeg : q.totalDegree + r.totalDegree = 0 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hq0 hr0, ← hr, MvPolynomial.totalDegree_C]
  omega

/-- A linear relaxation coordinate `u_j - x_i` satisfies `NoParamMultiplier`. -/
theorem noParamMultiplier_param_sub_var {d p : ℕ} (i : Fin d) (j : Fin p) :
    NoParamMultiplier (MvPolynomial.X (R := ℚ) (Sum.inr j) - MvPolynomial.X (Sum.inl i)) := by
  intro q hdvd
  have hdiv0 := rename_inr_dvd_evalState hdvd (fun _ => 0)
  have hdiv1 := rename_inr_dvd_evalState hdvd (fun _ => 1)
  have h0 : MvPolynomial.eval₂ MvPolynomial.C
      (Sum.elim (fun _ : Fin d => (MvPolynomial.C (0 : ℚ) : MvPolynomial (Fin p) ℚ))
        MvPolynomial.X)
      (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl i)) = MvPolynomial.X j := by
    simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, Sum.elim_inr, Sum.elim_inl,
      map_zero, sub_zero]
  have h1 : MvPolynomial.eval₂ MvPolynomial.C
      (Sum.elim (fun _ : Fin d => (MvPolynomial.C (1 : ℚ) : MvPolynomial (Fin p) ℚ))
        MvPolynomial.X)
      (MvPolynomial.X (Sum.inr j) - MvPolynomial.X (Sum.inl i)) = MvPolynomial.X j - 1 := by
    simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, Sum.elim_inr, Sum.elim_inl, map_one]
  rw [h0] at hdiv0
  rw [h1] at hdiv1
  have hdvd1 : q ∣ (1 : MvPolynomial (Fin p) ℚ) := by
    simpa only [sub_sub_cancel] using dvd_sub hdiv0 hdiv1
  obtain ⟨r, hr⟩ := hdvd1
  have hq0 : q ≠ 0 := by rintro rfl; simp at hr
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  have hdeg : q.totalDegree + r.totalDegree = 0 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hq0 hr0, ← hr, MvPolynomial.totalDegree_one]
  omega

private theorem totalDegree_eq_zero_of_dvd_X_of_ne {p : ℕ} {i j : Fin p} (hij : i ≠ j)
    {q : MvPolynomial (Fin p) ℚ}
    (hi : q ∣ MvPolynomial.X i) (hj : q ∣ MvPolynomial.X j) : q.totalDegree = 0 := by
  obtain ⟨r₁, hr₁⟩ := hi
  obtain ⟨r₂, hr₂⟩ := hj
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact MvPolynomial.X_ne_zero i (by simpa only [zero_mul] using hr₁)
  have hr₁0 : r₁ ≠ 0 := by
    rintro rfl
    exact MvPolynomial.X_ne_zero i (by simpa only [mul_zero] using hr₁)
  have hdeg1 : q.totalDegree + r₁.totalDegree = 1 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hq0 hr₁0, ← hr₁, MvPolynomial.totalDegree_X]
  by_contra hne
  have hr₁_zero : r₁.totalDegree = 0 := by omega
  have hr₁_eq : r₁ = MvPolynomial.C (r₁.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hr₁_zero
  set c : ℚ := r₁.coeff 0
  have hc0 : c ≠ 0 := fun hc => hr₁0 (by rw [hr₁_eq, hc, map_zero])
  have hq_eq : q = MvPolynomial.C c⁻¹ * MvPolynomial.X i := by
    have hmul := congrArg (MvPolynomial.C c⁻¹ * ·) hr₁
    rw [hr₁_eq, mul_comm q (MvPolynomial.C c), ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hc0, map_one, one_mul] at hmul
    exact hmul.symm
  have hev := congrArg (MvPolynomial.eval (Pi.single j (1 : ℚ))) hr₂
  rw [hq_eq] at hev
  simp only [MvPolynomial.eval_X, Pi.single_eq_same, map_mul, MvPolynomial.eval_C,
    Pi.single_eq_of_ne hij, mul_zero, zero_mul] at hev
  exact one_ne_zero hev

/-- If evaluating `P` at two state assignments `v₁, v₂` yields `c₁ * X i` and `c₂ * X j` with
`i ≠ j` and nonzero rationals `c₁, c₂`, then `NoParamMultiplier P` holds. -/
theorem noParamMultiplier_of_two_distinct_params {d p : ℕ} {P : MvPolynomial (Fin d ⊕ Fin p) ℚ}
    {i j : Fin p} (hij : i ≠ j) (v₁ v₂ : Fin d → ℚ) {c₁ c₂ : ℚ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (h₁ : MvPolynomial.eval₂ MvPolynomial.C
      (Sum.elim (fun a => MvPolynomial.C (v₁ a)) MvPolynomial.X) P =
      MvPolynomial.C c₁ * MvPolynomial.X i)
    (h₂ : MvPolynomial.eval₂ MvPolynomial.C
      (Sum.elim (fun a => MvPolynomial.C (v₂ a)) MvPolynomial.X) P =
      MvPolynomial.C c₂ * MvPolynomial.X j) :
    NoParamMultiplier P := by
  intro q hdvd
  have d₁ := rename_inr_dvd_evalState hdvd v₁
  have d₂ := rename_inr_dvd_evalState hdvd v₂
  rw [h₁] at d₁
  rw [h₂] at d₂
  have cancelC {a : Fin p} {c : ℚ} (hc : c ≠ 0) (hd : q ∣ MvPolynomial.C c * MvPolynomial.X a) :
      q ∣ MvPolynomial.X a := by
    obtain ⟨r, hr⟩ := hd
    refine ⟨MvPolynomial.C c⁻¹ * r, ?_⟩
    have hmul := congrArg (MvPolynomial.C c⁻¹ * ·) hr
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at hmul
    rw [hmul]
    ring
  exact totalDegree_eq_zero_of_dvd_X_of_ne hij (cancelC hc₁ d₁) (cancelC hc₂ d₂)

/-- **Syntactic elementary-formula restriction** on a family of polynomial vector fields:
1. all rational constants across the entire family lie in one fixed finite set `constSet`;
2. all coordinate polynomials have uniformly bounded total degree `≤ degBound`;
3. all monomial coefficients have uniformly bounded magnitude `≤ coeffBound`;
4. every coordinate polynomial satisfies `NoParamMultiplier`.

The additional amplitude, speed, Jacobian `ℓ₁`, and spectral bounds on `ContinuousTimeSystem`
control absolute rates. They allow relative speedups. With `p = 1 / k` and `k` states satisfying
`yᵢ' = 1 - yᵢ` from `1`, replacing `-p x + (1 - y₁)` by `-p x (∑ yᵢ) + (1 - y₁)` changes
the decay rate of `x` from `1 / k` to `1` while both rates stay bounded. -/
structure IsElementaryFamily {dim paramDim : ℕ → ℕ}
    (F : ∀ k, VectorFieldFormula (dim k) (paramDim k)) : Prop where
  /-- All syntactic constants across the family lie in one fixed finite set of rationals. -/
  exists_constSet : ∃ S : Finset ℚ, ∀ k i, (F k i).consts ⊆ S
  /-- Uniform total-degree bound across all instance sizes `k` and coordinates `i`. -/
  exists_degBound : ∃ D : ℕ, ∀ k i, (F k i).toMvPolynomial.totalDegree ≤ D
  /-- Uniform bound on absolute values of monomial coefficients. -/
  exists_coeffBound : ∃ B : ℚ, 0 ≤ B ∧ ∀ k i m, |(F k i).toMvPolynomial.coeff m| ≤ B
  /-- No coordinate polynomial admits a non-constant parameter-only multiplier. -/
  noParamMul : ∀ k i, NoParamMultiplier (F k i).toMvPolynomial

/-- Any family whose monomial coefficients grow without bound across `k` (such as multiplying a
nonzero vector field by `k + 1` or `2^k`) fails `IsElementaryFamily`. -/
theorem not_isElementaryFamily_of_unbounded_coeff {dim paramDim : ℕ → ℕ}
    (F : ∀ k, VectorFieldFormula (dim k) (paramDim k))
    (hunb : ∀ B : ℚ, ∃ k i m, B < |(F k i).toMvPolynomial.coeff m|) :
    ¬ IsElementaryFamily F := by
  intro hF
  obtain ⟨B, -, hB⟩ := hF.exists_coeffBound
  obtain ⟨k, i, m, hgt⟩ := hunb B
  exact not_le_of_gt hgt (hB k i m)

/-! ### Binary serialization of vector field formulas -/

/-- Prefix tokens for serializing `VectorFieldExpr` values to binary words. -/
inductive ExprToken : Type where
  /-- State variable token with wire index `i`. -/
  | var (i : ℕ)
  /-- Parameter token with index `j`. -/
  | param (j : ℕ)
  /-- Rational constant token. -/
  | const (q : ℚ)
  /-- Unary negation token. -/
  | neg
  /-- Binary addition token. -/
  | add
  /-- Binary multiplication token. -/
  | mul
  /-- Unbounded sum token carrying its arity. -/
  | sum (arity : ℕ)
  deriving DecidableEq

/-- Prefix token stream of a `VectorFieldExpr d p`. -/
@[expose] def VectorFieldExpr.tokens {d p : ℕ} : VectorFieldExpr d p → List ExprToken
  | .var i => [.var i.val]
  | .param j => [.param j.val]
  | .const q => [.const q]
  | .neg e => .neg :: e.tokens
  | .add e₁ e₂ => .add :: e₁.tokens ++ e₂.tokens
  | .mul e₁ e₂ => .mul :: e₁.tokens ++ e₂.tokens
  | .sum k es => .sum k :: (List.finRange k).flatMap (fun j => (es j).tokens)

/-- The prefix token stream of `e` has length equal to `e.size`. -/
theorem VectorFieldExpr.length_tokens {d p : ℕ} :
    ∀ e : VectorFieldExpr d p, e.tokens.length = e.size
  | .var _ | .param _ | .const _ => rfl
  | .neg e => by simp [tokens, size, length_tokens e]
  | .add e₁ e₂ => by simp [tokens, size, length_tokens e₁, length_tokens e₂]
  | .mul e₁ e₂ => by simp [tokens, size, length_tokens e₁, length_tokens e₂]
  | .sum k es => by
    simp only [tokens, size, List.length_cons, List.length_flatMap]
    congr 1
    have hmap : (List.finRange k).map (fun j => (es j).tokens.length) =
        (List.finRange k).map (fun j => (es j).size) :=
      List.map_congr_left fun j _ => length_tokens (es j)
    rw [hmap, Fin.sum_univ_def]

private theorem flatMap_tokens_append_injective {ι : Type*} {d p : ℕ}
    {es₁ es₂ : ι → VectorFieldExpr d p}
    (ih : ∀ j e₂ s₁ s₂, (es₁ j).tokens ++ s₁ = e₂.tokens ++ s₂ → es₁ j = e₂ ∧ s₁ = s₂) :
    ∀ (l : List ι) (t₁ t₂ : List ExprToken),
      l.flatMap (fun j => (es₁ j).tokens) ++ t₁ = l.flatMap (fun j => (es₂ j).tokens) ++ t₂ →
      (∀ j ∈ l, es₁ j = es₂ j) ∧ t₁ = t₂ := by
  intro l
  induction l with
  | nil =>
    intro t₁ t₂ hb
    exact ⟨fun _ h => absurd h List.not_mem_nil, hb⟩
  | cons j l ihl =>
    intro t₁ t₂ hb
    simp only [List.flatMap_cons, List.append_assoc] at hb
    obtain ⟨hj, hb'⟩ := ih j (es₂ j) _ _ hb
    obtain ⟨hrest, ht⟩ := ihl t₁ t₂ hb'
    refine ⟨fun i hi => ?_, ht⟩
    rcases List.mem_cons.mp hi with rfl | hmem
    · exact hj
    · exact hrest i hmem

private theorem VectorFieldExpr.tokens_append_injective {d p : ℕ} :
    ∀ (e₁ e₂ : VectorFieldExpr d p) (s₁ s₂ : List ExprToken),
      e₁.tokens ++ s₁ = e₂.tokens ++ s₂ → e₁ = e₂ ∧ s₁ = s₂ := by
  intro e₁
  induction e₁ with
  | var i =>
    intro e₂ s₁ s₂ h
    cases e₂ <;> simp only [tokens, List.cons_append, List.nil_append, List.cons.injEq,
      ExprToken.var.injEq, reduceCtorEq, false_and] at h
    exact ⟨congrArg VectorFieldExpr.var (Fin.ext h.1), h.2⟩
  | param i =>
    intro e₂ s₁ s₂ h
    cases e₂ <;> simp only [tokens, List.cons_append, List.nil_append, List.cons.injEq,
      ExprToken.param.injEq, reduceCtorEq, false_and] at h
    exact ⟨congrArg VectorFieldExpr.param (Fin.ext h.1), h.2⟩
  | const q₁ =>
    intro e₂ s₁ s₂ h
    cases e₂ <;> simp only [tokens, List.cons_append, List.nil_append, List.cons.injEq,
      ExprToken.const.injEq, reduceCtorEq, false_and] at h
    exact ⟨congrArg VectorFieldExpr.const h.1, h.2⟩
  | neg e₁ ih =>
    intro e₂ s₁ s₂ h
    cases e₂ <;> simp only [tokens, List.cons_append, List.cons.injEq, true_and,
      reduceCtorEq, false_and] at h
    obtain ⟨rfl, rfl⟩ := ih _ s₁ s₂ h
    exact ⟨rfl, rfl⟩
  | add a₁ b₁ iha ihb =>
    intro e₂ s₁ s₂ h
    cases e₂ <;> simp only [tokens, List.cons_append, List.append_assoc, List.cons.injEq, true_and,
      reduceCtorEq, false_and] at h
    obtain ⟨rfl, h'⟩ := iha _ (b₁.tokens ++ s₁) _ h
    obtain ⟨rfl, rfl⟩ := ihb _ s₁ s₂ h'
    exact ⟨rfl, rfl⟩
  | mul a₁ b₁ iha ihb =>
    intro e₂ s₁ s₂ h
    cases e₂ <;> simp only [tokens, List.cons_append, List.append_assoc, List.cons.injEq, true_and,
      reduceCtorEq, false_and] at h
    obtain ⟨rfl, h'⟩ := iha _ (b₁.tokens ++ s₁) _ h
    obtain ⟨rfl, rfl⟩ := ihb _ s₁ s₂ h'
    exact ⟨rfl, rfl⟩
  | sum k₁ es₁ ih =>
    intro e₂ s₁ s₂ h
    cases e₂ <;> simp only [tokens, List.cons_append, List.cons.injEq, ExprToken.sum.injEq,
      reduceCtorEq, false_and] at h
    obtain ⟨rfl, hbody⟩ := h
    obtain ⟨heq, hs⟩ := flatMap_tokens_append_injective ih (List.finRange k₁) s₁ s₂ hbody
    exact ⟨congrArg (VectorFieldExpr.sum k₁) (funext fun j => heq j (List.mem_finRange j)), hs⟩

/-- Prefix tokenization of expressions is injective. -/
theorem VectorFieldExpr.tokens_injective {d p : ℕ} :
    Function.Injective (VectorFieldExpr.tokens (d := d) (p := p)) := fun e₁ e₂ h =>
  (tokens_append_injective e₁ e₂ [] [] (by simpa only [List.append_nil] using h)).1

/-- Binary encoding of a single `ExprToken`: a 3-bit tag followed by the binary payload
(`encNat` for variable/parameter/sum indices, `encRat` for rational constants, empty for
fixed-arity operators). -/
@[expose] def encExprToken : ExprToken ↪ List Bool where
  toFun
    | .var i => false :: false :: false :: encNat i
    | .param j => false :: false :: true :: encNat j
    | .const q => false :: true :: false :: encRat q
    | .neg => [false, true, true]
    | .add => [true, false, false]
    | .mul => [true, false, true]
    | .sum k => true :: true :: false :: encNat k
  inj' a b h := by
    cases a <;> cases b <;> simp only [List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, true_and] at h
    · exact congrArg ExprToken.var (encNat.injective h)
    · exact congrArg ExprToken.param (encNat.injective h)
    · exact congrArg ExprToken.const (encRat.injective h)
    · rfl
    · rfl
    · rfl
    · exact congrArg ExprToken.sum (encNat.injective h)

/-- Binary encoding of a `VectorFieldExpr d p` as the framed list of its prefix tokens. -/
@[expose] def encExpr (d p : ℕ) : VectorFieldExpr d p ↪ List Bool :=
  ⟨fun e => encList encExprToken e.tokens,
    (encList encExprToken).injective.comp VectorFieldExpr.tokens_injective⟩

/-- The encoded bit length of an expression is at least its node count `e.size`. -/
theorem size_le_length_encExpr {d p : ℕ} (e : VectorFieldExpr d p) :
    e.size ≤ (encExpr d p e).length := by
  change e.size ≤ (encList encExprToken e.tokens).length
  rw [← VectorFieldExpr.length_tokens e]
  exact length_le_length_encList encExprToken e.tokens

/-- Binary encoding of a `VectorFieldFormula d p` as the framed list of its `d` coordinate
expressions in index order. -/
@[expose] def encVectorFieldFormula (d p : ℕ) : VectorFieldFormula d p ↪ List Bool where
  toFun F := encList (encExpr d p) (List.ofFn F)
  inj' F G h := by
    have hlist := (encList (encExpr d p)).injective h
    exact List.ofFn_injective hlist

/-- Binary encoding of a packaged vector field specification `⟨d, p, F⟩` with state dimension `d`
in unary, parameter count `p` in unary, and coordinate formulas encoded by
`encVectorFieldFormula d p`. -/
abbrev encFieldSpec : (Σ d : ℕ, Σ p : ℕ, VectorFieldFormula d p) ↪ List Bool :=
  encSigma encUnary fun d => encSigma encUnary fun p => encVectorFieldFormula d p

/-- Each coordinate expression's size is bounded by the encoded length of the packaged vector field
specification. -/
theorem size_le_length_encFieldSpec {d p : ℕ} (F : VectorFieldFormula d p) (i : Fin d) :
    (F i).size ≤ (encFieldSpec ⟨d, p, F⟩).length := by
  have hmem : F i ∈ List.ofFn F := List.mem_ofFn.mpr ⟨i, rfl⟩
  have h1 : (F i).size ≤ (encExpr d p (F i)).length := size_le_length_encExpr (F i)
  have h2 : (encExpr d p (F i)).length ≤ (encVectorFieldFormula d p F).length :=
    length_le_encList_of_mem (encExpr d p) hmem
  have h3 : (encVectorFieldFormula d p F).length ≤ (encFieldSpec ⟨d, p, F⟩).length := by
    change (encVectorFieldFormula d p F).length ≤
      (encProd encUnary (encSigma encUnary fun p => encVectorFieldFormula d p)
        (d, ⟨p, F⟩)).length
    have ha := length_le_encProd_right encUnary
      (encSigma encUnary fun p => encVectorFieldFormula d p) (d, ⟨p, F⟩)
    have hb := length_le_encProd_right encUnary (encVectorFieldFormula d p) (p, F)
    exact hb.trans ha
  exact h1.trans (h2.trans h3)

/-- Binary encoding of rational vectors `List ℚ` via framed binary rationals `encRat`. -/
abbrev encRatList : List ℚ ↪ List Bool := encList encRat

/-- Binary encoding of integer vectors `List ℤ` via framed binary integers `encIntBin`. -/
abbrev encIntList : List ℤ ↪ List Bool := encList encIntBin

/-! ### Boolean circuit uniformity predicates for functions and vector fields -/

/-- Paired query encoding `encProd encUnary encIn`: a bit index `j` in unary (framed), followed by
an encoded input `encIn a`. -/
abbrev encBitQuery {α : Type} (encIn : α ↪ List Bool) : (ℕ × α) ↪ List Bool :=
  encProd encUnary encIn

/-- Output-bit language of `f : α → β`: words `encBitQuery encIn (j, a)` where bit `j` of
`encOut (f a)` is `true`. -/
@[expose] def outputBitLanguage {α β : Type} (encIn : α ↪ List Bool) (encOut : β ↪ List Bool)
    (f : α → β) : Language Bool :=
  {w | ∃ a j, w = encBitQuery encIn (j, a) ∧ (encOut (f a))[j]? = some true}

/-- Output-length language of `f : α → β`: words `encBitQuery encIn (j, a)` where
`j < (encOut (f a)).length`. -/
@[expose] def outputLenLanguage {α β : Type} (encIn : α ↪ List Bool) (encOut : β ↪ List Bool)
    (f : α → β) : Language Bool :=
  {w | ∃ a j, w = encBitQuery encIn (j, a) ∧ j < (encOut (f a)).length}

/-- A function `f : α → β` is **bit-computable in a Boolean language class `𝒞`** (such as
`LogspaceUniformAC 0`, `LogspaceUniformNC 1`, or `LogspaceUniformNCAll`) when its encoded output
length is polynomially bounded in the encoded input length and both its output-bit and
output-length languages belong to `𝒞`. Both are exact languages on all words, rejecting
malformed queries. In particular, when all outputs have nonempty encodings the length query
at index zero recognizes the image of `encIn` on the suffix. Even a constant one-bit output
therefore requires input-code recognition. -/
structure BitComputableIn {α β : Type} (𝒞 : Set (Language Bool))
    (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) (f : α → β) : Prop where
  /-- Encoded output length is bounded by a polynomial in the encoded input length. -/
  polyOutLen : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
    ∀ a, (encOut (f a)).length ≤ p (encIn a).length
  /-- The output-bit language lies in `𝒞`. -/
  bitLang_mem : outputBitLanguage encIn encOut f ∈ 𝒞
  /-- The output-length language lies in `𝒞`. -/
  lenLang_mem : outputLenLanguage encIn encOut f ∈ 𝒞

/-- Any countable ambient language class `𝒞` admits only countably many `BitComputableIn`
functions, because each function is determined by its output-bit and output-length languages. -/
theorem countable_setOf_bitComputableIn {α β : Type} {𝒞 : Set (Language Bool)}
    (h𝒞 : 𝒞.Countable) (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) :
    {f : α → β | BitComputableIn 𝒞 encIn encOut f}.Countable := by
  have : Countable (𝒞 ×ˢ 𝒞) := (h𝒞.prod h𝒞).to_subtype
  let φ : {f : α → β // BitComputableIn 𝒞 encIn encOut f} →
      {p : Language Bool × Language Bool // p ∈ 𝒞 ×ˢ 𝒞} :=
    fun f => ⟨(outputBitLanguage encIn encOut f.val, outputLenLanguage encIn encOut f.val),
      ⟨f.property.bitLang_mem, f.property.lenLang_mem⟩⟩
  have hφ : Function.Injective φ := by
    intro ⟨f₁, _⟩ ⟨f₂, _⟩ hpair
    have hbit : outputBitLanguage encIn encOut f₁ = outputBitLanguage encIn encOut f₂ :=
      congrArg (fun p => p.val.1) hpair
    have hlen : outputLenLanguage encIn encOut f₁ = outputLenLanguage encIn encOut f₂ :=
      congrArg (fun p => p.val.2) hpair
    refine Subtype.ext (funext fun a => encOut.injective ?_)
    have hlt_iff (j : ℕ) : j < (encOut (f₁ a)).length ↔ j < (encOut (f₂ a)).length := by
      have hmem : encBitQuery encIn (j, a) ∈ outputLenLanguage encIn encOut f₁ ↔
          encBitQuery encIn (j, a) ∈ outputLenLanguage encIn encOut f₂ := by rw [hlen]
      constructor
      · intro hj
        obtain ⟨a', j', heq, hj'⟩ := hmem.mp ⟨a, j, rfl, hj⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((encBitQuery encIn).injective heq)
        exact hj'
      · intro hj
        obtain ⟨a', j', heq, hj'⟩ := hmem.mpr ⟨a, j, rfl, hj⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((encBitQuery encIn).injective heq)
        exact hj'
    have hlen_eq : (encOut (f₁ a)).length = (encOut (f₂ a)).length :=
      le_antisymm (not_lt.mp fun h => (lt_irrefl _) ((hlt_iff _).mp h))
        (not_lt.mp fun h => (lt_irrefl _) ((hlt_iff _).mpr h))
    refine List.ext_getElem hlen_eq fun j hj₁ hj₂ => Bool.eq_iff_iff.mpr ?_
    have hmem : encBitQuery encIn (j, a) ∈ outputBitLanguage encIn encOut f₁ ↔
        encBitQuery encIn (j, a) ∈ outputBitLanguage encIn encOut f₂ := by rw [hbit]
    constructor
    · intro h1
      obtain ⟨a', j', heq, h2⟩ := hmem.mp ⟨a, j, rfl, by rw [List.getElem?_eq_getElem hj₁, h1]⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((encBitQuery encIn).injective heq)
      rwa [List.getElem?_eq_getElem hj₂, Option.some.injEq] at h2
    · intro h2
      obtain ⟨a', j', heq, h1⟩ := hmem.mpr ⟨a, j, rfl, by rw [List.getElem?_eq_getElem hj₂, h2]⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((encBitQuery encIn).injective heq)
      rwa [List.getElem?_eq_getElem hj₁, Option.some.injEq] at h1
  exact Set.countable_coe_iff.mp hφ.countable

/-- `BitComputableIn` is monotone in the ambient Boolean language class `𝒞`. -/
theorem BitComputableIn.mono {α β : Type} {𝒞₁ 𝒞₂ : Set (Language Bool)}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β}
    (hsub : 𝒞₁ ⊆ 𝒞₂) (hf : BitComputableIn 𝒞₁ encIn encOut f) :
    BitComputableIn 𝒞₂ encIn encOut f where
  polyOutLen := hf.polyOutLen
  bitLang_mem := hsub hf.bitLang_mem
  lenLang_mem := hsub hf.lenLang_mem

/-- `BitComputableIn (LogspaceUniformAC 0)` implies `BitComputableIn (LogspaceUniformNC 1)` via
uniform fan-in reduction (`logspaceUniformAC_subset_NC_succ 0`). -/
theorem BitComputableIn.of_ac0_to_nc1 {α β : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β}
    (hf : BitComputableIn (LogspaceUniformAC 0) encIn encOut f) :
    BitComputableIn (LogspaceUniformNC 1) encIn encOut f :=
  hf.mono (logspaceUniformAC_subset_NC_succ 0)

/-- `BitComputableIn (LogspaceUniformNC 1)` implies `BitComputableIn LogspaceUniformNCAll`. -/
theorem BitComputableIn.of_nc1_to_nc {α β : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β}
    (hf : BitComputableIn (LogspaceUniformNC 1) encIn encOut f) :
    BitComputableIn LogspaceUniformNCAll encIn encOut f :=
  hf.mono (Set.subset_iUnion LogspaceUniformNC 1)

/-- Uniformity and permitted-operation discipline for a continuous-time ODE model:
* `fieldClass`: circuit class generating the serialized vector field description `1^k ↦ ⟨d, p, F⟩`;
* `initClass`: circuit class computing the rational initial state `x₀(a)` (`LogspaceUniformAC 0`
  for `ac0Discipline`, `LogspaceUniformNC 1` for `nc1Discipline`, and `LogspaceUniformNCAll` for
  `cpDiscipline`);
* `paramClass`: circuit class computing `shape a`, rational parameters `params a`, and the
  discrete threshold readout decoder `decode`;
* `usesBinaryDepth`: if `false`, bounds unbounded-sum algebraic depth `depth` (`AC⁰` operations);
  if `true`, bounds fan-in-two balanced depth `binaryDepth` (`NC¹` formulas);
* `depthBound`: asymptotic depth envelope `D k` (up to a constant factor). -/
structure UniformityDiscipline where
  /-- Boolean language class for uniform generation of the vector field formula. -/
  fieldClass : Set (Language Bool)
  /-- Boolean language class for computing the rational initial state `x₀(a)`. -/
  initClass : Set (Language Bool)
  /-- Boolean language class for parameter extraction and discrete readout decoding. -/
  paramClass : Set (Language Bool)
  /-- Whether formula depth is measured as fan-in-two `binaryDepth` (`true`) or unbounded-sum
  `depth` (`false`). -/
  usesBinaryDepth : Bool
  /-- Asymptotic algebraic formula depth envelope as a function of structural size `k`. -/
  depthBound : ℕ → ℕ

/-- The formula depth condition imposed by a `UniformityDiscipline` on a family of vector fields. -/
@[expose] def UniformityDiscipline.HasFormulaDepth (D : UniformityDiscipline)
    {dim paramDim : ℕ → ℕ} (F : ∀ k, VectorFieldFormula (dim k) (paramDim k)) : Prop :=
  ∃ c : ℕ, ∀ k i,
    (if D.usesBinaryDepth then (F k i).binaryDepth else (F k i).depth) ≤ c * D.depthBound k

/-- **§7 `AC⁰`-operations discipline** for `CLOG` ([BenHurSiegelmannFishman2002], §7):
constant-depth unbounded-sum algebraic vector field formulas generated in `LogspaceUniformAC 0`,
together with `LogspaceUniformAC 0` parameter extraction, initialization, and readout decoding
(tightening Def. 4.3's `NC` initialization per §7 so initialization cannot bypass `AC⁰`
uniformity at `t = 0`). -/
@[expose] def ac0Discipline : UniformityDiscipline where
  fieldClass := LogspaceUniformAC 0
  initClass := LogspaceUniformAC 0
  paramClass := LogspaceUniformAC 0
  usesBinaryDepth := false
  depthBound := fun _ => 1

/-- **Complexity Zoo `NC¹`-formula discipline** for `CLOG`:
logarithmic fan-in-two algebraic formula depth `O(log k)` generated in `LogspaceUniformNC 1`,
together with `LogspaceUniformNC 1` parameter extraction, initialization, and readout decoding
(tightening Def. 4.3's `NC` initialization per §7 so `CLOG` remains an `NC¹` counterpart). -/
@[expose] def nc1Discipline : UniformityDiscipline where
  fieldClass := LogspaceUniformNC 1
  initClass := LogspaceUniformNC 1
  paramClass := LogspaceUniformNC 1
  usesBinaryDepth := true
  depthBound := fun k => Nat.log 2 k + 1

/-- **§4 `CP` uniformity discipline** ([BenHurSiegelmannFishman2002], §4):
`LogspaceUniformNCAll`-uniform polynomial-size vector field generation, parameter extraction,
readout decoding, and `NC` initialization, with linear-in-`k` binary depth envelope. -/
@[expose] def cpDiscipline : UniformityDiscipline where
  fieldClass := LogspaceUniformNCAll
  initClass := LogspaceUniformNCAll
  paramClass := LogspaceUniformNCAll
  usesBinaryDepth := true
  depthBound := fun k => k + 1

/-- Every polynomial-size constant-depth `AC⁰` vector field family automatically satisfies the
`NC¹` logarithmic binary-depth bound. -/
theorem hasFormulaDepth_nc1_of_ac0 {dim paramDim : ℕ → ℕ}
    {F : ∀ k, VectorFieldFormula (dim k) (paramDim k)}
    (hdepth : ac0Discipline.HasFormulaDepth F)
    (hpoly : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧
      ∀ k, (encFieldSpec ⟨dim k, paramDim k, F k⟩).length ≤ p k) :
    nc1Discipline.HasFormulaDepth F := by
  obtain ⟨c, hc⟩ := hdepth
  obtain ⟨p, hp, hlen⟩ := hpoly
  obtain ⟨e, he⟩ := PolynomiallyBounded.exists_clog_le_mul_log (s := fun k => p k + 1) (by fun_prop)
  refine ⟨c * (e + 1), fun k i => ?_⟩
  simp only [nc1Discipline, ↓reduceIte]
  have hd : (F k i).depth ≤ c := by simpa [ac0Discipline] using hc k i
  have hsize : (F k i).size + 1 ≤ p k + 1 :=
    Nat.add_le_add_right ((size_le_length_encFieldSpec (F k) i).trans (hlen k)) 1
  have hclog : Nat.clog 2 ((F k i).size + 1) ≤ e * (Nat.log 2 k + 1) :=
    (Nat.clog_mono_right 2 hsize).trans (he k)
  calc
    (F k i).binaryDepth ≤ (F k i).depth * (Nat.clog 2 ((F k i).size + 1) + 1) :=
      VectorFieldExpr.binaryDepth_le_depth_mul_clog_size (F k i)
    _ ≤ c * (e * (Nat.log 2 k + 1) + 1) :=
      Nat.mul_le_mul hd (Nat.add_le_add_right hclog 1)
    _ ≤ c * ((e + 1) * (Nat.log 2 k + 1)) := by
      apply Nat.mul_le_mul_left c
      rw [Nat.add_mul, one_mul]
      omega
    _ = c * (e + 1) * (Nat.log 2 k + 1) := (Nat.mul_assoc c (e + 1) _).symm

/-- Every `NC¹` logarithmic binary-depth family automatically satisfies the `CP` depth bound. -/
theorem hasFormulaDepth_cp_of_nc1 {dim paramDim : ℕ → ℕ}
    {F : ∀ k, VectorFieldFormula (dim k) (paramDim k)}
    (hdepth : nc1Discipline.HasFormulaDepth F) :
    cpDiscipline.HasFormulaDepth F := by
  obtain ⟨c, hc⟩ := hdepth
  refine ⟨c, fun k i => ?_⟩
  simp only [cpDiscipline, ↓reduceIte]
  have hlog : Nat.log 2 k ≤ k := Nat.log_le_self 2 k
  exact (hc k i).trans (Nat.mul_le_mul_left c (Nat.add_le_add_right hlog 1))

end Cslib.Complexity.ContinuousTime
