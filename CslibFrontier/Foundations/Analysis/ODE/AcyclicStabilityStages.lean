/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, with `Mathlib/Analysis/ODE/AcyclicStability.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.AcyclicStability
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Explicit decay constants for acyclic networks of many stages

`Cslib.ForMathlib.Matrix.norm_le_of_fromBlocks_zero₁₂_of_lt` bounds the trajectories of a two-block
cascade `[[A₁, 0], [K, A₂]]` from decay bounds `‖xᵢ t‖ ≤ Mᵢ exp (-αᵢ t) ‖xᵢ 0‖` of the stages and
a Frobenius bound on the coupling `K`. This file iterates it over a finite acyclic network of
`N + 1` stages, splitting off the last stage at each step: the first `a + 1` stages form a cascade
whose output drives stage `a + 1`.

## Rate bookkeeping

Fix a rate `γ` that every stage attains and a step `δ > 0`. The cascade of the first `a + 1`
stages is bounded at the rate `γ - a δ`: each new stage costs the fixed amount `δ` of rate, so
`N + 1` stages decay at the rate `γ - N δ`. To reach a target rate `α < γ`, take
`δ = (γ - α) / N`. A uniform step is cheaper than halving the remaining gap at each stage: the
two-block theorem divides the coupling term by the rate lost, so a uniform step gives the factor
`N / (e (γ - α))` at every stage, while halving would give `2 ^ a / (e (γ - α))` at stage `a`,
whose product grows like `2 ^ (N ^ 2 / 2)`.

## The constant

With `c ≥ 1 / (e δ)` (stated as `1 ≤ e δ c`, so that `c` may be rational), the constant is the
recursion `Cslib.ForMathlib.Matrix.cascadeConst M k c`:

`C 0 = M 0`, `C (a + 1) = C a + M (a + 1) + C a M (a + 1) k (a + 1) c`,

where `M a` is the decay constant of stage `a` and `k a` bounds the Frobenius norm of all the
couplings into stage `a`. It is defined over any type with `+` and `*`, so a client computes it in
`ℚ` and casts (`Cslib.ForMathlib.Matrix.cascadeConst_map`).

## Two forms

* `Cslib.ForMathlib.Matrix.norm_le_of_blockTriangular_stages`: a state matrix on any `ι` with a
  stage map `b : ι → ℕ`, block lower triangular (`A.BlockTriangular (OrderDual.toDual ∘ b)`: a
  state of stage `b j` drives a state of stage `b i` only if `b j ≤ b i`), the stages being the
  diagonal blocks `A.toSquareBlock b a`.
* `Cslib.ForMathlib.Matrix.norm_le_of_sigma_stages`: the state `Σ a : Fin (N + 1), κ a` lists the
  states of each stage, and the stages are the blocks `A.submatrix (Sigma.mk a) (Sigma.mk a)` on
  the stages' own state types, which is the form a client with one certificate per stage uses.

Relabelling the state by an equivalence preserves decay bounds
(`Cslib.ForMathlib.Matrix.norm_le_of_submatrix_equiv`); this moves bounds between `Fin n` and
these forms, and through `Cslib.ForMathlib.LTISystem.reindexState`.

The qualitative statement needs nothing new: a block triangular matrix is Hurwitz iff its
diagonal blocks are (`Cslib.ForMathlib.Matrix.BlockTriangular.isHurwitz_iff`), and it decays at
every rate below the spectral abscissae of its blocks
(`Cslib.ForMathlib.Matrix.BlockTriangular.exists_norm_le`), which decay bounds of the blocks
provide through `Matrix.re_le_of_forall_norm_le`.

## Main results

* `Cslib.ForMathlib.Matrix.norm_le_of_submatrix_equiv`
* `Cslib.ForMathlib.Matrix.cascadeConst`, `Cslib.ForMathlib.Matrix.cascadeConst_map`,
  `Cslib.ForMathlib.Matrix.cascadeConst_nonneg`
* `Cslib.ForMathlib.Matrix.norm_le_of_blockTriangular_stages`,
  `Cslib.ForMathlib.Matrix.norm_le_of_sigma_stages`
-/

public section

open Set Matrix

namespace Cslib.ForMathlib.Matrix

variable {m n ι : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype ι]
  [DecidableEq ι]

/-! ### Relabelling the state -/

/-- **Relabelling the state preserves decay bounds.** If every trajectory of `ẋ = A x` satisfies
`‖x t‖ ≤ f t ‖x 0‖` for `t ≥ 0` (for instance `f t = M exp (-α t)`), so does every trajectory of
`ẋ = A' x` with `A' = A.submatrix e e` for an equivalence `e`, since relabelling the coordinates is
an isometry of the Euclidean norm. -/
theorem norm_le_of_submatrix_equiv {A : Matrix n n ℝ} (e : m ≃ n) {f : ℝ → ℝ}
    (h : ∀ x : ℝ → EuclideanSpace ℝ n, (toEuclideanCLM (𝕜 := ℝ) A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ f t * ‖x 0‖) :
    ∀ x : ℝ → EuclideanSpace ℝ m,
      (toEuclideanCLM (𝕜 := ℝ) (A.submatrix e e)).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ f t * ‖x 0‖ := by
  intro x hx t ht
  obtain ⟨y, rfl⟩ : ∃ y : ℝ → m → ℝ, x = fun τ => WithLp.toLp 2 (y τ) :=
    ⟨fun τ => (x τ).ofLp, by funext τ; simp⟩
  have hy := isTrajectoryOn_toEuclideanCLM_iff.1 hx
  have hz : (toEuclideanCLM (𝕜 := ℝ) A).IsTrajectoryOn
      (fun τ => WithLp.toLp 2 (y τ ∘ e.symm)) (Ici 0) := by
    refine isTrajectoryOn_toEuclideanCLM_iff.2 fun τ hτ => hasDerivWithinAt_pi.2 fun i => ?_
    simpa [submatrix_mulVec_equiv] using hasDerivWithinAt_pi.1 (hy τ hτ) (e.symm i)
  have hn (v : m → ℝ) : ‖WithLp.toLp 2 (v ∘ e.symm)‖ = ‖WithLp.toLp 2 v‖ := by
    simp only [EuclideanSpace.norm_eq, Function.comp_apply]
    rw [e.symm.sum_comp (fun i => ‖v i‖ ^ 2)]
  simpa only [hn] using h _ hz t ht

/-! ### The constant -/

/-- The decay constant of a cascade of stages with decay constants `M a` and coupling bounds
`k a`, at the cost `c` per stage: `C 0 = M 0` and
`C (a + 1) = C a + M (a + 1) + C a M (a + 1) k (a + 1) c`. This is the constant of the two-block
bound `Matrix.norm_le_of_fromBlocks_zero₁₂_of_lt` with `1 / (e (β - α))` replaced by `c`,
iterated. -/
@[expose] def cascadeConst {R : Type*} [Add R] [Mul R] (M k : ℕ → R) (c : R) : ℕ → R
  | 0 => M 0
  | a + 1 => cascadeConst M k c a + M (a + 1) + cascadeConst M k c a * M (a + 1) * k (a + 1) * c

/-- The constant commutes with ring homomorphisms, for instance with the cast `ℚ → ℝ`: a client
computes it in `ℚ`. -/
theorem cascadeConst_map {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S] (f : R →+* S)
    (M k : ℕ → R) (c : R) (a : ℕ) :
    f (cascadeConst M k c a) = cascadeConst (fun i => f (M i)) (fun i => f (k i)) (f c) a := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [cascadeConst, map_add, map_mul, ih]

/-- The constant is nonnegative if the stage constants and coupling bounds up to stage `a` are
(`k 0` is not used). -/
theorem cascadeConst_nonneg {M k : ℕ → ℝ} {c : ℝ} {a : ℕ} (hM : ∀ i ≤ a, 0 ≤ M i)
    (hk : ∀ i ≤ a, 0 ≤ k i) (hc : 0 ≤ c) : 0 ≤ cascadeConst M k c a := by
  induction a with
  | zero => exact hM 0 le_rfl
  | succ a ih =>
    have := ih (fun i hi => hM i (by omega)) (fun i hi => hk i (by omega))
    have := hM (a + 1) le_rfl
    have := hk (a + 1) le_rfl
    simp only [cascadeConst]
    positivity

/-! ### Many stages -/

/-- A decay bound also holds with a larger constant and a smaller rate. -/
private theorem decay_mono {A : Matrix n n ℝ} {M M' α α' : ℝ} (hM : 0 ≤ M) (hMM : M ≤ M')
    (hα : α' ≤ α)
    (h : ∀ x : ℝ → EuclideanSpace ℝ n, (toEuclideanCLM (𝕜 := ℝ) A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M * Real.exp (-(α * t)) * ‖x 0‖) :
    ∀ x : ℝ → EuclideanSpace ℝ n, (toEuclideanCLM (𝕜 := ℝ) A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ M' * Real.exp (-(α' * t)) * ‖x 0‖ := by
  intro x hx t ht
  refine (h x hx t ht).trans ?_
  have : Real.exp (-(α * t)) ≤ Real.exp (-(α' * t)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hα ht))
  gcongr
  exact hM.trans hMM

/-- The first `a + 1` stages, `{i // b i < a + 1}`, as the first `a` stages followed by
stage `a`. -/
private def splitLast (b : ι → ℕ) (a : ℕ) :
    {i // b i < a} ⊕ {i // b i = a} ≃ {i // b i < a + 1} where
  toFun := Sum.elim (fun i => ⟨i.val, by have := i.property; omega⟩)
    (fun i => ⟨i.val, by have := i.property; omega⟩)
  invFun i :=
    if h : b i.val < a then .inl ⟨i.val, h⟩ else .inr ⟨i.val, by have := i.property; omega⟩
  left_inv := by
    rintro (i | i)
    · simp [i.property]
    · have : ¬ b i.val < a := by have := i.property; omega
      simp [this]
  right_inv i := by
    by_cases h : b i.val < a <;> simp [h]

/-- The first `a + 1` stages of a block lower triangular matrix decay at the rate `γ - a δ`
with the constant `cascadeConst M k c a`. -/
private theorem norm_le_prefix {A : Matrix ι ι ℝ} {b : ι → ℕ} (hA : ∀ i j, b i < b j → A i j = 0)
    {N : ℕ} {M α k : ℕ → ℝ} {γ δ c : ℝ} (hM : ∀ a ≤ N, 0 ≤ M a) (hk : ∀ a ≤ N, 0 ≤ k a)
    (hγ : ∀ a ≤ N, γ ≤ α a) (hδ : 0 < δ) (hc : 1 ≤ Real.exp 1 * δ * c)
    (hK : ∀ a ≤ N, ∑ i : {i // b i = a}, ∑ j : {j // b j < a}, A i j ^ 2 ≤ k a ^ 2)
    (hS : ∀ a ≤ N, ∀ x : ℝ → EuclideanSpace ℝ {i // b i = a},
      (toEuclideanCLM (𝕜 := ℝ) (A.toSquareBlock b a)).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ M a * Real.exp (-(α a * t)) * ‖x 0‖) :
    ∀ a ≤ N, ∀ x : ℝ → EuclideanSpace ℝ {i // b i < a + 1},
      (toEuclideanCLM (𝕜 := ℝ) (A.submatrix (↑) (↑))).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ cascadeConst M k c a * Real.exp (-((γ - a * δ) * t)) * ‖x 0‖ := by
  have hc0 : 0 ≤ c := by nlinarith [mul_pos (Real.exp_pos 1) hδ]
  intro a ha
  induction a with
  | zero =>
    have h0 := hS 0 (Nat.zero_le _)
    let e : {i // b i < 0 + 1} ≃ {i // b i = 0} := Equiv.subtypeEquivRight fun i => by omega
    have hmat : (A.submatrix (↑) (↑) : Matrix {i // b i < 0 + 1} {i // b i < 0 + 1} ℝ) =
        (A.toSquareBlock b 0).submatrix e e := rfl
    rw [hmat]
    refine norm_le_of_submatrix_equiv e (decay_mono (hM 0 (Nat.zero_le _)) le_rfl ?_ h0)
    have := hγ 0 (Nat.zero_le _)
    simpa using this
  | succ a ih =>
    have hIH := ih (by omega)
    have hD : ∀ x : ℝ → EuclideanSpace ℝ {i // b i = a + 1},
        (toEuclideanCLM (𝕜 := ℝ) (A.toSquareBlock b (a + 1))).IsTrajectoryOn x (Ici 0) →
          ∀ t ≥ 0, ‖x t‖ ≤ M (a + 1) * Real.exp (-(γ * t)) * ‖x 0‖ :=
      decay_mono (hM _ ha) le_rfl (hγ _ ha) (hS _ ha)
    set K : Matrix {i // b i = a + 1} {i // b i < a + 1} ℝ := A.submatrix (↑) (↑)
    have hK' : ∑ i, ∑ j, K i j ^ 2 ≤ k (a + 1) ^ 2 := hK _ ha
    have hC : 0 ≤ cascadeConst M k c a :=
      cascadeConst_nonneg (fun i hi => hM i (by omega)) (fun i hi => hk i (by omega)) hc0
    have hmin : min (γ - a * δ) γ = γ - a * δ :=
      min_eq_left (by cast_nlinarith)
    have hlt : γ - ((a + 1 : ℕ) : ℝ) * δ < min (γ - a * δ) γ := by
      rw [hmin]; cast_linarith
    -- The two-block bound for the cascade of the first `a + 1` stages and stage `a + 1`.
    have h2 : ∀ x : ℝ → EuclideanSpace ℝ ({i // b i < a + 1} ⊕ {i // b i = a + 1}),
        (toEuclideanCLM (𝕜 := ℝ) (fromBlocks (A.submatrix (↑) (↑)) 0 K
          (A.toSquareBlock b (a + 1)))).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ cascadeConst M k c (a + 1) *
          Real.exp (-((γ - ((a + 1 : ℕ) : ℝ) * δ) * t)) * ‖x 0‖ := by
      intro x hx t ht
      refine (norm_le_of_fromBlocks_zero₁₂_of_lt hC (hM _ ha) (hk _ ha) hK' hIH hD hlt hx
        ht).trans ?_
      have hd : min (γ - a * δ) γ - (γ - ((a + 1 : ℕ) : ℝ) * δ) = δ := by
        rw [hmin]; push_cast; ring
      rw [hd]
      gcongr
      simp only [cascadeConst]
      have hCMk : 0 ≤ cascadeConst M k c a * M (a + 1) * k (a + 1) :=
        mul_nonneg (mul_nonneg hC (hM _ ha)) (hk _ ha)
      have hed : 0 < Real.exp 1 * δ := mul_pos (Real.exp_pos 1) hδ
      have : cascadeConst M k c a * M (a + 1) * k (a + 1) / (Real.exp 1 * δ) ≤
          cascadeConst M k c a * M (a + 1) * k (a + 1) * c := by
        rw [div_le_iff₀ hed]
        nlinarith
      linarith
    have hmat : (A.submatrix (↑) (↑) : Matrix {i // b i < a + 1 + 1} {i // b i < a + 1 + 1} ℝ) =
        (fromBlocks (A.submatrix (↑) (↑)) 0 K (A.toSquareBlock b (a + 1))).submatrix
          (splitLast b (a + 1)).symm (splitLast b (a + 1)).symm := by
      ext i j
      simp only [submatrix_apply, splitLast, Equiv.coe_fn_symm_mk]
      by_cases hi : b i.val < a + 1 <;> by_cases hj : b j.val < a + 1 <;>
        simp only [hi, hj, ↓reduceDIte, fromBlocks_apply₁₂]
      · rfl
      · exact hA _ _ (by have := j.property; omega)
      all_goals rfl
    rw [hmat]
    exact norm_le_of_submatrix_equiv _ h2

/-- **An explicit decay bound for a finite acyclic network.** Let the state matrix `A` on `ι` be
block lower triangular for the stage map `b : ι → ℕ` (a state of stage `b j` drives a state of
stage `b i` only if `b j ≤ b i`), with the stages `0, …, N`. Suppose that

* every stage `a ≤ N` decays, `‖xₐ t‖ ≤ M a exp (-α a t) ‖xₐ 0‖` for the diagonal block
  `A.toSquareBlock b a`, with `M a ≥ 0` and `γ ≤ α a`;
* the couplings into stage `a ≤ N` have Frobenius norm at most `k a ≥ 0`:
  `∑ i ∈ stage a, ∑ j ∈ stages < a, A i j ^ 2 ≤ k a ^ 2`;
* `δ > 0` and `1 ≤ e δ c`, i.e. `c ≥ 1 / (e δ)`.

Then every trajectory has `‖x t‖ ≤ cascadeConst M k c N exp (-(γ - N δ) t) ‖x 0‖`. The proof
splits off the last stage and applies `Matrix.norm_le_of_fromBlocks_zero₁₂_of_lt`, losing the
rate `δ` per stage. -/
theorem norm_le_of_blockTriangular_stages {A : Matrix ι ι ℝ} {b : ι → ℕ}
    (hA : A.BlockTriangular (OrderDual.toDual ∘ b)) {N : ℕ} (hN : ∀ i, b i ≤ N)
    {M α k : ℕ → ℝ} {γ δ c : ℝ} (hM : ∀ a ≤ N, 0 ≤ M a) (hk : ∀ a ≤ N, 0 ≤ k a)
    (hγ : ∀ a ≤ N, γ ≤ α a) (hδ : 0 < δ) (hc : 1 ≤ Real.exp 1 * δ * c)
    (hK : ∀ a ≤ N, ∑ i : {i // b i = a}, ∑ j : {j // b j < a}, A i j ^ 2 ≤ k a ^ 2)
    (hS : ∀ a ≤ N, ∀ x : ℝ → EuclideanSpace ℝ {i // b i = a},
      (toEuclideanCLM (𝕜 := ℝ) (A.toSquareBlock b a)).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ M a * Real.exp (-(α a * t)) * ‖x 0‖) :
    ∀ x : ℝ → EuclideanSpace ℝ ι, (toEuclideanCLM (𝕜 := ℝ) A).IsTrajectoryOn x (Ici 0) →
      ∀ t ≥ 0, ‖x t‖ ≤ cascadeConst M k c N * Real.exp (-((γ - N * δ) * t)) * ‖x 0‖ := by
  have hA' : ∀ i j, b i < b j → A i j = 0 := fun i j h =>
    hA (show OrderDual.toDual (b j) < OrderDual.toDual (b i) from h)
  have hP := norm_le_prefix hA' hM hk hγ hδ hc hK hS N le_rfl
  let e : ι ≃ {i // b i < N + 1} := (Equiv.subtypeUnivEquiv fun i => by
    have := hN i; omega).symm
  have hmat : A = (A.submatrix (↑) (↑) : Matrix {i // b i < N + 1} _ ℝ).submatrix e e := rfl
  rw [hmat]
  exact norm_le_of_submatrix_equiv e hP

/-- The states of stage `a` in `Σ a, κ a`, as the fibre of `Sigma.fst` over `a`. -/
private def sigmaFiber {N : ℕ} (κ : Fin (N + 1) → Type*) (a : Fin (N + 1)) :
    κ a ≃ {p : Σ a, κ a // (p.1 : ℕ) = a} where
  toFun i := ⟨⟨a, i⟩, rfl⟩
  invFun p := cast (congrArg κ (Fin.ext p.property)) p.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨a', i⟩, h⟩
    obtain rfl : a' = a := Fin.ext h
    rfl

/-- **An explicit decay bound for `N + 1` stages, on the stages' own states.** The state
`Σ a : Fin (N + 1), κ a` lists the states of each stage, and `A ⟨a, i⟩ ⟨a', j⟩ = 0` when
`a < a'` (later stages do not act on earlier ones). If the stage matrices
`A.submatrix (Sigma.mk a) (Sigma.mk a)` decay as `‖xₐ t‖ ≤ M a exp (-α a t) ‖xₐ 0‖` with
`M a ≥ 0` and `γ ≤ α a`, the couplings into stage `a` have Frobenius norm at most `k a`, `δ > 0`
and `1 ≤ e δ c`, then every trajectory has
`‖x t‖ ≤ cascadeConst M k c N exp (-(γ - N δ) t) ‖x 0‖`
(`Matrix.norm_le_of_blockTriangular_stages` for the stage map `Sigma.fst`). -/
theorem norm_le_of_sigma_stages {N : ℕ} {κ : Fin (N + 1) → Type*} [∀ a, Fintype (κ a)]
    [∀ a, DecidableEq (κ a)] {A : Matrix (Σ a, κ a) (Σ a, κ a) ℝ}
    (hA : ∀ i j, i.1 < j.1 → A i j = 0) {M α k : ℕ → ℝ} {γ δ c : ℝ}
    (hM : ∀ a : Fin (N + 1), 0 ≤ M a) (hk : ∀ a : Fin (N + 1), 0 ≤ k a)
    (hγ : ∀ a : Fin (N + 1), γ ≤ α a) (hδ : 0 < δ)
    (hc : 1 ≤ Real.exp 1 * δ * c)
    (hK : ∀ a : Fin (N + 1), ∑ i : κ a, ∑ j : {j : Σ a, κ a // j.1 < a}, A ⟨a, i⟩ j ^ 2 ≤
      k a ^ 2)
    (hS : ∀ a : Fin (N + 1), ∀ x : ℝ → EuclideanSpace ℝ (κ a),
      (toEuclideanCLM (𝕜 := ℝ) (A.submatrix (Sigma.mk a) (Sigma.mk a))).IsTrajectoryOn x
        (Ici 0) → ∀ t ≥ 0, ‖x t‖ ≤ M a * Real.exp (-(α a * t)) * ‖x 0‖) :
    ∀ x : ℝ → EuclideanSpace ℝ (Σ a, κ a),
      (toEuclideanCLM (𝕜 := ℝ) A).IsTrajectoryOn x (Ici 0) →
        ∀ t ≥ 0, ‖x t‖ ≤ cascadeConst M k c N * Real.exp (-((γ - N * δ) * t)) * ‖x 0‖ := by
  have hA' : A.BlockTriangular (OrderDual.toDual ∘ fun p : (Σ a, κ a) => (p.1 : ℕ)) :=
    fun i j h => hA i j (Fin.lt_def.2 h)
  refine norm_le_of_blockTriangular_stages hA' (fun p => Nat.le_of_lt_succ p.1.isLt)
    (fun a ha => hM ⟨a, Nat.lt_succ_of_le ha⟩) (fun a ha => hk ⟨a, Nat.lt_succ_of_le ha⟩)
    (fun a ha => hγ ⟨a, Nat.lt_succ_of_le ha⟩) hδ hc (fun a ha => ?_) (fun a ha => ?_)
  · obtain ⟨a, rfl⟩ : ∃ a' : Fin (N + 1), (a' : ℕ) = a := ⟨⟨a, Nat.lt_succ_of_le ha⟩, rfl⟩
    refine le_trans (le_of_eq ?_) (hK a)
    refine (Fintype.sum_equiv (sigmaFiber κ a)
      (fun i => ∑ j : {j : Σ a, κ a // j.1 < a}, A ⟨a, i⟩ j ^ 2)
      (fun p => ∑ j : {j : Σ a, κ a // (j.1 : ℕ) < a}, A p j ^ 2) fun i => ?_).symm
    let e : {j : Σ a, κ a // j.1 < a} ≃ {j : Σ a, κ a // (j.1 : ℕ) < (a : ℕ)} :=
      Equiv.subtypeEquivRight fun _ => Fin.lt_def
    exact Fintype.sum_equiv e (fun j => A ⟨a, i⟩ j ^ 2) (fun j => A ⟨a, i⟩ j ^ 2) fun _ => rfl
  · have hmat : A.toSquareBlock (fun p => (p.1 : ℕ)) a =
        (A.submatrix (Sigma.mk (⟨a, Nat.lt_succ_of_le ha⟩ : Fin (N + 1)))
          (Sigma.mk ⟨a, Nat.lt_succ_of_le ha⟩)).submatrix
          (sigmaFiber κ ⟨a, Nat.lt_succ_of_le ha⟩).symm
          (sigmaFiber κ ⟨a, Nat.lt_succ_of_le ha⟩).symm := by
      ext ⟨⟨a', i⟩, hi⟩ ⟨⟨a'', j⟩, hj⟩
      obtain rfl : a' = ⟨a, Nat.lt_succ_of_le ha⟩ := Fin.ext hi
      obtain rfl : a'' = ⟨a, Nat.lt_succ_of_le ha⟩ := Fin.ext hj
      rfl
    rw [hmat]
    exact norm_le_of_submatrix_equiv _ (hS _)

end Cslib.ForMathlib.Matrix
