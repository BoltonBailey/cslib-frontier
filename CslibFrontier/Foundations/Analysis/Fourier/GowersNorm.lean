/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gowers Uniformity Norms and the Generalized von Neumann Theorem

Iterated additive discrete derivatives (built on Mathlib's `fwdDiff`), multiplicative discrete
derivatives, Gowers uniformity norms `‖f‖_{U^d}` on finite abelian groups, systems of linear forms
over finite prime fields, an analytic uniformity-control property for linear-form averages,
monotonicity and phase invariance of Gowers norms, and the generalized von Neumann inequality.

## Main definitions

* `LinearForm`, `LinearFormSystem`, `HasFiniteComplexity`: systems of linear forms over `𝔽_p`
  and the finite-complexity (nonzero, pairwise non-proportional) condition.
* `iterAddDeriv`: iterated additive discrete derivatives `D_{h₁} ⋯ D_{h_d} f` built from
  Mathlib's `fwdDiff`.
* `mulDeriv`, `iterMulDeriv`: multiplicative discrete derivatives `Δ_h f`.
* `gowersNormPow`, `gowersNorm`: the Gowers uniformity norm `‖f‖_{U^d}`.
* `linearFormExpectation`, `linearFormExpectationC`, `HasComplexityAtMost`: real- and
  complex-valued multilinear linear-form averages, and the analytic uniformity-control property at
  Gowers order `d + 1` for independently chosen `[-1, 1]`-valued functions.

## Main results

* `gowersNormPow_succ_eq_expect_norm_sq`: recursive expectation identity for `‖f‖_{U^{d+1}}`.
* `gowersNorm_one_eq`: `‖f‖_{U^1} = ‖𝔼_{x ∈ V} f(x)‖`.
* `gowersNorm_le_succ`, `gowersNorm_mono`: monotonicity `‖f‖_{U^d} ≤ ‖f‖_{U^{d'}}` for `d ≤ d'`.
* `gowersNorm_mul_phase_eq`: invariance of `‖f‖_{U^d}` under multiplication by a real phase whose
  `d`-fold iterated forward difference takes integer values.
* `norm_linearFormExpectationC_le_gowersNorm`: generalized von Neumann inequality bounding
  `‖Λ_L(f)‖ ≤ ‖f i₀‖_{U^{m - 1}}` for `m ≥ 2` nonzero, pairwise non-proportional linear forms and
  `1`-bounded complex-valued functions.
* `hasComplexityAtMost_of_hasFiniteComplexity`: analytic uniformity-control corollary
  `HasComplexityAtMost L (m - 2)` (Gowers order `m - 1`) for a finite-complexity system of `m ≥ 2`
  linear forms, restricted to real-valued `[-1, 1]`-bounded inputs with `δ = ε`.

## Provenance and Scope

`HasComplexityAtMost` states the analytic uniformity-control property for independently chosen
real-valued `[-1, 1]`-bounded functions on `Fin n → ZMod p` with one small `U^{d+1}` Gowers norm;
it carries no algebraic partition or span condition (unlike the combinatorial Cauchy–Schwarz
complexity or algebraic true complexity in [HatamiHatamiLovett2016]).

The generalized von Neumann bound `norm_linearFormExpectationC_le_gowersNorm`
(`‖Λ_L(f)‖ ≤ ‖f i₀‖_{U^{m - 1}}` for `m ≥ 2` nonzero, pairwise non-proportional linear forms over
`𝔽_p` and `1`-bounded complex-valued functions on any finite `𝔽_p`-vector space `V`) follows
[Hatami, Hatami, and Lovett, §3.3, Lemma 3.14 and the singleton-partition observation immediately
after it, pp. 462–463][HatamiHatamiLovett2016], which gives Cauchy–Schwarz complexity at most
`m - 2` and hence Gowers order `m - 1` for pairwise linearly independent forms. The Lean corollary
`hasComplexityAtMost_of_hasFiniteComplexity` restricts that bound to real-valued `[-1, 1]`-bounded
inputs on `Fin n → ZMod p` and takes `δ = ε`.

## References

* [H. Hatami, P. Hatami, S. Lovett, *General Systems of Linear Forms: Equidistribution and True
  Complexity*][HatamiHatamiLovett2016]
-/

public section

namespace Cslib.Fourier

section LinearForms

variable {p : ℕ} [Fact p.Prime]

/-- A linear form over `𝔽_p` in `ℓ` variables. -/
abbrev LinearForm (p ℓ : ℕ) := Fin ℓ → ZMod p

/-- Evaluation of a linear form `L` at `x : Fin ℓ → V`. -/
def LinearForm.eval {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {ℓ : ℕ}
    (L : LinearForm p ℓ) (x : Fin ℓ → V) : V :=
  ∑ i : Fin ℓ, L i • x i

theorem LinearForm.eval_eq_sum {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {ℓ : ℕ}
    (L : LinearForm p ℓ) (x : Fin ℓ → V) :
    L.eval x = ∑ i : Fin ℓ, L i • x i := by
  rfl

@[simp]
theorem LinearForm.eval_zero_form {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {ℓ : ℕ}
    (x : Fin ℓ → V) : LinearForm.eval (p := p) (0 : LinearForm p ℓ) x = 0 := by
  simp [LinearForm.eval]

@[simp]
theorem LinearForm.eval_zero_arg {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {ℓ : ℕ}
    (L : LinearForm p ℓ) : L.eval (0 : Fin ℓ → V) = 0 := by
  simp [LinearForm.eval]

theorem LinearForm.eval_add_arg {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {ℓ : ℕ}
    (L : LinearForm p ℓ) (x y : Fin ℓ → V) :
    L.eval (x + y) = L.eval x + L.eval y := by
  simp [LinearForm.eval, Finset.sum_add_distrib]

theorem LinearForm.eval_smul_arg {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {ℓ : ℕ}
    (L : LinearForm p ℓ) (c : ZMod p) (x : Fin ℓ → V) :
    L.eval (c • x) = c • L.eval x := by
  simp only [LinearForm.eval, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm]

theorem LinearForm.eval_smul_form {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {ℓ : ℕ}
    (c : ZMod p) (L : LinearForm p ℓ) (x : Fin ℓ → V) :
    (c • L).eval x = c • L.eval x := by
  simp only [LinearForm.eval, Pi.smul_apply, Finset.smul_sum, smul_eq_mul, mul_smul]

theorem LinearForm.eval_map {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W] {ℓ : ℕ}
    (φ : V →ₗ[ZMod p] W) (L : LinearForm p ℓ) (x : Fin ℓ → V) :
    φ (L.eval x) = L.eval (φ ∘ x) := by
  simp [LinearForm.eval, map_sum, map_smul]

/-- A system of linear forms over `𝔽_p` in `ℓ` variables, indexed by `ι`. -/
abbrev LinearFormSystem (p : ℕ) (ι : Type*) (ℓ : ℕ) := ι → LinearForm p ℓ

/-- Real-valued multilinear expectation `𝔼_{x ∈ V^ℓ} [∏_{i ∈ ι} f_i(L_i(x))]`. -/
noncomputable def linearFormExpectation {ι : Type*} [Fintype ι] {ℓ : ℕ} {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (L : LinearFormSystem p ι ℓ) (f : ι → V → ℝ) : ℝ :=
  (∑ x : Fin ℓ → V, ∏ i : ι, f i ((L i).eval x)) / (Fintype.card (Fin ℓ → V) : ℝ)

theorem linearFormExpectation_eq_sum_div {ι : Type*} [Fintype ι] {ℓ : ℕ} {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (L : LinearFormSystem p ι ℓ) (f : ι → V → ℝ) :
    linearFormExpectation L f =
      (∑ x : Fin ℓ → V, ∏ i : ι, f i ((L i).eval x)) / (Fintype.card (Fin ℓ → V) : ℝ) := by
  rfl

/-- A system of linear forms has *finite complexity* if no
form is identically zero and no two distinct forms are scalar multiples of each other. -/
def HasFiniteComplexity {ι : Type*} {ℓ : ℕ} (L : LinearFormSystem p ι ℓ) : Prop :=
  (∀ i : ι, L i ≠ 0) ∧ (∀ i j : ι, i ≠ j → ∀ c : ZMod p, L i ≠ c • L j)

theorem hasFiniteComplexity_iff {ι : Type*} {ℓ : ℕ} (L : LinearFormSystem p ι ℓ) :
    HasFiniteComplexity (p := p) L ↔
      (∀ i : ι, L i ≠ 0) ∧ (∀ i j : ι, i ≠ j → ∀ c : ZMod p, L i ≠ c • L j) := by
  rfl

end LinearForms


/-- Iterated additive discrete derivative `D_{h₁} ⋯ D_{h_d} f`, built from Mathlib's `fwdDiff`. -/
def iterAddDeriv {V G : Type*} [AddCommMonoid V] [AddCommGroup G] :
    ∀ {d : ℕ}, (Fin d → V) → (V → G) → (V → G)
  | 0, _, f => f
  | _ + 1, h, f => fwdDiff (h 0) (iterAddDeriv (fun i => h i.succ) f)

@[simp]
theorem iterAddDeriv_zero {V G : Type*} [AddCommMonoid V] [AddCommGroup G]
    (h : Fin 0 → V) (f : V → G) : iterAddDeriv h f = f := by rfl

theorem iterAddDeriv_succ {V G : Type*} [AddCommMonoid V] [AddCommGroup G] {d : ℕ}
    (h : Fin (d + 1) → V) (f : V → G) :
    iterAddDeriv h f = fwdDiff (h 0) (iterAddDeriv (fun i => h i.succ) f) := by rfl

theorem iterAddDeriv_add {V G : Type*} [AddCommMonoid V] [AddCommGroup G] :
    ∀ {d : ℕ} (h : Fin d → V) (f g : V → G),
      iterAddDeriv h (f + g) = iterAddDeriv h f + iterAddDeriv h g
  | 0, _, _, _ => rfl
  | _ + 1, h, f, g => by
    rw [iterAddDeriv_succ, iterAddDeriv_succ, iterAddDeriv_succ, iterAddDeriv_add, fwdDiff_add]

theorem iterAddDeriv_neg {V G : Type*} [AddCommMonoid V] [AddCommGroup G] :
    ∀ {d : ℕ} (h : Fin d → V) (f : V → G),
      iterAddDeriv h (-f) = -iterAddDeriv h f
  | 0, _, _ => rfl
  | _ + 1, h, f => by
    rw [iterAddDeriv_succ, iterAddDeriv_succ, iterAddDeriv_neg]
    exact map_neg (fwdDiff_aux.fwdDiffₗ V G (h 0)) _

theorem iterAddDeriv_const_smul {V G R : Type*} [AddCommMonoid V] [AddCommGroup G]
    [Monoid R] [DistribMulAction R G] :
    ∀ {d : ℕ} (r : R) (h : Fin d → V) (f : V → G),
      iterAddDeriv h (r • f) = r • iterAddDeriv h f
  | 0, _, _, _ => rfl
  | _ + 1, r, h, f => by
    rw [iterAddDeriv_succ, iterAddDeriv_succ, iterAddDeriv_const_smul, fwdDiff_const_smul]

theorem iterAddDeriv_const {V G : Type*} [AddCommMonoid V] [AddCommGroup G] {d : ℕ}
    (h : Fin (d + 1) → V) (c : G) :
    iterAddDeriv h (fun _ => c) = 0 := by
  induction d with
  | zero =>
    rw [iterAddDeriv_succ, iterAddDeriv_zero, fwdDiff_const]
    rfl
  | succ d ih =>
    rw [iterAddDeriv_succ, ih]
    exact fwdDiff_const (h 0) (0 : G)

/-- Multiplicative derivative `(Δ_h f)(x) = f(x + h) * conj(f(x))`. -/
def mulDeriv {V : Type*} [Add V] (h : V) (f : V → ℂ) (x : V) : ℂ :=
  f (x + h) * starRingEnd ℂ (f x)

theorem mulDeriv_apply {V : Type*} [Add V] (h : V) (f : V → ℂ) (x : V) :
    mulDeriv h f x = f (x + h) * starRingEnd ℂ (f x) := by rfl

/-- Iterated multiplicative derivative `Δ_{h₁} ⋯ Δ_{h_d} f`. -/
def iterMulDeriv {V : Type*} [Add V] : ∀ {d : ℕ}, (Fin d → V) → (V → ℂ) → (V → ℂ)
  | 0, _, f => f
  | _ + 1, h, f => mulDeriv (h 0) (iterMulDeriv (fun i => h i.succ) f)

@[simp]
theorem iterMulDeriv_zero {V : Type*} [Add V] (h : Fin 0 → V) (f : V → ℂ) :
    iterMulDeriv h f = f := by rfl

theorem iterMulDeriv_succ {V : Type*} [Add V] {d : ℕ} (h : Fin (d + 1) → V) (f : V → ℂ) :
    iterMulDeriv h f = mulDeriv (h 0) (iterMulDeriv (fun i => h i.succ) f) := by rfl

theorem mulDeriv_mul {V : Type*} [Add V] (h : V) (f g : V → ℂ) (x : V) :
    mulDeriv h (fun y => f y * g y) x = mulDeriv h f x * mulDeriv h g x := by
  simp only [mulDeriv, map_mul]
  ring

theorem iterMulDeriv_mul {V : Type*} [Add V] :
    ∀ {d : ℕ} (h : Fin d → V) (f g : V → ℂ) (x : V),
      iterMulDeriv h (fun y => f y * g y) x = iterMulDeriv h f x * iterMulDeriv h g x
  | 0, _, _, _, _ => rfl
  | _ + 1, h, f, g, x => by
    simp only [iterMulDeriv_succ]
    have ih : iterMulDeriv (fun i => h i.succ) (fun y => f y * g y) =
        fun y => iterMulDeriv (fun i => h i.succ) f y *
          iterMulDeriv (fun i => h i.succ) g y :=
      funext (iterMulDeriv_mul (fun i => h i.succ) f g)
    rw [ih, mulDeriv_mul]

theorem mulDeriv_comm {V : Type*} [AddCommMonoid V] (h₁ h₂ : V) (f : V → ℂ) (x : V) :
    mulDeriv h₁ (mulDeriv h₂ f) x = mulDeriv h₂ (mulDeriv h₁ f) x := by
  simp only [mulDeriv, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    add_right_comm]
  ring

theorem iterMulDeriv_mulDeriv {V : Type*} [AddCommMonoid V] :
    ∀ {d : ℕ} (h : Fin d → V) (k : V) (f : V → ℂ) (x : V),
      iterMulDeriv h (mulDeriv k f) x = mulDeriv k (iterMulDeriv h f) x
  | 0, _, _, _, _ => rfl
  | _ + 1, h, k, f, x => by
    simp only [iterMulDeriv_succ]
    have ih : iterMulDeriv (fun i => h i.succ) (mulDeriv k f) =
        mulDeriv k (iterMulDeriv (fun i => h i.succ) f) :=
      funext (iterMulDeriv_mulDeriv (fun i => h i.succ) k f)
    rw [ih, mulDeriv_comm]

theorem norm_mulDeriv_le_one {V : Type*} [Add V] {f : V → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (h x : V) : ‖mulDeriv h f x‖ ≤ 1 := by
  simp only [mulDeriv, norm_mul, RCLike.norm_conj]
  calc
    ‖f (x + h)‖ * ‖f x‖ ≤ 1 * 1 := mul_le_mul (hf _) (hf _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The `2^d`-th power of the Gowers uniformity norm:
`𝔼_{x, h₁, ..., h_d ∈ V} (Δ_{h₁} ⋯ Δ_{h_d} f)(x)`. -/
noncomputable def gowersNormPow {V : Type*} [AddCommGroup V] [Fintype V]
    (d : ℕ) (f : V → ℂ) : ℂ :=
  (∑ h : Fin d → V, ∑ x : V, iterMulDeriv h f x) / ((Fintype.card V : ℂ) ^ (d + 1))

/-- The Gowers uniformity norm `‖f‖_{U^d} = |𝔼_{x, h₁, ..., h_d} Δ_{h₁} ⋯ Δ_{h_d} f(x)|^{1/2^d}`. -/
noncomputable def gowersNorm {V : Type*} [AddCommGroup V] [Fintype V]
    (d : ℕ) (f : V → ℂ) : ℝ :=
  ‖gowersNormPow d f‖ ^ ((1 : ℝ) / (2 ^ d : ℝ))

theorem gowersNorm_nonneg {V : Type*} [AddCommGroup V] [Fintype V]
    (d : ℕ) (f : V → ℂ) : 0 ≤ gowersNorm d f :=
  Real.rpow_nonneg (norm_nonneg _) _

theorem gowersNormPow_eq {V : Type*} [AddCommGroup V] [Fintype V]
    (d : ℕ) (f : V → ℂ) :
    gowersNormPow d f =
      (∑ h : Fin d → V, ∑ x : V, iterMulDeriv h f x) / ((Fintype.card V : ℂ) ^ (d + 1)) := by
  rfl

theorem gowersNorm_eq {V : Type*} [AddCommGroup V] [Fintype V]
    (d : ℕ) (f : V → ℂ) :
    gowersNorm d f = ‖gowersNormPow d f‖ ^ ((1 : ℝ) / (2 ^ d : ℝ)) := by
  rfl

/-- Elementary double-sum identity `∑_{h, x} g(x + h) conj(g(x)) = ‖∑_x g(x)‖²`. -/
theorem sum_mulDeriv_eq_norm_sq {V : Type*} [AddCommGroup V] [Fintype V] (g : V → ℂ) :
    (∑ h : V, ∑ x : V, mulDeriv h g x) = ((‖∑ x : V, g x‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : (∑ h : V, ∑ x : V, mulDeriv h g x) =
      ∑ x : V, (∑ h : V, g (x + h)) * starRingEnd ℂ (g x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mulDeriv, Finset.sum_mul]
  have hshift : ∀ x : V, ∑ h : V, g (x + h) = ∑ y : V, g y := fun x =>
    Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
  rw [h1]
  simp_rw [hshift, ← Finset.mul_sum, ← map_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Inductive identity:
`gowersNormPow (d + 1) f = 𝔼_{h ∈ V^d} ‖𝔼_{x ∈ V} (Δ_h f)(x)‖²`. -/
theorem gowersNormPow_succ_eq_expect_norm_sq {V : Type*} [AddCommGroup V] [Fintype V]
    (d : ℕ) (f : V → ℂ) :
    gowersNormPow (d + 1) f =
      (((∑ h : Fin d → V,
          ‖(∑ x : V, iterMulDeriv h f x) / (Fintype.card V : ℂ)‖ ^ 2) /
          ((Fintype.card V : ℝ) ^ d) : ℝ) : ℂ) := by
  unfold gowersNormPow
  have hsum :
      (∑ h : Fin (d + 1) → V, ∑ x : V, iterMulDeriv h f x) =
        ∑ hs : Fin d → V, ((‖∑ x : V, iterMulDeriv hs f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (d + 1) => V)).symm _
      (fun p => ∑ x : V, mulDeriv p.1 (iterMulDeriv p.2 f) x) (fun h => by
        simp only [Fin.consEquiv_symm_apply, iterMulDeriv_succ]
        rfl)]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun hs _ => ?_
    exact sum_mulDeriv_eq_norm_sq (iterMulDeriv hs f)
  rw [hsum]
  have hcard_pos : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := V)).ne'
  have hcard_posC : (Fintype.card V : ℂ) ≠ 0 := by
    exact_mod_cast hcard_pos
  have hnorm_div : ∀ hs : Fin d → V,
      ‖(∑ x : V, iterMulDeriv hs f x) / (Fintype.card V : ℂ)‖ ^ 2 =
        ‖∑ x : V, iterMulDeriv hs f x‖ ^ 2 / (Fintype.card V : ℝ) ^ 2 := by
    intro hs
    rw [norm_div, Complex.norm_natCast, div_pow]
  simp_rw [hnorm_div, ← Finset.sum_div, div_div, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
  congr 1
  ring

/-- `gowersNormPow (d + 1) f` is equal to the average of `gowersNormPow d (mulDeriv k f)` over
`k ∈ V`. -/
theorem gowersNormPow_succ_eq_avg_mulDeriv {V : Type*} [AddCommGroup V] [Fintype V]
    (d : ℕ) (f : V → ℂ) :
    gowersNormPow (d + 1) f =
      (∑ k : V, gowersNormPow d (mulDeriv k f)) / (Fintype.card V : ℂ) := by
  unfold gowersNormPow
  rw [← Finset.sum_div, div_div, ← pow_succ]
  congr 1
  rw [Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (d + 1) => V)).symm _
    (fun p => ∑ x : V, iterMulDeriv p.2 (mulDeriv p.1 f) x) (fun h => by
      simp only [Fin.consEquiv_symm_apply, iterMulDeriv_succ]
      refine Finset.sum_congr rfl fun x _ => ?_
      exact (iterMulDeriv_mulDeriv (fun i => h i.succ) (h 0) f x).symm)]
  rw [Fintype.sum_prod_type]

theorem gowersNorm_pow_two_pow {V : Type*} [AddCommGroup V] [Fintype V]
    (d : ℕ) (f : V → ℂ) :
    gowersNorm d f ^ (2 ^ d) = ‖gowersNormPow d f‖ := by
  unfold gowersNorm
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  have h2 : (2 ^ d : ℝ) ≠ 0 := by positivity
  have hcast : ((2 ^ d : ℕ) : ℝ) = (2 ^ d : ℝ) := by push_cast; rfl
  rw [hcast, one_div_mul_cancel h2, Real.rpow_one]

/-- `‖f‖_{U^1} = ‖𝔼_{x ∈ V} f(x)‖`. -/
theorem gowersNorm_one_eq {V : Type*} [AddCommGroup V] [Fintype V] (f : V → ℂ) :
    gowersNorm 1 f = ‖(∑ x : V, f x) / (Fintype.card V : ℂ)‖ := by
  unfold gowersNorm
  rw [gowersNormPow_succ_eq_expect_norm_sq 0 f]
  simp only [pow_zero, div_one, Fintype.sum_unique, iterMulDeriv_zero, Complex.norm_real,
    Real.norm_eq_abs, pow_one]
  rw [abs_of_nonneg (sq_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

/-- Monotonicity of Gowers uniformity norms: `‖f‖_{U^d} ≤ ‖f‖_{U^{d+1}}` for every `d ≥ 0`. -/
theorem gowersNorm_le_succ {V : Type*} [AddCommGroup V] [Fintype V]
    (d : ℕ) (f : V → ℂ) :
    gowersNorm d f ≤ gowersNorm (d + 1) f := by
  have hpow : ‖gowersNormPow d f‖ ^ 2 ≤ ‖gowersNormPow (d + 1) f‖ := by
    rw [gowersNormPow_succ_eq_expect_norm_sq d f, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))]
    have havg : gowersNormPow d f =
        (∑ h : Fin d → V, (∑ x : V, iterMulDeriv h f x) / (Fintype.card V : ℂ)) /
          ((Fintype.card V : ℂ) ^ d) := by
      unfold gowersNormPow
      rw [← Finset.sum_div, div_div, ← pow_succ']
    rw [havg, norm_div, norm_pow, Complex.norm_natCast]
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ d := by
      have : (0 : ℝ) < (Fintype.card V : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := V)
      positivity
    have hcs :
        (∑ h : Fin d → V, ‖(∑ x : V, iterMulDeriv h f x) / (Fintype.card V : ℂ)‖) ^ 2 ≤
          ((Fintype.card V : ℝ) ^ d) *
            ∑ h : Fin d → V, ‖(∑ x : V, iterMulDeriv h f x) / (Fintype.card V : ℂ)‖ ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d → V)))
        (f := fun h => ‖(∑ x : V, iterMulDeriv h f x) / (Fintype.card V : ℂ)‖)
      simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h
    have htri :
        ‖∑ h : Fin d → V, (∑ x : V, iterMulDeriv h f x) / (Fintype.card V : ℂ)‖ ≤
          ∑ h : Fin d → V, ‖(∑ x : V, iterMulDeriv h f x) / (Fintype.card V : ℂ)‖ :=
      norm_sum_le _ _
    have hsq :
        ‖∑ h : Fin d → V, (∑ x : V, iterMulDeriv h f x) / (Fintype.card V : ℂ)‖ ^ 2 ≤
          ((Fintype.card V : ℝ) ^ d) *
            ∑ h : Fin d → V, ‖(∑ x : V, iterMulDeriv h f x) / (Fintype.card V : ℂ)‖ ^ 2 :=
      le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) hcs
    rw [div_pow, div_le_div_iff₀ (pow_pos hcard_pos 2) hcard_pos]
    calc
      ‖∑ h : Fin d → V, (∑ x : V, iterMulDeriv h f x) / (Fintype.card V : ℂ)‖ ^ 2 *
          (Fintype.card V : ℝ) ^ d
        ≤ (((Fintype.card V : ℝ) ^ d) *
            ∑ h : Fin d → V, ‖(∑ x : V, iterMulDeriv h f x) / (Fintype.card V : ℂ)‖ ^ 2) *
          (Fintype.card V : ℝ) ^ d := mul_le_mul_of_nonneg_right hsq hcard_pos.le
      _ = (∑ h : Fin d → V, ‖(∑ x : V, iterMulDeriv h f x) / (Fintype.card V : ℂ)‖ ^ 2) *
          ((Fintype.card V : ℝ) ^ d) ^ 2 := by ring
  unfold gowersNorm
  have hexp : 0 ≤ (1 : ℝ) / (2 ^ (d + 1) : ℝ) := by positivity
  have hr := Real.rpow_le_rpow (sq_nonneg _) hpow hexp
  have hlhs : (‖gowersNormPow d f‖ ^ 2) ^ ((1 : ℝ) / (2 ^ (d + 1) : ℝ)) =
      ‖gowersNormPow d f‖ ^ ((1 : ℝ) / (2 ^ d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    rw [pow_succ]
    field_simp
  rwa [hlhs] at hr

theorem gowersNorm_mono {V : Type*} [AddCommGroup V] [Fintype V]
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (f : V → ℂ) :
    gowersNorm d₁ f ≤ gowersNorm d₂ f := by
  induction hd with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (gowersNorm_le_succ _ f)

/-- Multiplicative derivative of a real phase `x ↦ exp(2πi P(x))` equals
`exp(2πi (fwdDiff h P x))`. -/
theorem mulDeriv_cexp_phase {V : Type*} [AddCommMonoid V] (h : V) (P : V → ℝ) (x : V) :
    mulDeriv h (fun y => Complex.exp (2 * Real.pi * Complex.I * (P y : ℂ))) x =
      Complex.exp (2 * Real.pi * Complex.I * ((fwdDiff h P x : ℝ) : ℂ)) := by
  unfold mulDeriv fwdDiff
  rw [← Complex.exp_conj, map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem iterMulDeriv_cexp_phase {V : Type*} [AddCommMonoid V] :
    ∀ {d : ℕ} (h : Fin d → V) (P : V → ℝ) (x : V),
      iterMulDeriv h (fun y => Complex.exp (2 * Real.pi * Complex.I * (P y : ℂ))) x =
        Complex.exp (2 * Real.pi * Complex.I * ((iterAddDeriv h P x : ℝ) : ℂ))
  | 0, _, _, _ => rfl
  | _ + 1, h, P, x => by
    simp only [iterMulDeriv_succ, iterAddDeriv_succ]
    have ih :
        iterMulDeriv (fun i => h i.succ)
          (fun y => Complex.exp (2 * Real.pi * Complex.I * (P y : ℂ))) =
        fun y => Complex.exp
          (2 * Real.pi * Complex.I * ((iterAddDeriv (fun i => h i.succ) P y : ℝ) : ℂ)) :=
      funext (iterMulDeriv_cexp_phase (fun i => h i.succ) P)
    rw [ih, mulDeriv_cexp_phase]

/-- Invariance of the Gowers `U^d`-norm under multiplication by a real phase whose `d`-fold
iterated forward difference takes integer values (`P` of degree `< d`). -/
theorem gowersNorm_mul_phase_eq {V : Type*} [AddCommGroup V] [Fintype V]
    {d : ℕ} (f : V → ℂ) (P : V → ℝ)
    (hP : ∀ (h : Fin d → V) (x : V), ∃ k : ℤ, iterAddDeriv h P x = (k : ℝ)) :
    gowersNorm d (fun x => f x * Complex.exp (2 * Real.pi * Complex.I * (P x : ℂ))) =
      gowersNorm d f := by
  unfold gowersNorm gowersNormPow
  have hsum :
      (∑ h : Fin d → V, ∑ x : V,
          iterMulDeriv h (fun y => f y * Complex.exp (2 * Real.pi * Complex.I * (P y : ℂ))) x) =
        ∑ h : Fin d → V, ∑ x : V, iterMulDeriv h f x := by
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun x _ => ?_
    rw [iterMulDeriv_mul, iterMulDeriv_cexp_phase]
    obtain ⟨k, hk⟩ := hP h x
    rw [hk]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ)) = 1 := by
      have hmul :
          (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [hmul]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hexp, mul_one]
  rw [hsum]

/-- Complex-valued linear-form expectation
`Λ_L(f₁, ..., f_m) = 𝔼_{x ∈ V^ℓ} [∏_i f_i(L_i(x))]`. -/
noncomputable def linearFormExpectationC {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] {ℓ : ℕ}
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (L : LinearFormSystem p ι ℓ) (f : ι → V → ℂ) : ℂ :=
  (∑ x : Fin ℓ → V, ∏ i : ι, f i ((L i).eval x)) / (Fintype.card (Fin ℓ → V) : ℂ)

theorem linearFormExpectationC_eq_sum_div {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] {ℓ : ℕ}
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (L : LinearFormSystem p ι ℓ) (f : ι → V → ℂ) :
    linearFormExpectationC L f =
      (∑ x : Fin ℓ → V, ∏ i : ι, f i ((L i).eval x)) / (Fintype.card (Fin ℓ → V) : ℂ) := by
  rfl

theorem linearFormExpectationC_ofReal {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] {ℓ : ℕ}
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (L : LinearFormSystem p ι ℓ) (f : ι → V → ℝ) :
    linearFormExpectationC L (fun i x => (f i x : ℂ)) =
      (linearFormExpectation L f : ℂ) := by
  unfold linearFormExpectationC
  rw [linearFormExpectation_eq_sum_div]
  push_cast
  rfl

/-- Analytic uniformity-control property at Gowers order `d + 1` for a system `L` of linear forms
over `𝔽_p`: for every `ε > 0` there exists `δ > 0` such that for every `n : ℕ` and independently
chosen real-valued functions `f_i : (Fin n → ZMod p) → [-1, 1]`, if some `f_i` has
`‖f_i‖_{U^{d+1}} ≤ δ`, then `|Λ_L(f)| ≤ ε`. This is an analytic uniformity-control property
without an algebraic partition or span condition. -/
def HasComplexityAtMost {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] {ℓ : ℕ}
    (L : LinearFormSystem p ι ℓ) (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (f : ι → (Fin n → ZMod p) → ℝ),
      (∀ i x, |f i x| ≤ 1) →
      (∃ i : ι, gowersNorm (d + 1) (fun x => (f i x : ℂ)) ≤ δ) →
      |linearFormExpectation L f| ≤ ε

theorem hasComplexityAtMost_iff {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] {ℓ : ℕ}
    (L : LinearFormSystem p ι ℓ) (d : ℕ) :
    HasComplexityAtMost L d ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (n : ℕ) (f : ι → (Fin n → ZMod p) → ℝ),
          (∀ i x, |f i x| ≤ 1) →
          (∃ i : ι, gowersNorm (d + 1) (fun x => (f i x : ℂ)) ≤ δ) →
          |linearFormExpectation L f| ≤ ε := by
  rfl

/-- Linear-algebraic separation lemma: if `L₀ ≠ 0` is not a scalar multiple of `L₁`, then there
exists `w ∈ 𝔽_p^ℓ` with `L₁(w) = 0` and `L₀(w) = 1`. -/
private theorem exists_sep_vector {p ℓ : ℕ} [Fact p.Prime]
    {L₀ L₁ : LinearForm p ℓ} (hL₀ : L₀ ≠ 0) (hnot : ∀ c : ZMod p, L₀ ≠ c • L₁) :
    ∃ w : Fin ℓ → ZMod p, (∑ j : Fin ℓ, L₁ j * w j) = 0 ∧ (∑ j : Fin ℓ, L₀ j * w j) = 1 := by
  by_cases hL₁ : L₁ = 0
  · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin ℓ, L₀ j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hL₀ (funext h)
    refine ⟨fun j => if j = j₀ then (L₀ j₀)⁻¹ else 0, ?_, ?_⟩
    · simp [hL₁]
    · simp [mul_inv_cancel₀ hj₀]
  · obtain ⟨u, hu⟩ : ∃ u : Fin ℓ → ZMod p, (∑ j : Fin ℓ, L₁ j * u j) ≠ 0 := by
      obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin ℓ, L₁ j₁ ≠ 0 := by
        by_contra h
        push Not at h
        exact hL₁ (funext h)
      refine ⟨fun j => if j = j₁ then 1 else 0, ?_⟩
      simpa using hj₁
    let c : ZMod p := (∑ j : Fin ℓ, L₀ j * u j) * (∑ j : Fin ℓ, L₁ j * u j)⁻¹
    have hne : L₀ ≠ c • L₁ := hnot c
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin ℓ, L₀ j₀ ≠ c * L₁ j₀ := by
      by_contra h
      push Not at h
      exact hne (funext h)
    let e₀ : Fin ℓ → ZMod p := fun j => if j = j₀ then 1 else 0
    let w₀ : Fin ℓ → ZMod p := fun j => e₀ j - (L₁ j₀ * (∑ i : Fin ℓ, L₁ i * u i)⁻¹) * u j
    have hw₁ : (∑ j : Fin ℓ, L₁ j * w₀ j) = 0 := by
      have h1 : (∑ j : Fin ℓ, L₁ j * e₀ j) = L₁ j₀ := by simp [e₀]
      calc
        ∑ j : Fin ℓ, L₁ j * w₀ j
          = (∑ j : Fin ℓ, L₁ j * e₀ j) -
              (L₁ j₀ * (∑ i : Fin ℓ, L₁ i * u i)⁻¹) * (∑ j : Fin ℓ, L₁ j * u j) := by
            simp only [w₀, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
        _ = L₁ j₀ - L₁ j₀ * ((∑ i : Fin ℓ, L₁ i * u i)⁻¹ * (∑ j : Fin ℓ, L₁ j * u j)) := by
            rw [h1, mul_assoc]
        _ = L₁ j₀ - L₁ j₀ * 1 := by rw [inv_mul_cancel₀ hu]
        _ = 0 := by ring
    have hw₀ : (∑ j : Fin ℓ, L₀ j * w₀ j) ≠ 0 := by
      have h0 : (∑ j : Fin ℓ, L₀ j * e₀ j) = L₀ j₀ := by simp [e₀]
      have hcalc : (∑ j : Fin ℓ, L₀ j * w₀ j) = L₀ j₀ - c * L₁ j₀ := by
        calc
          ∑ j : Fin ℓ, L₀ j * w₀ j
            = (∑ j : Fin ℓ, L₀ j * e₀ j) -
                (L₁ j₀ * (∑ i : Fin ℓ, L₁ i * u i)⁻¹) * (∑ j : Fin ℓ, L₀ j * u j) := by
              simp only [w₀, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
          _ = L₀ j₀ - c * L₁ j₀ := by
              rw [h0]
              dsimp [c]
              ring
      rw [hcalc]
      exact sub_ne_zero.mpr hj₀
    let a : ZMod p := (∑ j : Fin ℓ, L₀ j * w₀ j)⁻¹
    refine ⟨fun j => a * w₀ j, ?_, ?_⟩
    · calc
        ∑ j : Fin ℓ, L₁ j * (a * w₀ j) = a * ∑ j : Fin ℓ, L₁ j * w₀ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [hw₁, mul_zero]
    · calc
        ∑ j : Fin ℓ, L₀ j * (a * w₀ j) = a * ∑ j : Fin ℓ, L₀ j * w₀ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        _ = 1 := inv_mul_cancel₀ hw₀

private theorem linearForm_eval_shift {p ℓ : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V]
    (L : LinearForm p ℓ) (x : Fin ℓ → V) (w : Fin ℓ → ZMod p) (h : V) :
    L.eval (fun j => x j + w j • h) = L.eval x + (∑ j : Fin ℓ, L j * w j) • h := by
  simp only [LinearForm.eval_eq_sum, smul_add, Finset.sum_add_distrib, smul_smul, Finset.sum_smul]

/-- Inductive generalized von Neumann bound for `k + 2` linear forms indexed by `Fin (k + 2)`
bounding `‖Λ_L(f)‖` by `‖f 0‖_{U^{k+1}}`. -/
private theorem norm_linearFormExpectationC_fin_le {p ℓ : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V] :
    ∀ (k : ℕ) (L : LinearFormSystem p (Fin (k + 2)) ℓ),
      HasFiniteComplexity (p := p) L →
      ∀ (f : Fin (k + 2) → V → ℂ),
        (∀ i x, ‖f i x‖ ≤ 1) →
        ‖linearFormExpectationC L f‖ ≤ gowersNorm (k + 1) (f 0)
  | 0, L, hL, f, hf => by
    rw [hasFiniteComplexity_iff] at hL
    obtain ⟨w, hw1, hw0⟩ := exists_sep_vector (p := p) (hL.1 0) (hL.2 0 1 (by decide))
    have hcardV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := V)
    have hcardV_ne : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast hcardV_pos.ne'
    have hfactor :
        linearFormExpectationC L f =
          ((∑ x : Fin ℓ → V, f 1 ((L 1).eval x)) / (Fintype.card (Fin ℓ → V) : ℂ)) *
            ((∑ v : V, f 0 v) / (Fintype.card V : ℂ)) := by
      unfold linearFormExpectationC
      have havg :
          (∑ x : Fin ℓ → V, ∏ i : Fin 2, f i ((L i).eval x)) =
            (∑ x : Fin ℓ → V, f 1 ((L 1).eval x) * (∑ v : V, f 0 v)) /
              (Fintype.card V : ℂ) := by
        rw [eq_div_iff hcardV_ne]
        have hstep :
            (∑ x : Fin ℓ → V, ∏ i : Fin 2, f i ((L i).eval x)) * (Fintype.card V : ℂ) =
              ∑ h : V, ∑ x : Fin ℓ → V,
                f 0 ((L 0).eval (fun j => x j + w j • h)) *
                  f 1 ((L 1).eval (fun j => x j + w j • h)) := by
          have hconst : ∀ h : V,
              (∑ x : Fin ℓ → V,
                  f 0 ((L 0).eval (fun j => x j + w j • h)) *
                    f 1 ((L 1).eval (fun j => x j + w j • h))) =
                ∑ x : Fin ℓ → V, ∏ i : Fin 2, f i ((L i).eval x) := by
            intro h
            let e : (Fin ℓ → V) ≃ (Fin ℓ → V) := Equiv.addRight (fun j => w j • h)
            refine Fintype.sum_equiv e _ _ fun x => ?_
            have he : e x = fun j => x j + w j • h := rfl
            simp [he, Fin.prod_univ_two]
          simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        rw [hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 : ∀ h : V,
            (L 1).eval (fun j => x j + w j • h) = (L 1).eval x := by
          intro h
          rw [linearForm_eval_shift, hw1, zero_smul, add_zero]
        have h0 : ∀ h : V,
            (L 0).eval (fun j => x j + w j • h) = (L 0).eval x + h := by
          intro h
          rw [linearForm_eval_shift, hw0, one_smul]
        simp_rw [h0, h1, ← Finset.sum_mul]
        rw [mul_comm]
        congr 1
        exact Fintype.sum_equiv (Equiv.addLeft ((L 0).eval x)) _ _ fun _ => rfl
      rw [havg, ← Finset.sum_mul, div_div, div_mul_div_comm, mul_comm (Fintype.card V : ℂ)]
    rw [hfactor, norm_mul]
    have hnorm0 : ‖(∑ v : V, f 0 v) / (Fintype.card V : ℂ)‖ = gowersNorm 1 (f 0) :=
      (gowersNorm_one_eq (f 0)).symm
    rw [hnorm0]
    have hbound1 :
        ‖(∑ x : Fin ℓ → V, f 1 ((L 1).eval x)) / (Fintype.card (Fin ℓ → V) : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_natCast]
      have hpos : (0 : ℝ) < (Fintype.card (Fin ℓ → V) : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := Fin ℓ → V)
      rw [div_le_one hpos]
      calc
        ‖∑ x : Fin ℓ → V, f 1 ((L 1).eval x)‖
          ≤ ∑ x : Fin ℓ → V, ‖f 1 ((L 1).eval x)‖ := norm_sum_le _ _
        _ ≤ ∑ _x : Fin ℓ → V, (1 : ℝ) := Finset.sum_le_sum fun x _ => hf 1 _
        _ = (Fintype.card (Fin ℓ → V) : ℝ) := by simp
    calc
      ‖(∑ x : Fin ℓ → V, f 1 ((L 1).eval x)) / (Fintype.card (Fin ℓ → V) : ℂ)‖ *
          gowersNorm 1 (f 0)
        ≤ 1 * gowersNorm 1 (f 0) :=
          mul_le_mul_of_nonneg_right hbound1 (gowersNorm_nonneg 1 (f 0))
      _ = gowersNorm 1 (f 0) := one_mul _
  | k + 1, L, hL, f, hf => by
    rw [hasFiniteComplexity_iff] at hL
    let last : Fin (k + 3) := Fin.last (k + 2)
    have h0last : (0 : Fin (k + 3)) ≠ last := by
      intro h
      have := congrArg Fin.val h
      simp [last] at this
    obtain ⟨w, hwlast, hw0⟩ := exists_sep_vector (p := p) (hL.1 0) (hL.2 0 last h0last)
    let L' : LinearFormSystem p (Fin (k + 2)) ℓ := fun i => L i.castSucc
    have hL' : HasFiniteComplexity (p := p) L' := by
      rw [hasFiniteComplexity_iff]
      refine ⟨fun i => hL.1 i.castSucc, fun i j hij c => ?_⟩
      exact hL.2 i.castSucc j.castSucc (fun h => hij (Fin.castSucc_injective _ h)) c
    have hcardV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := V)
    have hcardVℓ_pos : (0 : ℝ) < (Fintype.card (Fin ℓ → V) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Fin ℓ → V)
    have hcardV_ne : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast hcardV_pos.ne'
    let Sx : (Fin ℓ → V) → ℂ := fun x =>
      (∑ h : V, ∏ i : Fin (k + 2),
        f i.castSucc ((L i.castSucc).eval (fun j => x j + w j • h))) / (Fintype.card V : ℂ)
    have hexp_eq :
        linearFormExpectationC L f =
          (∑ x : Fin ℓ → V, f last ((L last).eval x) * Sx x) /
            (Fintype.card (Fin ℓ → V) : ℂ) := by
      unfold linearFormExpectationC
      congr 1
      have hinner :
          (∑ x : Fin ℓ → V, f last ((L last).eval x) * Sx x) * (Fintype.card V : ℂ) =
            (∑ x : Fin ℓ → V, ∏ i : Fin (k + 3), f i ((L i).eval x)) *
              (Fintype.card V : ℂ) := by
        calc
          (∑ x : Fin ℓ → V, f last ((L last).eval x) * Sx x) * (Fintype.card V : ℂ)
            = ∑ x : Fin ℓ → V,
                f last ((L last).eval x) *
                  ∑ h : V, ∏ i : Fin (k + 2),
                    f i.castSucc ((L i.castSucc).eval (fun j => x j + w j • h)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => ?_
              dsimp [Sx]
              rw [mul_div_assoc', div_mul_cancel₀ _ hcardV_ne]
          _ = ∑ h : V, ∑ x : Fin ℓ → V,
                (∏ i : Fin (k + 2),
                  f i.castSucc ((L i.castSucc).eval (fun j => x j + w j • h))) *
                  f last ((L last).eval (fun j => x j + w j • h)) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun x _ => ?_
              rw [linearForm_eval_shift, hwlast, zero_smul, add_zero, mul_comm]
          _ = ∑ _h : V, ∑ x : Fin ℓ → V, ∏ i : Fin (k + 3), f i ((L i).eval x) := by
              refine Finset.sum_congr rfl fun h _ => ?_
              let e : (Fin ℓ → V) ≃ (Fin ℓ → V) := Equiv.addRight (fun j => w j • h)
              refine Fintype.sum_equiv e _ _ fun x => ?_
              have he : e x = fun j => x j + w j • h := rfl
              rw [he]
              exact (Fin.prod_univ_castSucc
                (fun i : Fin (k + 3) => f i ((L i).eval (fun j => x j + w j • h)))).symm
          _ = (∑ x : Fin ℓ → V, ∏ i : Fin (k + 3), f i ((L i).eval x)) *
                (Fintype.card V : ℂ) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact (mul_right_cancel₀ hcardV_ne hinner).symm
    -- Cauchy-Schwarz over `x ∈ V^ℓ`: `‖Λ_L(f)‖² ≤ 𝔼_x ‖Sx x‖²`.
    have hcs_sq :
        ‖linearFormExpectationC L f‖ ^ 2 ≤
          (∑ x : Fin ℓ → V, ‖Sx x‖ ^ 2) / (Fintype.card (Fin ℓ → V) : ℝ) := by
      rw [hexp_eq, norm_div, Complex.norm_natCast, div_pow]
      have htri :
          ‖∑ x : Fin ℓ → V, f last ((L last).eval x) * Sx x‖ ≤
            ∑ x : Fin ℓ → V, ‖Sx x‖ := by
        calc
          ‖∑ x : Fin ℓ → V, f last ((L last).eval x) * Sx x‖
            ≤ ∑ x : Fin ℓ → V, ‖f last ((L last).eval x) * Sx x‖ := norm_sum_le _ _
          _ ≤ ∑ x : Fin ℓ → V, ‖Sx x‖ := by
              refine Finset.sum_le_sum fun x _ => ?_
              rw [norm_mul]
              calc
                ‖f last ((L last).eval x)‖ * ‖Sx x‖ ≤ 1 * ‖Sx x‖ :=
                  mul_le_mul_of_nonneg_right (hf last _) (norm_nonneg _)
                _ = ‖Sx x‖ := one_mul _
      have hsq :
          (∑ x : Fin ℓ → V, ‖Sx x‖) ^ 2 ≤
            (Fintype.card (Fin ℓ → V) : ℝ) * ∑ x : Fin ℓ → V, ‖Sx x‖ ^ 2 := by
        simpa [Finset.card_univ] using
          sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin ℓ → V)))
            (f := fun x => ‖Sx x‖)
      rw [div_le_div_iff₀ (pow_pos hcardVℓ_pos 2) hcardVℓ_pos]
      calc
        ‖∑ x : Fin ℓ → V, f last ((L last).eval x) * Sx x‖ ^ 2 *
            (Fintype.card (Fin ℓ → V) : ℝ)
          ≤ (∑ x : Fin ℓ → V, ‖Sx x‖) ^ 2 * (Fintype.card (Fin ℓ → V) : ℝ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) htri 2) hcardVℓ_pos.le
        _ ≤ ((Fintype.card (Fin ℓ → V) : ℝ) * ∑ x : Fin ℓ → V, ‖Sx x‖ ^ 2) *
              (Fintype.card (Fin ℓ → V) : ℝ) :=
            mul_le_mul_of_nonneg_right hsq hcardVℓ_pos.le
        _ = (∑ x : Fin ℓ → V, ‖Sx x‖ ^ 2) * (Fintype.card (Fin ℓ → V) : ℝ) ^ 2 := by ring
    -- Expand `𝔼_x ‖Sx x‖² = 𝔼_{h ∈ V} Λ_{L'}(Δ_{(L_i·w) h} f_i)`.
    let coeff : Fin (k + 2) → ZMod p := fun i => ∑ j : Fin ℓ, L i.castSucc j * w j
    let fShift : V → Fin (k + 2) → V → ℂ := fun h i => mulDeriv (coeff i • h) (f i.castSucc)
    have hexpand :
        (((∑ x : Fin ℓ → V, ‖Sx x‖ ^ 2) / (Fintype.card (Fin ℓ → V) : ℝ) : ℝ) : ℂ) =
          (∑ h : V, linearFormExpectationC L' (fShift h)) / (Fintype.card V : ℂ) := by
      have hterm : ∀ x : Fin ℓ → V,
          ((‖Sx x‖ ^ 2 : ℝ) : ℂ) =
            (∑ h₁ : V, ∑ h₂ : V,
              ∏ i : Fin (k + 2),
                f i.castSucc ((L i.castSucc).eval (fun j => x j + w j • h₁)) *
                  starRingEnd ℂ
                    (f i.castSucc ((L i.castSucc).eval (fun j => x j + w j • h₂)))) /
              ((Fintype.card V : ℂ) ^ 2) := by
        intro x
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        dsimp [Sx]
        rw [map_div₀, map_natCast, div_mul_div_comm, ← sq]
        congr 1
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₂ _ => ?_
        rw [map_prod, ← Finset.prod_mul_distrib]
      rw [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
      simp_rw [hterm, ← Finset.sum_div, div_div]
      unfold linearFormExpectationC
      simp_rw [← Finset.sum_div, div_div]
      have hdenom :
          (Fintype.card V : ℂ) ^ 2 * (Fintype.card (Fin ℓ → V) : ℂ) =
            (Fintype.card (Fin ℓ → V) : ℂ) * (Fintype.card V : ℂ) * (Fintype.card V : ℂ) := by
        ring
      have hnum :
          (∑ x : Fin ℓ → V, ∑ h₁ : V, ∑ h₂ : V,
            ∏ i : Fin (k + 2),
              f i.castSucc ((L i.castSucc).eval (fun j => x j + w j • h₁)) *
                starRingEnd ℂ
                  (f i.castSucc ((L i.castSucc).eval (fun j => x j + w j • h₂)))) =
            (∑ h : V, ∑ x' : Fin ℓ → V, ∏ i : Fin (k + 2), fShift h i ((L' i).eval x')) *
              (Fintype.card V : ℂ) := by
        let e : ((Fin ℓ → V) × V × V) ≃ (V × (Fin ℓ → V) × V) :=
          { toFun := fun ⟨x, h₁, h₂⟩ => (h₁ - h₂, fun j => x j + w j • h₂, h₂)
            invFun := fun ⟨h, x', h₂⟩ => (fun j => x' j - w j • h₂, h + h₂, h₂)
            left_inv := fun ⟨x, h₁, h₂⟩ => by
              refine Prod.ext (funext fun j => ?_) (Prod.ext ?_ rfl)
              · exact add_sub_cancel_right (x j) (w j • h₂)
              · exact sub_add_cancel h₁ h₂
            right_inv := fun ⟨h, x', h₂⟩ => by
              refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) rfl)
              · exact add_sub_cancel_right h h₂
              · exact sub_add_cancel (x' j) (w j • h₂) }
        calc
          (∑ x : Fin ℓ → V, ∑ h₁ : V, ∑ h₂ : V,
            ∏ i : Fin (k + 2),
              f i.castSucc ((L i.castSucc).eval (fun j => x j + w j • h₁)) *
                starRingEnd ℂ
                  (f i.castSucc ((L i.castSucc).eval (fun j => x j + w j • h₂))))
            = ∑ t : (Fin ℓ → V) × V × V,
                match t with
                | (x, h₁, h₂) =>
                  ∏ i : Fin (k + 2),
                    f i.castSucc ((L i.castSucc).eval (fun j => x j + w j • h₁)) *
                      starRingEnd ℂ
                        (f i.castSucc ((L i.castSucc).eval (fun j => x j + w j • h₂))) := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Fintype.sum_prod_type]
          _ = ∑ s : V × (Fin ℓ → V) × V,
                match s with
                | (h, x', _) =>
                  ∏ i : Fin (k + 2), fShift h i ((L' i).eval x') := by
              refine Fintype.sum_equiv e _ _ fun ⟨x, h₁, h₂⟩ => ?_
              refine Finset.prod_congr rfl fun i _ => ?_
              dsimp [e, fShift, mulDeriv, L', coeff]
              have harg :
                  (L i.castSucc).eval (fun j => x j + w j • h₁) =
                    (L i.castSucc).eval (fun j => x j + w j • h₂) +
                      (∑ j : Fin ℓ, L i.castSucc j * w j) • (h₁ - h₂) := by
                rw [linearForm_eval_shift, linearForm_eval_shift, smul_sub]
                abel
              rw [harg]
          _ = (∑ h : V, ∑ x' : Fin ℓ → V, ∏ i : Fin (k + 2), fShift h i ((L' i).eval x')) *
                (Fintype.card V : ℂ) := by
              rw [Fintype.sum_prod_type]
              simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                mul_comm (Fintype.card V : ℂ), ← Finset.sum_mul]
      rw [hnum, hdenom, mul_div_mul_right _ _ hcardV_ne]
    -- Apply inductive hypothesis to each `h ∈ V` and Jensen's inequality on `t ↦ t^(2^(k+1))`.
    have hstep_ih :
        (∑ x : Fin ℓ → V, ‖Sx x‖ ^ 2) / (Fintype.card (Fin ℓ → V) : ℝ) ≤
          (∑ h : V, gowersNorm (k + 1) (mulDeriv h (f 0))) / (Fintype.card V : ℝ) := by
      have hnorm_eq :
          (∑ x : Fin ℓ → V, ‖Sx x‖ ^ 2) / (Fintype.card (Fin ℓ → V) : ℝ) =
            ‖(∑ h : V, linearFormExpectationC L' (fShift h)) / (Fintype.card V : ℂ)‖ := by
        rw [← hexpand, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hcardVℓ_pos.le)]
      rw [hnorm_eq, norm_div, Complex.norm_natCast]
      apply div_le_div_of_nonneg_right _ hcardV_pos.le
      calc
        ‖∑ h : V, linearFormExpectationC L' (fShift h)‖
          ≤ ∑ h : V, ‖linearFormExpectationC L' (fShift h)‖ := norm_sum_le _ _
        _ ≤ ∑ h : V, gowersNorm (k + 1) (fShift h 0) := by
            refine Finset.sum_le_sum fun h _ => ?_
            exact norm_linearFormExpectationC_fin_le k L' hL' (fShift h)
              (fun i x => norm_mulDeriv_le_one (hf i.castSucc) _ x)
        _ = ∑ h : V, gowersNorm (k + 1) (mulDeriv h (f 0)) := by
            refine Finset.sum_congr rfl fun h _ => ?_
            have hcoeff0 : coeff 0 = 1 := hw0
            have hf0 : fShift h 0 = mulDeriv h (f 0) := by
              funext x
              simp [fShift, hcoeff0]
            rw [hf0]
    have hle_avg :
        ‖linearFormExpectationC L f‖ ^ 2 ≤
          (∑ h : V, gowersNorm (k + 1) (mulDeriv h (f 0))) / (Fintype.card V : ℝ) :=
      le_trans hcs_sq hstep_ih
    have hpow_le :
        ‖linearFormExpectationC L f‖ ^ (2 ^ (k + 2)) ≤
          gowersNorm (k + 2) (f 0) ^ (2 ^ (k + 2)) := by
      have hjensen :
          ((∑ h : V, gowersNorm (k + 1) (mulDeriv h (f 0))) / (Fintype.card V : ℝ)) ^
            (2 ^ (k + 1)) ≤
            (∑ h : V, gowersNorm (k + 1) (mulDeriv h (f 0)) ^ (2 ^ (k + 1))) /
              (Fintype.card V : ℝ) := by
        have hw_sum : ∑ _h : V, (1 / (Fintype.card V : ℝ)) = 1 := by
          simp [Finset.sum_const, nsmul_eq_mul, hcardV_pos.ne']
        have h := Real.pow_arith_mean_le_arith_mean_pow (s := Finset.univ)
          (w := fun _ : V => (1 / (Fintype.card V : ℝ)))
          (z := fun h : V => gowersNorm (k + 1) (mulDeriv h (f 0)))
          (fun _ _ => by positivity) hw_sum (fun h _ => gowersNorm_nonneg _ _) (2 ^ (k + 1))
        simpa [one_div, Finset.mul_sum, ← div_eq_inv_mul, ← Finset.sum_div] using h
      have hrhs_eq :
          (∑ h : V, gowersNorm (k + 1) (mulDeriv h (f 0)) ^ (2 ^ (k + 1))) /
              (Fintype.card V : ℝ) =
            gowersNorm (k + 2) (f 0) ^ (2 ^ (k + 2)) := by
        rw [gowersNorm_pow_two_pow, gowersNormPow_succ_eq_avg_mulDeriv]
        have hreal : ∀ h : V,
            gowersNormPow (k + 1) (mulDeriv h (f 0)) =
              ((‖gowersNormPow (k + 1) (mulDeriv h (f 0))‖ : ℝ) : ℂ) := by
          intro h
          rw [gowersNormPow_succ_eq_expect_norm_sq k (mulDeriv h (f 0)), Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg
              (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))]
        have hsum_real :
            (∑ h : V, gowersNormPow (k + 1) (mulDeriv h (f 0))) / (Fintype.card V : ℂ) =
              (((∑ h : V, ‖gowersNormPow (k + 1) (mulDeriv h (f 0))‖) /
                (Fintype.card V : ℝ) : ℝ) : ℂ) := by
          push_cast
          congr 1
          refine Finset.sum_congr rfl fun h _ => hreal h
        rw [hsum_real, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hcardV_pos.le)]
        congr 1
        refine Finset.sum_congr rfl fun h _ => gowersNorm_pow_two_pow (k + 1) _
      have hlhs_eq :
          ‖linearFormExpectationC L f‖ ^ (2 ^ (k + 2)) =
            (‖linearFormExpectationC L f‖ ^ 2) ^ (2 ^ (k + 1)) := by
        rw [← pow_mul]
        congr 1
        ring
      rw [hlhs_eq, ← hrhs_eq]
      exact le_trans (pow_le_pow_left₀ (sq_nonneg _) hle_avg _) hjensen
    have hpow_pos : 0 < 2 ^ (k + 2) := by positivity
    exact le_of_pow_le_pow_left₀ hpow_pos.ne' (gowersNorm_nonneg _ _) hpow_le

/-- Generalized von Neumann inequality for pairwise non-proportional linear forms
([Hatami, Hatami, and Lovett, §3.3, Lemma 3.14 and the singleton-partition observation immediately
after it, pp. 462–463][HatamiHatamiLovett2016]): for any finite-complexity system `L` of `m ≥ 2`
nonzero, pairwise non-proportional linear forms over `𝔽_p`, any finite `𝔽_p`-vector space `V`,
any `1`-bounded complex-valued functions `f_i : V → ℂ`, and any index `i₀`,
`‖Λ_L(f)‖ ≤ ‖f_{i₀}‖_{U^{m - 1}}`. -/
theorem norm_linearFormExpectationC_le_gowersNorm {p ℓ : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {L : LinearFormSystem p ι ℓ} (hL : HasFiniteComplexity (p := p) L)
    (hm : 2 ≤ Fintype.card ι) (f : ι → V → ℂ) (hf : ∀ i x, ‖f i x‖ ≤ 1) (i₀ : ι) :
    ‖linearFormExpectationC L f‖ ≤ gowersNorm (Fintype.card ι - 1) (f i₀) := by
  classical
  let k : ℕ := Fintype.card ι - 2
  have hk : Fintype.card ι = k + 2 := by omega
  have hk1 : Fintype.card ι - 1 = k + 1 := by omega
  let e0 : Fin (k + 2) ≃ ι := (Fintype.equivFinOfCardEq hk).symm
  let j₀ : Fin (k + 2) := e0.symm i₀
  let e : Fin (k + 2) ≃ ι := (Equiv.swap (0 : Fin (k + 2)) j₀).trans e0
  have he0 : e 0 = i₀ := by
    simp [e, j₀]
  rw [hasFiniteComplexity_iff] at hL
  have hL_e : HasFiniteComplexity (p := p) (L ∘ e) := by
    rw [hasFiniteComplexity_iff]
    refine ⟨fun i => hL.1 (e i),
      fun i j hij c => hL.2 (e i) (e j) (fun h => hij (e.injective h)) c⟩
  have hEq : linearFormExpectationC L f = linearFormExpectationC (L ∘ e) (f ∘ e) := by
    unfold linearFormExpectationC
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (Fintype.prod_equiv e _ _ fun _ => rfl).symm
  rw [hEq, hk1, ← he0]
  exact norm_linearFormExpectationC_fin_le k (L ∘ e) hL_e (f ∘ e) (fun i x => hf (e i) x)

/-- Analytic uniformity-control corollary of `norm_linearFormExpectationC_le_gowersNorm`: every
finite-complexity system of `m ≥ 2` nonzero, pairwise non-proportional linear forms over `𝔽_p`
satisfies `HasComplexityAtMost L (m - 2)` (Gowers order `m - 1`). Compared with
`norm_linearFormExpectationC_le_gowersNorm`, this corollary restricts to real-valued
`[-1, 1]`-bounded inputs on `Fin n → ZMod p` and takes `δ = ε`. -/
theorem hasComplexityAtMost_of_hasFiniteComplexity {p ℓ : ℕ} [Fact p.Prime]
    {ι : Type*} [Fintype ι] {L : LinearFormSystem p ι ℓ}
    (hL : HasFiniteComplexity (p := p) L) (hm : 2 ≤ Fintype.card ι) :
    HasComplexityAtMost L (Fintype.card ι - 2) := by
  intro ε hε
  refine ⟨ε, hε, fun n f hf ⟨i₀, hi₀⟩ => ?_⟩
  have hk : Fintype.card ι - 2 + 1 = Fintype.card ι - 1 := by omega
  have hC := norm_linearFormExpectationC_le_gowersNorm hL hm (fun i x => (f i x : ℂ))
    (fun i x => by simpa [Complex.norm_real, Real.norm_eq_abs] using hf i x) i₀
  rw [linearFormExpectationC_ofReal, Complex.norm_real, Real.norm_eq_abs, ← hk] at hC
  exact le_trans hC hi₀

end Cslib.Fourier
