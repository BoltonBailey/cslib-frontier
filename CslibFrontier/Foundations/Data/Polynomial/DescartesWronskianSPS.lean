/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.RingTheory.Derivation.Wronskian
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Data.Polynomial.SparseRealRoots
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Koiran–Portier–Tavenas Wronskian–Rolle and Bounded-Factor Real-`τ` Bounds

This module formalizes the Wronskian–Rolle real-root method of Koiran, Portier, and Tavenas
([KoiranPortierTavenas2015]) for univariate real polynomials, motivated by Koiran's real
`τ`-conjecture for sums of products of sparse polynomials ([Koiran2011]):

1. **Nonvanishing polynomial Wronskians (`polyWronskian_ne_zero`, `prefixWronskian_ne_zero`):**
   specializing `Derivation.wronskian_ne_zero`
   (`CslibFrontier.Foundations.RingTheory.Derivation.Wronskian`) to `Polynomial.derivative'` over
   `ℝ[X]` via the fraction-free constant-field property.
2. **Koiran–Portier–Tavenas Wronskian–Rolle bound (`posRootsCard_linearComb_le_of_wronskian`,
   `posRootsCard_linearComb_le_of_linearIndependent`):**
   if every leading prefix Wronskian `W_s = W(F_0, ..., F_s)` of `F : Fin k → ℝ[X]` is nonzero,
   then every nontrivial real linear combination `∑ c_i F_i` has at most
   `k * (1 + ∑ s, posRootsCard (prefixWronskian F s)) - 1` distinct strictly positive real roots.
3. **Coarser distinct-root step for bounded distinct sparse factors
   (`posRootsCard_le_of_boundedDistinctSparseFactors`,
   `realRoots_le_of_boundedDistinctSparseFactors`):**
   combining the Theorem 8 Wronskian–Rolle bound with Leibniz power factoring of the Wronskian and
   Descartes' support bound (from `CslibFrontier.Foundations.Data.Polynomial.SparseRealRoots`)
   yields an unconditional, exponent-independent bound on the number of distinct real roots
   (`roots.toFinset.card`) of any nonzero sum of `k` power products `∑ i, c_i ∏ ν, h_ν ^ α_{i,ν}`
   of `u` distinct `r`-sparse base polynomials (polynomial in `r` for every fixed `(k, u)`). This
   uses Theorem 8 rather than the sharper Theorem 9 / Theorem 12 multiplicity bounds of
   [KoiranPortierTavenas2015] (tracked in #13394).

## Main definitions

* `Cslib.ForMathlib.Polynomial.SPS.posRoots`, `Cslib.ForMathlib.Polynomial.SPS.posRootsCard`,
  `Cslib.ForMathlib.Polynomial.SPS.realRootsCard`: distinct strictly positive and distinct real
  roots of a polynomial in `ℝ[X]`.
* `Cslib.ForMathlib.Polynomial.SPS.polyWronskian`,
  `Cslib.ForMathlib.Polynomial.SPS.prefixWronskian`: polynomial Wronskian and leading prefix
  Wronskians of a family `F : Fin k → ℝ[X]`.
* `Cslib.ForMathlib.Polynomial.SPS.boundedFactorPosBound`,
  `Cslib.ForMathlib.Polynomial.SPS.boundedFactorRealBound`: explicit exponent-independent positive
  and real root bounds for `(k, u, r)`.

## Main results

* `Cslib.ForMathlib.Polynomial.SPS.polyWronskian_ne_zero`,
  `Cslib.ForMathlib.Polynomial.SPS.prefixWronskian_ne_zero`: nonvanishing Wronskians for
  `ℝ`-linearly independent polynomial families.
* `Cslib.ForMathlib.Polynomial.SPS.posRootsCard_linearComb_le_of_wronskian`,
  `Cslib.ForMathlib.Polynomial.SPS.posRootsCard_linearComb_le_of_linearIndependent`:
  Koiran–Portier–Tavenas Wronskian–Rolle positive-root bound.
* `Cslib.ForMathlib.Polynomial.SPS.posRootsCard_le_of_boundedDistinctSparseFactors`,
  `Cslib.ForMathlib.Polynomial.SPS.realRoots_le_of_boundedDistinctSparseFactors`: unconditional
  exponent-free positive- and real-root bounds for sums of `k` power products of `u` distinct
  `r`-sparse base polynomials.

## References

* [P. Koiran, *Shallow Circuits with High-Powered Inputs*][Koiran2011]
* [P. Koiran, N. Portier, S. Tavenas, *A Wronskian Approach to the Real
  $\tau$-Conjecture*][KoiranPortierTavenas2015]
-/

public section

open Polynomial Finset Filter Topology

namespace Cslib.ForMathlib.Polynomial.SPS

/-! ### Support cardinality arithmetic for univariate polynomials -/

section SupportArithmetic

/-- The constant polynomial `1` has support cardinality at most `1`. -/
private theorem support_one_card_le {R : Type*} [Semiring R] :
    (1 : R[X]).support.card ≤ 1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [Subsingleton.elim (1 : R[X]) 0]
  · rw [← Polynomial.C_1, Polynomial.support_C one_ne_zero]
    simp

/-- The support size of `p ^ n` is at most `p.support.card ^ n`. -/
private theorem support_pow_card_le {R : Type*} [CommSemiring R] (p : R[X]) (n : ℕ) :
    (p ^ n).support.card ≤ p.support.card ^ n := by
  simpa using Cslib.ForMathlib.Polynomial.card_support_prod_le (Finset.range n) (fun _ => p)

/-- Multiplying by a scalar cannot increase polynomial support cardinality. -/
private theorem support_C_mul_card_le {R : Type*} [Semiring R] (c : R) (p : R[X]) :
    (C c * p).support.card ≤ p.support.card :=
  Finset.card_le_card fun _ hn =>
    Polynomial.mem_support_iff.2 (right_ne_zero_of_mul (by rwa [← Polynomial.coeff_C_mul,
      ← Polynomial.mem_support_iff]))

/-- Differentiating a polynomial cannot increase its support cardinality. -/
private theorem support_derivative_card_le {R : Type*} [Semiring R] (p : R[X]) :
    p.derivative.support.card ≤ p.support.card := by
  rw [← Finset.card_image_of_injective p.derivative.support Nat.succ_injective]
  refine Finset.card_le_card fun _ hn => ?_
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
  rw [Polynomial.mem_support_iff, Polynomial.coeff_derivative] at hk
  exact Polynomial.mem_support_iff.2 (left_ne_zero_of_mul hk)

end SupportArithmetic

/-! ### Positive and real root counters (reusing `SparseRealRoots`) -/

/-- The finite set of distinct strictly positive real roots of `f : ℝ[X]`. -/
noncomputable def posRoots (f : ℝ[X]) : Finset ℝ :=
  f.roots.toFinset.filter (0 < ·)

/-- The number of distinct strictly positive real roots of `f : ℝ[X]`. -/
@[expose] noncomputable def posRootsCard (f : ℝ[X]) : ℕ :=
  (posRoots f).card

/-- The number of distinct real roots of `f : ℝ[X]`. -/
noncomputable def realRootsCard (f : ℝ[X]) : ℕ :=
  f.roots.toFinset.card

/-- Membership characterization for `posRoots f`. -/
theorem mem_posRoots {f : ℝ[X]} (hf : f ≠ 0) {x : ℝ} :
    x ∈ posRoots f ↔ 0 < x ∧ f.eval x = 0 := by
  simp only [posRoots, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hf,
    Polynomial.IsRoot.def, and_comm]

/-- Zero polynomial has no positive roots. -/
@[simp] theorem posRootsCard_zero : posRootsCard 0 = 0 := by
  simp [posRootsCard, posRoots]

/-- Distinct positive roots are bounded by `f.support.card - 1`, derived directly from
`Cslib.ForMathlib.Polynomial.signVariations_le_card_support_sub_one` (`SparseRealRoots`) and
Mathlib's `Polynomial.roots_countP_pos_le_signVariations`. -/
private theorem posRootsCard_le_support_card_sub_one (f : ℝ[X]) :
    posRootsCard f ≤ f.support.card - 1 := by
  have hsub : posRoots f = (f.roots.filter (fun x : ℝ => decide (0 < x))).toFinset :=
    Finset.ext fun x => by simp [posRoots]
  rw [posRootsCard, hsub]
  exact ((Multiset.toFinset_card_le _).trans_eq (Multiset.countP_eq_card_filter _ _).symm).trans <|
    (Polynomial.roots_countP_pos_le_signVariations (P := f)).trans
      (Cslib.ForMathlib.Polynomial.signVariations_le_card_support_sub_one f)

/-- Composing a nonzero polynomial with `-X` remains nonzero. -/
private lemma comp_neg_X_ne_zero {f : ℝ[X]} (hf : f ≠ 0) : f.comp (-X) ≠ 0 := fun h0 =>
  hf <| by simpa [Polynomial.comp_assoc] using congrArg (·.comp (-X)) h0

/-- Counting real roots by splitting into positive, negative (via `f(-X)`), and zero. -/
private theorem realRootsCard_le_pos_add_neg_add_one {f : ℝ[X]} (hf : f ≠ 0) :
    realRootsCard f ≤ posRootsCard f + posRootsCard (f.comp (-X)) + 1 := by
  have hfneg := comp_neg_X_ne_zero hf
  have hsub : f.roots.toFinset ⊆
      posRoots f ∪ (posRoots (f.comp (-X))).image (fun x => -x) ∪ {0} := fun x hx => by
    have hroot : f.eval x = 0 := (Polynomial.mem_roots hf).1 (Multiset.mem_toFinset.1 hx)
    rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨-x, (mem_posRoots hfneg).2 ⟨neg_pos.2 hxneg, by simp [Polynomial.eval_comp, hroot]⟩,
          neg_neg x⟩))
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self 0)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((mem_posRoots hf).2 ⟨hxpos, hroot⟩))
  exact (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans <|
    Nat.add_le_add_right
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)) 1

/-! ### Koiran–Portier–Tavenas Wronskian–Rolle & Bounded-Factor Real-`τ` Bound -/

section WronskianRolle

/-- The polynomial Wronskian of `F : Fin k → ℝ[X]` via `Cslib.ForMathlib.Derivation.wronskian` on
`Polynomial.derivative'`. -/
@[expose] noncomputable def polyWronskian {k : ℕ} (F : Fin k → ℝ[X]) : ℝ[X] :=
  Cslib.ForMathlib.Derivation.wronskian (Polynomial.derivative' (R := ℝ)) F

/-- The `s`-th leading prefix Wronskian `W(F_0, ..., F_s)` of order `s.val + 1`. -/
@[expose] noncomputable def prefixWronskian {k : ℕ} (F : Fin k → ℝ[X]) (s : Fin k) : ℝ[X] :=
  polyWronskian (fun i : Fin (s.val + 1) => F ⟨i.val, by omega⟩)

/-- Fraction-free constant-field characterization for `Polynomial.derivative'` over `ℝ[X]`. -/
private lemma derivative_const_field (a b : ℝ[X]) (hb : b ≠ 0)
    (h : b * Polynomial.derivative' a = a * Polynomial.derivative' b) :
    ∃ c : ℝ, a = c • b := by
  have hderiv : b * a.derivative = a * b.derivative := by
    simpa [Polynomial.derivative'_apply] using h
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  by_cases hb' : b.derivative = 0
  · have haC := Polynomial.eq_C_of_derivative_eq_zero
      ((mul_eq_zero.1 (by rwa [hb', mul_zero] at hderiv)).resolve_left hb)
    have hbC := Polynomial.eq_C_of_derivative_eq_zero hb'
    have hb0 : b.coeff 0 ≠ 0 := fun h0 => hb (by rw [hbC, h0, map_zero])
    refine ⟨a.coeff 0 / b.coeff 0, ?_⟩
    rw [Polynomial.smul_eq_C_mul]
    conv_rhs =>
      arg 2
      rw [hbC]
    rw [← map_mul, div_mul_cancel₀ _ hb0, ← haC]
  have hlc_deriv (p : ℝ[X]) (hp : 0 < p.natDegree) :
      p.derivative.leadingCoeff = (p.natDegree : ℝ) * p.leadingCoeff := by
    have hnz : p.derivative.coeff (p.natDegree - 1) ≠ 0 := by
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hp]
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 fun h0 => by simp [h0] at hp)
        (by positivity)
    rw [Polynomial.leadingCoeff,
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (Polynomial.natDegree_derivative_le p) hnz,
      Polynomial.coeff_derivative, Nat.sub_add_cancel hp, Polynomial.leadingCoeff, mul_comm]
    exact congrArg (· * p.coeff p.natDegree) (by exact_mod_cast Nat.sub_add_cancel hp)
  have hdeg_eq (u : ℝ[X]) (hu : u ≠ 0) (hbu : b * u.derivative = u * b.derivative) :
      u.natDegree = b.natDegree := by
    have hpos (p : ℝ[X]) (hp' : p.derivative ≠ 0) : 0 < p.natDegree :=
      Nat.pos_of_ne_zero fun h0 => hp' (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
    have hu' : u.derivative ≠ 0 := fun h0 =>
      mul_ne_zero hu hb' (hbu.symm.trans (by rw [h0, mul_zero]))
    have hlc := congrArg Polynomial.leadingCoeff hbu
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
      hlc_deriv u (hpos u hu'), hlc_deriv b (hpos b hb')] at hlc
    exact_mod_cast mul_left_cancel₀
      (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hb) (Polynomial.leadingCoeff_ne_zero.2 hu))
      (by linarith : b.leadingCoeff * u.leadingCoeff * (u.natDegree : ℝ) =
        b.leadingCoeff * u.leadingCoeff * (b.natDegree : ℝ))
  let c : ℝ := a.leadingCoeff / b.leadingCoeff
  let r : ℝ[X] := a - C c * b
  by_cases hr0 : r = 0
  · exact ⟨c, Polynomial.smul_eq_C_mul c ▸ sub_eq_zero.1 hr0⟩
  · have hr_eq : b * r.derivative = r * b.derivative := by
      simp only [r, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add]
      linear_combination hderiv
    have hne : r.coeff r.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hr0
    refine False.elim <| (hdeg_eq r hr0 hr_eq ▸ hne) ?_
    have hdeg_ab := hdeg_eq a ha hderiv
    simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul, c]
    rw [← hdeg_ab, ← Polynomial.leadingCoeff, hdeg_ab, ← Polynomial.leadingCoeff,
      div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.2 hb), sub_self]

/-- Any `ℝ`-linearly independent family of real polynomials has nonzero polynomial Wronskian
(direct specialization of `Derivation.wronskian_ne_zero`). -/
theorem polyWronskian_ne_zero {k : ℕ} {F : Fin k → ℝ[X]} (hF : LinearIndependent ℝ F) :
    polyWronskian F ≠ 0 :=
  Derivation.wronskian_ne_zero (Polynomial.derivative' (R := ℝ)) derivative_const_field hF

/-- Every leading prefix Wronskian of an `ℝ`-linearly independent family is nonzero. -/
theorem prefixWronskian_ne_zero {k : ℕ} {F : Fin k → ℝ[X]} (hF : LinearIndependent ℝ F)
    (s : Fin k) :
    prefixWronskian F s ≠ 0 := by
  refine polyWronskian_ne_zero (hF.comp (fun i : Fin (s.val + 1) => ⟨i.val, by omega⟩) ?_)
  intro a b hab
  exact Fin.ext (by simpa using congrArg Fin.val hab)

/-- Analytic Wronskian of `k` real functions at `x : ℝ`. -/
private noncomputable def analyticWronskian {k : ℕ} (f : Fin k → ℝ → ℝ) (x : ℝ) : ℝ :=
  (Matrix.of fun i j : Fin k => iteratedDeriv i.val (f j) x).det

/-- Polynomial evaluation is smooth (`ContDiff ℝ (⊤ : ℕ∞)`). -/
private lemma polynomial_contDiff (p : ℝ[X]) : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => p.eval t) := by
  have heq : (fun t : ℝ => p.eval t) = fun t => ∑ e ∈ p.support, p.coeff e * t ^ e := by
    ext t; rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [heq]
  exact ContDiff.sum fun e _ => contDiff_const.mul (contDiff_id.pow e)

/-- Iterated polynomial derivative evaluates to `iteratedDeriv`. -/
private lemma eval_iterate_derivative (p : ℝ[X]) (n : ℕ) (x : ℝ) :
    (((Polynomial.derivative' (R := ℝ))^[n] p)).eval x =
      iteratedDeriv n (fun t => p.eval t) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Polynomial.derivative'_apply, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun t => p.eval t) =
        fun t => (((Polynomial.derivative' (R := ℝ))^[n] p)).eval t :=
      _root_.funext fun t => (ih t).symm
    rw [hfun, ← Polynomial.deriv]

/-- Evaluating `polyWronskian F` at `x` yields `analyticWronskian` of the evaluated functions. -/
private lemma eval_polyWronskian {k : ℕ} (F : Fin k → ℝ[X]) (x : ℝ) :
    (polyWronskian F).eval x = analyticWronskian (fun j t => (F j).eval t) x := by
  change (Polynomial.evalRingHom x)
      (Cslib.ForMathlib.Derivation.wronskian (Polynomial.derivative' (R := ℝ)) F) = _
  rw [Cslib.ForMathlib.Derivation.wronskian, RingHom.map_det]
  congr 1
  ext i j
  simp [Derivation.wronskianMatrix, eval_iterate_derivative]

/-- Scaling all columns of an analytic Wronskian by a smooth function `u` multiplies the Wronskian
by `(u x) ^ k` (via lower-triangular binomial matrix factorization). -/
private lemma analyticWronskian_mul_left {k : ℕ} {u : ℝ → ℝ} {h : Fin k → ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ k u x) (hh : ∀ j, ContDiffAt ℝ k (h j) x) :
    analyticWronskian (fun j t => u t * h j t) x = (u x) ^ k * analyticWronskian h x := by
  let L : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i m =>
    if m.val ≤ i.val then (i.val.choose m.val : ℝ) * iteratedDeriv (i.val - m.val) u x else 0
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun m j => iteratedDeriv m.val (h j) x
  have hLM : (Matrix.of fun i j : Fin k => iteratedDeriv i.val (fun t => u t * h j t) x) =
      L * M := Matrix.ext fun i j => by
    rw [Matrix.of_apply, iteratedDeriv_fun_mul (hu.of_le (by exact_mod_cast i.isLt.le))
      ((hh j).of_le (by exact_mod_cast i.isLt.le)), Matrix.mul_apply,
      ← Finset.sum_range_reflect]
    simp only [L, M, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun m =>
      (if m ≤ i.val then (i.val.choose m : ℝ) * iteratedDeriv (i.val - m) u x else 0) *
        iteratedDeriv m (h j) x)]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt)) fun m _ hm => by
      simp [show ¬ m ≤ i.val by simpa using hm]]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmi : m ≤ i.val := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [ite_eq_left hmi, show i.val + 1 - 1 - m = i.val - m by omega,
      Nat.choose_symm hmi, Nat.sub_sub_self hmi]
  have hL_det : L.det = (u x) ^ k := by
    rw [Matrix.det_of_isLowerTriangular L fun i m him => by
      have hilt : i < m := him
      simp [L, not_le.2 hilt]]
    simp [L]
  rw [analyticWronskian, hLM, Matrix.det_mul, hL_det]
  rfl

/-- Prepending the constant function `1` reduces the analytic Wronskian to the Wronskian of
derivatives. -/
private lemma analyticWronskian_cons_one {k : ℕ} (h : Fin k → ℝ → ℝ) (x : ℝ) :
    analyticWronskian (Fin.cons (fun _ => (1 : ℝ)) h) x =
      analyticWronskian (fun j => deriv (h j)) x := by
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun i' j' =>
      iteratedDeriv i'.val ((Fin.cons (α := fun _ => ℝ → ℝ) (fun _ => (1 : ℝ)) h) j') x
  change M.det = _
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hrest : ∀ i : Fin k, M i.succ 0 = 0 := fun i => by
    simp [M, iteratedDeriv_succ', show deriv (fun _ : ℝ => (1 : ℝ)) = 0 from
      _root_.funext fun _ => deriv_const _ _]
  rw [Finset.sum_eq_zero fun i _ => by rw [hrest i, mul_zero, zero_mul], add_zero]
  simp only [M, Fin.val_zero, pow_zero, one_mul, Matrix.of_apply, Fin.cons_zero, iteratedDeriv_zero,
    Fin.succAbove_zero]
  exact congrArg Matrix.det <| Matrix.ext fun i j => by simp [iteratedDeriv_succ']

/-- `deriv f` is `ContDiffOn ℝ (⊤ : ℕ∞)` on an open set `J` whenever `f` is. -/
private lemma contDiffOn_deriv_of_isOpen {f : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f J) :
    ContDiffOn ℝ (⊤ : ℕ∞) (deriv f) J :=
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn
    ((contDiffOn_infty_iff_fderiv_of_isOpen hJ).1 hf).2).congr fun _ _ => rfl

/-- Analytic Wronskians depend only on the germs of the functions at `x`. -/
private lemma analyticWronskian_congr {k : ℕ} {f g : Fin k → ℝ → ℝ} {x : ℝ}
    (h : ∀ j, f j =ᶠ[𝓝 x] g j) : analyticWronskian f x = analyticWronskian g x :=
  congrArg Matrix.det <| Matrix.ext fun i j => (h j).iteratedDeriv_eq i.val

/-- Quotient-Wronskian identity on an open set `J` where `f 0` is nonvanishing:
`W(f_0, ..., f_{s+1})(x) = f_0(x)^{s+2} * W((f_1/f_0)', ..., (f_{s+1}/f_0)')(x)`. -/
private lemma analyticWronskian_quotient_reduction {k : ℕ} {J : Set ℝ} (hJ : IsOpen J)
    {f : Fin (k + 1) → ℝ → ℝ} (hf : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (f j) J)
    (hf0 : ∀ x ∈ J, f 0 x ≠ 0) (s : Fin k) {x : ℝ} (hx : x ∈ J) :
    analyticWronskian (fun i : Fin (s.val + 2) => f ⟨i.val, by omega⟩) x =
      (f 0 x) ^ (s.val + 2) *
        analyticWronskian (fun i : Fin (s.val + 1) =>
          deriv (fun t => f ⟨i.val + 1, by omega⟩ t / f 0 t)) x := by
  let q : Fin (s.val + 2) → ℝ → ℝ := fun i t => f ⟨i.val, by omega⟩ t / f 0 t
  have hnhds : J ∈ 𝓝 x := hJ.mem_nhds hx
  have hq_cd (i : Fin (s.val + 2)) : ContDiffAt ℝ (s.val + 2 : ℕ) (q i) x :=
    (((hf ⟨i.val, by omega⟩).div (hf 0) hf0).contDiffAt hnhds).of_le (WithTop.coe_le_coe.2 le_top)
  have hf0_cd : ContDiffAt ℝ (s.val + 2 : ℕ) (f 0) x :=
    ((hf 0).contDiffAt hnhds).of_le (WithTop.coe_le_coe.2 le_top)
  rw [analyticWronskian_congr fun i =>
        Filter.eventuallyEq_of_mem hnhds fun t ht => (mul_div_cancel₀ _ (hf0 t ht)).symm,
    analyticWronskian_mul_left hf0_cd hq_cd,
    analyticWronskian_congr (f := q) (g := Fin.cons (fun _ => (1 : ℝ))
      (fun i : Fin (s.val + 1) => fun t => f ⟨i.val + 1, by omega⟩ t / f 0 t))
      (Fin.cases (Filter.eventuallyEq_of_mem hnhds fun t ht => by simp [q, div_self (hf0 t ht)])
        fun _ => Filter.EventuallyEq.rfl),
    analyticWronskian_cons_one]

/-- Derivative of the quotient `(∑ c_i f_i) / f_0` on an open set where `f_0 ≠ 0`. -/
private lemma deriv_quotient_linearComb {k : ℕ} {J : Set ℝ} (hJ : IsOpen J)
    {f : Fin (k + 1) → ℝ → ℝ} (hf : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (f j) J)
    (hf0 : ∀ x ∈ J, f 0 x ≠ 0) (c : Fin (k + 1) → ℝ) {x : ℝ} (hx : x ∈ J) :
    deriv (fun t => (∑ i : Fin (k + 1), c i * f i t) / f 0 t) x =
      ∑ j : Fin k, c j.succ * deriv (fun t => f j.succ t / f 0 t) x := by
  have hnhds : J ∈ 𝓝 x := hJ.mem_nhds hx
  have hq_eq : (fun t => (∑ i : Fin (k + 1), c i * f i t) / f 0 t) =ᶠ[𝓝 x]
      fun t => c 0 + ∑ j : Fin k, c j.succ * (f j.succ t / f 0 t) :=
    Filter.eventuallyEq_of_mem hnhds fun t ht => by
      rw [Fin.sum_univ_succ, add_div, mul_div_cancel_right₀ _ (hf0 t ht)]
      sum_ring
  have hdiff (j : Fin k) : DifferentiableAt ℝ (fun t => f j.succ t / f 0 t) x :=
    (((hf j.succ).div (hf 0) hf0).differentiableOn (by simp) x hx).differentiableAt hnhds
  rw [hq_eq.deriv_eq, deriv_const_add']
  exact (HasDerivAt.fun_sum fun j _ => (hdiff j).hasDerivAt.const_mul (c j.succ)).deriv

/-- Pólya–Wronskian–Rolle theorem on an open interval `J`: if all leading prefix Wronskians of
smooth functions `f : Fin k → ℝ → ℝ` are nonvanishing on `J`, then any nontrivial linear
combination `∑ c_i f_i` has at most `k - 1` roots in `J`. -/
private lemma card_zeros_le_of_analyticWronskian_ne_zero :
    ∀ {k : ℕ} {J : Set ℝ}, IsOpen J → J.OrdConnected →
      ∀ (f : Fin k → ℝ → ℝ),
        (∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (f j) J) →
        (∀ s : Fin k, ∀ x ∈ J,
          analyticWronskian (fun i : Fin (s.val + 1) => f ⟨i.val, by omega⟩) x ≠ 0) →
        ∀ (c : Fin k → ℝ), (∃ i, c i ≠ 0) →
        ∀ Z : Finset ℝ, (∀ z ∈ Z, z ∈ J ∧ ∑ i, c i * f i z = 0) →
          Z.card + 1 ≤ k
  | 0, _, _, _, _, _, _, _, ⟨i, _⟩, _, _ => Fin.elim0 i
  | k + 1, J, hJopen, hJconn, f, hf, hW, c, hc, Z, hZ => by
    have hf0 : ∀ x ∈ J, f 0 x ≠ 0 := fun x hx h => hW 0 x hx <| by
      rw [analyticWronskian]
      exact (Matrix.det_fin_one _).trans h
    by_cases htail : ∃ j : Fin k, c j.succ ≠ 0
    · by_cases hZsmall : Z.card ≤ 1
      · obtain ⟨j, _⟩ := htail
        have := j.isLt
        omega
      let g : Fin k → ℝ → ℝ := fun j => deriv (fun t => f j.succ t / f 0 t)
      have hg_cd (j : Fin k) : ContDiffOn ℝ (⊤ : ℕ∞) (g j) J :=
        contDiffOn_deriv_of_isOpen hJopen ((hf j.succ).div (hf 0) hf0)
      have hg_W (s : Fin k) (x : ℝ) (hx : x ∈ J) :
          analyticWronskian (fun i : Fin (s.val + 1) =>
            g ⟨i.val, lt_of_lt_of_le i.isLt s.isLt⟩) x ≠ 0 :=
        right_ne_zero_of_mul <|
          analyticWronskian_quotient_reduction hJopen hf hf0 s hx ▸ hW s.succ x hx
      let q : ℝ → ℝ := fun t => (∑ i : Fin (k + 1), c i * f i t) / f 0 t
      have hq_cd : ContDiffOn ℝ (⊤ : ℕ∞) q J :=
        (ContDiffOn.sum fun i _ => contDiffOn_const.mul (hf i)).div (hf 0) hf0
      let a : Fin Z.card ↪o ℝ := Z.orderEmbOfFin rfl
      have hrolle (t : Fin (Z.card - 1)) :
          ∃ w ∈ Set.Ioo (a ⟨t.val, lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩)
              (a ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩),
            w ∈ J ∧ ∑ j : Fin k, c j.succ * g j w = 0 := by
        have h1 := hZ _ (Z.orderEmbOfFin_mem rfl ⟨t.val, lt_of_lt_of_le t.isLt (Nat.sub_le _ _)⟩)
        have h2 := hZ _ (Z.orderEmbOfFin_mem rfl ⟨t.val + 1, Nat.add_lt_of_lt_sub t.isLt⟩)
        have hIcc := hJconn.out h1.1 h2.1
        obtain ⟨w, hwIoo, hwderiv⟩ := exists_deriv_eq_zero
          (a.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self _)))
          (hq_cd.continuousOn.mono hIcc) (by simp [q, a, h1.2, h2.2])
        exact ⟨w, hwIoo, hIcc (Set.Ioo_subset_Icc_self hwIoo), by
          rwa [← deriv_quotient_linearComb hJopen hf hf0 c (hIcc (Set.Ioo_subset_Icc_self hwIoo))]⟩
      choose w hwIoo hwJ hwzero using hrolle
      have hw_mono : StrictMono w := fun t₁ t₂ hlt =>
        (hwIoo t₁).2.trans_le
          ((a.monotone (Fin.mk_le_mk.2 (by omega))).trans (hwIoo t₂).1.le)
      have hih := card_zeros_le_of_analyticWronskian_ne_zero hJopen hJconn g hg_cd hg_W
        (fun j => c j.succ) htail (Finset.univ.image w) fun z hz => by
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hz
          exact ⟨hwJ t, hwzero t⟩
      rw [Finset.card_image_of_injective _ hw_mono.injective, Finset.card_univ,
        Fintype.card_fin] at hih
      omega
    · push Not at htail
      have hc0 : c 0 ≠ 0 := hc.elim fun i => Fin.cases id (fun j h => (h (htail j)).elim) i
      have hZempty : Z = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun z hz => by
        obtain ⟨hzJ, hzeval⟩ := hZ z hz
        rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => by rw [htail j, zero_mul],
          add_zero] at hzeval
        exact mul_ne_zero hc0 (hf0 z hzJ) hzeval
      simp [hZempty]

/-- The `t`-th element of `S.orderEmbOfFin rfl` lies strictly below `x` iff
`t.val < (S.filter (· < x)).card`. -/
private lemma orderEmbOfFin_lt_iff (S : Finset ℝ) (x : ℝ) (t : Fin S.card) :
    S.orderEmbOfFin rfl t < x ↔ t.val < (S.filter (· < x)).card := by
  let a : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  have hfilt : S.filter (· < x) = (Finset.univ.filter fun u : Fin S.card => a u < x).image a := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hy, hyx⟩ => by
      obtain ⟨u, rfl⟩ := Set.mem_range.1
        (show y ∈ Set.range a from S.range_orderEmbOfFin rfl ▸ Finset.mem_coe.2 hy)
      exact ⟨u, hyx, rfl⟩, fun ⟨u, hux, hu⟩ => hu ▸ ⟨S.orderEmbOfFin_mem rfl u, hux⟩⟩
  rw [hfilt, Finset.card_image_of_injective _ a.injective]
  constructor
  · intro hlt
    have hsub : Finset.Iic t ⊆ Finset.univ.filter fun u : Fin S.card => a u < x := fun u hu =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (a.monotone (Finset.mem_Iic.1 hu)).trans_lt hlt⟩
    have := (Fin.card_Iic t).symm.trans_le (Finset.card_le_card hsub)
    omega
  · intro hlt
    by_contra hge
    have hsub : (Finset.univ.filter fun u : Fin S.card => a u < x) ⊆ Finset.Iio t := fun u hu =>
      Finset.mem_Iio.2 (a.lt_iff_lt.1 ((Finset.mem_filter.1 hu).2.trans_le (not_lt.1 hge)))
    have := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio t)
    omega

/-- Splitting `(0, ∞) \ S` into `S.card + 1` open intervals: if a nonzero polynomial `f` has at
most `b` roots in every open interval inside `Set.Ioi 0 \ S`, then
`posRootsCard f ≤ (S.card + 1) * b + S.card`. -/
private lemma posRootsCard_le_of_interval_bound {f : ℝ[X]} (hf : f ≠ 0)
    (S : Finset ℝ) (hSpos : ∀ y ∈ S, 0 < y) (b : ℕ)
    (hb : ∀ J : Set ℝ, IsOpen J → J.OrdConnected → J ⊆ Set.Ioi (0 : ℝ) →
      (∀ y ∈ S, y ∉ J) →
      ∀ Z : Finset ℝ, (∀ z ∈ Z, z ∈ J ∧ f.eval z = 0) → Z.card ≤ b) :
    posRootsCard f ≤ (S.card + 1) * b + S.card := by
  let a : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  let R : Finset ℝ := posRoots f \ S
  let bucket (j : Fin (S.card + 1)) : Finset ℝ :=
    R.filter (fun x => (S.filter (· < x)).card = j.val)
  have hbucket_le (j : Fin (S.card + 1)) : (bucket j).card ≤ b := by
    let lo : ℝ := if h : 0 < j.val then a ⟨j.val - 1, by omega⟩ else 0
    have hlo_nonneg : 0 ≤ lo := by
      dsimp only [lo]
      split_ifs with h
      · exact (hSpos _ (S.orderEmbOfFin_mem rfl _)).le
      · exact le_rfl
    have hlo_lt : ∀ x ∈ bucket j, lo < x ∧ f.eval x = 0 := fun x hx => by
      obtain ⟨hxR, hcard⟩ := Finset.mem_filter.1 hx
      obtain ⟨hx0, hxeval⟩ := (mem_posRoots hf).1 (Finset.mem_sdiff.1 hxR).1
      refine ⟨?_, hxeval⟩
      dsimp only [lo]
      split_ifs with hpos
      · exact (orderEmbOfFin_lt_iff S x ⟨j.val - 1, by omega⟩).2
          (show j.val - 1 < (S.filter (· < x)).card from hcard.symm ▸ Nat.sub_lt hpos Nat.one_pos)
      · exact hx0
    have hlo_ge_lt (u : Fin S.card) (huj : u.val < j.val) : a u ≤ lo := by
      simp only [lo, show 0 < j.val by omega, ↓reduceDIte]
      exact a.monotone (Fin.mk_le_mk.2 (by omega))
    by_cases hj : j.val < S.card
    · let hi : ℝ := a ⟨j.val, hj⟩
      refine hb (Set.Ioo lo hi) isOpen_Ioo Set.ordConnected_Ioo
        (fun _ hx => lt_of_le_of_lt hlo_nonneg hx.1) (fun y hyS hyJ => ?_) (bucket j)
        fun x hx => ?_
      · obtain ⟨u, rfl⟩ : y ∈ Set.range a := S.range_orderEmbOfFin rfl ▸ Finset.mem_coe.2 hyS
        by_cases huj : u.val < j.val
        · linarith [hlo_ge_lt u huj, hyJ.1]
        · linarith [a.monotone (Fin.mk_le_mk.2 (by omega) : (⟨j.val, hj⟩ : Fin S.card) ≤ u), hyJ.2]
      · obtain ⟨hxR, hcard⟩ := Finset.mem_filter.1 hx
        have hnotlt : ¬ hi < x := fun h => by
          have : j.val < (S.filter (· < x)).card := (orderEmbOfFin_lt_iff S x ⟨j.val, hj⟩).1 h
          omega
        have hne : x ≠ hi := fun h =>
          (Finset.mem_sdiff.1 hxR).2 (h ▸ S.orderEmbOfFin_mem rfl _)
        exact ⟨⟨(hlo_lt x hx).1, lt_of_le_of_ne (not_lt.1 hnotlt) hne⟩, (hlo_lt x hx).2⟩
    · refine hb (Set.Ioi lo) isOpen_Ioi Set.ordConnected_Ioi
        (fun _ hx => lt_of_le_of_lt hlo_nonneg hx) (fun y hyS hyJ => ?_) (bucket j) hlo_lt
      obtain ⟨u, rfl⟩ : y ∈ Set.range a := S.range_orderEmbOfFin rfl ▸ Finset.mem_coe.2 hyS
      linarith [hlo_ge_lt u (by omega), Set.mem_Ioi.1 hyJ]
  have hR_le : R.card ≤ (S.card + 1) * b := by
    have hcov : R = Finset.univ.biUnion bucket := Finset.ext fun x => by
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, bucket, Finset.mem_filter]
      exact ⟨fun hx => ⟨⟨_, Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))⟩,
        hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
    rw [hcov, Finset.card_biUnion fun j₁ _ j₂ _ hne =>
      Finset.disjoint_filter.2 fun _ _ h1 h2 => hne (Fin.ext (h1.symm.trans h2))]
    exact (Finset.sum_le_sum fun j _ => hbucket_le j).trans_eq (by simp)
  exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hR_le S.card)

/-- Internal form of the KPT Wronskian–Rolle bound parameterized directly by a finite set `S`
covering all positive roots of the prefix Wronskians. -/
private lemma posRootsCard_linearComb_le_of_wronskian_cover {k : ℕ} (hk : 1 ≤ k)
    (F : Fin k → ℝ[X]) (c : Fin k → ℝ)
    (hW : ∀ s : Fin k, prefixWronskian F s ≠ 0)
    (hc : ∃ i, c i ≠ 0)
    (S : Finset ℝ) (hSpos : ∀ y ∈ S, 0 < y)
    (hScover : ∀ s : Fin k, posRoots (prefixWronskian F s) ⊆ S) :
    posRootsCard (∑ i, C (c i) * F i) ≤ k * (1 + S.card) - 1 := by
  let f : ℝ[X] := ∑ i, C (c i) * F i
  by_cases hf : f = 0
  · simp [f, hf]
  have hbound := posRootsCard_le_of_interval_bound hf S hSpos (k - 1) fun J hJopen hJconn hJpos
      hJavoid Z hZ => by
    have hle := card_zeros_le_of_analyticWronskian_ne_zero hJopen hJconn
      (fun j t => (F j).eval t) (fun j => (polynomial_contDiff (F j)).contDiffOn)
      (fun s x hxJ h0 => hJavoid x
        (hScover s ((mem_posRoots (hW s)).2 ⟨hJpos hxJ, by
          rw [prefixWronskian, eval_polyWronskian]
          exact h0⟩)) hxJ)
      c hc Z fun z hz => by
        obtain ⟨hzJ, hzeval⟩ := hZ z hz
        exact ⟨hzJ, by simpa [f, Polynomial.eval_finsetSum] using hzeval⟩
    omega
  cases k with
  | zero => omega
  | succ k' =>
    simp only [Nat.add_sub_cancel] at hbound
    have h1 : (k' + 1) * (1 + S.card) = (S.card + 1) * k' + S.card + 1 := by ring
    change posRootsCard f ≤ (k' + 1) * (1 + S.card) - 1
    omega

/-- Koiran–Portier–Tavenas Wronskian–Rolle positive root bound [KoiranPortierTavenas2015]:
if every leading prefix Wronskian `W_s = prefixWronskian F s` is nonzero, then every nontrivial
linear combination `∑ c_i F_i` satisfies
`posRootsCard (∑ i, C (c i) * F i) ≤ k * (1 + ∑ s, posRootsCard (prefixWronskian F s)) - 1`. -/
theorem posRootsCard_linearComb_le_of_wronskian {k : ℕ}
    (F : Fin k → ℝ[X]) (c : Fin k → ℝ)
    (hW : ∀ s : Fin k, prefixWronskian F s ≠ 0)
    (hc : ∃ i, c i ≠ 0) :
    posRootsCard (∑ i, C (c i) * F i) ≤
      k * (1 + ∑ s : Fin k, posRootsCard (prefixWronskian F s)) - 1 := by
  have hk : 1 ≤ k := by
    obtain ⟨i, _⟩ := hc
    exact Nat.pos_of_ne_zero fun h => (h ▸ i).elim0
  let S : Finset ℝ := Finset.univ.biUnion fun s : Fin k => posRoots (prefixWronskian F s)
  exact (posRootsCard_linearComb_le_of_wronskian_cover hk F c hW hc S
    (fun _ hy => by
      obtain ⟨s, _, hys⟩ := Finset.mem_biUnion.1 hy
      exact ((mem_posRoots (hW s)).1 hys).1)
    (fun s => Finset.subset_biUnion_of_mem
      (fun t : Fin k => posRoots (prefixWronskian F t)) (Finset.mem_univ s))).trans
    (Nat.sub_le_sub_right (Nat.mul_le_mul_left k (Nat.add_le_add_left Finset.card_biUnion_le 1)) 1)

/-- Corollary of the KPT Wronskian–Rolle bound [KoiranPortierTavenas2015] for `ℝ`-linearly
independent families, obtaining nonvanishing prefix Wronskians directly from
`Derivation.wronskian_ne_zero`. -/
theorem posRootsCard_linearComb_le_of_linearIndependent {k : ℕ}
    {F : Fin k → ℝ[X]} (hF : LinearIndependent ℝ F) (c : Fin k → ℝ) (hc : ∃ i, c i ≠ 0) :
    posRootsCard (∑ i, C (c i) * F i) ≤
      k * (1 + ∑ s : Fin k, posRootsCard (prefixWronskian F s)) - 1 :=
  posRootsCard_linearComb_le_of_wronskian F c (prefixWronskian_ne_zero hF) hc

/-! ### Bounded Distinct Sparse Factors Real-`τ` Bound -/

/-- Factoring powers out of the `i`-th derivative of a power product `∏ ν, h ν ^ α ν`,
with explicit exponent-independent support bound `≤ ((u + 1) * r ^ u) ^ i`. -/
private lemma iterate_derivative_prod_pow_factor {u r : ℕ} (hr : 1 ≤ r)
    (h : Fin u → ℝ[X]) (hh : ∀ ν, (h ν).support.card ≤ r) (α : Fin u → ℕ) :
    ∀ i : ℕ, ∃ Q : ℝ[X],
      (Polynomial.derivative' (R := ℝ))^[i] (∏ ν : Fin u, h ν ^ α ν) =
        (∏ ν : Fin u, h ν ^ (α ν - i)) * Q ∧
      Q.support.card ≤ ((u + 1) * r ^ u) ^ i
  | 0 => ⟨1, by simp, by simpa using support_one_card_le⟩
  | i + 1 => by
    obtain ⟨Q, hQ_eq, hQ_supp⟩ := iterate_derivative_prod_pow_factor hr h hh α i
    let e (ν : Fin u) : ℕ := if i < α ν then 1 else 0
    have hprod_split (s : Finset (Fin u)) : (∏ ν ∈ s, h ν ^ (α ν - i)) =
        (∏ ν ∈ s, h ν ^ (α ν - (i + 1))) * (∏ ν ∈ s, h ν ^ e ν) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun ν _ => by
        dsimp only [e]
        split_ifs <;> rw [← pow_add] <;> exact congrArg (h ν ^ ·) (by omega)
    have hprod_supp (s : Finset (Fin u)) : (∏ ν ∈ s, h ν ^ e ν).support.card ≤ r ^ s.card :=
      (Cslib.ForMathlib.Polynomial.card_support_prod_le s _).trans <|
        (Finset.prod_le_prod fun ν _ => by
          dsimp only [e]
          split_ifs
          · simpa using hh ν
          · simpa using support_one_card_le.trans hr).trans_eq (by simp)
    let Q1 : ℝ[X] := ∑ μ : Fin u,
      C (((α μ - i : ℕ) : ℝ)) * (∏ ν ∈ Finset.univ.erase μ, h ν ^ e ν) * (h μ).derivative * Q
    let Q2 : ℝ[X] := (∏ ν : Fin u, h ν ^ e ν) * Q.derivative
    refine ⟨Q1 + Q2, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', Polynomial.derivative'_apply, hQ_eq,
        Polynomial.derivative_mul, mul_add]
      refine congrArg₂ (· + ·) ?_ (by rw [hprod_split Finset.univ, mul_assoc])
      rw [Polynomial.derivative_prod_finset, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      by_cases hμ : i < α μ
      · rw [Polynomial.derivative_pow, show α μ - i - 1 = α μ - (i + 1) by omega,
          hprod_split (Finset.univ.erase μ),
          ← Finset.mul_prod_erase Finset.univ
            (fun ν => h ν ^ (α ν - (i + 1))) (Finset.mem_univ μ)]
        ring
      · simp [show α μ - i = 0 by omega]
    · have hQ1_supp : Q1.support.card ≤ u * r ^ u * Q.support.card :=
        (Cslib.ForMathlib.Polynomial.card_support_sum_le Finset.univ _).trans <|
          (Finset.sum_le_sum fun μ _ => Polynomial.card_support_mul_le.trans <|
            Nat.mul_le_mul_right _ <| (Polynomial.card_support_mul_le.trans <| Nat.mul_le_mul
              ((support_C_mul_card_le _ _).trans <| by
                simpa [Finset.card_erase_of_mem (Finset.mem_univ μ)] using
                  hprod_supp (Finset.univ.erase μ))
              ((support_derivative_card_le _).trans (hh μ))).trans_eq <| by
                rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos μ).ne')]).trans_eq
              (by simp [mul_assoc])
      have hQ2_supp : Q2.support.card ≤ r ^ u * Q.support.card :=
        Polynomial.card_support_mul_le.trans <| Nat.mul_le_mul
          (by simpa using hprod_supp Finset.univ) (support_derivative_card_le Q)
      exact ((Finset.card_le_card Polynomial.support_add).trans (Finset.card_union_le _ _)).trans <|
        (by linarith [Nat.add_le_add hQ1_supp hQ2_supp] :
          _ ≤ (u + 1) * r ^ u * Q.support.card).trans
            (pow_succ' ((u + 1) * r ^ u) i ▸ Nat.mul_le_mul_left _ hQ_supp)

/-- Factoring common base-factor powers out of `polyWronskian` for `s` power products of `u`
distinct `r`-sparse polynomials, leaving a residual factor `R` whose support cardinality is
bounded solely in terms of `(s, u, r)` (independent of all exponents `α`). -/
private lemma polyWronskian_prod_pow_factor {s u r : ℕ} (hr : 1 ≤ r)
    (h : Fin u → ℝ[X]) (hh : ∀ ν, (h ν).support.card ≤ r) (α : Fin s → Fin u → ℕ) :
    ∃ R : ℝ[X],
      polyWronskian (fun j : Fin s => ∏ ν : Fin u, h ν ^ α j ν) =
        (∏ j : Fin s, ∏ ν : Fin u, h ν ^ (α j ν - (s - 1))) * R ∧
      R.support.card ≤
        s.factorial * (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) := by
  choose Q hQ_eq hQ_supp using fun (i j : Fin s) =>
    iterate_derivative_prod_pow_factor hr h hh (α j) i.val
  let d (i j : Fin s) (ν : Fin u) : ℕ := (α j ν - i.val) - (α j ν - (s - 1))
  let M : Matrix (Fin s) (Fin s) ℝ[X] := Matrix.of fun i j =>
    (∏ ν : Fin u, h ν ^ d i j ν) * Q i j
  have hW_eq : polyWronskian (fun j : Fin s => ∏ ν : Fin u, h ν ^ α j ν) =
      (∏ j : Fin s, ∏ ν : Fin u, h ν ^ (α j ν - (s - 1))) * M.det := by
    rw [polyWronskian, Cslib.ForMathlib.Derivation.wronskian, ← Matrix.det_mul_row]
    refine congrArg Matrix.det <| Matrix.ext fun i j => ?_
    simp only [Derivation.wronskianMatrix, Matrix.of_apply, hQ_eq i j, M, ← mul_assoc]
    refine congrArg (· * Q i j) ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun ν _ => by
      rw [← pow_add]
      exact congrArg (h ν ^ ·) (by dsimp only [d]; have := i.isLt; omega)
  have hM_entry_supp (i j : Fin s) :
      (M i j).support.card ≤ (u + 1) ^ i.val * r ^ (u * (s - 1)) := by
    have hprod_d : (∏ ν : Fin u, h ν ^ d i j ν).support.card ≤ r ^ (u * ((s - 1) - i.val)) :=
      (Cslib.ForMathlib.Polynomial.card_support_prod_le Finset.univ _).trans <|
        (Finset.prod_le_prod (g := fun _ => r ^ ((s - 1) - i.val)) fun ν _ =>
          (support_pow_card_le (h ν) _).trans
            ((Nat.pow_le_pow_left (hh ν) _).trans
              (Nat.pow_le_pow_right hr (by
                dsimp only [d]
                have := i.isLt
                omega)))).trans_eq
          (by simp [← pow_mul, mul_comm])
    have hQ_s : (Q i j).support.card ≤ (u + 1) ^ i.val * r ^ (u * i.val) := by
      simpa [mul_pow, pow_mul] using hQ_supp i j
    refine (Polynomial.card_support_mul_le.trans (Nat.mul_le_mul hprod_d hQ_s)).trans_eq ?_
    rw [mul_left_comm, ← pow_add, ← mul_add, Nat.sub_add_cancel (by omega : i.val ≤ s - 1)]
  refine ⟨M.det, hW_eq, ?_⟩
  rw [Matrix.det_apply']
  refine (Cslib.ForMathlib.Polynomial.card_support_sum_le Finset.univ _).trans <|
    (Finset.sum_le_sum (g := fun _ =>
        (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1))) fun σ _ => ?_).trans_eq
      (by simp [Fintype.card_perm, mul_assoc])
  have hsmul : (((Equiv.Perm.sign σ : ℤ) : ℝ[X]) * ∏ i : Fin s, M (σ i) i).support.card ≤
      (∏ i : Fin s, M (σ i) i).support.card := by
    rw [show ((Equiv.Perm.sign σ : ℤ) : ℝ[X]) = C ((Equiv.Perm.sign σ : ℤ) : ℝ) by simp]
    exact support_C_mul_card_le _ _
  refine (hsmul.trans (Cslib.ForMathlib.Polynomial.card_support_prod_le Finset.univ _)).trans <|
    (Finset.prod_le_prod fun i _ => hM_entry_supp (σ i) i).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Equiv.sum_comp σ (fun i : Fin s => i.val),
    Fin.sum_univ_eq_sum_range (fun x => x) s, Finset.sum_range_id, ← pow_mul, mul_right_comm]

/-- Explicit exponent-independent upper bound on positive roots of a `k`-term linear combination of
power products of `u` distinct `r`-sparse polynomials. -/
@[expose] def boundedFactorPosBound (k u r : ℕ) : ℕ :=
  k * (1 + u * (r - 1) +
    ∑ s ∈ Finset.Icc 1 k,
      (s.factorial * (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) - 1)) - 1

/-- Explicit exponent-independent upper bound on distinct real roots of a `k`-term linear
combination of power products of `u` distinct `r`-sparse polynomials. -/
@[expose] def boundedFactorRealBound (k u r : ℕ) : ℕ :=
  2 * boundedFactorPosBound k u r + 1

/-- `boundedFactorPosBound` is monotone in the top fan-in `k`. -/
theorem boundedFactorPosBound_mono_k {k₁ k₂ u r : ℕ} (hk : k₁ ≤ k₂) :
    boundedFactorPosBound k₁ u r ≤ boundedFactorPosBound k₂ u r :=
  Nat.sub_le_sub_right (Nat.mul_le_mul hk (Nat.add_le_add_left
    (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hk)) _)) 1

/-- Extracting a minimal (hence `ℝ`-linearly independent) subcollection spanning a nonzero linear
combination `f = ∑ i, C (c i) * F i`. -/
private lemma exists_linearIndependent_subcomb {k : ℕ} (F : Fin k → ℝ[X]) (c : Fin k → ℝ)
    (hf : ∑ i : Fin k, C (c i) * F i ≠ 0) :
    ∃ (k' : ℕ) (ι : Fin k' → Fin k) (c' : Fin k' → ℝ),
      1 ≤ k' ∧ k' ≤ k ∧ LinearIndependent ℝ (F ∘ ι) ∧ (∃ j, c' j ≠ 0) ∧
      ∑ i : Fin k, C (c i) * F i = ∑ j : Fin k', C (c' j) * F (ι j) := by
  classical
  obtain ⟨s, hs_sub, hspan, hli_s⟩ := exists_linearIndependent ℝ (Set.range F)
  have hfin : s.Finite := (Set.finite_range F).subset hs_sub
  let S : Finset ℝ[X] := hfin.toFinset
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hmem (j : Fin S.card) : (e j).val ∈ Set.range F :=
    hs_sub (hfin.mem_toFinset.1 (e j).property)
  choose ι hι using hmem
  have hFι : F ∘ ι = fun j => (e j).val := _root_.funext hι
  have hli : LinearIndependent ℝ (F ∘ ι) := hFι ▸
    hli_s.comp (fun j => ⟨(e j).val, hfin.mem_toFinset.1 (e j).property⟩) fun a b h =>
      e.injective (Subtype.ext (congrArg (Subtype.val (p := (· ∈ s))) h))
  have hf_mem : ∑ i : Fin k, C (c i) * F i ∈ Submodule.span ℝ (Set.range (F ∘ ι)) := by
    have hrange : Set.range (F ∘ ι) = s := by
      ext p
      simp only [hFι, Set.mem_range]
      exact ⟨fun ⟨j, hj⟩ => hj ▸ hfin.mem_toFinset.1 (e j).property,
        fun hp => ⟨e.symm ⟨p, hfin.mem_toFinset.2 hp⟩, by simp⟩⟩
    rw [hrange, hspan]
    exact Submodule.sum_mem _ fun i _ =>
      Polynomial.smul_eq_C_mul (c i) ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf_mem
  have hf_eq : ∑ i : Fin k, C (c i) * F i = ∑ j : Fin S.card, C (c' j) * F (ι j) := by
    simpa only [Function.comp_apply, Polynomial.smul_eq_C_mul] using hc'.symm
  have hc'_ne : ∃ j, c' j ≠ 0 := by_contra fun hall => by
    push Not at hall
    exact hf (hf_eq.trans (Finset.sum_eq_zero fun j _ => by simp [hall j]))
  have hk'_pos : 1 ≤ S.card := by
    obtain ⟨j, _⟩ := hc'_ne
    exact Nat.pos_of_ne_zero fun h => (h ▸ j).elim0
  have hk'_le : S.card ≤ k :=
    (Finset.card_le_card fun p hp => Finset.mem_image.2 <| by
      obtain ⟨i, rfl⟩ := hs_sub (hfin.mem_toFinset.1 hp)
      exact ⟨i, Finset.mem_univ _, rfl⟩).trans (Finset.card_image_le.trans (by simp))
  exact ⟨S.card, ι, c', hk'_pos, hk'_le, hli, hc'_ne, hf_eq⟩

/-- Degenerate `r = 0` case: when every base polynomial `h ν = 0`, any linear combination of
power products is a constant polynomial, hence has `0` positive roots. -/
private lemma posRootsCard_eq_zero_of_support_zero {k u : ℕ}
    (h : Fin u → ℝ[X]) (hh : ∀ ν, (h ν).support.card ≤ 0)
    (α : Fin k → Fin u → ℕ) (c : Fin k → ℝ) :
    posRootsCard (∑ i : Fin k, C (c i) * ∏ ν : Fin u, h ν ^ α i ν) = 0 := by
  have hh0 (ν : Fin u) : h ν = 0 :=
    Polynomial.support_eq_empty.1 (Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero (hh ν)))
  have hprod_C (i : Fin k) : ∃ a : ℝ, (∏ ν : Fin u, h ν ^ α i ν) = C a := by
    by_cases hall : ∀ ν : Fin u, α i ν = 0
    · exact ⟨1, by simp [hall]⟩
    · push Not at hall
      obtain ⟨ν, hν⟩ := hall
      refine ⟨0, ?_⟩
      rw [map_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ ν) (by rw [hh0 ν, zero_pow hν])
  choose a ha using hprod_C
  have hf_C : (∑ i : Fin k, C (c i) * ∏ ν : Fin u, h ν ^ α i ν) = C (∑ i : Fin k, c i * a i) := by
    simp_rw [ha, ← map_mul, ← map_sum]
  rw [hf_C, posRootsCard, posRoots, Polynomial.roots_C]
  simp

/-- Positive-root covering bound for factored prefix Wronskians `W_s = base_powers * R_s`. -/
private lemma posRoots_prefixWronskian_subset_union {k' u : ℕ}
    (h : Fin u → ℝ[X]) (α' : Fin k' → Fin u → ℕ) (R : Fin k' → ℝ[X])
    (hW_ne : ∀ s : Fin k',
      prefixWronskian (fun j : Fin k' => ∏ ν : Fin u, h ν ^ α' j ν) s ≠ 0)
    (hR_eq : ∀ s : Fin k',
      prefixWronskian (fun j : Fin k' => ∏ ν : Fin u, h ν ^ α' j ν) s =
        (∏ j : Fin (s.val + 1), ∏ ν : Fin u, h ν ^ (α' ⟨j.val, by omega⟩ ν - s.val)) * R s)
    (s : Fin k') :
    posRoots (prefixWronskian (fun j : Fin k' => ∏ ν : Fin u, h ν ^ α' j ν) s) ⊆
      (Finset.univ.biUnion fun ν : Fin u => posRoots (h ν)) ∪
        (Finset.univ.biUnion fun t : Fin k' => posRoots (R t)) := fun x hx => by
  obtain ⟨hxpos, hxeval⟩ := (mem_posRoots (hW_ne s)).1 hx
  rw [hR_eq s, Polynomial.eval_mul, mul_eq_zero] at hxeval
  rcases hxeval with hbase | hR0
  · simp only [Polynomial.eval_prod, Finset.prod_eq_zero_iff, Polynomial.eval_pow,
      pow_eq_zero_iff'] at hbase
    obtain ⟨j, -, ν, -, hν0, hpos⟩ := hbase
    have hν_ne : h ν ≠ 0 := fun h0 => hW_ne s <| by
      rw [hR_eq s]
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ j)
        (Finset.prod_eq_zero (Finset.mem_univ ν) (by rw [h0, zero_pow hpos]))) _
    exact Finset.mem_union_left _ (Finset.mem_biUnion.2
      ⟨ν, Finset.mem_univ ν, (mem_posRoots hν_ne).2 ⟨hxpos, hν0⟩⟩)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨s, Finset.mem_univ s, (mem_posRoots (right_ne_zero_of_mul (hR_eq s ▸ hW_ne s))).2
        ⟨hxpos, hR0⟩⟩)

/-- Coarser distinct-positive-root step toward [KoiranPortierTavenas2015] Theorem 12 (via the
Theorem 8 Wronskian route rather than Theorem 9; the sharper multiplicity bound is tracked in
#13394): any nonzero linear combination `∑_{i=1}^k c_i ∏_{ν=1}^u h_ν^{α_{i,ν}}` with `r`-sparse
base factors `h_ν` has at most `boundedFactorPosBound k u r` distinct positive real roots,
**completely independent of the exponents `α`**. -/
theorem posRootsCard_le_of_boundedDistinctSparseFactors {k u r : ℕ}
    (h : Fin u → ℝ[X]) (hh : ∀ ν, (h ν).support.card ≤ r)
    (α : Fin k → Fin u → ℕ) (c : Fin k → ℝ)
    (hf : ∑ i : Fin k, C (c i) * ∏ ν : Fin u, h ν ^ α i ν ≠ 0) :
    posRootsCard (∑ i : Fin k, C (c i) * ∏ ν : Fin u, h ν ^ α i ν) ≤
      boundedFactorPosBound k u r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [posRootsCard_eq_zero_of_support_zero h hh α c]
  let F : Fin k → ℝ[X] := fun i => ∏ ν : Fin u, h ν ^ α i ν
  obtain ⟨k', ι, c', hk'_pos, hk'_le, hli, hc'_ne, hf_eq⟩ :=
    exists_linearIndependent_subcomb F c hf
  let F' : Fin k' → ℝ[X] := F ∘ ι
  have hW_ne : ∀ s : Fin k', prefixWronskian F' s ≠ 0 := prefixWronskian_ne_zero hli
  choose R hR_eq hR_supp using fun s : Fin k' => by
    simpa [prefixWronskian, F', F] using
      polyWronskian_prod_pow_factor hr h hh (fun j : Fin (s.val + 1) => α (ι ⟨j.val, by omega⟩))
  let S_h : Finset ℝ := Finset.univ.biUnion fun ν : Fin u => posRoots (h ν)
  let S_R : Finset ℝ := Finset.univ.biUnion fun s : Fin k' => posRoots (R s)
  have hSh_card : S_h.card ≤ u * (r - 1) := Finset.card_biUnion_le.trans <|
    (Finset.sum_le_sum fun ν _ =>
      (posRootsCard_le_support_card_sub_one (h ν)).trans (Nat.sub_le_sub_right (hh ν) 1)).trans_eq
      (by simp)
  have hSR_card : S_R.card ≤ ∑ s ∈ Finset.Icc 1 k',
      (s.factorial * (u + 1) ^ (s * (s - 1) / 2) * r ^ (u * s * (s - 1)) - 1) := by
    refine Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun s _ =>
        (posRootsCard_le_support_card_sub_one (R s)).trans
          (Nat.sub_le_sub_right (hR_supp s) 1)).trans_eq ?_
    rw [Fin.sum_univ_eq_sum_range (fun t =>
      (t + 1).factorial * (u + 1) ^ ((t + 1) * t / 2) * r ^ (u * (t + 1) * t) - 1),
      show Finset.Icc 1 k' = Finset.Ico 1 (k' + 1) from rfl,
      Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [add_comm 1 t]
    simp only [Nat.add_sub_cancel]
  have hS_card := (Finset.card_union_le S_h S_R).trans (Nat.add_le_add hSh_card hSR_card)
  have hcore := posRootsCard_linearComb_le_of_wronskian_cover hk'_pos F' c' hW_ne hc'_ne (S_h ∪ S_R)
    (fun _ hy => by
      rcases Finset.mem_union.1 hy with hyh | hyR
      · exact (Finset.mem_filter.1 (Finset.mem_biUnion.1 hyh).choose_spec.2).2
      · exact (Finset.mem_filter.1 (Finset.mem_biUnion.1 hyR).choose_spec.2).2)
    (posRoots_prefixWronskian_subset_union h (fun j => α (ι j)) R hW_ne hR_eq)
  refine (hf_eq ▸ hcore.trans ?_).trans (boundedFactorPosBound_mono_k hk'_le)
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left k' (by omega)) 1

/-- Coarser distinct-real-root step toward [KoiranPortierTavenas2015] Theorem 12 (via the
Theorem 8 Wronskian route, bounding `roots.toFinset.card` rather than roots with multiplicity; the
sharper Theorem 9/12 bounds are tracked in #13394): any nonzero linear combination
`∑_{i=1}^k c_i ∏_{ν=1}^u h_ν^{α_{i,ν}}` with `r`-sparse base factors `h_ν` has at most
`boundedFactorRealBound k u r` distinct real roots, **independent of the exponents `α`**.
For every fixed `(k, u)`, this gives a polynomial-in-`r` distinct-real-root bound independent of
the exponents `α` (dependence on `(k, u)` is superpolynomial). -/
theorem realRoots_le_of_boundedDistinctSparseFactors {k u r : ℕ}
    (h : Fin u → ℝ[X]) (hh : ∀ ν, (h ν).support.card ≤ r)
    (α : Fin k → Fin u → ℕ) (c : Fin k → ℝ)
    (hf : ∑ i : Fin k, C (c i) * ∏ ν : Fin u, h ν ^ α i ν ≠ 0) :
    realRootsCard (∑ i : Fin k, C (c i) * ∏ ν : Fin u, h ν ^ α i ν) ≤
      boundedFactorRealBound k u r := by
  let f : ℝ[X] := ∑ i : Fin k, C (c i) * ∏ ν : Fin u, h ν ^ α i ν
  have hcomp_eq : f.comp (-X) =
      ∑ i : Fin k, C (c i) * ∏ ν : Fin u, ((h ν).comp (-X)) ^ α i ν := by
    simp [f, Polynomial.sum_comp, Polynomial.prod_comp, Polynomial.mul_comp, Polynomial.pow_comp]
  have hpos1 : posRootsCard f ≤ boundedFactorPosBound k u r :=
    posRootsCard_le_of_boundedDistinctSparseFactors h hh α c hf
  have hpos2 : posRootsCard (f.comp (-X)) ≤ boundedFactorPosBound k u r :=
    hcomp_eq ▸ posRootsCard_le_of_boundedDistinctSparseFactors (fun ν => (h ν).comp (-X))
      (fun ν => (Cslib.ForMathlib.Polynomial.card_support_comp_neg_X (h ν)).le.trans (hh ν))
      α c (hcomp_eq ▸ comp_neg_X_ne_zero hf)
  have htot : realRootsCard f ≤ posRootsCard f + posRootsCard (f.comp (-X)) + 1 :=
    realRootsCard_le_pos_add_neg_add_one hf
  change realRootsCard f ≤ boundedFactorRealBound k u r
  unfold boundedFactorRealBound
  omega

end WronskianRolle

end Cslib.ForMathlib.Polynomial.SPS
