/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.InterlacingFamilies
public import CslibFrontier.Foundations.Data.Polynomial.Gegenbauer
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import CslibFrontier.Foundations.Algebra.Polynomial.RealRootSign
import CslibFrontier.Tactic.FinIndex
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real Roots, Interlacing, and Christoffel Weights for Gegenbauer Polynomials

Analytic and root-structure properties of the real Gegenbauer (ultraspherical) polynomials
`gegenbauer lam n` and their monic normalizations `monicGegenbauer lam n` for `0 < lam : ℝ` and
`n : ℕ`, built on `CslibFrontier.Foundations.Data.Polynomial.Gegenbauer`,
`CslibFrontier.Foundations.Algebra.Polynomial.InterlacingFamilies`, and
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Tridiagonal`.

Finite-sum quadrature agreement across orders (`n ≤ m`, `P.natDegree < 2 * n`), Rayleigh/spectral
root bounds for `largestRoot`, weighted-integral quadrature identity, and
`CslibFrontierResults/` registration remain tracked in #17961.

## Main definitions

* `Cslib.ForMathlib.Polynomial.Gegenbauer.symmJacobiMatrix`: the `n × n` real symmetric
  tridiagonal Jacobi matrix with `0` diagonal and off-diagonal `m ↦ √(jacobiBeta lam m)`.
* `Cslib.ForMathlib.Polynomial.Gegenbauer.gegenbauerRoot`: the `i`-th smallest real root of
  `monicGegenbauer lam n` (`i : Fin n`) via `Cslib.InterlacingFamilies.orderedRoot`, strictly
  increasing for `0 < lam`.
* `Cslib.ForMathlib.Polynomial.Gegenbauer.christoffelWeight`: the Christoffel–Darboux
  weight `(∑ k < n, (k ! * (k + λ) / (2 λ)_k) * (C_k^{(λ)}(r))^2)⁻¹` (specified by
  `Cslib.ForMathlib.Polynomial.Gegenbauer.christoffelWeight_def`).
* `Cslib.ForMathlib.Polynomial.Gegenbauer.largestRoot`: the maximal real root of
  `monicGegenbauer lam n` via `Cslib.InterlacingFamilies.maxRoot` (`0` when the root multiset is
  empty).

## Main results

* `Cslib.ForMathlib.Polynomial.Gegenbauer.isHermitian_symmJacobiMatrix`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.charpoly_symmJacobiMatrix`: Hermiticity of
  `symmJacobiMatrix lam n` and identification of its characteristic polynomial with
  `monicGegenbauer lam n`.
* `Cslib.ForMathlib.Polynomial.Gegenbauer.roots_card_monicGegenbauer`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.roots_card_gegenbauer`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.nodup_roots_monicGegenbauer`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.isRealRooted_monicGegenbauer`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.mem_Ioo_of_mem_roots_monicGegenbauer`: `n` simple real
  roots strictly inside `(-1, 1)` with reflection symmetry `roots_map_neg_gegenbauer`.
* `Cslib.ForMathlib.Polynomial.Gegenbauer.gegenbauerRoot_interlace`: strict interlacing between
  the roots of `monicGegenbauer lam n` and `monicGegenbauer lam (n + 1)`.
* `Cslib.ForMathlib.Polynomial.Gegenbauer.christoffelWeight_def`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.christoffelWeight_pos`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.christoffelWeight_eq_inv_deriv_mul`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.sum_christoffelWeight_mul_gegenbauer`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.sum_christoffelWeight`: unfolding specification,
  positivity, confluent formula, discrete orthogonality, and weight sum.
* `Cslib.ForMathlib.Polynomial.Gegenbauer.largestRoot_def`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.largestRoot_strictMono`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.le_largestRoot`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.largestRoot_nonneg`,
  `Cslib.ForMathlib.Polynomial.Gegenbauer.largestRoot_lt_one`: root contract, strict
  monotonicity on `Set.Ici 1`, and basic bounds for `largestRoot lam n`.
-/

public section

open Finset Polynomial
open Cslib.ForMathlib.Matrix

namespace Cslib.ForMathlib.Polynomial.Gegenbauer

section JacobiMatrix

/-- The `n × n` real symmetric tridiagonal Jacobi matrix of `monicGegenbauer lam`, with `0`
diagonal and superdiagonal/subdiagonal `m ↦ √(jacobiBeta lam m)`. -/
noncomputable def symmJacobiMatrix (lam : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  tridiagonal (fun m => √(jacobiBeta lam m)) 0 (fun m => √(jacobiBeta lam m)) n

/-- Entrywise specification of `symmJacobiMatrix`. -/
theorem symmJacobiMatrix_apply (lam : ℝ) (n : ℕ) (i j : Fin n) :
    symmJacobiMatrix lam n i j =
      if i.val = j.val then 0
      else if i.val + 1 = j.val then √(jacobiBeta lam i.val)
      else if j.val + 1 = i.val then √(jacobiBeta lam j.val)
      else 0 := by
  conv_lhs => unfold symmJacobiMatrix
  exact tridiagonal_apply _ _ _ _ _ _

/-- Positivity of `jacobiBeta lam m` for `0 < lam`. -/
private theorem jacobiBeta_pos {lam : ℝ} (hlam : 0 < lam) (m : ℕ) : 0 < jacobiBeta lam m := by
  rw [jacobiBeta_def]
  positivity

/-- `symmJacobiMatrix lam n` is real symmetric (Hermitian). -/
theorem isHermitian_symmJacobiMatrix (lam : ℝ) (n : ℕ) :
    (symmJacobiMatrix lam n).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_tridiagonal 0 (fun m => √(jacobiBeta lam m)) n

/-- The characteristic polynomial of `symmJacobiMatrix lam n` is `monicGegenbauer lam n`. -/
theorem charpoly_symmJacobiMatrix {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (symmJacobiMatrix lam n).charpoly = monicGegenbauer lam n :=
  charpoly_tridiagonal_eq_monicGegenbauer (ascPochhammer_pos n lam hlam).ne' fun m _ =>
    Real.mul_self_sqrt (jacobiBeta_pos hlam m).le

end JacobiMatrix

section RealRoots

private theorem monicGegenbauer_scale_pos {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 < (n.factorial : ℝ) / (2 ^ n * (ascPochhammer ℝ n).eval lam) := by
  have hpoch := ascPochhammer_pos n lam hlam
  positivity

/-- For `0 < lam`, `monicGegenbauer lam n` and `gegenbauer lam n` have the same root multiset. -/
theorem roots_monicGegenbauer {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (monicGegenbauer lam n).roots = (gegenbauer lam n).roots := by
  rw [monicGegenbauer_def, Polynomial.roots_C_mul _ (monicGegenbauer_scale_pos hlam n).ne']

/-- For `0 < lam`, `monicGegenbauer lam n` has `n` real roots counted with multiplicity. -/
theorem roots_card_monicGegenbauer {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (monicGegenbauer lam n).roots.card = n := by
  have hJ := isHermitian_symmJacobiMatrix lam n
  rw [← charpoly_symmJacobiMatrix hlam n, hJ.roots_charpoly_eq_eigenvalues, Multiset.card_map,
    Finset.card_val, Finset.card_fin]

/-- For `0 < lam`, `gegenbauer lam n` has `n` real roots counted with multiplicity. -/
theorem roots_card_gegenbauer {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (gegenbauer lam n).roots.card = n := by
  rw [← roots_monicGegenbauer hlam n, roots_card_monicGegenbauer hlam n]

private theorem deriv_mul_pred_pos_of_eval_eq_zero {lam : ℝ} (hlam : 0 < lam) (t : ℕ) {x : ℝ}
    (hx : (gegenbauer lam (t + 1)).eval x = 0) :
    0 < (derivative (gegenbauer lam (t + 1))).eval x * (gegenbauer lam t).eval x := by
  have h2lam : (ascPochhammer ℝ t).eval (2 * lam) ≠ 0 :=
    (ascPochhammer_pos t (2 * lam) (by positivity)).ne'
  have hcd := christoffel_darboux_confluent h2lam x
  rw [hx, mul_zero, sub_zero] at hcd
  have hsum_pos :
      0 < 2 * ∑ k ∈ range (t + 1),
        ((k.factorial : ℝ) * ((k : ℝ) + lam) / (ascPochhammer ℝ k).eval (2 * lam)) *
          ((gegenbauer lam k).eval x) ^ 2 := by
    have hnn : ∀ k ∈ range (t + 1),
        0 ≤ ((k.factorial : ℝ) * ((k : ℝ) + lam) / (ascPochhammer ℝ k).eval (2 * lam)) *
          ((gegenbauer lam k).eval x) ^ 2 := fun k _ => by
      have hp := ascPochhammer_pos k (2 * lam) (by positivity)
      positivity
    have h0 := single_le_sum hnn (mem_range.mpr (Nat.succ_pos t))
    simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add, one_mul,
      ascPochhammer_zero, eval_one, div_one, gegenbauer_zero, one_pow, mul_one] at h0
    linarith
  have hfac_pos : 0 < ((t + 1).factorial : ℝ) / (ascPochhammer ℝ t).eval (2 * lam) := by
    have hp := ascPochhammer_pos t (2 * lam) (by positivity)
    positivity
  rw [hcd] at hsum_pos
  exact pos_of_mul_pos_right hsum_pos hfac_pos.le

/-- All roots of `gegenbauer lam n` are simple when `0 < lam`. -/
theorem nodup_roots_gegenbauer {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (gegenbauer lam n).roots.Nodup := by
  cases n with
  | zero => simp
  | succ t =>
    rw [Multiset.nodup_iff_count_le_one]
    intro r
    by_contra! hgt
    have hrmem : r ∈ (gegenbauer lam (t + 1)).roots :=
      Multiset.count_pos.mp (lt_trans Nat.zero_lt_one hgt)
    have hreval : (gegenbauer lam (t + 1)).eval r = 0 :=
      (mem_roots (gegenbauer_ne_zero (ascPochhammer_pos (t + 1) lam hlam).ne')).mp hrmem
    have hmul_gt : 1 < (gegenbauer lam (t + 1)).rootMultiplicity r := by
      rwa [← Polynomial.count_roots]
    have hderiv0 : (derivative (gegenbauer lam (t + 1))).eval r = 0 := by
      simpa using (isRoot_iterate_derivative_of_lt_rootMultiplicity hmul_gt).eq_zero
    have hpos := deriv_mul_pred_pos_of_eval_eq_zero hlam t hreval
    rw [hderiv0, zero_mul] at hpos
    exact lt_irrefl 0 hpos

/-- All roots of `monicGegenbauer lam n` are simple when `0 < lam`. -/
theorem nodup_roots_monicGegenbauer {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (monicGegenbauer lam n).roots.Nodup := by
  rw [roots_monicGegenbauer hlam n]
  exact nodup_roots_gegenbauer hlam n

/-- Negating the roots of `gegenbauer lam n` preserves its root multiset. -/
theorem roots_map_neg_gegenbauer (lam : ℝ) (n : ℕ) :
    (gegenbauer lam n).roots.map (- ·) = (gegenbauer lam n).roots := by
  rw [← Polynomial.roots_comp_neg_X, gegenbauer_comp_neg_X,
    show (-1 : ℝ[X]) ^ n = C ((-1 : ℝ) ^ n) by simp,
    Polynomial.roots_C_mul _ (pow_ne_zero n (by norm_num))]

/-- Root symmetry under reflection: `-r ∈ roots ↔ r ∈ roots`. -/
theorem neg_mem_roots_gegenbauer_iff (lam : ℝ) (n : ℕ) (r : ℝ) :
    -r ∈ (gegenbauer lam n).roots ↔ r ∈ (gegenbauer lam n).roots := by
  constructor
  · intro hr
    have hmem : -(-r) ∈ (gegenbauer lam n).roots.map (- ·) := Multiset.mem_map_of_mem _ hr
    simpa [roots_map_neg_gegenbauer] using hmem
  · intro hr
    rw [← roots_map_neg_gegenbauer]
    exact Multiset.mem_map_of_mem _ hr

/-- For `0 < lam`, `gegenbauer lam n` is strictly positive on `[1, ∞)`. -/
theorem gegenbauer_eval_pos_of_one_le {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    0 < (gegenbauer lam n).eval x := by
  induction n generalizing lam x with
  | zero => simp
  | succ n ih =>
    have h1 : 0 < (gegenbauer lam (n + 1)).eval 1 := by
      have hp := ascPochhammer_pos (n + 1) (2 * lam) (by positivity)
      rw [gegenbauer_eval_one]
      positivity
    have hmono : MonotoneOn (fun t : ℝ => (gegenbauer lam (n + 1)).eval t) (Set.Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (Polynomial.continuous _).continuousOn (Polynomial.differentiable _).differentiableOn
        fun y hy => ?_
      rw [Polynomial.deriv, derivative_gegenbauer_succ, eval_mul, eval_C]
      exact (mul_pos (by positivity) (ih (by positivity) (Set.mem_Ici.mp (interior_subset hy)))).le
    exact h1.trans_le (hmono (Set.mem_Ici.mpr le_rfl) hx hx)

/-- Every real root of `monicGegenbauer lam n` (`0 < lam`) lies strictly in `(-1, 1)`. -/
theorem mem_Ioo_of_mem_roots_monicGegenbauer {lam : ℝ} (hlam : 0 < lam) {n : ℕ} {r : ℝ}
    (hr : r ∈ (monicGegenbauer lam n).roots) : r ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [roots_monicGegenbauer hlam n] at hr
  have hne : gegenbauer lam n ≠ 0 := gegenbauer_ne_zero (ascPochhammer_pos n lam hlam).ne'
  have hr0 : (gegenbauer lam n).eval r = 0 := (mem_roots hne).mp hr
  have hneg0 : (gegenbauer lam n).eval (-r) = 0 := by rw [gegenbauer_eval_neg, hr0, mul_zero]
  refine ⟨?_, ?_⟩
  · by_contra! hle
    have hpos := gegenbauer_eval_pos_of_one_le hlam n (show 1 ≤ -r by linarith)
    linarith
  · by_contra! hle
    have hpos := gegenbauer_eval_pos_of_one_le hlam n hle
    linarith

end RealRoots

section Interlacing

/-- For `0 < lam`, `monicGegenbauer lam n` is real-rooted in the sense of
`Cslib.InterlacingFamilies.IsRealRooted`. -/
theorem isRealRooted_monicGegenbauer {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    Cslib.InterlacingFamilies.IsRealRooted (monicGegenbauer lam n) :=
  ⟨monic_monicGegenbauer (ascPochhammer_pos n lam hlam).ne',
    (roots_card_monicGegenbauer hlam n).trans
      (natDegree_monicGegenbauer (ascPochhammer_pos n lam hlam).ne').symm⟩

private theorem card_toFinset_monicGegenbauer {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (monicGegenbauer lam n).roots.toFinset.card = n := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots_monicGegenbauer hlam n),
    roots_card_monicGegenbauer hlam n]

/-- The `i`-th smallest real root of `monicGegenbauer lam n` (`i : Fin n`), defined via
`Cslib.InterlacingFamilies.orderedRoot (monicGegenbauer lam n) i.val`. It falls back to `0` when
`i.val ≥ (monicGegenbauer lam n).roots.card` (e.g. `n = 0` or `monicGegenbauer lam n = 0`, such
as `λ = 0` with `n ≥ 1`), and at parameters outside `0 < λ` with real roots (such as
`λ = -1 / 2, n = 2`, where `monicGegenbauer (-1 / 2) 2 = X ^ 2 - 1`) it returns those sorted
real roots (`-1`, `1`). For `0 < λ`, all `n` real roots are simple (`nodup_roots_monicGegenbauer`),
so `gegenbauerRoot lam n` is strictly increasing (`strictMono_gegenbauerRoot`). -/
noncomputable def gegenbauerRoot (lam : ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  Cslib.InterlacingFamilies.orderedRoot (monicGegenbauer lam n) i.val

/-- Unfolding lemma expressing `gegenbauerRoot` via `Cslib.InterlacingFamilies.orderedRoot`. -/
theorem gegenbauerRoot_def (lam : ℝ) (n : ℕ) (i : Fin n) :
    gegenbauerRoot lam n i =
      Cslib.InterlacingFamilies.orderedRoot (monicGegenbauer lam n) i.val := by
  conv_lhs => unfold gegenbauerRoot

/-- For `0 < lam`, `gegenbauerRoot lam n` is strictly increasing on `Fin n`. -/
theorem strictMono_gegenbauerRoot {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    StrictMono (gegenbauerRoot lam n) := by
  intro i j hij
  have hp := isRealRooted_monicGegenbauer hlam n
  have hdeg : (monicGegenbauer lam n).natDegree = n :=
    natDegree_monicGegenbauer (ascPochhammer_pos n lam hlam).ne'
  have hle := Cslib.InterlacingFamilies.orderedRoot_mono hp (Fin.le_def.mp hij.le)
    (Nat.lt_of_lt_of_eq j.isLt hdeg.symm)
  refine lt_of_le_of_ne hle fun heq => ?_
  have hlen : (Cslib.InterlacingFamilies.orderedRoots (monicGegenbauer lam n)).length = n :=
    (Cslib.InterlacingFamilies.length_orderedRoots_of_isRealRooted hp).trans hdeg
  have hnd : (Cslib.InterlacingFamilies.orderedRoots (monicGegenbauer lam n)).Nodup := by
    rw [← Multiset.coe_nodup, Cslib.InterlacingFamilies.orderedRoots, Multiset.sort_eq]
    exact nodup_roots_monicGegenbauer hlam n
  have hi' : i.val < (Cslib.InterlacingFamilies.orderedRoots (monicGegenbauer lam n)).length :=
    Nat.lt_of_lt_of_eq i.isLt hlen.symm
  have hj' : j.val < (Cslib.InterlacingFamilies.orderedRoots (monicGegenbauer lam n)).length :=
    Nat.lt_of_lt_of_eq j.isLt hlen.symm
  have hget : (Cslib.InterlacingFamilies.orderedRoots (monicGegenbauer lam n))[i.val] =
      (Cslib.InterlacingFamilies.orderedRoots (monicGegenbauer lam n))[j.val] := by
    simpa only [gegenbauerRoot_def, Cslib.InterlacingFamilies.orderedRoot,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
      List.getElem?_eq_getElem hj', Option.getD_some] using heq
  exact hij.ne (Fin.ext (hnd.getElem_inj_iff.mp hget))

/-- Every `gegenbauerRoot lam n i` is a root of `monicGegenbauer lam n`. -/
theorem gegenbauerRoot_mem_roots {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (i : Fin n) :
    gegenbauerRoot lam n i ∈ (monicGegenbauer lam n).roots := by
  rw [gegenbauerRoot_def]
  exact Cslib.InterlacingFamilies.mem_roots_orderedRoot (isRealRooted_monicGegenbauer hlam n)
    ((natDegree_monicGegenbauer (ascPochhammer_pos n lam hlam).ne').symm ▸ i.isLt)

/-- Evaluation of `monicGegenbauer lam n` at `gegenbauerRoot lam n i` vanishes. -/
theorem eval_gegenbauerRoot_eq_zero {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (i : Fin n) :
    (monicGegenbauer lam n).eval (gegenbauerRoot lam n i) = 0 :=
  (mem_roots (monic_monicGegenbauer (ascPochhammer_pos n lam hlam).ne').ne_zero).mp
    (gegenbauerRoot_mem_roots hlam i)

private theorem eval_gegenbauer_gegenbauerRoot {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (i : Fin n) :
    (gegenbauer lam n).eval (gegenbauerRoot lam n i) = 0 := by
  have hr := eval_gegenbauerRoot_eq_zero hlam i
  rw [monicGegenbauer_def, eval_mul, eval_C] at hr
  exact (mul_eq_zero.mp hr).resolve_left (monicGegenbauer_scale_pos hlam n).ne'

/-- The range of `gegenbauerRoot lam n` equals `(monicGegenbauer lam n).roots.toFinset`. -/
theorem range_gegenbauerRoot {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    Set.range (gegenbauerRoot lam n) = (monicGegenbauer lam n).roots.toFinset := by
  have hfinset :
      Finset.univ.image (gegenbauerRoot lam n) = (monicGegenbauer lam n).roots.toFinset :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun i _ => Multiset.mem_toFinset.mpr
        (gegenbauerRoot_mem_roots hlam i))
      (by rw [Finset.card_image_of_injective _ (strictMono_gegenbauerRoot hlam n).injective,
        Finset.card_fin, card_toFinset_monicGegenbauer hlam n])
  rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, hfinset]

private theorem deriv_mul_lt_zero_of_no_root_Ioo {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (ha : p.eval a = 0) (hb : p.eval b = 0) (hda : (derivative p).eval a ≠ 0)
    (hdb : (derivative p).eval b ≠ 0) (hno : ∀ y ∈ Set.Ioo a b, p.eval y ≠ 0) :
    (derivative p).eval a * (derivative p).eval b < 0 := by
  obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  obtain ⟨q, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr <| (mul_eq_zero.mp (by
    have h := congrArg (·.eval b) hq₁
    simpa [hb] using h.symm)).resolve_left (sub_ne_zero.mpr hab.ne')
  subst hq₂
  have hda' : (derivative ((X - C a) * ((X - C b) * q))).eval a = (a - b) * q.eval a := by simp
  have hdb' : (derivative ((X - C a) * ((X - C b) * q))).eval b = (b - a) * q.eval b := by simp
  rw [hq₁, hda', hdb']
  have hq_pos : 0 < q.eval a * q.eval b := by
    by_contra! hle
    obtain ⟨c, hcI, hc0⟩ := Cslib.ForMathlib.Polynomial.exists_root_Ioo_of_mul_neg hab
      (lt_of_le_of_ne hle (mul_ne_zero (fun h => hda (by rw [hq₁, hda', h, mul_zero]))
        (fun h => hdb (by rw [hq₁, hdb', h, mul_zero]))))
    exact hno c hcI (by simp [hq₁, hc0])
  rw [show (a - b) * q.eval a * ((b - a) * q.eval b) = -(b - a) ^ 2 * (q.eval a * q.eval b) by
    ring]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos (sub_pos.mpr hab))) hq_pos

/-- Strict interlacing of consecutive Gegenbauer polynomial roots for `0 < lam`:
`r_i^{(n+1)} < r_i^{(n)} < r_{i+1}^{(n+1)}` for every `i : Fin n`. -/
theorem gegenbauerRoot_interlace {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (i : Fin n) :
    gegenbauerRoot lam (n + 1) i.castSucc < gegenbauerRoot lam n i ∧
      gegenbauerRoot lam n i < gegenbauerRoot lam (n + 1) i.succ := by
  let r : Fin (n + 1) → ℝ := gegenbauerRoot lam (n + 1)
  have hr_mono : StrictMono r := strictMono_gegenbauerRoot hlam (n + 1)
  have hex : ∀ j : Fin n, ∃ s ∈ Set.Ioo (r j.castSucc) (r j.succ),
      (gegenbauer lam n).eval s = 0 := by
    intro j
    have hab : r j.castSucc < r j.succ := hr_mono Fin.castSucc_lt_succ
    have hno : ∀ y ∈ Set.Ioo (r j.castSucc) (r j.succ),
        (gegenbauer lam (n + 1)).eval y ≠ 0 := by
      intro y hy hy0
      have hyr : y ∈ Set.range r := by
        rw [range_gegenbauerRoot hlam (n + 1), Finset.mem_coe, Multiset.mem_toFinset,
          roots_monicGegenbauer hlam (n + 1)]
        exact (mem_roots (gegenbauer_ne_zero (ascPochhammer_pos (n + 1) lam hlam).ne')).mpr hy0
      obtain ⟨k, rfl⟩ := hyr
      have h1 : j.castSucc < k := hr_mono.lt_iff_lt.mp hy.1
      have h2 : k < j.succ := hr_mono.lt_iff_lt.mp hy.2
      fin_index
    have ha0 := eval_gegenbauer_gegenbauerRoot hlam j.castSucc
    have hb0 := eval_gegenbauer_gegenbauerRoot hlam j.succ
    have hpa := deriv_mul_pred_pos_of_eval_eq_zero hlam n ha0
    have hpb := deriv_mul_pred_pos_of_eval_eq_zero hlam n hb0
    have hd_neg := deriv_mul_lt_zero_of_no_root_Ioo hab ha0 hb0
      (left_ne_zero_of_mul hpa.ne') (left_ne_zero_of_mul hpb.ne') hno
    have hprod_neg : (gegenbauer lam n).eval (r j.castSucc) *
        (gegenbauer lam n).eval (r j.succ) < 0 := by
      by_contra! hnn
      have hpos : 0 < ((derivative (gegenbauer lam (n + 1))).eval (r j.castSucc) *
            (derivative (gegenbauer lam (n + 1))).eval (r j.succ)) *
          ((gegenbauer lam n).eval (r j.castSucc) * (gegenbauer lam n).eval (r j.succ)) := by
        nlinarith
      linarith [mul_nonpos_of_nonpos_of_nonneg hd_neg.le hnn]
    exact Cslib.ForMathlib.Polynomial.exists_root_Ioo_of_mul_neg hab hprod_neg
  choose s hsI hs0 using hex
  have hs_mono : StrictMono s := fun j₁ j₂ hj =>
    (hsI j₁).2.trans_le ((hr_mono.monotone (by simp [Fin.le_def]; omega)).trans (hsI j₂).1.le)
  have hs_mem : ∀ j : Fin n, s j ∈ (monicGegenbauer lam n).roots.toFinset := fun j => by
    rw [Multiset.mem_toFinset, roots_monicGegenbauer hlam n]
    exact (mem_roots (gegenbauer_ne_zero (ascPochhammer_pos n lam hlam).ne')).mpr (hs0 j)
  have hs_eq : s = gegenbauerRoot lam n :=
    (Finset.orderEmbOfFin_unique (card_toFinset_monicGegenbauer hlam n) hs_mem hs_mono).trans
      (Finset.orderEmbOfFin_unique (card_toFinset_monicGegenbauer hlam n)
        (fun j => Multiset.mem_toFinset.mpr (gegenbauerRoot_mem_roots hlam j))
        (strictMono_gegenbauerRoot hlam n)).symm
  simpa [hs_eq] using hsI i

end Interlacing

section Quadrature

/-- Christoffel–Darboux weight at node `r`:
`(∑ k ∈ range n, (k ! * (k + λ) / (2 λ)_k) * (C_k^{(λ)}(r))^2)⁻¹`. -/
noncomputable def christoffelWeight (lam : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  (∑ k ∈ range n,
    ((k.factorial : ℝ) * ((k : ℝ) + lam) / (ascPochhammer ℝ k).eval (2 * lam)) *
      ((gegenbauer lam k).eval r) ^ 2)⁻¹

/-- Unfolding specification for `christoffelWeight`. -/
theorem christoffelWeight_def (lam : ℝ) (n : ℕ) (r : ℝ) :
    christoffelWeight lam n r =
      (∑ k ∈ range n,
        ((k.factorial : ℝ) * ((k : ℝ) + lam) / (ascPochhammer ℝ k).eval (2 * lam)) *
          ((gegenbauer lam k).eval r) ^ 2)⁻¹ := by
  conv_lhs => unfold christoffelWeight

private theorem christoffelCoeff_pos {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    0 < (k.factorial : ℝ) * ((k : ℝ) + lam) / (ascPochhammer ℝ k).eval (2 * lam) := by
  have hp := ascPochhammer_pos k (2 * lam) (by positivity)
  positivity

/-- Positivity of `christoffelWeight lam n r` for `0 < lam` and `1 ≤ n`. -/
theorem christoffelWeight_pos {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    0 < christoffelWeight lam n r := by
  rw [christoffelWeight, inv_pos]
  have hnn : ∀ k ∈ range n,
      0 ≤ ((k.factorial : ℝ) * ((k : ℝ) + lam) / (ascPochhammer ℝ k).eval (2 * lam)) *
        ((gegenbauer lam k).eval r) ^ 2 :=
    fun k _ => mul_nonneg (christoffelCoeff_pos hlam k).le (sq_nonneg _)
  have h0 := single_le_sum hnn (mem_range.mpr hn)
  simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add, one_mul,
    ascPochhammer_zero, eval_one, div_one, gegenbauer_zero, one_pow, mul_one] at h0
  linarith

/-- Confluent Christoffel–Darboux expression for `christoffelWeight lam (n + 1) r` at a root `r`
of `gegenbauer lam (n + 1)`. -/
theorem christoffelWeight_eq_inv_deriv_mul {lam : ℝ} (hlam : 0 < lam) (n : ℕ) {r : ℝ}
    (hr : (gegenbauer lam (n + 1)).eval r = 0) :
    christoffelWeight lam (n + 1) r =
      2 * (ascPochhammer ℝ n).eval (2 * lam) /
        (((n + 1).factorial : ℝ) * (derivative (gegenbauer lam (n + 1))).eval r *
          (gegenbauer lam n).eval r) := by
  have hp : (ascPochhammer ℝ n).eval (2 * lam) ≠ 0 :=
    (ascPochhammer_pos n (2 * lam) (by positivity)).ne'
  have hcd := christoffel_darboux_confluent (R := ℝ) hp r
  rw [hr, mul_zero, sub_zero] at hcd
  set S := ∑ k ∈ range (n + 1),
    ((k.factorial : ℝ) * ((k : ℝ) + lam) / (ascPochhammer ℝ k).eval (2 * lam)) *
      ((gegenbauer lam k).eval r) ^ 2
  change S⁻¹ = _
  rw [← inv_div _ (2 * (ascPochhammer ℝ n).eval (2 * lam))]
  congr 1
  have h2 : ((n + 1).factorial : ℝ) / (ascPochhammer ℝ n).eval (2 * lam) *
        ((derivative (gegenbauer lam (n + 1))).eval r * (gegenbauer lam n).eval r) =
      2 * (((n + 1).factorial : ℝ) * (derivative (gegenbauer lam (n + 1))).eval r *
        (gegenbauer lam n).eval r / (2 * (ascPochhammer ℝ n).eval (2 * lam))) := by
    field_simp [hp]
  linarith

/-- **Discrete orthogonality at the roots of `monicGegenbauer lam n`**: for `0 < lam` and
`j, k < n`, `∑ r ∈ (monicGegenbauer lam n).roots.toFinset, christoffelWeight lam n r * ...`
equals `(2 λ)_j / (j ! * (j + λ))` if `j = k` and `0` otherwise. -/
theorem sum_christoffelWeight_mul_gegenbauer {lam : ℝ} (hlam : 0 < lam) {n j k : ℕ}
    (hj : j < n) (hk : k < n) :
    ∑ r ∈ (monicGegenbauer lam n).roots.toFinset,
        christoffelWeight lam n r * (gegenbauer lam j).eval r * (gegenbauer lam k).eval r =
      if j = k then
        (ascPochhammer ℝ j).eval (2 * lam) / ((j.factorial : ℝ) * ((j : ℝ) + lam))
      else 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let c : ℕ → ℝ := fun m => (m.factorial : ℝ) * ((m : ℝ) + lam) / (ascPochhammer ℝ m).eval (2 * lam)
  let r : Fin (t + 1) → ℝ := gegenbauerRoot lam (t + 1)
  let w : Fin (t + 1) → ℝ := fun i => √(christoffelWeight lam (t + 1) (r i))
  let s : ℕ → ℝ := fun m => √(c m)
  let V : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ := fun i m =>
    w i * s m.val * (gegenbauer lam m.val).eval (r i)
  have hVVt : V * Matrix.transpose V = 1 := by
    ext i₁ i₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply]
    have hsum : (∑ m : Fin (t + 1), V i₁ m * V i₂ m) = w i₁ * w i₂ * ∑ m ∈ range (t + 1),
        c m * (gegenbauer lam m).eval (r i₁) * (gegenbauer lam m).eval (r i₂) := by
      rw [← Fin.sum_univ_eq_sum_range (fun m => c m * (gegenbauer lam m).eval (r i₁) *
        (gegenbauer lam m).eval (r i₂)), mul_sum]
      refine Fintype.sum_congr _ _ fun m => ?_
      dsimp only [V]
      linear_combination (gegenbauer lam m.val).eval (r i₁) * (gegenbauer lam m.val).eval (r i₂) *
        w i₁ * w i₂ * Real.mul_self_sqrt (christoffelCoeff_pos hlam m.val).le
    rw [hsum]
    split_ifs with heq
    · subst heq
      have hwpos := christoffelWeight_pos hlam (Nat.succ_pos t) (r i₁)
      have hsq : ∑ m ∈ range (t + 1), c m * (gegenbauer lam m).eval (r i₁) *
          (gegenbauer lam m).eval (r i₁) = (christoffelWeight lam (t + 1) (r i₁))⁻¹ := by
        rw [christoffelWeight, inv_inv]
        exact sum_congr rfl fun _ _ => by ring
      rw [hsq, show w i₁ * w i₁ = _ from Real.mul_self_sqrt hwpos.le, mul_inv_cancel₀ hwpos.ne']
    · have hcd := christoffel_darboux (R := ℝ)
        (ascPochhammer_pos t (2 * lam) (by positivity)).ne' (r i₁) (r i₂)
      rw [eval_gegenbauer_gegenbauerRoot hlam i₁, eval_gegenbauer_gegenbauerRoot hlam i₂] at hcd
      simp only [mul_zero, zero_mul, sub_zero] at hcd
      rw [eq_zero_of_ne_zero_of_mul_left_eq_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr
        ((strictMono_gegenbauerRoot hlam (t + 1)).injective.ne heq))) hcd, mul_zero]
  have hent := congrArg (fun M : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ => M ⟨j, hj⟩ ⟨k, hk⟩)
    (_root_.mul_eq_one_comm.mp hVVt)
  rw [Matrix.mul_apply, Matrix.one_apply] at hent
  have hnorm : (∑ i : Fin (t + 1), Matrix.transpose V ⟨j, hj⟩ i * V i ⟨k, hk⟩) = s j * s k *
      ∑ x ∈ (monicGegenbauer lam (t + 1)).roots.toFinset, christoffelWeight lam (t + 1) x *
        (gegenbauer lam j).eval x * (gegenbauer lam k).eval x := by
    have hfinset : (monicGegenbauer lam (t + 1)).roots.toFinset = Finset.univ.image r :=
      Finset.coe_injective (by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ,
        ← range_gegenbauerRoot hlam (t + 1)])
    rw [hfinset, Finset.sum_image fun _ _ _ _ h => (strictMono_gegenbauerRoot hlam _).injective h,
      mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.transpose_apply]
    dsimp only [V]
    linear_combination s j * s k * (gegenbauer lam j).eval (r i) * (gegenbauer lam k).eval (r i) *
      Real.mul_self_sqrt (christoffelWeight_pos hlam (Nat.succ_pos t) (r i)).le
  rw [hnorm] at hent
  split_ifs with hjk
  · subst hjk
    simp only [↓reduceIte, show s j * s j = c j from
      Real.mul_self_sqrt (christoffelCoeff_pos hlam j).le] at hent
    rw [eq_inv_of_mul_eq_one_right hent, inv_div]
  · simp only [Fin.mk.injEq, hjk, ↓reduceIte] at hent
    exact (mul_eq_zero.mp hent).resolve_left (mul_ne_zero
      (Real.sqrt_pos.mpr (christoffelCoeff_pos hlam j)).ne'
      (Real.sqrt_pos.mpr (christoffelCoeff_pos hlam k)).ne')

/-- The Christoffel weights sum to `lam⁻¹` for `0 < lam` and `1 ≤ n`. -/
theorem sum_christoffelWeight {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    ∑ r ∈ (monicGegenbauer lam n).roots.toFinset, christoffelWeight lam n r = lam⁻¹ := by
  have h := sum_christoffelWeight_mul_gegenbauer hlam (j := 0) (k := 0) hn hn
  simpa using h

end Quadrature

section LargestRoot

/-- The maximal real root of `monicGegenbauer lam n`, defined via
`Cslib.InterlacingFamilies.maxRoot (monicGegenbauer lam n)`. It returns `0` when
`(monicGegenbauer lam n).roots = 0` (in particular at `n = 0` or `monicGegenbauer lam n = 0`,
such as `λ = 0` with `n ≥ 1`), and at parameters outside `0 < λ` with real roots (such as
`λ = -1 / 2, n = 2`) it returns the largest real root (`1`). -/
noncomputable def largestRoot (lam : ℝ) (n : ℕ) : ℝ :=
  Cslib.InterlacingFamilies.maxRoot (monicGegenbauer lam n)

/-- Unfolding lemma expressing `largestRoot` via `Cslib.InterlacingFamilies.maxRoot`. -/
theorem largestRoot_def (lam : ℝ) (n : ℕ) :
    largestRoot lam n = Cslib.InterlacingFamilies.maxRoot (monicGegenbauer lam n) := by
  conv_lhs => unfold largestRoot

/-- `largestRoot lam 0 = 0`. -/
@[simp]
theorem largestRoot_zero (lam : ℝ) : largestRoot lam 0 = 0 := by
  simp [largestRoot, Cslib.InterlacingFamilies.maxRoot, Cslib.InterlacingFamilies.orderedRoots]

/-- `largestRoot lam 1 = 0`. -/
@[simp]
theorem largestRoot_one (lam : ℝ) : largestRoot lam 1 = 0 := by
  by_cases hlam : lam = 0
  · subst hlam
    simp [largestRoot, Cslib.InterlacingFamilies.maxRoot,
      Cslib.InterlacingFamilies.orderedRoots, monicGegenbauer_def]
  · simp [largestRoot, Cslib.InterlacingFamilies.maxRoot,
      Cslib.InterlacingFamilies.orderedRoots, monicGegenbauer_one hlam]

/-- For `0 < lam`, `largestRoot lam (k + 1)` equals the last ordered root
`gegenbauerRoot lam (k + 1) (Fin.last k)`. -/
theorem largestRoot_eq_gegenbauerRoot_last {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    largestRoot lam (k + 1) = gegenbauerRoot lam (k + 1) (Fin.last k) := by
  have hp := isRealRooted_monicGegenbauer hlam (k + 1)
  have hdeg : (monicGegenbauer lam (k + 1)).natDegree = k + 1 :=
    natDegree_monicGegenbauer (ascPochhammer_pos (k + 1) lam hlam).ne'
  have hext := Cslib.InterlacingFamilies.mem_roots_minRoot_and_maxRoot hp
    (by rw [hdeg]; exact Nat.succ_pos k)
  rw [largestRoot_def, gegenbauerRoot_def, hext.2.2.2, hdeg]
  rfl

/-- For `0 < lam` and `1 ≤ n`, `largestRoot lam n` is a root of `monicGegenbauer lam n`. -/
theorem largestRoot_mem_roots {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    largestRoot lam n ∈ (monicGegenbauer lam n).roots := by
  have hp := isRealRooted_monicGegenbauer hlam n
  have hdeg : (monicGegenbauer lam n).natDegree = n :=
    natDegree_monicGegenbauer (ascPochhammer_pos n lam hlam).ne'
  rw [largestRoot_def]
  exact (Cslib.InterlacingFamilies.mem_roots_minRoot_and_maxRoot hp
    (by rw [hdeg]; exact hn)).2.1

/-- For `0 < lam` and `1 ≤ n`, `(monicGegenbauer lam n).eval (largestRoot lam n) = 0`. -/
theorem eval_largestRoot_eq_zero {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    (monicGegenbauer lam n).eval (largestRoot lam n) = 0 :=
  (mem_roots (monic_monicGegenbauer (ascPochhammer_pos n lam hlam).ne').ne_zero).mp
    (largestRoot_mem_roots hlam hn)

/-- Every real root of `monicGegenbauer lam n` (`0 < lam`) is at most `largestRoot lam n`. -/
theorem le_largestRoot {lam : ℝ} (hlam : 0 < lam) {n : ℕ} {r : ℝ}
    (hr : (monicGegenbauer lam n).eval r = 0) : r ≤ largestRoot lam n := by
  have hmem : r ∈ (monicGegenbauer lam n).roots :=
    (mem_roots (monic_monicGegenbauer (ascPochhammer_pos n lam hlam).ne').ne_zero).mpr hr
  rw [largestRoot_def]
  exact (Cslib.InterlacingFamilies.minRoot_le_and_le_maxRoot hmem).2

/-- For all `lam : ℝ` and `n : ℕ`, `0 ≤ largestRoot lam n`. -/
theorem largestRoot_nonneg (lam : ℝ) (n : ℕ) : 0 ≤ largestRoot lam n := by
  by_cases h0 : (monicGegenbauer lam n).roots = 0
  · simp [largestRoot_def, Cslib.InterlacingFamilies.maxRoot,
      Cslib.InterlacingFamilies.orderedRoots, h0]
  · have hc : ((n.factorial : ℝ) / (2 ^ n * (ascPochhammer ℝ n).eval lam)) ≠ 0 := by
      intro hc0
      exact h0 (by rw [monicGegenbauer_def, hc0, map_zero, zero_mul, Polynomial.roots_zero])
    have hroots : (monicGegenbauer lam n).roots = (gegenbauer lam n).roots := by
      rw [monicGegenbauer_def, Polynomial.roots_C_mul _ hc]
    have hne : Cslib.InterlacingFamilies.orderedRoots (monicGegenbauer lam n) ≠ [] := fun hnil =>
      h0 (by simpa [Cslib.InterlacingFamilies.orderedRoots] using congrArg Multiset.ofList hnil)
    have hmem : largestRoot lam n ∈ (monicGegenbauer lam n).roots := by
      rw [largestRoot_def, Cslib.InterlacingFamilies.maxRoot, List.getLastD_eq_getLast?,
        List.getLast?_eq_some_getLast hne, Option.getD_some]
      exact (Multiset.mem_sort (r := (· ≤ ·))).mp (List.getLast_mem hne)
    have hneg : -largestRoot lam n ∈ (monicGegenbauer lam n).roots := by
      rw [hroots, neg_mem_roots_gegenbauer_iff, ← hroots]
      exact hmem
    have hle := (Cslib.InterlacingFamilies.minRoot_le_and_le_maxRoot hneg).2
    rw [← largestRoot_def] at hle
    linarith

/-- For `0 < lam` and all `n : ℕ`, `largestRoot lam n < 1`. -/
theorem largestRoot_lt_one {lam : ℝ} (hlam : 0 < lam) (n : ℕ) : largestRoot lam n < 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (mem_Ioo_of_mem_roots_monicGegenbauer hlam (largestRoot_mem_roots hlam hn)).2

/-- For `0 < lam`, `largestRoot lam` is strictly monotone on `Set.Ici 1` (`1 ≤ n`). -/
theorem largestRoot_strictMono {lam : ℝ} (hlam : 0 < lam) :
    StrictMonoOn (largestRoot lam) (Set.Ici 1) := by
  refine strictMonoOn_of_lt_add_one Set.ordConnected_Ici fun n _ hn _ => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Set.mem_Ici.mp hn))
  rw [largestRoot_eq_gegenbauerRoot_last hlam k, largestRoot_eq_gegenbauerRoot_last hlam (k + 1)]
  simpa [show (Fin.last k).succ = Fin.last (k + 1) from Fin.ext rfl] using
    (gegenbauerRoot_interlace hlam (k + 1) (Fin.last k)).2

end LargestRoot

-- Boundary checks: `λ = 1` Chebyshev `U_2` (`± 1 / 2`, `christoffelWeight = 1 / 2`).
private example : largestRoot 1 2 = 1 / 2 := by
  have h2 (x : ℝ) : (monicGegenbauer (1 : ℝ) 2).eval x = x ^ 2 - 1 / 4 := by
    rw [monicGegenbauer_def, gegenbauer_two]
    norm_num [eval_mul, eval_C, eval_sub, eval_one, eval_pow, eval_X, eval_ofNat,
      Nat.factorial_two, ascPochhammer_succ_eval, ascPochhammer_one]
    ring
  have hev : (monicGegenbauer (1 : ℝ) 2).eval (1 / 2) = 0 := by
    rw [h2]; norm_num
  refine le_antisymm ?_ (le_largestRoot one_pos hev)
  have hr := eval_largestRoot_eq_zero one_pos (by decide : 1 ≤ 2)
  rw [h2] at hr
  nlinarith [largestRoot_nonneg 1 2]

private example : christoffelWeight 1 2 (1 / 2) = 1 / 2 := by
  simp only [christoffelWeight_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_zero, Nat.cast_one, one_mul,
    ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X, div_one, gegenbauer_zero,
    gegenbauer_one, eval_mul, eval_C, mul_one]
  norm_num

-- Boundary checks outside `0 < λ`: `λ = -1 / 2, n = 2` (`X ^ 2 - 1` -> `-1, 1`), `λ = 0, n = 2`.
private example :
    gegenbauerRoot (-1 / 2) 2 0 = -1 ∧
      gegenbauerRoot (-1 / 2) 2 1 = 1 ∧
      largestRoot (-1 / 2) 2 = 1 ∧
      gegenbauerRoot 0 2 0 = 0 := by
  have hpoly : monicGegenbauer (-1 / 2 : ℝ) 2 = (X - C (1 : ℝ)) * (X - C (-1 : ℝ)) := by
    rw [monicGegenbauer_def, gegenbauer_two]
    have hc1 : ((2 : ℕ).factorial : ℝ) / (2 ^ 2 * (ascPochhammer ℝ 2).eval (-1 / 2)) = -2 := by
      rw [Nat.factorial_two, ascPochhammer_succ_eval, ascPochhammer_one, eval_X]
      norm_num
    have hc2 : (2 : ℝ) * (-1 / 2) * (-1 / 2 + 1) = -1 / 2 := by norm_num
    have h12 : C (-2 : ℝ) * C (-1 / 2 : ℝ) = 1 := by rw [← C_mul]; norm_num
    rw [hc1, hc2, mul_sub, ← mul_assoc, h12, one_mul]
    simp only [C_1, C_neg]
    ring
  have hroots : (monicGegenbauer (-1 / 2 : ℝ) 2).roots = {1, -1} := by
    rw [hpoly, roots_mul (mul_ne_zero (X_sub_C_ne_zero 1) (X_sub_C_ne_zero (-1))),
      roots_X_sub_C, roots_X_sub_C]
    rfl
  have hperm :
      (Cslib.InterlacingFamilies.orderedRoots (monicGegenbauer (-1 / 2 : ℝ) 2)).Perm [-1, 1] := by
    rw [← Multiset.coe_eq_coe, Cslib.InterlacingFamilies.orderedRoots, Multiset.sort_eq, hroots]
    exact Multiset.cons_swap (1 : ℝ) (-1) 0
  have hsort :
      Cslib.InterlacingFamilies.orderedRoots (monicGegenbauer (-1 / 2 : ℝ) 2) = [-1, 1] :=
    hperm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) (Multiset.pairwise_sort _ _)
      (by simp [List.pairwise_cons])
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [gegenbauerRoot_def, Cslib.InterlacingFamilies.orderedRoot, hsort]
  · simp [gegenbauerRoot_def, Cslib.InterlacingFamilies.orderedRoot, hsort]
  · simp [largestRoot_def, Cslib.InterlacingFamilies.maxRoot, hsort]
  · simp [gegenbauerRoot_def, Cslib.InterlacingFamilies.orderedRoot,
      Cslib.InterlacingFamilies.orderedRoots, monicGegenbauer_def]

end Cslib.ForMathlib.Polynomial.Gegenbauer
