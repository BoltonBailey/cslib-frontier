/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/SpecialFunctions/Trigonometric/Chebyshev/`)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Order.Interval.Set.Defs

import CslibFrontier.Foundations.Algebra.Polynomial.RealRootSign
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-!
# Higher-order Markov brothers' and Duffin–Schaeffer inequalities

A real polynomial `p` of degree at most `d` bounded by `M` on `[-1, 1]` satisfies
`|p^{(k)}(x)| ≤ T_d^{(k)}(1) * M` on `[-1, 1]` for every `k : ℕ`, where `T_d` is the `d`-th
Chebyshev polynomial of the first kind (V. A. Markov; [Shadrin2004], Section 1.1, (1.1); see
also [BorweinErdelyi1995], Section 5.2). For `1 ≤ k`, the stronger refinement of Duffin and
Schaeffer ([Shadrin2004], Section 5.3, Theorem 5.18; see also [DuffinSchaeffer1941]) requires
`|p| ≤ M` only at the `d + 1` Chebyshev extrema `cos (i * π / d)` (`0 ≤ i ≤ d`); this
formalizes the uniform real-interval bound on `[-1, 1]` (Theorem 5.18 of [Shadrin2004] also
records the intermediate pointwise majorant proved internally below, and Section 5.1, Theorem 5.3
notes the complex-strip extension of [DuffinSchaeffer1941]).

We follow Shadrin's real-algebraic proof ([Shadrin2004], Section 5.3, preprint pp. 49–53):

1. **Markov's root-interlacing lemma** ([Shadrin2004], Lemma 5.11): if two degree-`m` real
   polynomials with positive leading coefficients have simple real roots that weakly interlace
   with at least one strict inequality, then their derivatives have strictly interlacing simple
   roots, and the same holds for all `k`-th derivatives with `1 ≤ k < m`.
2. **Chebyshev intervals** ([Shadrin2004], Lemma 5.13 and Proposition 5.14): for the nodal
   polynomials `ω_i(X) = ∏_{j ≠ i} (X - τ_j)` of the Chebyshev extrema `τ_0 < ⋯ < τ_d`, each
   `ω_i` weakly interlaces between `ω_d` and `ω_0`. The roots `ξ_j < η_j` of `ω_d^{(k)}` and
   `ω_0^{(k)}` divide `[-1, 1]` into Chebyshev intervals `[η_{j-1}, ξ_j]` (where all `ω_i^{(k)}`
   share a common sign, giving `|p^{(k)}(x)| ≤ |T_d^{(k)}(x)|` from Lagrange interpolation) and
   Zolotarev intervals `(ξ_j, η_j)`.
3. **Zolotarev intervals and the Shadrin majorant** ([Shadrin2004], Theorem 5.15 and Lemma 5.17):
   the degree-`(d - k + 1)` polynomial `r(X) = k⁻¹ (X² - 1) T_d^{(k+1)}(X) + X T_d^{(k)}(X)`
   equals `-T_d^{(k)}` at every left Chebyshev-interval endpoint `η_{j-1}` and `+T_d^{(k)}` at
   every right endpoint `ξ_j`. Thus `r - λ p^{(k)}` (`|λ| < 1`) has all `d - k + 1` of its roots
   inside the open Chebyshev intervals and cannot vanish on `(ξ_j, η_j)`, yielding
   `|p^{(k)}(x)| ≤ |r(x)|`. Expanding `T_d^{(k-1)}` with nonnegative coefficients in the Chebyshev
   basis (`Polynomial.Chebyshev.T_iterate_derivative_mem_span_T`) and applying the Chebyshev
   differential equation bounds `|r(x)| ≤ T_d^{(k)}(1)` on `[-1, 1]`.

## Main results

* `Cslib.ForMathlib.Polynomial.abs_eval_iterate_derivative_le_of_forall_node`: **the
  Markov–Duffin–Schaeffer inequality** (`1 ≤ k`, assuming `|p(Chebyshev.node d i)| ≤ M` for
  `i ≤ d`).
* `Cslib.ForMathlib.Polynomial.abs_eval_iterate_derivative_le`: **V. A. Markov's inequality for
  higher derivatives** (all `k : ℕ`, assuming `|p| ≤ M` on `[-1, 1]`).

## References

* [P. Borwein, T. Erdélyi, *Polynomials and Polynomial Inequalities*][BorweinErdelyi1995],
  Section 5.2.
* [R. J. Duffin, A. C. Schaeffer, *A Refinement of an Inequality of the Brothers
  Markoff*][DuffinSchaeffer1941].
* [A. Shadrin, *Twelve Proofs of the Markov Inequality*][Shadrin2004], Section 1.1 `(1.1)`,
  Section 5.1 (Theorem 5.3), and Section 5.3 (preprint pp. 49–53: Lemma 5.11, Lemma 5.13,
  Proposition 5.14, Theorem 5.15, Lemma 5.17 `(5.14)`, Theorem 5.18).
-/

public section

open Polynomial

namespace Cslib.ForMathlib.Polynomial

open Finset Real

/-! ### Simple real roots and Markov's interlacing lemma -/

/-- `g` has degree `m`, positive leading coefficient, and `m` strictly increasing roots `a`. -/
private structure HasSimpleRoots (g : ℝ[X]) (m : ℕ) (a : Fin m → ℝ) : Prop where
  natDegree_eq : g.natDegree = m
  leadingCoeff_pos : 0 < g.leadingCoeff
  strictMono : StrictMono a
  eval_eq_zero : ∀ i, g.eval (a i) = 0

private theorem HasSimpleRoots.ne_zero {g : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hg : HasSimpleRoots g m a) : g ≠ 0 :=
  leadingCoeff_ne_zero.mp hg.leadingCoeff_pos.ne'

private theorem HasSimpleRoots.eq_C_leadingCoeff_mul_prod {g : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hg : HasSimpleRoots g m a) :
    g = C g.leadingCoeff * ∏ i : Fin m, (X - C (a i)) := by
  classical
  have hcard : #(univ.image a) = m := by
    rw [card_image_of_injective _ hg.strictMono.injective, card_univ, Fintype.card_fin]
  have hroots : g.roots = (univ.image a).val :=
    roots_eq_of_natDegree_le_card_of_ne_zero (fun t ht ↦ by
      obtain ⟨i, -, rfl⟩ := mem_image.mp ht
      exact hg.eval_eq_zero i) (hg.natDegree_eq.le.trans_eq hcard.symm) hg.ne_zero
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (by rw [hroots, card_val, hcard, hg.natDegree_eq] : g.roots.card = g.natDegree)]
  rw [hroots, ← Finset.prod_eq_multiset_prod,
    Finset.prod_image fun _ _ _ _ h ↦ hg.strictMono.injective h]

private theorem HasSimpleRoots.roots_unique {g : ℝ[X]} {m : ℕ} {a b : Fin m → ℝ}
    (ha : HasSimpleRoots g m a) (hb : HasSimpleRoots g m b) : a = b := by
  classical
  have hs : #(univ.image a) = m := by
    rw [card_image_of_injective _ ha.strictMono.injective, card_univ, Fintype.card_fin]
  have hb_mem (i : Fin m) : b i ∈ univ.image a := by
    have h0 := hb.eval_eq_zero i
    rw [ha.eq_C_leadingCoeff_mul_prod, eval_mul, eval_C, eval_prod] at h0
    obtain ⟨j, -, hj⟩ :=
      Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left ha.leadingCoeff_pos.ne')
    exact mem_image.mpr ⟨j, mem_univ j, (sub_eq_zero.mp (by simpa using hj)).symm⟩
  exact (Finset.orderEmbOfFin_unique hs
      (fun i ↦ mem_image_of_mem a (mem_univ i)) ha.strictMono).trans
    (Finset.orderEmbOfFin_unique hs hb_mem hb.strictMono).symm

private theorem HasSimpleRoots.congr {g g' : ℝ[X]} {m m' : ℕ} {a : Fin m → ℝ}
    (hg : HasSimpleRoots g m a) (hgg : g = g') (hmm : m = m') :
    HasSimpleRoots g' m' (a ∘ Fin.cast hmm.symm) := by
  subst hgg hmm
  exact hg

private theorem HasSimpleRoots.eval_sign_nonneg {g : ℝ[X]} {r : ℕ} {a : Fin r → ℝ}
    (hg : HasSimpleRoots g r a) {t : ℝ} {m : ℕ}
    (hlo : ∀ i : Fin r, i.val < m → a i ≤ t) (hhi : ∀ i : Fin r, m ≤ i.val → t ≤ a i) :
    0 ≤ (-1 : ℝ) ^ (r - m) * g.eval t := by
  rw [hg.eq_C_leadingCoeff_mul_prod, eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  rw [mul_left_comm, neg_one_pow_mul_prod_sub a t m]
  exact mul_nonneg hg.leadingCoeff_pos.le (mul_nonneg
    (Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hlo i (mem_filter.mp hi).2))
    (Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hhi i (mem_filter.mp hi).2)))

private theorem HasSimpleRoots.eval_sign_pos {g : ℝ[X]} {r : ℕ} {a : Fin r → ℝ}
    (hg : HasSimpleRoots g r a) {t : ℝ} {m : ℕ}
    (hlo : ∀ i : Fin r, i.val < m → a i < t) (hhi : ∀ i : Fin r, m ≤ i.val → t < a i) :
    0 < (-1 : ℝ) ^ (r - m) * g.eval t := by
  rw [hg.eq_C_leadingCoeff_mul_prod, eval_mul, eval_C, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  rw [mul_left_comm, neg_one_pow_mul_prod_sub a t m]
  exact mul_pos hg.leadingCoeff_pos (mul_pos
    (Finset.prod_pos fun i hi ↦ sub_pos.mpr (hlo i (mem_filter.mp hi).2))
    (Finset.prod_pos fun i hi ↦ sub_pos.mpr (hhi i (mem_filter.mp hi).2)))

/-- Sign of `g'(a i)` at the `i`-th simple root `a i` of `g`. -/
private theorem HasSimpleRoots.deriv_at_root_sign_pos {g : ℝ[X]} {r : ℕ} {a : Fin r → ℝ}
    (hg : HasSimpleRoots g r a) (i : Fin r) :
    0 < (-1 : ℝ) ^ (r - 1 - i.val) * (derivative g).eval (a i) := by
  cases r with
  | zero => exact i.elim0
  | succ r' =>
    have hderiv : (derivative g).eval (a i) =
        g.leadingCoeff * ∏ j ∈ (univ : Finset (Fin (r' + 1))).erase i, (a i - a j) := by
      conv_lhs =>
        rw [show g = C g.leadingCoeff * Lagrange.nodal univ a by
          simpa [Lagrange.nodal] using hg.eq_C_leadingCoeff_mul_prod]
      rw [derivative_C_mul, eval_mul, eval_C,
        Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i), Lagrange.eval_nodal]
    rw [hderiv, mul_left_comm, show r' + 1 - 1 - i.val = r' - i.val by omega]
    exact mul_pos hg.leadingCoeff_pos (prod_erase_sub_sign_pos hg.strictMono i)

/-- Logarithmic derivative of a real-rooted polynomial away from its roots. -/
private theorem HasSimpleRoots.eval_derivative_div_eval {g : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hg : HasSimpleRoots g m a) {t : ℝ} (ht : ∀ i, t ≠ a i) :
    (derivative g).eval t / g.eval t = ∑ i : Fin m, (t - a i)⁻¹ := by
  have hnodal : g = C g.leadingCoeff * Lagrange.nodal univ a := by
    simpa [Lagrange.nodal] using hg.eq_C_leadingCoeff_mul_prod
  rw [hnodal, derivative_C_mul, Lagrange.derivative_nodal, eval_mul, eval_C, eval_mul, eval_C,
    mul_div_mul_left _ _ hg.leadingCoeff_pos.ne', eval_finsetSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Lagrange.eval_nodal, Lagrange.eval_nodal,
    ← Finset.mul_prod_erase univ (fun j ↦ t - a j) (mem_univ i)]
  have hne : t - a i ≠ 0 := sub_ne_zero.mpr (ht i)
  have hprod_ne : (∏ j ∈ univ.erase i, (t - a j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (ht j)
  field_simp [hne, hprod_ne]

/-- If `(-1)^(n+1) * p(x) > 0` and `(-1)^n * p(y) > 0` with `x < y`, then `p` vanishes in
`(x, y)`. -/
private theorem exists_root_Ioo_of_alternating_sign {p : ℝ[X]} {x y : ℝ} (hxy : x < y) {n : ℕ}
    (hx : 0 < (-1 : ℝ) ^ (n + 1) * p.eval x) (hy : 0 < (-1 : ℝ) ^ n * p.eval y) :
    ∃ c ∈ Set.Ioo x y, p.eval c = 0 := by
  refine Cslib.ForMathlib.Polynomial.exists_root_Ioo_of_mul_neg hxy ?_
  have hprod := mul_pos hx hy
  have hsgn : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n = -1 := by
    rw [← pow_add, show n + 1 + n = 2 * n + 1 by omega, pow_succ, pow_mul]
    norm_num
  nlinarith

/-- Rolle's theorem for `HasSimpleRoots`: `g'` has `m - 1` strictly increasing roots separating the
roots of `g`. -/
private theorem HasSimpleRoots.exists_derivative {g : ℝ[X]} {m : ℕ} {a : Fin m → ℝ} (hm : 1 ≤ m)
    (hg : HasSimpleRoots g m a) :
    ∃ a' : Fin (m - 1) → ℝ, HasSimpleRoots (derivative g) (m - 1) a' ∧
      ∀ j : Fin (m - 1), a ⟨j.val, by omega⟩ < a' j ∧ a' j < a ⟨j.val + 1, by omega⟩ := by
  have hex : ∀ j : Fin (m - 1),
      ∃ c ∈ Set.Ioo (a ⟨j.val, by omega⟩) (a ⟨j.val + 1, by omega⟩), (derivative g).eval c = 0 :=
    fun j ↦ exists_hasDerivAt_eq_zero (hg.strictMono (Fin.lt_def.mpr (by simp)))
      g.continuous.continuousOn ((hg.eval_eq_zero _).trans (hg.eval_eq_zero _).symm)
      fun t _ ↦ g.hasDerivAt t
  choose a' ha'_mem ha'_root using hex
  have ha'_strict : StrictMono a' := fun i j hij ↦
    ((ha'_mem i).2.trans_le (hg.strictMono.monotone
      (Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hij))))).trans (ha'_mem j).1
  refine ⟨a', ⟨by rw [natDegree_derivative, hg.natDegree_eq], ?_, ha'_strict, ha'_root⟩, ha'_mem⟩
  rw [leadingCoeff_derivative, hg.natDegree_eq]
  exact mul_pos hg.leadingCoeff_pos (Nat.cast_pos.mpr hm)

/-- Iterating Rolle's theorem: `g^{(k)}` has `m - k` simple roots. -/
private theorem HasSimpleRoots.exists_iterate_derivative {g : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hg : HasSimpleRoots g m a) {k : ℕ} (hk : k ≤ m) :
    ∃ a' : Fin (m - k) → ℝ, HasSimpleRoots (derivative^[k] g) (m - k) a' := by
  induction k with
  | zero => exact ⟨a, by simpa using hg⟩
  | succ r ih =>
    obtain ⟨b, hb⟩ := ih (by omega)
    obtain ⟨c, hc, -⟩ := hb.exists_derivative (by omega)
    exact ⟨_, hc.congr (Function.iterate_succ_apply' ..).symm (by omega)⟩

/-- If all roots of `g` lie in `[-1, 1]`, then for `1 ≤ k ≤ m`, all roots of `g^{(k)}` lie
strictly inside `(-1, 1)`. -/
private theorem HasSimpleRoots.iterate_derivative_mem_Ioo {g : ℝ[X]} {m : ℕ} {a : Fin m → ℝ}
    (hg : HasSimpleRoots g m a) (ha_mem : ∀ i, a i ∈ Set.Icc (-1 : ℝ) 1) {k : ℕ} (hk1 : 1 ≤ k)
    (hkm : k ≤ m) {a' : Fin (m - k) → ℝ} (ha' : HasSimpleRoots (derivative^[k] g) (m - k) a') :
    ∀ j, a' j ∈ Set.Ioo (-1 : ℝ) 1 := by
  induction k with
  | zero => omega
  | succ r ih =>
    obtain ⟨b, hb⟩ := hg.exists_iterate_derivative (by omega : r ≤ m)
    obtain ⟨c, hc, hc_between⟩ := hb.exists_derivative (by omega)
    have hsub : m - r - 1 = m - (r + 1) := by omega
    rw [ha'.roots_unique (hc.congr (Function.iterate_succ_apply' ..).symm hsub)]
    intro j
    have hmem := hc_between (j.cast hsub.symm)
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [hb.roots_unique (by simpa using hg)] at hmem
      exact ⟨(ha_mem _).1.trans_lt hmem.1, hmem.2.trans_le (ha_mem _).2⟩
    · have hb_Ioo := ih hr (by omega) hb
      exact ⟨(hb_Ioo _).1.trans hmem.1, hmem.2.trans (hb_Ioo _).2⟩

/-- Weak interlacing with at least one strict inequality between two sorted `m`-tuples. -/
private def WeaklyInterlaces {m : ℕ} (a b : Fin m → ℝ) : Prop :=
  (∀ j, a j ≤ b j) ∧ (∀ j : Fin (m - 1), b ⟨j.val, by omega⟩ ≤ a ⟨j.val + 1, by omega⟩) ∧
    ∃ j, a j < b j

/-- Strict interlacing between two sorted `m`-tuples:
`a₀ < b₀ < a₁ < b₁ < ⋯ < a_{m-1} < b_{m-1}`. -/
private def StrictlyInterlaces {m : ℕ} (a b : Fin m → ℝ) : Prop :=
  (∀ j, a j < b j) ∧ ∀ j : Fin (m - 1), b ⟨j.val, by omega⟩ < a ⟨j.val + 1, by omega⟩

/-- **Markov's root-interlacing lemma** ([Shadrin2004], Lemma 5.11): if `u` and `v` have degree
`m ≥ 2`, positive leading coefficients, and weakly interlacing simple roots (not all equal), then
the roots of `u'` and `v'` strictly interlace. -/
private theorem HasSimpleRoots.interlaces_derivative {u v : ℝ[X]} {m : ℕ} (hm : 2 ≤ m)
    {a b : Fin m → ℝ} (hu : HasSimpleRoots u m a) (hv : HasSimpleRoots v m b)
    (hw : WeaklyInterlaces a b) {a' b' : Fin (m - 1) → ℝ}
    (hu' : HasSimpleRoots (derivative u) (m - 1) a')
    (hv' : HasSimpleRoots (derivative v) (m - 1) b') :
    StrictlyInterlaces a' b' := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨ale_b, ble_a, ⟨j₀, hj₀⟩⟩ := hw
  obtain ⟨a₁, ha₁, ha₁_between⟩ := hu.exists_derivative (by omega)
  obtain rfl : a' = a₁ := hu'.roots_unique ha₁
  have hv'_sign (r : Fin m') : 0 < (-1 : ℝ) ^ (m' - r.val) * (derivative v).eval (a' r) := by
    set α : ℝ := a' r
    have hα_lo : a r.castSucc < α := (ha₁_between r).1
    have hα_hi : α < a r.succ := (ha₁_between r).2
    have hsum_a : ∑ i : Fin (m' + 1), (α - a i)⁻¹ = 0 := by
      rw [← hu.eval_derivative_div_eval fun i ↦ (le_or_gt i r.castSucc).elim
          (fun h ↦ ((hu.strictMono.monotone h).trans_lt hα_lo).ne')
          (fun h ↦ (hα_hi.trans_le (hu.strictMono.monotone (by grind))).ne),
        ha₁.eval_eq_zero r, zero_div]
    have hb_lt (i : Fin (m' + 1)) (hi : i < r.castSucc) : b i < α :=
      (ble_a ⟨i.val, by omega⟩).trans_lt ((hu.strictMono.monotone (by grind)).trans_lt hα_lo)
    have hα_lt_b (i : Fin (m' + 1)) (hi : r.castSucc < i) : α < b i :=
      hα_hi.trans_le ((hu.strictMono.monotone (by grind)).trans (ale_b i))
    have hb_ne_of (hne : α ≠ b r.castSucc) (i : Fin (m' + 1)) : α ≠ b i := by
      rcases lt_trichotomy i r.castSucc with hi | rfl | hi
      · exact (hb_lt i hi).ne'
      · exact hne
      · exact (hα_lt_b i hi).ne
    have hinv_le {x y : ℝ} (hxy : x ≤ y) (hs : y < α ∨ α < x) : (α - x)⁻¹ ≤ (α - y)⁻¹ := by
      rcases hs with hy | hx
      · exact inv_anti₀ (sub_pos.mpr hy) (by linarith)
      · rw [← neg_sub x, ← neg_sub y, inv_neg, inv_neg, neg_le_neg_iff]
        exact inv_anti₀ (sub_pos.mpr hx) (by linarith)
    have hinv_lt {x y : ℝ} (hxy : x < y) (hs : y < α ∨ α < x) : (α - x)⁻¹ < (α - y)⁻¹ := by
      rcases hs with hy | hx
      · exact inv_strictAnti₀ (sub_pos.mpr hy) (by linarith)
      · rw [← neg_sub x, ← neg_sub y, inv_neg, inv_neg, neg_lt_neg_iff]
        exact inv_strictAnti₀ (sub_pos.mpr hx) (by linarith)
    rcases lt_trichotomy (b r.castSucc) α with hbr_lt | hbr_eq | hα_lt_br
    · have hside (i : Fin (m' + 1)) : b i < α ∨ α < a i := by
        rcases lt_trichotomy i r.castSucc with h | rfl | h
        · exact Or.inl (hb_lt i h)
        · exact Or.inl hbr_lt
        · exact Or.inr (hα_hi.trans_le (hu.strictMono.monotone (by grind)))
      have hdiv_pos : 0 < (derivative v).eval α / v.eval α := by
        rw [hv.eval_derivative_div_eval (hb_ne_of hbr_lt.ne'), ← hsum_a]
        exact Finset.sum_lt_sum (fun i _ ↦ hinv_le (ale_b i) (hside i))
          ⟨j₀, mem_univ j₀, hinv_lt hj₀ (hside j₀)⟩
      have hv_sign : 0 < (-1 : ℝ) ^ (m' - r.val) * v.eval α :=
        Nat.succ_sub_succ_eq_sub m' r.val ▸ hv.eval_sign_pos (m := r.val + 1)
          (fun i hi ↦ (Fin.le_def.mpr (Nat.le_of_lt_succ hi)).lt_or_eq.elim (hb_lt i)
            (fun h ↦ h ▸ hbr_lt))
          (fun i hi ↦ hα_lt_b i hi)
      have hmul := mul_pos hdiv_pos hv_sign
      rwa [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul hv_sign.ne')] at hmul
    · simpa [← hbr_eq] using hv.deriv_at_root_sign_pos r.castSucc
    · have hshift_le (j : Fin m') : (α - b j.castSucc)⁻¹ ≤ (α - a j.succ)⁻¹ :=
        hinv_le (ble_a j) <| (lt_or_ge j r).elim
          (fun h ↦ Or.inl ((hu.strictMono.monotone (by grind)).trans_lt hα_lo))
          (fun h ↦ Or.inr (h.lt_or_eq.elim (fun hgt ↦ hα_lt_b _ hgt) (fun heq ↦ heq ▸ hα_lt_br)))
      have hdiv_neg : (derivative v).eval α / v.eval α < 0 := by
        rw [hv.eval_derivative_div_eval (hb_ne_of hα_lt_br.ne), Fin.sum_univ_castSucc]
        have h0 := hsum_a
        rw [Fin.sum_univ_succ] at h0
        have hlast : (α - b (Fin.last m'))⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr (hα_lt_b _ r.isLt))
        have hfirst : 0 < (α - a 0)⁻¹ :=
          inv_pos.mpr (sub_pos.mpr ((hu.strictMono.monotone (Fin.zero_le _)).trans_lt hα_lo))
        linarith [Finset.sum_le_sum fun j (_ : j ∈ univ) ↦ hshift_le j]
      have hv_sign : 0 < (-1 : ℝ) ^ (m' + 1 - r.val) * v.eval α :=
        hv.eval_sign_pos (fun i hi ↦ hb_lt i hi)
          (fun i hi ↦ (Fin.le_def.mpr hi).lt_or_eq.elim (hα_lt_b i) (fun h ↦ h ▸ hα_lt_br))
      rw [show m' + 1 - r.val = (m' - r.val) + 1 by omega, pow_succ] at hv_sign
      have hneg : (-1 : ℝ) ^ (m' - r.val) * v.eval α < 0 := by linarith
      have hmul := mul_pos_of_neg_of_neg hdiv_neg hneg
      rwa [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul hneg.ne)] at hmul
  have hex_c (r : Fin m') :
      ∃ c, (a' r < c ∧ if h : r.val + 1 < m' then c < a' ⟨r.val + 1, h⟩ else
        c < b (Fin.last m')) ∧ (derivative v).eval c = 0 := by
    split_ifs with hlt
    · exact exists_root_Ioo_of_alternating_sign (ha₁.strictMono (Fin.lt_def.mpr (by simp)))
        ((show m' - r.val = (m' - (r.val + 1)) + 1 by omega) ▸ hv'_sign r)
        (hv'_sign ⟨r.val + 1, hlt⟩)
    · have hleft : (derivative v).eval (a' r) < 0 := by
        have h := hv'_sign r
        rw [show m' - r.val = 1 by omega] at h
        linarith
      have hright : 0 < (derivative v).eval (b (Fin.last m')) := by
        simpa [Nat.sub_self] using hv.deriv_at_root_sign_pos (Fin.last m')
      have hlt_end : a' r < b (Fin.last m') :=
        (ha₁_between r).2.trans_le ((hu.strictMono.monotone (Fin.le_last _)).trans (ale_b _))
      exact intermediate_value_Ioo hlt_end.le (derivative v).continuous.continuousOn ⟨hleft, hright⟩
  choose c hc_bnd hc_root using hex_c
  have hc_hi : ∀ r : Fin (m' - 1), c ⟨r.val, by omega⟩ < a' ⟨r.val + 1, by omega⟩ := fun r ↦ by
    simpa [show r.val + 1 < m' by omega] using (hc_bnd ⟨r.val, by omega⟩).2
  have hc_mono : StrictMono c := fun i j hij ↦
    ((hc_hi ⟨i.val, by omega⟩).trans_le
      (ha₁.strictMono.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hij))))).trans
      (hc_bnd j).1
  rw [hv'.roots_unique ⟨hv'.natDegree_eq, hv'.leadingCoeff_pos, hc_mono, hc_root⟩]
  exact ⟨fun r ↦ (hc_bnd r).1, hc_hi⟩

/-- Iterating Markov's interlacing lemma `k ≥ 1` times preserves strict interlacing. -/
private theorem HasSimpleRoots.interlaces_iterate_derivative {u v : ℝ[X]} {m : ℕ}
    {a b : Fin m → ℝ} (hu : HasSimpleRoots u m a) (hv : HasSimpleRoots v m b)
    (hw : WeaklyInterlaces a b) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m)
    {a' b' : Fin (m - k) → ℝ}
    (hu' : HasSimpleRoots (derivative^[k] u) (m - k) a')
    (hv' : HasSimpleRoots (derivative^[k] v) (m - k) b') :
    StrictlyInterlaces a' b' := by
  induction k with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact hu.interlaces_derivative (by omega) hv hw (by simpa using hu') (by simpa using hv')
    · obtain ⟨ar', har'⟩ := hu.exists_iterate_derivative (by omega : r ≤ m)
      obtain ⟨br', hbr'⟩ := hv.exists_iterate_derivative (by omega : r ≤ m)
      have hstr := ih hr (by omega) har' hbr'
      have hw' : WeaklyInterlaces ar' br' :=
        ⟨fun j ↦ (hstr.1 j).le, fun j ↦ (hstr.2 j).le, ⟨⟨0, by omega⟩, hstr.1 ⟨0, by omega⟩⟩⟩
      have hsub : m - r - 1 = m - (r + 1) := by omega
      have hstep := har'.interlaces_derivative (by omega) hbr' hw'
        (hu'.congr (Function.iterate_succ_apply' ..) hsub.symm)
        (hv'.congr (Function.iterate_succ_apply' ..) hsub.symm)
      exact ⟨fun j ↦ by simpa using hstep.1 (j.cast hsub.symm),
        fun j ↦ by simpa using hstep.2 ⟨j.val, by omega⟩⟩

/-! ### Leibniz rule and Shadrin's Chebyshev majorant bound -/

/-- Leibniz rule for `(X + C a) * f`:
`((X + a) f)^{(k + 1)} = (X + a) f^{(k + 1)} + (k + 1) f^{(k)}`. -/
private theorem iterate_derivative_X_add_C_mul (a : ℝ) (f : ℝ[X]) (k : ℕ) :
    derivative^[k + 1] ((X + C a) * f) =
      (X + C a) * derivative^[k + 1] f + C ((k + 1 : ℕ) : ℝ) * derivative^[k] f := by
  rw [add_mul, iterate_map_add derivative (k + 1), mul_comm X f, iterate_derivative_mul_X,
    iterate_derivative_C_mul, Nat.add_sub_cancel, nsmul_eq_mul, ← C_eq_natCast]
  ring

/-- **Shadrin's majorant bound** ([Shadrin2004], Lemma 5.17, (5.14)): for `1 ≤ k` and
`x ∈ [-1, 1]`, `|k⁻¹ (x² - 1) T_d^{(k+1)}(x) + x T_d^{(k)}(x)| ≤ T_d^{(k)}(1)`. -/
private theorem abs_eval_shadrin_majorant_le (d : ℕ) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(k : ℝ)⁻¹ * (x ^ 2 - 1) * (derivative^[k + 1] (Chebyshev.T ℝ d)).eval x +
        x * (derivative^[k] (Chebyshev.T ℝ d)).eval x| ≤
      (derivative^[k] (Chebyshev.T ℝ d)).eval 1 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨f, hfsupp, hfderiv⟩ := Submodule.mem_span_set.mp
    (Chebyshev.T_iterate_derivative_mem_span_T (R := ℝ) d k')
  have hderiv_sum (r : ℕ) :
      derivative^[k' + r] (Chebyshev.T ℝ d) = ∑ q ∈ f.support, f q • derivative^[r] q := by
    rw [add_comm, Function.iterate_add_apply, ← hfderiv, Finsupp.sum, ← pow_apply_eq_iterate,
      map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [map_nsmul, pow_apply_eq_iterate]
  have hlin : ((k' + 1 : ℕ) : ℝ)⁻¹ * (x ^ 2 - 1) *
        (derivative^[k' + 2] (Chebyshev.T ℝ d)).eval x +
        x * (derivative^[k' + 1] (Chebyshev.T ℝ d)).eval x =
      ∑ q ∈ f.support, (f q : ℝ) * (((k' + 1 : ℕ) : ℝ)⁻¹ * (x ^ 2 - 1) *
        (derivative (derivative q)).eval x + x * (derivative q).eval x) := by
    rw [hderiv_sum 2, hderiv_sum 1]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    sum_ring [eval_finsetSum, nsmul_eq_mul, eval_mul, eval_natCast]
  have hrhs : (derivative^[k' + 1] (Chebyshev.T ℝ d)).eval 1 =
      ∑ q ∈ f.support, (f q : ℝ) * (derivative q).eval 1 := by
    rw [hderiv_sum 1, eval_finsetSum]
    exact Finset.sum_congr rfl fun q _ ↦ by simp
  rw [hlin, hrhs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq ↦ ?_)
  obtain ⟨m, -, rfl⟩ := hfsupp hq
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hode := Chebyshev.one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) (m : ℤ) 0 x
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Nat.cast_zero, mul_zero,
    zero_add, one_mul, Int.cast_natCast, zero_pow two_ne_zero, sub_zero] at hode
  have hident : ((k' + 1 : ℕ) : ℝ)⁻¹ * (x ^ 2 - 1) *
        (derivative (derivative (Chebyshev.T ℝ m))).eval x +
      x * (derivative (Chebyshev.T ℝ m)).eval x =
      ((k' + 1 : ℕ) : ℝ)⁻¹ * (m : ℝ) ^ 2 * (Chebyshev.T ℝ m).eval x +
        (1 - ((k' + 1 : ℕ) : ℝ)⁻¹) * x * (derivative (Chebyshev.T ℝ m)).eval x := by
    linear_combination -(((k' + 1 : ℕ) : ℝ)⁻¹ * hode)
  have hk_inv : ((k' + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk)
  have h1sub : 0 ≤ 1 - ((k' + 1 : ℕ) : ℝ)⁻¹ := sub_nonneg.mpr hk_inv
  have hx_le : |x| ≤ 1 := abs_le.mpr hx
  have hT_le : |(Chebyshev.T ℝ m).eval x| ≤ 1 := Chebyshev.abs_eval_T_real_le_one m hx_le
  have hT'1 : (derivative (Chebyshev.T ℝ m)).eval 1 = (m : ℝ) ^ 2 := by
    simpa using Chebyshev.derivative_T_eval_one (R := ℝ) (m : ℤ)
  have hT'_le : |(derivative (Chebyshev.T ℝ m)).eval x| ≤ (m : ℝ) ^ 2 := by
    simpa [hT'1] using Chebyshev.abs_iterate_derivative_T_real_le m 1 hx_le
  rw [hident, hT'1]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ)⁻¹),
    abs_of_nonneg (sq_nonneg (m : ℝ)), abs_of_nonneg h1sub]
  calc _ ≤ ((k' + 1 : ℕ) : ℝ)⁻¹ * (m : ℝ) ^ 2 * 1 +
        (1 - ((k' + 1 : ℕ) : ℝ)⁻¹) * 1 * (m : ℝ) ^ 2 := by
        gcongr
    _ = (m : ℝ) ^ 2 := by ring

/-! ### Main proof on Chebyshev and Zolotarev intervals -/

/-- Partition of `[-1, 1]` into the `m + 1` closed intervals `[L j, R j]` and the `m` open gaps
`(R j, L (j + 1))`. -/
private theorem mem_Icc_partition_intervals {m : ℕ} {L R : Fin (m + 1) → ℝ}
    (hL0 : L 0 = -1) (hRm : R (Fin.last m) = 1)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (∃ j : Fin (m + 1), x ∈ Set.Icc (L j) (R j)) ∨
      ∃ j : Fin m, x ∈ Set.Ioo (R j.castSucc) (L j.succ) := by
  classical
  have hmem : (univ.filter fun j : Fin (m + 1) ↦ L j ≤ x).Nonempty :=
    ⟨0, mem_filter.mpr ⟨mem_univ 0, hL0.symm ▸ hx.1⟩⟩
  set j := (univ.filter fun j : Fin (m + 1) ↦ L j ≤ x).max' hmem
  have hj_le : L j ≤ x := (mem_filter.mp (Finset.max'_mem _ hmem)).2
  by_cases hxR : x ≤ R j
  · exact Or.inl ⟨j, hj_le, hxR⟩
  · have hj_lt : j.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) fun heq ↦
      hxR ((hx.2.trans_eq hRm.symm).trans_eq (congrArg R (Fin.ext heq.symm)))
    refine Or.inr ⟨⟨j.val, hj_lt⟩, not_le.mp hxR, lt_of_not_ge fun hge ↦ ?_⟩
    exact Nat.not_succ_le_self j.val
      (Finset.le_max' (univ.filter fun i : Fin (m + 1) ↦ L i ≤ x) ⟨j.val + 1, by omega⟩
        (mem_filter.mpr ⟨mem_univ _, hge⟩))

/-- The `d + 1` Chebyshev extrema in strictly increasing order `τ₀ = -1 < τ₁ < ⋯ < τ_d = 1`. -/
private noncomputable def chebNodeAsc (d : ℕ) (i : Fin (d + 1)) : ℝ :=
  Chebyshev.node d (d - i.val)

private theorem strictMono_chebNodeAsc (d : ℕ) : StrictMono (chebNodeAsc d) := fun i j hij ↦
  Chebyshev.node_lt (Nat.sub_le d i.val) (by have := j.isLt; have := Fin.lt_def.mp hij; omega)

private theorem eval_T_chebNodeAsc (d : ℕ) (i : Fin (d + 1)) :
    (Chebyshev.T ℝ d).eval (chebNodeAsc d i) = (-1 : ℝ) ^ (d - i.val) :=
  Chebyshev.eval_T_real_node (Finset.mem_Iic.mpr (Nat.sub_le d i.val))

/-- Positivity of `T_d(τ_i) * nodalWeight univ τ i = |nodalWeight univ τ i|`. -/
private theorem chebNodeAsc_weight_pos (d : ℕ) (i : Fin (d + 1)) :
    0 < (Chebyshev.T ℝ d).eval (chebNodeAsc d i) * Lagrange.nodalWeight univ (chebNodeAsc d) i := by
  rw [eval_T_chebNodeAsc, Lagrange.nodalWeight, Finset.prod_inv_distrib]
  have hinv := inv_pos.mpr (prod_erase_sub_sign_pos (strictMono_chebNodeAsc d) i)
  rwa [mul_inv, ← inv_pow, inv_neg_one] at hinv

private theorem abs_nodalWeight_chebNodeAsc (d : ℕ) (i : Fin (d + 1)) :
    |Lagrange.nodalWeight univ (chebNodeAsc d) i| =
      (Chebyshev.T ℝ d).eval (chebNodeAsc d i) * Lagrange.nodalWeight univ (chebNodeAsc d) i := by
  calc |Lagrange.nodalWeight univ (chebNodeAsc d) i|
      = |(Chebyshev.T ℝ d).eval (chebNodeAsc d i) *
          Lagrange.nodalWeight univ (chebNodeAsc d) i| := by
          rw [abs_mul, eval_T_chebNodeAsc, abs_neg_one_pow, one_mul]
    _ = _ := abs_of_pos (chebNodeAsc_weight_pos d i)

/-- Differentiated Lagrange interpolation at the `d + 1` ascending Chebyshev extrema. -/
private theorem eval_iterate_derivative_eq_sum_chebNodeAsc {d : ℕ} (k : ℕ) {f : ℝ[X]}
    (hf : f.natDegree ≤ d) (t : ℝ) :
    (derivative^[k] f).eval t =
      ∑ i : Fin (d + 1), f.eval (chebNodeAsc d i) * Lagrange.nodalWeight univ (chebNodeAsc d) i *
        (derivative^[k] (Lagrange.nodal (univ.erase i) (chebNodeAsc d))).eval t := by
  have hdeg : f.degree < #(univ : Finset (Fin (d + 1))) := by nat_degree
  have hinterp : f = ∑ i : Fin (d + 1),
      C (f.eval (chebNodeAsc d i) * Lagrange.nodalWeight univ (chebNodeAsc d) i) *
        Lagrange.nodal (univ.erase i) (chebNodeAsc d) := by
    conv_lhs => rw [Lagrange.eq_interpolate (strictMono_chebNodeAsc d).injective.injOn hdeg]
    rw [Lagrange.interpolate_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (mem_univ i),
      ← Lagrange.nodal_erase_eq_nodal_div (mem_univ i), map_mul]
    ring
  conv_lhs => rw [hinterp, ← pow_apply_eq_iterate, map_sum]
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_apply_eq_iterate, iterate_derivative_C_mul, eval_mul, eval_C]

private theorem chebNodal_monic_natDegree (d : ℕ) (i : Fin (d + 1)) :
    (Lagrange.nodal (univ.erase i) (chebNodeAsc d)).Monic ∧
      (Lagrange.nodal (univ.erase i) (chebNodeAsc d)).natDegree = d :=
  ⟨monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _, by
    rw [Lagrange.natDegree_nodal, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    omega⟩

/-- Top-derivative case `k = d` of the Markov–Duffin–Schaeffer inequality (`M = 1`): every
`d`-th derivative of a monic degree-`d` nodal basis polynomial is the constant `d! ≥ 0`. -/
private theorem abs_eval_iterate_derivative_self_of_forall_node_one {d : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ d) (hM : ∀ i ≤ d, |p.eval (Chebyshev.node d i)| ≤ 1) (x : ℝ) :
    |(derivative^[d] p).eval x| ≤ (derivative^[d] (Chebyshev.T ℝ d)).eval 1 := by
  have hnodal_deriv (i : Fin (d + 1)) (y : ℝ) :
      (derivative^[d] (Lagrange.nodal (univ.erase i) (chebNodeAsc d))).eval y = d.factorial := by
    obtain ⟨hmonic, hdeg⟩ := chebNodal_monic_natDegree d i
    have hcoeff : (Lagrange.nodal (univ.erase i) (chebNodeAsc d)).coeff d = 1 := by
      simpa [leadingCoeff, hdeg] using hmonic.leadingCoeff
    rw [eq_C_of_natDegree_le_zero ((natDegree_iterate_derivative _ d).trans (by omega)),
      eval_C, coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul,
      hcoeff, mul_one]
  rw [eval_iterate_derivative_eq_sum_chebNodeAsc d hp x,
    eval_iterate_derivative_eq_sum_chebNodeAsc d
      (by rw [Chebyshev.natDegree_T, Int.natAbs_natCast]) 1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hp_i : |p.eval (chebNodeAsc d i)| ≤ 1 := hM (d - i.val) (Nat.sub_le d i.val)
  rw [hnodal_deriv i x, hnodal_deriv i 1, abs_mul, abs_mul,
    abs_of_nonneg (a := (d.factorial : ℝ)) (Nat.cast_nonneg _), abs_nodalWeight_chebNodeAsc]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp_i (chebNodeAsc_weight_pos d i).le)
    (Nat.cast_nonneg _)

/-- Root-counting step for Zolotarev intervals ([Shadrin2004], Theorem 5.15): if `r` has degree
`m + 1`, `q` has degree `≤ m`, `(-1)^(m - j) * (-r(L j)) > 0`, `(-1)^(m - j) * r(R j) > 0`, and
`|q| ≤ |r|` at all `L j` and `R j`, then `|q(x)| ≤ |r(x)|` in every gap `(R j₀, L (j₀ + 1))`. -/
private theorem abs_eval_le_of_zolotarev_sign {m : ℕ} {r q : ℝ[X]} (hr_deg : r.natDegree = m + 1)
    (hq_deg : q.natDegree ≤ m) {L R : Fin (m + 1) → ℝ}
    (hLR : ∀ j : Fin (m + 1), L j < R j) (hRL : ∀ j : Fin m, R j.castSucc < L j.succ)
    (hrL_pos : ∀ j : Fin (m + 1), 0 < (-1 : ℝ) ^ (m - j.val) * (-r.eval (L j)))
    (hrR_pos : ∀ j : Fin (m + 1), 0 < (-1 : ℝ) ^ (m - j.val) * r.eval (R j))
    (hqL : ∀ j : Fin (m + 1), |q.eval (L j)| ≤ (-1 : ℝ) ^ (m - j.val) * (-r.eval (L j)))
    (hqR : ∀ j : Fin (m + 1), |q.eval (R j)| ≤ (-1 : ℝ) ^ (m - j.val) * r.eval (R j))
    {j₀ : Fin m} {x : ℝ} (hx : x ∈ Set.Ioo (R j₀.castSucc) (L j₀.succ)) :
    |q.eval x| ≤ |r.eval x| := by
  classical
  by_contra hgt
  push Not at hgt
  have hq_ne : q.eval x ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at hgt
    linarith [abs_nonneg (r.eval x)]
  set lam : ℝ := r.eval x / q.eval x
  have hlam_lt : |lam| < 1 := by
    rw [abs_div, div_lt_one (abs_pos.mpr hq_ne)]
    exact hgt
  let Q : ℝ[X] := r - C lam * q
  have hQ_deg : Q.natDegree = m + 1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by nat_degree), hr_deg]
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hQ_deg; omega
  have hQx : Q.eval x = 0 := by
    simp only [Q, eval_sub, eval_mul, eval_C, lam, div_mul_cancel₀ _ hq_ne, sub_self]
  have hex_c (j : Fin (m + 1)) : ∃ t ∈ Set.Ioo (L j) (R j), Q.eval t = 0 := by
    have hstrict_mul {A B : ℝ} (hA : 0 < A) (hB : |B| ≤ A) :
        |(-1 : ℝ) ^ (m - j.val) * (lam * B)| < A := by
      rw [abs_mul, abs_neg_one_pow, one_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left hB (abs_nonneg lam)).trans_lt
        ((mul_lt_mul_of_pos_right hlam_lt hA).trans_eq (one_mul _))
    refine exists_root_Ioo_of_alternating_sign (n := m - j.val) (hLR j) ?_ ?_
    · rw [show (-1 : ℝ) ^ (m - j.val + 1) * Q.eval (L j) =
          (-1 : ℝ) ^ (m - j.val) * (-r.eval (L j)) +
            (-1 : ℝ) ^ (m - j.val) * (lam * q.eval (L j)) by
        simp only [Q, eval_sub, eval_mul, eval_C, pow_succ]
        ring]
      linarith [(abs_lt.mp (hstrict_mul (hrL_pos j) (hqL j))).1]
    · rw [show (-1 : ℝ) ^ (m - j.val) * Q.eval (R j) =
          (-1 : ℝ) ^ (m - j.val) * r.eval (R j) - (-1 : ℝ) ^ (m - j.val) * (lam * q.eval (R j)) by
        simp only [Q, eval_sub, eval_mul, eval_C]
        ring]
      linarith [(abs_lt.mp (hstrict_mul (hrR_pos j) (hqR j))).2]
  choose c hc_mem hc_root using hex_c
  have hR_mono : StrictMono R := Fin.strictMono_iff_lt_succ.mpr fun i ↦ (hRL i).trans (hLR i.succ)
  have hL_mono : StrictMono L :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ (hLR i.castSucc).trans (hRL i)
  have hc_mono : StrictMono c := fun a b hab ↦
    (hc_mem a).2.trans <| ((hRL ⟨a.val, by omega⟩).trans_le
      (hL_mono.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hab)))).trans (hc_mem b).1
  have hx_not_mem : x ∉ (univ.image c : Finset ℝ) := by
    intro hmem
    obtain ⟨j, -, hjx⟩ := mem_image.mp hmem
    rcases le_or_gt j j₀.castSucc with hle | hgt
    · linarith [hx.1, (hc_mem j).2.trans_le (hR_mono.monotone hle)]
    · linarith [hx.2, (hL_mono.monotone (show j₀.succ ≤ j by grind)).trans_lt (hc_mem j).1]
  have hle_deg := Polynomial.card_le_natDegree_of_forall_eval_eq_zero
    (s := insert x (univ.image c)) hQ_ne fun t ht ↦ by
    rcases mem_insert.mp ht with rfl | ht'
    · exact hQx
    · obtain ⟨j, -, rfl⟩ := mem_image.mp ht'
      exact hc_root j
  rw [card_insert_of_notMem hx_not_mem, card_image_of_injective _ hc_mono.injective,
    card_univ, Fintype.card_fin, hQ_deg] at hle_deg
  omega

/-- Relates the Shadrin majorant polynomial `k⁻¹ (X² - 1) T_d^{(k+1)} + X T_d^{(k)}` to the
`k`-th derivatives of the endpoint nodal polynomials `ω_0` and `ω_d` ([Shadrin2004], Theorem 5.15,
step 1). -/
private theorem shadrin_poly_eq_nodal_deriv {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k < d) :
    let c : ℝ := (derivative (Chebyshev.T ℝ d)).leadingCoeff
    let r : ℝ[X] := C ((k : ℝ)⁻¹) * (X ^ 2 - 1) * derivative^[k + 1] (Chebyshev.T ℝ d) +
      X * derivative^[k] (Chebyshev.T ℝ d)
    r = C ((k : ℝ)⁻¹ * c) * (X + 1) *
          derivative^[k] (Lagrange.nodal (univ.erase 0) (chebNodeAsc d)) -
        derivative^[k] (Chebyshev.T ℝ d) ∧
      r = C ((k : ℝ)⁻¹ * c) * (X - 1) *
          derivative^[k] (Lagrange.nodal (univ.erase (Fin.last d)) (chebNodeAsc d)) +
        derivative^[k] (Chebyshev.T ℝ d) ∧
      r.natDegree = d - k + 1 := by
  intro c r
  classical
  have hd_pos : 0 < d := by omega
  let T : ℝ[X] := Chebyshev.T ℝ d
  let τ : Fin (d + 1) → ℝ := chebNodeAsc d
  have hc_pos : 0 < c := by
    rw [show c = (derivative T).leadingCoeff from rfl, leadingCoeff_derivative,
      Chebyshev.natDegree_T, Int.natAbs_natCast, Chebyshev.leadingCoeff_T]
    positivity
  have hT'_roots : HasSimpleRoots (derivative T) (d - 1)
      (fun j : Fin (d - 1) ↦ τ ⟨j.val + 1, by omega⟩) :=
    ⟨by simp [T], hc_pos, fun _ _ hij ↦ strictMono_chebNodeAsc d (by grind), fun j ↦ by
      have h0 := (Chebyshev.isLocalExtr_T_real (n := d) (k := d - (j.val + 1)) (by omega)
        (by omega)).deriv_eq_zero
      rwa [Polynomial.deriv] at h0⟩
  let S : Finset (Fin (d + 1)) := ((univ : Finset (Fin (d + 1))).erase 0).erase (Fin.last d)
  have hT'_eq : derivative T = C c * Lagrange.nodal S τ := by
    let mid : Fin (d - 1) → Fin (d + 1) := fun j ↦ ⟨j.val + 1, by omega⟩
    have hmid_eq : S = univ.image mid := by
      ext i
      simp only [S, mem_erase, mem_univ, and_true, mem_image, true_and, ne_eq, Fin.ext_iff,
        Fin.val_zero, Fin.val_last, mid]
      exact ⟨fun ⟨h1, h0⟩ ↦ ⟨⟨i.val - 1, by omega⟩, by simp only; omega⟩, fun ⟨j, hj⟩ ↦ by omega⟩
    rw [Lagrange.nodal, hmid_eq,
      Finset.prod_image fun _ _ _ _ h ↦ Fin.ext (by simpa [mid, Fin.ext_iff] using h)]
    exact hT'_roots.eq_C_leadingCoeff_mul_prod
  have hω0_eq : C c * Lagrange.nodal (univ.erase 0) τ = (X + C (-1 : ℝ)) * derivative T := by
    rw [← Finset.insert_erase
        (mem_erase.mpr ⟨by simp [Fin.ext_iff, hd_pos.ne'], mem_univ (Fin.last d)⟩),
      Lagrange.nodal, Finset.prod_insert (notMem_erase _ _), ← Lagrange.nodal,
      show τ (Fin.last d) = 1 by simp [τ, chebNodeAsc, Chebyshev.node_eq_one], map_neg, map_one,
      hT'_eq]
    ring
  have hωd_eq : C c * Lagrange.nodal (univ.erase (Fin.last d)) τ =
      (X + C (1 : ℝ)) * derivative T := by
    rw [← Finset.insert_erase
        (mem_erase.mpr ⟨by simp [Fin.ext_iff, hd_pos.ne'.symm], mem_univ 0⟩),
      Lagrange.nodal, Finset.prod_insert (notMem_erase _ _), Finset.erase_right_comm,
      ← Lagrange.nodal,
      show τ 0 = -1 by simp [τ, chebNodeAsc, Chebyshev.node_eq_neg_one hd_pos.ne'],
      map_neg, map_one, sub_neg_eq_add, hT'_eq]
    ring
  have hrel (g : ℝ[X]) (a : ℝ) (ha : a ^ 2 = 1) (hg : C c * g = (X + C a) * derivative T) :
      r = C ((k : ℝ)⁻¹ * c) * (X - C a) * derivative^[k] g + C a * derivative^[k] T := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hder := congrArg (derivative^[k' + 1]) hg
    rw [iterate_derivative_C_mul, iterate_derivative_X_add_C_mul,
      ← Function.iterate_succ_apply derivative (k' + 1),
      ← Function.iterate_succ_apply derivative k'] at hder
    conv_rhs =>
      rw [map_mul, mul_assoc (C _), mul_assoc (C _), mul_right_comm (C c), hder]
    dsimp only [r, T]
    have hk_inv : C (((k' + 1 : ℕ) : ℝ)⁻¹) * C (((k' + 1 : ℕ) : ℝ)) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ (by positivity), map_one]
    have ha_sq : (C a : ℝ[X]) ^ 2 = 1 := by rw [← map_pow, ha, map_one]
    linear_combination -(X - C a) * derivative^[k' + 1] (Chebyshev.T ℝ d) * hk_inv +
      C (((k' + 1 : ℕ) : ℝ)⁻¹) * derivative^[k' + 2] (Chebyshev.T ℝ d) * ha_sq
  have hr0 := hrel _ (-1) (by norm_num) hω0_eq
  simp only [map_neg, map_one, sub_neg_eq_add, neg_mul, one_mul, ← sub_eq_add_neg] at hr0
  have hrd := hrel _ 1 (by norm_num) hωd_eq
  simp only [map_one, one_mul] at hrd
  refine ⟨hr0, hrd, ?_⟩
  let ω0 : ℝ[X] := Lagrange.nodal (univ.erase 0) τ
  obtain ⟨hω0_monic, hω0_deg⟩ := chebNodal_monic_natDegree d 0
  have hω0k_ne : (derivative^[k] ω0).coeff (d - k) ≠ 0 := by
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hkd.le, nsmul_eq_mul,
      show ω0.coeff d = 1 by simpa [leadingCoeff, hω0_deg] using hω0_monic.leadingCoeff, mul_one]
    exact Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkd.le).ne'
  have hω0k_deg : (derivative^[k] ω0).natDegree = d - k :=
    le_antisymm ((natDegree_iterate_derivative _ k).trans (by rw [hω0_deg]))
      (le_natDegree_of_ne_zero hω0k_ne)
  have hmul_deg : (C ((k : ℝ)⁻¹ * c) * (X + 1) * derivative^[k] ω0).natDegree = d - k + 1 := by
    rw [mul_assoc, natDegree_C_mul (by positivity), ← map_one C,
      natDegree_mul (monic_X_add_C 1).ne_zero (fun h ↦ hω0k_ne (by simp [h])),
      natDegree_X_add_C, hω0k_deg, add_comm]
  have hT_deg : (derivative^[k] T).natDegree ≤ d - k :=
    (natDegree_iterate_derivative T k).trans (by simp [T, Chebyshev.natDegree_T])
  have hlt : (derivative^[k] T).natDegree <
      (C ((k : ℝ)⁻¹ * c) * (X + 1) * derivative^[k] ω0).natDegree := by omega
  rw [hr0]
  exact (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hmul_deg

/-- The `M = 1` case of the Markov–Duffin–Schaeffer inequality for `1 ≤ k < d`
([Shadrin2004], Proposition 5.14, Theorem 5.15 and Theorem 5.18). -/
private theorem abs_eval_iterate_derivative_le_of_forall_node_one {d k : ℕ} (hk1 : 1 ≤ k)
    (hkd : k < d) {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hM : ∀ i ≤ d, |p.eval (Chebyshev.node d i)| ≤ 1) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(derivative^[k] p).eval x| ≤ (derivative^[k] (Chebyshev.T ℝ d)).eval 1 := by
  classical
  set m : ℕ := d - k
  have : NeZero m := ⟨by omega⟩
  let T : ℝ[X] := Chebyshev.T ℝ d
  let ω : Fin (d + 1) → ℝ[X] := fun i ↦ Lagrange.nodal (univ.erase i) (chebNodeAsc d)
  have hω_roots (i : Fin (d + 1)) : HasSimpleRoots (ω i) d (chebNodeAsc d ∘ i.succAbove) :=
    ⟨(chebNodal_monic_natDegree d i).2,
     (chebNodal_monic_natDegree d i).1.leadingCoeff.symm ▸ one_pos,
     (strictMono_chebNodeAsc d).comp i.strictMono_succAbove,
     fun j ↦ Lagrange.eval_nodal_at_node (mem_erase.mpr ⟨Fin.succAbove_ne i j, mem_univ _⟩)⟩
  choose ζ hζ using fun i : Fin (d + 1) ↦ (hω_roots i).exists_iterate_derivative (by omega : k ≤ d)
  have hζ_Ioo (i : Fin (d + 1)) :=
    (hω_roots i).iterate_derivative_mem_Ioo (fun _ ↦ Chebyshev.node_mem_Icc) hk1 (by omega) (hζ i)
  let ξ : Fin m → ℝ := ζ (Fin.last d)
  let η : Fin m → ℝ := ζ 0
  have hdeleted {i j : Fin (d + 1)} (hij : i < j) : StrictlyInterlaces (ζ j) (ζ i) :=
    (hω_roots j).interlaces_iterate_derivative (hω_roots i)
      ⟨fun _ ↦ (strictMono_chebNodeAsc d).monotone (by grind [Fin.succAbove]),
       fun _ ↦ (strictMono_chebNodeAsc d).monotone (by grind [Fin.succAbove]),
       ⟨⟨i.val, by omega⟩, strictMono_chebNodeAsc d (by grind [Fin.succAbove])⟩⟩
      hk1 hkd (hζ j) (hζ i)
  have hξ_lt_η : StrictlyInterlaces ξ η := hdeleted (Fin.lt_def.mpr (by simp; omega))
  have hζ_between (i : Fin (d + 1)) (j : Fin m) : ξ j ≤ ζ i j ∧ ζ i j ≤ η j :=
    ⟨(Fin.le_last i).lt_or_eq.elim (fun h ↦ ((hdeleted h).1 j).le) (fun h ↦ h ▸ le_rfl),
     (Fin.zero_le i).lt_or_eq.elim (fun h ↦ ((hdeleted h).1 j).le) (fun h ↦ h ▸ le_rfl)⟩
  let L : Fin (m + 1) → ℝ := Fin.cons (-1) η
  let R : Fin (m + 1) → ℝ := Fin.snoc ξ 1
  have hLR (j : Fin (m + 1)) : L j < R j := j.cases
    (by simpa only [L, R, Fin.cons_zero, Fin.snoc_apply_zero] using (hζ_Ioo (Fin.last d) 0).1)
    fun j ↦ by
      rw [show L j.succ = η j from Fin.cons_succ ..]
      by_cases hj : j.val + 1 < m
      · simpa only [R, show j.succ = (⟨j.val + 1, hj⟩ : Fin m).castSucc from Fin.ext rfl,
          Fin.snoc_castSucc] using hξ_lt_η.2 ⟨j.val, by omega⟩
      · simpa only [R, show j.succ = Fin.last m from Fin.ext (by simp; omega),
          Fin.snoc_last] using (hζ_Ioo 0 j).2
  have hleft (j : Fin (m + 1)) (l : Fin m) : l.val < j.val → η l ≤ L j :=
    j.cases (fun hl ↦ by simp at hl) fun _ hl ↦
      (hζ 0).strictMono.monotone (Fin.le_def.mpr (Nat.le_of_lt_succ hl))
  have hright (j : Fin (m + 1)) (l : Fin m) : j.val ≤ l.val → R j ≤ ξ l :=
    j.lastCases (fun hl ↦ absurd (hl.trans_lt l.isLt) (lt_irrefl _)) fun _ hl ↦ by
      simpa only [R, Fin.snoc_castSucc] using
        (hζ (Fin.last d)).strictMono.monotone (Fin.le_def.mpr hl)
  have hω_sign (j : Fin (m + 1)) {t : ℝ} (ht : t ∈ Set.Icc (L j) (R j)) (i : Fin (d + 1)) :
      0 ≤ (-1 : ℝ) ^ (m - j.val) * (derivative^[k] (ω i)).eval t :=
    (hζ i).eval_sign_nonneg
      (fun l hl ↦ (hζ_between i l).2.trans ((hleft j l hl).trans ht.1))
      (fun l hl ↦ ht.2.trans ((hright j l hl).trans (hζ_between i l).1))
  have hT_deg : T.natDegree ≤ d := by simp [T, Chebyshev.natDegree_T]
  have hcheb_le (j : Fin (m + 1)) {t : ℝ} (ht : t ∈ Set.Icc (L j) (R j)) :
      |(derivative^[k] p).eval t| ≤ (-1 : ℝ) ^ (m - j.val) * (derivative^[k] T).eval t := by
    rw [eval_iterate_derivative_eq_sum_chebNodeAsc k hp t,
      eval_iterate_derivative_eq_sum_chebNodeAsc k hT_deg t, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hωs := hω_sign j ht i
    rw [abs_mul, abs_mul, abs_nodalWeight_chebNodeAsc,
      (by simpa [abs_mul] using abs_of_nonneg hωs : |(derivative^[k] (ω i)).eval t| = _)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hM (d - i.val) (Nat.sub_le d i.val)) (chebNodeAsc_weight_pos d i).le) hωs).trans_eq ?_
    ring
  rcases mem_Icc_partition_intervals (Fin.cons_zero (-1) η) (Fin.snoc_last 1 ξ) hx with
    ⟨j, hjx⟩ | ⟨j₀, hj₀x⟩
  · refine (hcheb_le j hjx).trans ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_neg_one_pow, one_mul]
    exact Chebyshev.abs_iterate_derivative_T_real_le d k (abs_le.mpr hx)
  · have hT_pos_of (j : Fin (m + 1)) {t : ℝ} (i₀ : Fin (d + 1)) (ht : t ∈ Set.Icc (L j) (R j))
        (hstrict : 0 < (-1 : ℝ) ^ (m - j.val) * (derivative^[k] (ω i₀)).eval t) :
        0 < (-1 : ℝ) ^ (m - j.val) * (derivative^[k] T).eval t := by
      rw [eval_iterate_derivative_eq_sum_chebNodeAsc k hT_deg t, Finset.mul_sum]
      refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, mem_univ _, ?_⟩ <;>
        rw [mul_comm ((-1 : ℝ) ^ (m - j.val)), mul_assoc, mul_comm ((derivative^[k] _).eval _)]
      · exact mul_nonneg (chebNodeAsc_weight_pos d i).le (hω_sign j ht i)
      · exact mul_pos (chebNodeAsc_weight_pos d i₀) hstrict
    let r : ℝ[X] := C ((k : ℝ)⁻¹) * (X ^ 2 - 1) * derivative^[k + 1] T + X * derivative^[k] T
    obtain ⟨hr0, hrd, hr_deg⟩ := shadrin_poly_eq_nodal_deriv (d := d) hk1 hkd
    have hω_eval (i : Fin (d + 1)) (j : Fin m) := (hζ i).eval_eq_zero j
    dsimp only [ω] at hω_eval
    have hrL (j : Fin (m + 1)) : r.eval (L j) = -(derivative^[k] T).eval (L j) :=
      j.cases (by simp [r, T, hr0, L]) fun j ↦ by simp [r, T, hr0, L, η, hω_eval 0 j]
    have hrR (j : Fin (m + 1)) : r.eval (R j) = (derivative^[k] T).eval (R j) :=
      j.lastCases (by simp [r, T, hrd, R]) fun j ↦ by simp [r, T, hrd, R, ξ, hω_eval (Fin.last d) j]
    refine (abs_eval_le_of_zolotarev_sign (r := r) hr_deg
      ((natDegree_iterate_derivative p k).trans (by omega)) hLR
      (fun j ↦ by simpa only [R, L, Fin.snoc_castSucc, Fin.cons_succ] using hξ_lt_η.1 j)
      (fun j ↦ by
        simpa [hrL j] using (hT_pos_of j (Fin.last d) ⟨le_rfl, (hLR j).le⟩ <|
          (hζ (Fin.last d)).eval_sign_pos (fun l hl ↦ (hξ_lt_η.1 l).trans_le (hleft j l hl))
            (fun l hl ↦ (hLR j).trans_le (hright j l hl))))
      (fun j ↦ by
        simpa [hrR j] using (hT_pos_of j 0 ⟨(hLR j).le, le_rfl⟩ <|
          (hζ 0).eval_sign_pos (fun l hl ↦ (hleft j l hl).trans_lt (hLR j))
            (fun l hl ↦ (hright j l hl).trans_lt (hξ_lt_η.1 l))))
      (fun j ↦ by simpa [hrL j] using hcheb_le j ⟨le_rfl, (hLR j).le⟩)
      (fun j ↦ by simpa [hrR j] using hcheb_le j ⟨(hLR j).le, le_rfl⟩) hj₀x).trans ?_
    simpa [r, T] using abs_eval_shadrin_majorant_le d hk1 hx

/-! ### Main theorems -/

/-- **The Markov–Duffin–Schaeffer inequality** ([Shadrin2004], Section 5.3, Theorem 5.18; see also
[DuffinSchaeffer1941]): if a real polynomial `p` of degree at most `d` satisfies
`|p(cos (i * π / d))| ≤ M` at the `d + 1` Chebyshev extrema `i = 0, …, d`, then for every `1 ≤ k`
and every `x ∈ [-1, 1]`, `|p^{(k)}(x)| ≤ T_d^{(k)}(1) * M`.

This formalizes the uniform real-interval bound on `[-1, 1]` (Theorem 5.18 of [Shadrin2004] also
records the intermediate pointwise majorant proved internally above, and Section 5.1, Theorem 5.3
notes the complex-strip extension of [DuffinSchaeffer1941]). The hypothesis `1 ≤ k` is necessary:
for `k = 0`, bounding `p` at the Chebyshev extrema alone does not bound `|p|` across `[-1, 1]`. -/
theorem abs_eval_iterate_derivative_le_of_forall_node {d k : ℕ} (hk : 1 ≤ k) {p : ℝ[X]}
    (hp : p.natDegree ≤ d) {M : ℝ} (hM : ∀ i ≤ d, |p.eval (Chebyshev.node d i)| ≤ M) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(derivative^[k] p).eval x| ≤ (derivative^[k] (Chebyshev.T ℝ d)).eval 1 * M := by
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (hM 0 (Nat.zero_le d))
  by_cases hdk : d < k
  · rw [iterate_derivative_eq_zero (hp.trans_lt hdk),
      iterate_derivative_eq_zero (by rw [Chebyshev.natDegree_T, Int.natAbs_natCast]; exact hdk)]
    simp
  push Not at hdk
  rcases eq_or_lt_of_le hM_nonneg with rfl | hM_pos
  · have hp0 : p = 0 := by_contra fun hne ↦ by
      have hle := Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hne
        (Chebyshev.strictAntiOn_node d).injOn fun i hi ↦
          abs_nonpos_iff.mp (hM i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
      rw [Finset.card_range] at hle
      omega
    simp [hp0]
  have hdeg' : (C M⁻¹ * p).natDegree ≤ d := (natDegree_C_mul_le _ _).trans hp
  have hM' (i : ℕ) (hi : i ≤ d) : |(C M⁻¹ * p).eval (Chebyshev.node d i)| ≤ 1 := by
    rw [eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.mpr hM_pos), inv_mul_le_iff₀ hM_pos, mul_one]
    exact hM i hi
  have hscale : |(derivative^[k] (C M⁻¹ * p)).eval x| ≤ (derivative^[k] (Chebyshev.T ℝ d)).eval 1 :=
    (lt_or_eq_of_le hdk).elim
      (fun hlt ↦ abs_eval_iterate_derivative_le_of_forall_node_one hk hlt hdeg' hM' hx)
      (fun hkeq ↦ hkeq ▸ abs_eval_iterate_derivative_self_of_forall_node_one hdeg' hM' x)
  rwa [iterate_derivative_C_mul, eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.mpr hM_pos),
    inv_mul_le_iff₀ hM_pos, mul_comm] at hscale

/-- **V. A. Markov's inequality for higher derivatives** ([Shadrin2004], Section 1.1, (1.1); see
also [BorweinErdelyi1995], Section 5.2): a real polynomial `p` of degree at most `d` with
`|p| ≤ M` on `[-1, 1]` satisfies `|p^{(k)}(x)| ≤ T_d^{(k)}(1) * M` on `[-1, 1]` for every
`k : ℕ`. -/
theorem abs_eval_iterate_derivative_le {d k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) {M : ℝ}
    (hM : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |p.eval y| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(derivative^[k] p).eval x| ≤ (derivative^[k] (Chebyshev.T ℝ d)).eval 1 * M := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa [Chebyshev.T_eval_one] using hM x hx
  · exact abs_eval_iterate_derivative_le_of_forall_node hk hp
      (fun i _ ↦ hM _ Chebyshev.node_mem_Icc) hx

end Cslib.ForMathlib.Polynomial
