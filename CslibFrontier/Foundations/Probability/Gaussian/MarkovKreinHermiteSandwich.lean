/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import CslibFrontier.Foundations.Algebra.Polynomial.RealRootSign
import CslibFrontier.Foundations.Probability.Gaussian.Hermite
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import CslibFrontier.Foundations.RingTheory.Polynomial.Hermite
import CslibFrontier.Tactic.NatDegree
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Order.Polynomial

/-!
# Markov–Krein Hermite sandwiching polynomials for the step function

This file constructs, for every integer `k ≥ 0`, the canonical degree-`4k`
Chebyshev–Markov–Stieltjes / Markov–Krein Hermite-interpolation polynomials `markovKreinLower k`
and `markovKreinUpper k` in `ℝ[X]` that sandwich the half-line step functions on all of `ℝ`
[Freud1971, §I.5] [KreinNudelman1977] [Szego1975, §3.41]:
```
  (markovKreinLower k).eval z ≤ 1_{z > 0} ≤ 1_{z ≥ 0} ≤ (markovKreinUpper k).eval z,
```
with exact standard Gaussian `L¹` error equal to the Christoffel number at `0`, namely the Wallis
ratio
```
  ∫ x, ((markovKreinUpper k).eval x - (markovKreinLower k).eval x) ∂gaussianReal 0 1
    = wallisGap k
    = 4 ^ k * (k !) ^ 2 / (2 * k + 1) ! = Θ(1 / √(k + 1)).
```
Consequently, any probability distribution matching the first `4k` moments of a nondegenerate
Gaussian `gaussianReal μ v` fools the half-line `[μ, ∞)` (and `(μ, ∞)`) within `wallisGap k / 2`
[DiakonikolasGopalanJaiswalServedioViola2010].

## Main definitions

* `ProbabilityTheory.hermiteOddQuot`: the monic degree-`2k` polynomial `Q_k = He_{2k+1} / X`.
* `ProbabilityTheory.markovKreinUpper`: the unique polynomial `U_k` of degree `≤ 4k`
  interpolating `1_{z ≥ 0}` with zero derivative at every nonzero root of `He_{2k+1}`
  and value `1` at `0`.
* `ProbabilityTheory.markovKreinLower`: the reflected lower sandwich `1 - U_k(-X)`.
* `ProbabilityTheory.wallisGap`: the exact Gaussian `L¹` gap `4 ^ k * (k !) ^ 2 / (2 * k + 1) !`.

## Main results

* `ProbabilityTheory.exists_strictMono_roots_hermite`,
  `ProbabilityTheory.exists_strictMono_posRoots_hermite_odd`: real simple splitting and
  symmetric odd-degree factorization of the probabilists' Hermite polynomials [Szego1975].
* `ProbabilityTheory.exists_unique_markovKreinUpper`,
  `ProbabilityTheory.markovKreinUpper_sub_lower`: Bézout construction, uniqueness, and
  the exact square identity `U_k - L_k = (Q_k / Q_k(0)) ^ 2` [Freud1971].
* `ProbabilityTheory.indicator_Ici_le_markovKreinUpper`,
  `ProbabilityTheory.markovKreinLower_le_indicator_Ioi`: global pointwise sandwiching on `ℝ`
  proved via Rolle root counting and derivative sign alternation.
* `ProbabilityTheory.integral_markovKreinUpper_sub_lower`,
  `ProbabilityTheory.integral_markovKreinUpper`, `ProbabilityTheory.integral_markovKreinLower`:
  exact standard Gaussian expectations and Wallis gap.
* `ProbabilityTheory.wallisGap_le_inv_sqrt`, `ProbabilityTheory.inv_sqrt_le_wallisGap`,
  `ProbabilityTheory.exists_wallisGap_lt`: sharp `Θ(1 / √(k + 1))` bounds and vanishing limit.
* `ProbabilityTheory.abs_measureReal_sub_half_le_of_approx_markovKrein`,
  `ProbabilityTheory.exists_affine_markovKrein_sandwich`,
  `ProbabilityTheory.abs_measureReal_sub_half_le_of_gaussian_moment_eq`:
  approximate and exact `4k`-moment-matching fooling for half-lines on `ℝ`
  [KreinNudelman1977] [DiakonikolasGopalanJaiswalServedioViola2010].

## References

* [I. Diakonikolas, P. Gopalan, R. Jaiswal, R. A. Servedio, E. Viola, *Bounded Independence Fools
  Halfspaces*][DiakonikolasGopalanJaiswalServedioViola2010]
* [G. Freud, *Orthogonal Polynomials*][Freud1971]
* [M. G. Krein, A. A. Nudel'man, *The Markov Moment Problem and Extremal
  Problems*][KreinNudelman1977]
* [G. Szegő, *Orthogonal Polynomials*][Szego1975]
-/

public section

open scoped Polynomial
open Polynomial MeasureTheory

namespace ProbabilityTheory

/-! ### Section 1: Real splitting and odd symmetry of probabilists' Hermite polynomials -/

private noncomputable abbrev hermiteR (n : ℕ) : ℝ[X] :=
  (Polynomial.hermite n).map (algebraMap ℤ ℝ)

private theorem hermiteR_zero : hermiteR 0 = 1 := by
  rw [hermiteR, Polynomial.hermite_zero, Polynomial.C_1, Polynomial.map_one]

private theorem hermiteR_one : hermiteR 1 = X := by
  simp only [hermiteR, Polynomial.hermite_one, Polynomial.map_X]

private theorem hermiteR_succ (n : ℕ) :
    hermiteR (n + 1) = X * hermiteR n - derivative (hermiteR n) := by
  simp only [hermiteR, Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.derivative_map]

private theorem hermiteR_succ_succ (n : ℕ) :
    hermiteR (n + 2) = X * hermiteR (n + 1) - C ((n + 1 : ℕ) : ℝ) * hermiteR n := by
  simp only [hermiteR, Polynomial.hermite_succ_succ, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_add, Polynomial.map_natCast, Polynomial.map_one,
    Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]

private theorem hermiteR_monic (n : ℕ) : (hermiteR n).Monic :=
  (Polynomial.hermite_monic n).map (algebraMap ℤ ℝ)

private theorem hermiteR_natDegree (n : ℕ) : (hermiteR n).natDegree = n := by
  rw [hermiteR, (Polynomial.hermite_monic n).natDegree_map, Polynomial.natDegree_hermite]

private theorem aeval_hermite_eq_eval_hermiteR (n : ℕ) (x : ℝ) :
    Polynomial.aeval x (Polynomial.hermite n) = (hermiteR n).eval x := by
  rw [hermiteR, Polynomial.eval_map, ← Polynomial.aeval_def]

private theorem hermiteR_eval_neg (n : ℕ) (x : ℝ) :
    (hermiteR n).eval (-x) = (-1 : ℝ) ^ n * (hermiteR n).eval x := by
  have h := congrArg (fun p : ℤ[X] => Polynomial.aeval x p) (Polynomial.hermite_comp_neg n)
  simpa only [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X, map_mul, map_pow, map_one,
    aeval_hermite_eq_eval_hermiteR] using h

private theorem sign_prod_sub_of_cut {n : ℕ} (c : Fin n → ℝ) (x : ℝ) (m : ℕ)
    (hlt : ∀ j : Fin n, j.val < m → c j < x)
    (hgt : ∀ j : Fin n, m ≤ j.val → x < c j) :
    0 < (-1 : ℝ) ^ (n - m) * ∏ j : Fin n, (x - c j) := by
  rw [neg_one_pow_mul_prod_sub c x m]
  exact mul_pos
    (Finset.prod_pos fun j hj => sub_pos.mpr (hlt j (Finset.mem_filter.mp hj).2))
    (Finset.prod_pos fun j hj => sub_pos.mpr (hgt j (Finset.mem_filter.mp hj).2))

private theorem eval_derivative_prod_X_sub_C {n : ℕ} (r : Fin n → ℝ) (i : Fin n) :
    (derivative (∏ j : Fin n, (X - C (r j)))).eval (r i) =
      ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
  have hsplit : (∏ j : Fin n, (X - C (r j))) =
      (X - C (r i)) * ∏ j ∈ Finset.univ.erase i, (X - C (r j)) :=
    (Finset.mul_prod_erase Finset.univ (fun j => X - C (r j)) (Finset.mem_univ i)).symm
  rw [hsplit, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero]
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
    add_zero, one_mul, eval_prod]

private theorem eq_C_mul_prod_X_sub_C_of_strictMono_roots {n : ℕ} {p : ℝ[X]} (hp : p ≠ 0)
    (hdeg : p.natDegree ≤ n) {t : Fin n → ℝ} (ht : StrictMono t)
    (hroots : ∀ i, p.eval (t i) = 0) :
    p = C p.leadingCoeff * ∏ i : Fin n, (X - C (t i)) ∧ p.natDegree = n := by
  let s : Finset ℝ := Finset.univ.image t
  have hcard_s : s.card = n := by
    rw [Finset.card_image_of_injective _ ht.injective, Finset.card_univ, Fintype.card_fin]
  have hle : s.val ≤ p.roots := by
    rw [Multiset.le_iff_subset s.nodup]
    intro a ha
    rw [Finset.mem_val, Finset.mem_image] at ha
    obtain ⟨i, -, rfl⟩ := ha
    exact (Polynomial.mem_roots hp).mpr (hroots i)
  have hcard_le : n ≤ p.roots.card := by
    rw [← hcard_s, Finset.card_def]
    exact Multiset.card_le_card hle
  have hroots_le : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  have hdeg_eq : p.natDegree = n := le_antisymm hdeg (le_trans hcard_le hroots_le)
  have hcard_eq : p.roots.card = p.natDegree := le_antisymm hroots_le (hdeg_eq ▸ hcard_le)
  have hs_eq : s.val = p.roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [hcard_eq, hdeg_eq, ← Finset.card_def, hcard_s])
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard_eq
  rw [← hs_eq] at hfac
  have hprod : (Multiset.map (fun a => X - C a) s.val).prod = ∏ i : Fin n, (X - C (t i)) := by
    change ∏ a ∈ s, (X - C a) = ∏ i : Fin n, (X - C (t i))
    exact Finset.prod_image fun i _ j _ hij => ht.injective hij
  rw [hprod] at hfac
  exact ⟨hfac.symm, hdeg_eq⟩

private theorem exists_large_pos_eval_hermiteR (n : ℕ) (hn : 0 < n) (M : ℝ) :
    ∃ B > M, 0 < (hermiteR n).eval B := by
  have hdeg : 0 < (hermiteR n).degree := by
    rw [Polynomial.degree_eq_natDegree (hermiteR_monic n).ne_zero, hermiteR_natDegree]
    exact_mod_cast hn
  have hlead : 0 ≤ (hermiteR n).leadingCoeff := by
    rw [(hermiteR_monic n).leadingCoeff]
    norm_num
  have htend := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlead
  obtain ⟨B₀, hB₀⟩ :=
    Filter.eventually_atTop.mp (htend.eventually (Filter.eventually_gt_atTop (0 : ℝ)))
  refine ⟨max B₀ (M + 1), lt_of_lt_of_le (lt_add_one M) (le_max_right _ _),
    hB₀ _ (le_max_left _ _)⟩

private theorem strictMono_fin_of_lt_succ {n : ℕ} {f : Fin n → ℝ}
    (h : ∀ i (hi : i + 1 < n), f ⟨i, by omega⟩ < f ⟨i + 1, hi⟩) : StrictMono f := by
  intro a b hab
  have hnat : ∀ d i (hi : i + d + 1 < n), f ⟨i, by omega⟩ < f ⟨i + d + 1, hi⟩ := by
    intro d
    induction d with
    | zero =>
      intro i hi
      exact h i hi
    | succ d ih =>
      intro i hi
      exact lt_trans (ih i (by omega)) (h (i + d + 1) hi)
  have hlt : a.val < b.val := hab
  have hstep := hnat (b.val - a.val - 1) a.val (by omega)
  have ha : (⟨a.val, by omega⟩ : Fin n) = a := Fin.ext rfl
  have hb : (⟨a.val + (b.val - a.val - 1) + 1, by omega⟩ : Fin n) = b :=
    Fin.ext (by dsimp; omega)
  rwa [ha, hb] at hstep

private theorem hermiteR_step_sign {m : ℕ} {r : Fin (m + 1) → ℝ} (hr : StrictMono r)
    (hH : hermiteR (m + 1) = ∏ j : Fin (m + 1), (X - C (r j))) (i : Fin (m + 1)) :
    0 < (-1 : ℝ) ^ (m + 1 - i.val) * (hermiteR (m + 2)).eval (r i) := by
  have hev : (hermiteR (m + 2)).eval (r i) = -∏ j ∈ Finset.univ.erase i, (r i - r j) := by
    have hri : (hermiteR (m + 1)).eval (r i) = 0 := by
      rw [hH, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by simp only [eval_sub, eval_X, eval_C, sub_self])
    rw [hermiteR_succ, eval_sub, eval_mul, hri, mul_zero, zero_sub, hH,
      eval_derivative_prod_X_sub_C]
  have hpow : (-1 : ℝ) ^ (m + 1 - i.val) = -((-1 : ℝ) ^ (m - i.val)) := by
    have hle : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
    have hsub : m + 1 - i.val = (m - i.val) + 1 := by omega
    rw [hsub, pow_succ]
    ring
  rw [hev, hpow, neg_mul_neg]
  exact prod_erase_sub_sign_pos hr i

private theorem hermiteR_step_interlacing_roots {m : ℕ} {r : Fin (m + 1) → ℝ} (hr : StrictMono r)
    (hH : hermiteR (m + 1) = ∏ j : Fin (m + 1), (X - C (r j))) :
    ∃ (t0 tlast : ℝ) (tmid : Fin m → ℝ),
      t0 < r ⟨0, by omega⟩ ∧ (hermiteR (m + 2)).eval t0 = 0 ∧
      r ⟨m, by omega⟩ < tlast ∧ (hermiteR (m + 2)).eval tlast = 0 ∧
      (∀ i : Fin m, tmid i ∈ Set.Ioo (r ⟨i.val, by omega⟩) (r ⟨i.val + 1, by omega⟩) ∧
        (hermiteR (m + 2)).eval (tmid i) = 0) := by
  have hsign := hermiteR_step_sign hr hH
  obtain ⟨B, hB_gt, hB_pos⟩ := exists_large_pos_eval_hermiteR (m + 2) (by omega) (r ⟨m, by omega⟩)
  obtain ⟨A, hA_gt, hA_pos⟩ := exists_large_pos_eval_hermiteR (m + 2) (by omega) (-r ⟨0, by omega⟩)
  have hleft_mul :
      (hermiteR (m + 2)).eval (-A) * (hermiteR (m + 2)).eval (r ⟨0, by omega⟩) < 0 := by
    have h0 := hsign ⟨0, by omega⟩
    have hAneg : (-1 : ℝ) ^ (m + 2) * (hermiteR (m + 2)).eval (-A) = (hermiteR (m + 2)).eval A := by
      rw [hermiteR_eval_neg]
      have hsq : (-1 : ℝ) ^ (m + 2) * (-1 : ℝ) ^ (m + 2) = 1 := by
        rw [← mul_pow]
        norm_num
      linear_combination (hermiteR (m + 2)).eval A * hsq
    have hmul_pos : 0 < ((-1 : ℝ) ^ (m + 2) * (hermiteR (m + 2)).eval (-A)) *
        ((-1 : ℝ) ^ (m + 1) * (hermiteR (m + 2)).eval (r ⟨0, by omega⟩)) :=
      mul_pos (hAneg.symm ▸ hA_pos) (by simpa only [Nat.sub_zero] using h0)
    have hpow : (-1 : ℝ) ^ (m + 2) * (-1 : ℝ) ^ (m + 1) = -1 := by
      rw [← pow_add]
      exact Odd.neg_one_pow ⟨m + 1, by omega⟩
    nlinarith
  have hright_mul : (hermiteR (m + 2)).eval (r ⟨m, by omega⟩) * (hermiteR (m + 2)).eval B < 0 := by
    have hm := hsign ⟨m, by omega⟩
    have hsub : m + 1 - m = 1 := by omega
    rw [hsub, pow_one] at hm
    nlinarith
  obtain ⟨t0, ht0_mem, ht0_root⟩ :=
    Cslib.ForMathlib.Polynomial.exists_root_Ioo_of_mul_neg (by linarith) hleft_mul
  obtain ⟨tlast, htlast_mem, htlast_root⟩ :=
    Cslib.ForMathlib.Polynomial.exists_root_Ioo_of_mul_neg hB_gt hright_mul
  have hmid : ∀ i : Fin m, ∃ x ∈ Set.Ioo (r ⟨i.val, by omega⟩) (r ⟨i.val + 1, by omega⟩),
      (hermiteR (m + 2)).eval x = 0 := by
    intro i
    have hi1 := hsign ⟨i.val, by omega⟩
    have hi2 := hsign ⟨i.val + 1, by omega⟩
    have hpow : (-1 : ℝ) ^ (m + 1 - i.val) * (-1 : ℝ) ^ (m + 1 - (i.val + 1)) = -1 := by
      have h1 : m + 1 - i.val = (m - i.val) + 1 := by omega
      have h2 : m + 1 - (i.val + 1) = m - i.val := by omega
      rw [h1, h2, pow_succ]
      have hsq : (-1 : ℝ) ^ (m - i.val) * (-1 : ℝ) ^ (m - i.val) = 1 := by
        rw [← mul_pow]
        norm_num
      linear_combination -hsq
    have hmul_pos := mul_pos hi1 hi2
    have hmul_neg : (hermiteR (m + 2)).eval (r ⟨i.val, by omega⟩) *
        (hermiteR (m + 2)).eval (r ⟨i.val + 1, by omega⟩) < 0 := by nlinarith
    exact Cslib.ForMathlib.Polynomial.exists_root_Ioo_of_mul_neg
      (hr (Fin.mk_lt_mk.mpr (by omega))) hmul_neg
  choose tmid htmid_mem htmid_root using hmid
  exact ⟨t0, tlast, tmid, ht0_mem.right, ht0_root, htlast_mem.left, htlast_root,
    fun i => ⟨htmid_mem i, htmid_root i⟩⟩

private theorem hermiteR_step_roots {m : ℕ} {r : Fin (m + 1) → ℝ} (hr : StrictMono r)
    (hH : hermiteR (m + 1) = ∏ j : Fin (m + 1), (X - C (r j))) :
    ∃ t : Fin (m + 2) → ℝ, StrictMono t ∧
      hermiteR (m + 2) = ∏ j : Fin (m + 2), (X - C (t j)) := by
  obtain ⟨t0, tlast, tmid, ht0_lt, ht0_root, htlast_gt, htlast_root, htmid⟩ :=
    hermiteR_step_interlacing_roots hr hH
  let t : Fin (m + 2) → ℝ := fun j =>
    if h0 : j.val = 0 then t0
    else if hl : j.val = m + 1 then tlast
    else tmid ⟨j.val - 1, by omega⟩
  have ht_lt_r : ∀ j : Fin (m + 1), t ⟨j.val, by omega⟩ < r j := by
    intro j
    by_cases hj0 : j.val = 0
    · simp only [t, hj0, ↓reduceDIte]
      have : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [this]
      exact ht0_lt
    · have hjl : j.val ≠ m + 1 := by omega
      simp only [t, hj0, hjl, ↓reduceDIte]
      have h := (htmid ⟨j.val - 1, by omega⟩).left.right
      have hidx : (⟨j.val - 1 + 1, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp; omega)
      simpa only [hidx] using h
  have hr_lt_t : ∀ j : Fin (m + 1), r j < t ⟨j.val + 1, by omega⟩ := by
    intro j
    have hj0 : j.val + 1 ≠ 0 := by omega
    by_cases hjl : j.val + 1 = m + 1
    · simp only [t, hjl, ↓reduceDIte]
      have : j = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this]
      exact htlast_gt
    · simp only [t, hj0, hjl, ↓reduceDIte]
      have h := (htmid ⟨j.val, by omega⟩).left.left
      have hidx : (⟨j.val + 1 - 1, by omega⟩ : Fin m) = ⟨j.val, by omega⟩ := Fin.ext rfl
      simpa only [hidx] using h
  have ht_mono : StrictMono t :=
    strictMono_fin_of_lt_succ fun n hn =>
      lt_trans (ht_lt_r ⟨n, by omega⟩) (hr_lt_t ⟨n, by omega⟩)
  have ht_roots : ∀ j : Fin (m + 2), (hermiteR (m + 2)).eval (t j) = 0 := by
    intro j
    by_cases h0 : j.val = 0
    · simp only [t, h0, ↓reduceDIte]
      exact ht0_root
    · by_cases hl : j.val = m + 1
      · simp only [t, hl, ↓reduceDIte]
        exact htlast_root
      · simp only [t, h0, hl, ↓reduceDIte]
        exact (htmid ⟨j.val - 1, by omega⟩).right
  have hfac := (eq_C_mul_prod_X_sub_C_of_strictMono_roots (hermiteR_monic (m + 2)).ne_zero
    (le_of_eq (hermiteR_natDegree (m + 2))) ht_mono ht_roots).left
  rw [(hermiteR_monic (m + 2)).leadingCoeff, map_one, one_mul] at hfac
  exact ⟨t, ht_mono, hfac⟩

/-- Every probabilists' Hermite polynomial `He_n` splits over `ℝ` into `n` strictly ordered
simple roots [Szego1975, §3.3]. -/
theorem exists_strictMono_roots_hermite (n : ℕ) :
    ∃ r : Fin n → ℝ, StrictMono r ∧
      (Polynomial.hermite n).map (algebraMap ℤ ℝ) = ∏ i : Fin n, (X - C (r i)) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    change hermiteR 0 = _
    rw [hermiteR_zero, Finset.univ_eq_empty, Finset.prod_empty]
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨fun _ => 0, fun i j hij => by omega, ?_⟩
      change hermiteR 1 = ∏ _ : Fin 1, (X - C (0 : ℝ))
      rw [hermiteR_one, Fin.prod_univ_one, map_zero, sub_zero]
    | succ k =>
      obtain ⟨r, hr, hH⟩ := ih
      exact hermiteR_step_roots hr hH

private theorem strictMono_eq_of_image_eq {n : ℕ} {f g : Fin n → ℝ} (hf : StrictMono f)
    (hg : StrictMono g) (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have hcard : (Finset.univ.image f).card = n := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  exact (Finset.orderEmbOfFin_unique hcard
      (fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)) hf).trans
    (Finset.orderEmbOfFin_unique hcard
      (fun i => him ▸ Finset.mem_image_of_mem g (Finset.mem_univ i)) hg).symm

private theorem prod_X_sub_C_split_odd {k : ℕ} {r : Fin (2 * k + 1) → ℝ} {ρ : Fin k → ℝ}
    (hmid0 : r ⟨k, by omega⟩ = 0)
    (hpos : ∀ j : Fin k, r ⟨k + 1 + j.val, by omega⟩ = ρ j)
    (hneg : ∀ j : Fin k, r ⟨k - 1 - j.val, by omega⟩ = -ρ j) :
    ∏ i : Fin (2 * k + 1), (X - C (r i)) =
      X * (∏ j : Fin k, (X - C (ρ j))) * (∏ j : Fin k, (X + C (ρ j))) := by
  let sMid : Finset (Fin (2 * k + 1)) := {⟨k, by omega⟩}
  let sPos : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun i => k < i.val)
  let sNeg : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun i => i.val < k)
  have hd1 : Disjoint sMid sPos :=
    Finset.disjoint_singleton_left.mpr fun h => lt_irrefl k (Finset.mem_filter.mp h).right
  have hd2 : Disjoint (sMid ∪ sPos) sNeg :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_singleton_left.mpr fun h => lt_irrefl k (Finset.mem_filter.mp h).right,
       Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2⟩
  have hun : (sMid ∪ sPos) ∪ sNeg = Finset.univ := by
    ext i
    simp only [sMid, sPos, sNeg, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy i.val k with h | h | h
    · exact Or.inr h
    · exact Or.inl (Or.inl (Fin.ext h))
    · exact Or.inl (Or.inr h)
  rw [← hun, Finset.prod_union hd2, Finset.prod_union hd1, Finset.prod_singleton, hmid0, map_zero,
    sub_zero]
  have hpPos : ∏ i ∈ sPos, (X - C (r i)) = ∏ j : Fin k, (X - C (ρ j)) := by
    refine Finset.prod_bij (fun i hi => ⟨i.val - (k + 1), by
        have hlt := i.isLt
        have hgt := (Finset.mem_filter.mp hi).right
        omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ heq => by
        have h1 := (Finset.mem_filter.mp hi₁).right
        have h2 := (Finset.mem_filter.mp hi₂).right
        have hv : i₁.val - (k + 1) = i₂.val - (k + 1) := congrArg Fin.val heq
        exact Fin.ext (by omega))
      (fun j _ => ⟨⟨k + 1 + j.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
      (fun i hi => by
        have hgt := (Finset.mem_filter.mp hi).right
        have hidx : i = ⟨k + 1 + (i.val - (k + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
        conv_lhs => rw [hidx]
        rw [hpos ⟨i.val - (k + 1), by have := i.isLt; omega⟩])
  have hpNeg : ∏ i ∈ sNeg, (X - C (r i)) = ∏ j : Fin k, (X + C (ρ j)) := by
    refine Finset.prod_bij (fun i hi => ⟨k - 1 - i.val, by
        have hlt := (Finset.mem_filter.mp hi).right
        omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ heq => by
        have h1 := (Finset.mem_filter.mp hi₁).right
        have h2 := (Finset.mem_filter.mp hi₂).right
        have hv : k - 1 - i₁.val = k - 1 - i₂.val := congrArg Fin.val heq
        exact Fin.ext (by omega))
      (fun j _ => ⟨⟨k - 1 - j.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
      (fun i hi => by
        have hlt := (Finset.mem_filter.mp hi).right
        have hidx : i = ⟨k - 1 - (k - 1 - i.val), by omega⟩ := Fin.ext (by dsimp; omega)
        conv_lhs => rw [hidx]
        rw [hneg ⟨k - 1 - i.val, by omega⟩, map_neg, sub_neg_eq_add])
  rw [hpPos, hpNeg]

/-- Every odd-degree probabilists' Hermite polynomial `He_{2k+1}` factors symmetrically over `ℝ`
as `X * (∏ j, (X - C (ρ j))) * (∏ j, (X + C (ρ j)))` with `0 < ρ 0 < ... < ρ (k - 1)`
[Szego1975, §3.3]. -/
theorem exists_strictMono_posRoots_hermite_odd (k : ℕ) :
    ∃ ρ : Fin k → ℝ, StrictMono ρ ∧ (∀ j, 0 < ρ j) ∧
      (Polynomial.hermite (2 * k + 1)).map (algebraMap ℤ ℝ) =
        X * (∏ j : Fin k, (X - C (ρ j))) * (∏ j : Fin k, (X + C (ρ j))) := by
  obtain ⟨r, hr, hH⟩ := exists_strictMono_roots_hermite (2 * k + 1)
  let r' : Fin (2 * k + 1) → ℝ := fun i => -r i.rev
  have hr' : StrictMono r' := fun i j hij => neg_lt_neg (hr (Fin.rev_lt_rev.mpr hij))
  have hroot_iff : ∀ x : ℝ, (hermiteR (2 * k + 1)).eval x = 0 ↔ x ∈ Finset.univ.image r := by
    intro x
    rw [hermiteR, hH, eval_prod, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero, Finset.mem_image]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
  have him : Finset.univ.image r = Finset.univ.image r' := by
    have hsub : Finset.univ.image r' ⊆ Finset.univ.image r := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      rw [← hroot_iff]
      have hri : (hermiteR (2 * k + 1)).eval (r i.rev) = 0 :=
        (hroot_iff _).mpr (Finset.mem_image_of_mem r (Finset.mem_univ i.rev))
      rw [hermiteR_eval_neg, hri, mul_zero]
    exact (Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ hr.injective,
        Finset.card_image_of_injective _ hr'.injective])).symm
  have hsym : r = r' := strictMono_eq_of_image_eq hr hr' him
  have hmid0 : r ⟨k, by omega⟩ = 0 := by
    have h := congrFun hsym ⟨k, by omega⟩
    have hrev : (⟨k, by omega⟩ : Fin (2 * k + 1)).rev = ⟨k, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    dsimp only [r'] at h
    rw [hrev] at h
    linarith
  let ρ : Fin k → ℝ := fun j => r ⟨k + 1 + j.val, by omega⟩
  have hρ_mono : StrictMono ρ := fun i j hij => hr (Fin.mk_lt_mk.mpr (by omega))
  have hρ_pos : ∀ j : Fin k, 0 < ρ j := fun j => by
    rw [← hmid0]
    exact hr (Fin.mk_lt_mk.mpr (by omega))
  have hneg_r : ∀ j : Fin k, r ⟨k - 1 - j.val, by omega⟩ = -ρ j := by
    intro j
    have h := congrFun hsym ⟨k - 1 - j.val, by omega⟩
    have hrev : (⟨k - 1 - j.val, by omega⟩ : Fin (2 * k + 1)).rev = ⟨k + 1 + j.val, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; omega)
    simpa only [r', hrev, ρ] using h
  exact ⟨ρ, hρ_mono, hρ_pos, hH.trans (prod_X_sub_C_split_odd hmid0 (fun _ => rfl) hneg_r)⟩

/-! ### Section 2: Canonical Markov–Krein Hermite interpolation and exact difference -/

private theorem isCoprime_X_sub_C_of_ne {a b : ℝ} (hab : a ≠ b) :
    IsCoprime (X - C a : ℝ[X]) (X - C b) := by
  refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h : C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b) = C ((b - a)⁻¹ * (b - a)) := by
    rw [map_mul, map_sub]
    ring
  rw [h, inv_mul_cancel₀ hba, map_one]

private theorem sq_X_sub_C_dvd_iff (p : ℝ[X]) (r : ℝ) :
    (X - C r) ^ 2 ∣ p ↔ p.eval r = 0 ∧ (derivative p).eval r = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨by simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self,
        zero_pow two_ne_zero, zero_mul], ?_⟩
    rw [derivative_mul, sq, derivative_mul, derivative_sub, derivative_X, derivative_C]
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero, zero_mul,
      add_zero]
  · rintro ⟨hr, hdr⟩
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    have hq0 : q.eval r = 0 := by
      have hd := congrArg (Polynomial.eval r) (congrArg derivative hq)
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C] at hd
      simpa only [hdr, sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C,
        sub_self, zero_mul, add_zero] using hd.symm
    obtain ⟨s, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
    exact ⟨s, by rw [hq]; ring⟩

private theorem isCoprime_X_mul_pos_sq_neg_sq {k : ℕ} {ρ : Fin k → ℝ} (hρ_pos : ∀ j, 0 < ρ j) :
    IsCoprime (X * (∏ j : Fin k, (X - C (ρ j))) ^ 2) ((∏ j : Fin k, (X + C (ρ j))) ^ 2) := by
  have hX : IsCoprime (X : ℝ[X]) (∏ j : Fin k, (X + C (ρ j))) := by
    refine IsCoprime.prod_right fun j _ => ?_
    have h := isCoprime_X_sub_C_of_ne (a := 0) (b := -ρ j) (by linarith [hρ_pos j])
    simpa only [map_zero, sub_zero, map_neg, sub_neg_eq_add] using h
  have hP : IsCoprime (∏ i : Fin k, (X - C (ρ i))) (∏ j : Fin k, (X + C (ρ j))) := by
    refine IsCoprime.prod_left fun i _ => IsCoprime.prod_right fun j _ => ?_
    have h := isCoprime_X_sub_C_of_ne (a := ρ i) (b := -ρ j) (by linarith [hρ_pos i, hρ_pos j])
    simpa only [map_neg, sub_neg_eq_add] using h
  exact (hX.pow_right).mul_left (hP.pow_left.pow_right)

private theorem exists_bezout_upper {k : ℕ} {ρ : Fin k → ℝ} (hρ_pos : ∀ j, 0 < ρ j) :
    ∃ U : ℝ[X], U.natDegree ≤ 4 * k ∧
      (∏ j : Fin k, (X + C (ρ j))) ^ 2 ∣ U ∧
      X * (∏ j : Fin k, (X - C (ρ j))) ^ 2 ∣ U - 1 := by
  let Ppos : ℝ[X] := ∏ j : Fin k, (X - C (ρ j))
  let Pneg : ℝ[X] := ∏ j : Fin k, (X + C (ρ j))
  have hPpos_monic : Ppos.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hPneg_monic : Pneg.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => monic_X_add_C _
  have hPpos_deg : Ppos.natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  have hPneg_deg : Pneg.natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => monic_X_add_C _]
    simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  let D : ℝ[X] := X * Ppos ^ 2
  have hD_monic : D.Monic := monic_X.mul (hPpos_monic.pow 2)
  have hD_deg : D.natDegree = 2 * k + 1 := by
    dsimp only [D]
    rw [monic_X.natDegree_mul (hPpos_monic.pow 2), natDegree_X, hPpos_monic.natDegree_pow,
      hPpos_deg]
    omega
  have hD_ne_one : D ≠ 1 := by
    intro h
    have := congrArg Polynomial.natDegree h
    rw [hD_deg, natDegree_one] at this
    omega
  obtain ⟨A, B, hAB⟩ := isCoprime_X_mul_pos_sq_neg_sq hρ_pos
  let B₀ : ℝ[X] := B %ₘ D
  have hB₀_lt : B₀.natDegree < 2 * k + 1 :=
    hD_deg ▸ Polynomial.natDegree_modByMonic_lt B hD_monic hD_ne_one
  refine ⟨B₀ * Pneg ^ 2, by nat_degree, ⟨B₀, mul_comm _ _⟩, ?_⟩
  · refine ⟨-(A + (B /ₘ D) * Pneg ^ 2), ?_⟩
    have hmod : B₀ + D * (B /ₘ D) = B := Polynomial.modByMonic_add_div B D
    have hAB' : A * D + B * Pneg ^ 2 = 1 := hAB
    linear_combination hmod * Pneg ^ 2 + hAB'

private theorem eval_hermite_odd_eq_zero_iff {k : ℕ} {ρ : Fin k → ℝ}
    (hH : hermiteR (2 * k + 1) = X * (∏ j : Fin k, (X - C (ρ j))) * (∏ j : Fin k, (X + C (ρ j))))
    (x : ℝ) :
    Polynomial.aeval x (Polynomial.hermite (2 * k + 1)) = 0 ↔
      x = 0 ∨ (∃ j : Fin k, x = ρ j) ∨ (∃ j : Fin k, x = -ρ j) := by
  rw [aeval_hermite_eq_eval_hermiteR, hH]
  simp only [eval_mul, eval_X, eval_prod, eval_sub, eval_add, eval_C, mul_eq_zero,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
  constructor
  · rintro ((rfl | ⟨j, hj⟩) | ⟨j, hj⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨j, hj⟩)
    · exact Or.inr (Or.inr ⟨j, by linarith⟩)
  · rintro (rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ⟨j, rfl⟩)
    · exact Or.inr ⟨j, by ring⟩

private theorem dvd_sq_prod_of_roots_deriv {k : ℕ} {a : Fin k → ℝ} (ha : Function.Injective a)
    (p : ℝ[X]) (h : ∀ j : Fin k, p.eval (a j) = 0 ∧ (derivative p).eval (a j) = 0) :
    (∏ j : Fin k, (X - C (a j))) ^ 2 ∣ p := by
  rw [← Finset.prod_pow]
  refine Finset.prod_dvd_of_coprime ?_ fun j _ => (sq_X_sub_C_dvd_iff p (a j)).mpr (h j)
  intro i _ j _ hij
  exact (isCoprime_X_sub_C_of_ne (fun heq => hij (ha heq))).pow_left.pow_right

private theorem dvd_sq_neg_prod_of_roots_deriv {k : ℕ} {ρ : Fin k → ℝ} (hρ : Function.Injective ρ)
    (p : ℝ[X]) (h : ∀ j : Fin k, p.eval (-ρ j) = 0 ∧ (derivative p).eval (-ρ j) = 0) :
    (∏ j : Fin k, (X + C (ρ j))) ^ 2 ∣ p := by
  have hd := dvd_sq_prod_of_roots_deriv (neg_injective.comp hρ) p h
  simpa only [Function.comp_apply, map_neg, sub_neg_eq_add] using hd

private theorem natDegree_X_mul_pos_sq_neg_sq {k : ℕ} (ρ : Fin k → ℝ) :
    ((X * (∏ j : Fin k, (X - C (ρ j))) ^ 2) * (∏ j : Fin k, (X + C (ρ j))) ^ 2).natDegree =
      4 * k + 1 := by
  have hPneg_monic : (∏ j : Fin k, (X + C (ρ j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => monic_X_add_C _
  have hPpos_monic : (∏ j : Fin k, (X - C (ρ j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have h1 : (∏ j : Fin k, (X - C (ρ j))).natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have h2 : (∏ j : Fin k, (X + C (ρ j))).natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => monic_X_add_C _]
    simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  rw [(monic_X.mul (hPpos_monic.pow 2)).natDegree_mul (hPneg_monic.pow 2),
    monic_X.natDegree_mul (hPpos_monic.pow 2), natDegree_X,
    hPpos_monic.natDegree_pow, hPneg_monic.natDegree_pow, h1, h2]
  omega

private theorem markovKreinUpper_eq_of_spec {k : ℕ} {ρ : Fin k → ℝ} (hρ_mono : StrictMono ρ)
    (hρ_pos : ∀ j, 0 < ρ j)
    (hH : (Polynomial.hermite (2 * k + 1)).map (algebraMap ℤ ℝ) =
      X * (∏ j : Fin k, (X - C (ρ j))) * (∏ j : Fin k, (X + C (ρ j))))
    {U p : ℝ[X]} (hU_deg : U.natDegree ≤ 4 * k)
    (hU_neg : (∏ j : Fin k, (X + C (ρ j))) ^ 2 ∣ U)
    (hU_pos : X * (∏ j : Fin k, (X - C (ρ j))) ^ 2 ∣ U - 1)
    (hp_deg : p.natDegree ≤ 4 * k) (hp0 : p.eval 0 = 1)
    (hp_neg : ∀ r < 0, Polynomial.aeval r (Polynomial.hermite (2 * k + 1)) = 0 →
      p.eval r = 0 ∧ (derivative p).eval r = 0)
    (hp_pos : ∀ r > 0, Polynomial.aeval r (Polynomial.hermite (2 * k + 1)) = 0 →
      p.eval r = 1 ∧ (derivative p).eval r = 0) :
    p = U := by
  have hneg_dvd : (∏ j : Fin k, (X + C (ρ j))) ^ 2 ∣ p - U :=
    dvd_sub (dvd_sq_neg_prod_of_roots_deriv hρ_mono.injective p fun j =>
      hp_neg (-ρ j) (neg_lt_zero.mpr (hρ_pos j))
        ((eval_hermite_odd_eq_zero_iff hH _).mpr (Or.inr (Or.inr ⟨j, rfl⟩)))) hU_neg
  have hpos_dvd : X * (∏ j : Fin k, (X - C (ρ j))) ^ 2 ∣ p - U := by
    have hsub : p - U = (p - 1) - (U - 1) := by ring
    rw [hsub]
    refine dvd_sub ?_ hU_pos
    have hX_dvd : X ∣ p - 1 := by
      rw [← sub_zero (X : ℝ[X]), ← map_zero C, Polynomial.dvd_iff_isRoot, IsRoot.def,
        eval_sub, eval_one, hp0, sub_self]
    have hP_dvd : (∏ j : Fin k, (X - C (ρ j))) ^ 2 ∣ p - 1 := by
      refine dvd_sq_prod_of_roots_deriv hρ_mono.injective (p - 1) fun j => ?_
      have ⟨h1, h2⟩ := hp_pos (ρ j) (hρ_pos j)
        ((eval_hermite_odd_eq_zero_iff hH _).mpr (Or.inr (Or.inl ⟨j, rfl⟩)))
      exact ⟨by simp only [eval_sub, eval_one, h1, sub_self],
        by simp only [derivative_sub, derivative_one, sub_zero, h2]⟩
    have hcop : IsCoprime (X : ℝ[X]) ((∏ j : Fin k, (X - C (ρ j))) ^ 2) :=
      (IsCoprime.prod_right fun j _ => by
        simpa only [map_zero, sub_zero] using
          isCoprime_X_sub_C_of_ne (a := 0) (b := ρ j) (ne_of_lt (hρ_pos j))).pow_right
    exact hcop.mul_dvd hX_dvd hP_dvd
  have hall_dvd :
      (X * (∏ j : Fin k, (X - C (ρ j))) ^ 2) * (∏ j : Fin k, (X + C (ρ j))) ^ 2 ∣ p - U :=
    (isCoprime_X_mul_pos_sq_neg_sq hρ_pos).mul_dvd hpos_dvd hneg_dvd
  by_contra hne
  have hdeg_le := Polynomial.natDegree_le_of_dvd hall_dvd (sub_ne_zero.mpr hne)
  have hbig_deg := natDegree_X_mul_pos_sq_neg_sq ρ
  have hsub_deg : (p - U).natDegree ≤ 4 * k := by nat_degree
  omega

/-- Existence and uniqueness of the canonical degree-`≤ 4k` Markov–Krein upper sandwich
interpolating `1_{z ≥ 0}` with zero derivative at all nonzero roots of `He_{2k+1}` and
value `1` at `0` [Freud1971, §I.5]. -/
theorem exists_unique_markovKreinUpper (k : ℕ) :
    ∃! p : ℝ[X], p.natDegree ≤ 4 * k ∧ p.eval 0 = 1 ∧
      (∀ r < 0, Polynomial.aeval r (Polynomial.hermite (2 * k + 1)) = 0 →
        p.eval r = 0 ∧ (derivative p).eval r = 0) ∧
      (∀ r > 0, Polynomial.aeval r (Polynomial.hermite (2 * k + 1)) = 0 →
        p.eval r = 1 ∧ (derivative p).eval r = 0) := by
  obtain ⟨ρ, hρ_mono, hρ_pos, hH⟩ := exists_strictMono_posRoots_hermite_odd k
  obtain ⟨U, hU_deg, hU_neg, hU_pos⟩ := exists_bezout_upper hρ_pos
  refine ⟨U, ⟨hU_deg, ?_, ?_, ?_⟩, ?_⟩
  · have hX : X - C (0 : ℝ) ∣ U - 1 := by
      simpa only [map_zero, sub_zero] using dvd_trans (dvd_mul_right X _) hU_pos
    have h0 := Polynomial.dvd_iff_isRoot.mp hX
    simpa only [IsRoot.def, eval_sub, eval_one, sub_eq_zero] using h0
  · intro r hr hroot
    rcases (eval_hermite_odd_eq_zero_iff hH r).mp hroot with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact absurd hr (lt_irrefl 0)
    · exact absurd (hρ_pos j) (not_lt.mpr hr.le)
    · have hfac : (X - C (-ρ j)) ^ 2 ∣ U := by
        refine dvd_trans ?_ hU_neg
        rw [map_neg, sub_neg_eq_add, ← Finset.prod_pow]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      exact (sq_X_sub_C_dvd_iff U (-ρ j)).mp hfac
  · intro r hr hroot
    rcases (eval_hermite_odd_eq_zero_iff hH r).mp hroot with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact absurd hr (lt_irrefl 0)
    · have hfac : (X - C (ρ j)) ^ 2 ∣ U - 1 := by
        refine dvd_trans ?_ (dvd_trans (dvd_mul_left _ X) hU_pos)
        rw [← Finset.prod_pow]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have ⟨h1, h2⟩ := (sq_X_sub_C_dvd_iff (U - 1) (ρ j)).mp hfac
      exact ⟨by simpa only [eval_sub, eval_one, sub_eq_zero] using h1,
        by simpa only [derivative_sub, derivative_one, sub_zero] using h2⟩
    · exact absurd (hρ_pos j) (by linarith)
  · rintro p ⟨hp_deg, hp0, hp_neg, hp_pos⟩
    exact markovKreinUpper_eq_of_spec hρ_mono hρ_pos hH hU_deg hU_neg hU_pos
      hp_deg hp0 hp_neg hp_pos

/-- The canonical degree-`4k` Markov–Krein upper Hermite sandwiching polynomial `U_k`. -/
noncomputable def markovKreinUpper (k : ℕ) : ℝ[X] :=
  (exists_unique_markovKreinUpper k).choose

/-- The canonical degree-`4k` Markov–Krein lower Hermite sandwiching polynomial
`L_k(X) = 1 - U_k(-X)`. -/
@[expose] noncomputable def markovKreinLower (k : ℕ) : ℝ[X] :=
  1 - (markovKreinUpper k).comp (-X)

/-- The monic degree-`2k` odd-Hermite quotient polynomial `Q_k = He_{2k+1} / X`, defined
recursively by `Q_0 = 1` and `Q_{k+1} = He_{2k+2} - (2k + 2) Q_k`. -/
@[expose] noncomputable def hermiteOddQuot : ℕ → ℝ[X]
  | 0 => 1
  | k + 1 =>
    (Polynomial.hermite (2 * k + 2)).map (algebraMap ℤ ℝ) -
      C ((2 * k + 2 : ℕ) : ℝ) * hermiteOddQuot k

private theorem markovKreinUpper_spec (k : ℕ) :
    (markovKreinUpper k).natDegree ≤ 4 * k ∧
      (markovKreinUpper k).eval 0 = 1 ∧
      (∀ r < 0, Polynomial.aeval r (Polynomial.hermite (2 * k + 1)) = 0 →
        (markovKreinUpper k).eval r = 0 ∧ (derivative (markovKreinUpper k)).eval r = 0) ∧
      (∀ r > 0, Polynomial.aeval r (Polynomial.hermite (2 * k + 1)) = 0 →
        (markovKreinUpper k).eval r = 1 ∧ (derivative (markovKreinUpper k)).eval r = 0) :=
  (exists_unique_markovKreinUpper k).choose_spec.left

/-- Uniqueness characterization of `markovKreinUpper k`. -/
theorem markovKreinUpper_unique {k : ℕ} {p : ℝ[X]}
    (hdeg : p.natDegree ≤ 4 * k) (h0 : p.eval 0 = 1)
    (hneg : ∀ r < 0, Polynomial.aeval r (Polynomial.hermite (2 * k + 1)) = 0 →
      p.eval r = 0 ∧ (derivative p).eval r = 0)
    (hpos : ∀ r > 0, Polynomial.aeval r (Polynomial.hermite (2 * k + 1)) = 0 →
      p.eval r = 1 ∧ (derivative p).eval r = 0) :
    p = markovKreinUpper k :=
  (exists_unique_markovKreinUpper k).choose_spec.right p ⟨hdeg, h0, hneg, hpos⟩

private theorem markovKreinUpper_natDegree_le (k : ℕ) : (markovKreinUpper k).natDegree ≤ 4 * k :=
  (markovKreinUpper_spec k).left

private theorem markovKreinLower_natDegree_le (k : ℕ) : (markovKreinLower k).natDegree ≤ 4 * k := by
  have _ := markovKreinUpper_natDegree_le k
  nat_degree [markovKreinLower]

/-- Value at the origin: `(markovKreinUpper k).eval 0 = 1`. -/
theorem markovKreinUpper_eval_zero (k : ℕ) : (markovKreinUpper k).eval 0 = 1 :=
  (markovKreinUpper_spec k).right.left

/-- Interpolation at negative roots of `He_{2k+1}`: `U_k(r) = 0` and `U_k'(r) = 0`. -/
theorem markovKreinUpper_of_root_neg {k : ℕ} {r : ℝ} (hr : r < 0)
    (hroot : Polynomial.aeval r (Polynomial.hermite (2 * k + 1)) = 0) :
    (markovKreinUpper k).eval r = 0 ∧ (derivative (markovKreinUpper k)).eval r = 0 :=
  (markovKreinUpper_spec k).right.right.left r hr hroot

/-- Interpolation at positive roots of `He_{2k+1}`: `U_k(r) = 1` and `U_k'(r) = 0`. -/
theorem markovKreinUpper_of_root_pos {k : ℕ} {r : ℝ} (hr : 0 < r)
    (hroot : Polynomial.aeval r (Polynomial.hermite (2 * k + 1)) = 0) :
    (markovKreinUpper k).eval r = 1 ∧ (derivative (markovKreinUpper k)).eval r = 0 :=
  (markovKreinUpper_spec k).right.right.right r hr hroot

/-- Value at the origin: `(markovKreinLower k).eval 0 = 0`. -/
theorem markovKreinLower_eval_zero (k : ℕ) : (markovKreinLower k).eval 0 = 0 := by
  simp only [markovKreinLower, eval_sub, eval_one, eval_comp, eval_neg, eval_X, neg_zero,
    markovKreinUpper_eval_zero, sub_self]

/-- Base case `k = 0`: `markovKreinUpper 0 = 1`. -/
theorem markovKreinUpper_zero : markovKreinUpper 0 = 1 := by
  symm
  refine markovKreinUpper_unique (by simp only [natDegree_one, Nat.zero_le])
    (by simp only [eval_one]) ?_ ?_
  · intro r hr hroot
    simp only [Nat.mul_zero, zero_add, hermite_one, aeval_X] at hroot
    exact absurd hroot (ne_of_lt hr)
  · intro r hr hroot
    simp only [Nat.mul_zero, zero_add, hermite_one, aeval_X] at hroot
    exact absurd hroot (ne_of_gt hr)

/-- Base case `k = 0`: `markovKreinLower 0 = 0`. -/
theorem markovKreinLower_zero : markovKreinLower 0 = 0 := by
  simp only [markovKreinLower, markovKreinUpper_zero, one_comp, sub_self]

/-- Exact quotient identity `X * hermiteOddQuot k = He_{2k+1}`. -/
theorem X_mul_hermiteOddQuot (k : ℕ) :
    X * hermiteOddQuot k = (Polynomial.hermite (2 * k + 1)).map (algebraMap ℤ ℝ) := by
  induction k with
  | zero =>
    simp only [hermiteOddQuot, mul_one, Nat.mul_zero, zero_add, hermite_one, map_X]
  | succ k ih =>
    change X * (hermiteR (2 * k + 2) - C ((2 * k + 2 : ℕ) : ℝ) * hermiteOddQuot k) =
      hermiteR (2 * k + 3)
    have hrec := hermiteR_succ_succ (2 * k + 1)
    have h2k3 : 2 * k + 1 + 2 = 2 * k + 3 := by omega
    have h2k2 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
    rw [h2k3, h2k2] at hrec
    change X * hermiteOddQuot k = hermiteR (2 * k + 1) at ih
    rw [hrec, mul_sub, ← ih]
    ring

private theorem hermiteOddQuot_monic (k : ℕ) : (hermiteOddQuot k).Monic := by
  have hX := X_mul_hermiteOddQuot k
  have hm : (X * hermiteOddQuot k).Monic := hX.symm ▸ hermiteR_monic (2 * k + 1)
  exact monic_X.of_mul_monic_left hm

private theorem hermiteOddQuot_natDegree (k : ℕ) : (hermiteOddQuot k).natDegree = 2 * k := by
  have hX := X_mul_hermiteOddQuot k
  have hdeg := congrArg Polynomial.natDegree hX
  rw [monic_X.natDegree_mul (hermiteOddQuot_monic k), natDegree_X, hermiteR_natDegree] at hdeg
  omega

private theorem hermiteOddQuot_eval_zero_mul (k : ℕ) :
    (hermiteOddQuot k).eval 0 * ((2 ^ k * k.factorial : ℕ) : ℝ) =
      (-1 : ℝ) ^ k * ((2 * k + 1).factorial : ℝ) := by
  have hq0 : (hermiteOddQuot k).eval 0 =
      ((Polynomial.hermite (2 * k + 1)).coeff 1 : ℝ) := by
    have h1 := congrArg (fun p : ℝ[X] => p.coeff 1) (X_mul_hermiteOddQuot k)
    simpa only [coeff_X_mul, coeff_zero_eq_eval_zero, coeff_map, eq_intCast] using h1
  have hexp := Polynomial.coeff_hermite_explicit k 1
  rw [Nat.choose_one_right] at hexp
  have hfac : (2 * k + 1).factorial =
      (2 * k + 1) * (2 * k - 1).doubleFactorial * (2 ^ k * k.factorial) := by
    rw [Nat.factorial_eq_mul_doubleFactorial (2 * k), Nat.doubleFactorial_add_one (2 * k),
      Nat.doubleFactorial_two_mul k]
  rw [hq0, hexp, hfac]
  push_cast
  ring

private theorem hermiteOddQuot_eval_zero_ne_zero (k : ℕ) : (hermiteOddQuot k).eval 0 ≠ 0 := by
  intro h0
  have h := hermiteOddQuot_eval_zero_mul k
  rw [h0, zero_mul] at h
  have hrhs : (-1 : ℝ) ^ k * ((2 * k + 1).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact hrhs h.symm

private theorem comp_neg_X_prod_X_sub_C_sq {k : ℕ} (a : Fin k → ℝ) :
    ((∏ j : Fin k, (X - C (a j))) ^ 2).comp (-X) = (∏ j : Fin k, (X + C (a j))) ^ 2 := by
  rw [pow_comp, prod_comp]
  have hinner : ∏ j : Fin k, (X - C (a j)).comp (-X) =
      (-1 : ℝ[X]) ^ k * ∏ j : Fin k, (X + C (a j)) := by
    calc ∏ j : Fin k, (X - C (a j)).comp (-X)
        = ∏ j : Fin k, -(X + C (a j)) := Finset.prod_congr rfl fun j _ => by
            simp only [sub_comp, X_comp, C_comp]
            ring
      _ = (-1 : ℝ[X]) ^ k * ∏ j : Fin k, (X + C (a j)) := by
            rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  rw [hinner, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow, one_mul]

private theorem hermiteOddQuot_sq_dvd_markovKreinUpper_sub_lower (k : ℕ) :
    hermiteOddQuot k ^ 2 ∣ markovKreinUpper k - markovKreinLower k := by
  obtain ⟨ρ, hρ_mono, hρ_pos, hH⟩ := exists_strictMono_posRoots_hermite_odd k
  have hQ_eq : hermiteOddQuot k =
      (∏ j : Fin k, (X - C (ρ j))) * (∏ j : Fin k, (X + C (ρ j))) := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
    rw [X_mul_hermiteOddQuot, hH, mul_assoc]
  have hU_neg : (∏ j : Fin k, (X + C (ρ j))) ^ 2 ∣ markovKreinUpper k :=
    dvd_sq_neg_prod_of_roots_deriv hρ_mono.injective (markovKreinUpper k) fun j =>
      markovKreinUpper_of_root_neg (neg_lt_zero.mpr (hρ_pos j))
        ((eval_hermite_odd_eq_zero_iff hH _).mpr (Or.inr (Or.inr ⟨j, rfl⟩)))
  have hU_pos : (∏ j : Fin k, (X - C (ρ j))) ^ 2 ∣ markovKreinUpper k - 1 :=
    dvd_sq_prod_of_roots_deriv hρ_mono.injective (markovKreinUpper k - 1) fun j => by
      have ⟨h1, h2⟩ := markovKreinUpper_of_root_pos (hρ_pos j)
        ((eval_hermite_odd_eq_zero_iff hH _).mpr (Or.inr (Or.inl ⟨j, rfl⟩)))
      exact ⟨by simp only [eval_sub, eval_one, h1, sub_self],
        by simp only [derivative_sub, derivative_one, sub_zero, h2]⟩
  have hcomp_prod_pos := comp_neg_X_prod_X_sub_C_sq ρ
  have hcomp_prod_neg :
      ((∏ j : Fin k, (X + C (ρ j))) ^ 2).comp (-X) = (∏ j : Fin k, (X - C (ρ j))) ^ 2 := by
    simpa only [map_neg, sub_neg_eq_add, ← sub_eq_add_neg] using
      comp_neg_X_prod_X_sub_C_sq (fun j => -ρ j)
  have hL_neg : (∏ j : Fin k, (X + C (ρ j))) ^ 2 ∣ markovKreinLower k := by
    obtain ⟨q, hq⟩ := hU_pos
    refine ⟨-q.comp (-X), ?_⟩
    have hc := congrArg (fun f : ℝ[X] => f.comp (-X)) hq
    simp only [sub_comp, one_comp, mul_comp, hcomp_prod_pos] at hc
    rw [markovKreinLower]
    linear_combination -hc
  have hL_pos : (∏ j : Fin k, (X - C (ρ j))) ^ 2 ∣ markovKreinLower k - 1 := by
    obtain ⟨q, hq⟩ := hU_neg
    refine ⟨-q.comp (-X), ?_⟩
    have hc := congrArg (fun f : ℝ[X] => f.comp (-X)) hq
    simp only [mul_comp, hcomp_prod_neg] at hc
    rw [markovKreinLower]
    linear_combination -hc
  have hdvd_pos : (∏ j : Fin k, (X - C (ρ j))) ^ 2 ∣ markovKreinUpper k - markovKreinLower k := by
    have hsub : markovKreinUpper k - markovKreinLower k =
        (markovKreinUpper k - 1) - (markovKreinLower k - 1) := by ring
    rw [hsub]
    exact dvd_sub hU_pos hL_pos
  have hcop : IsCoprime ((∏ j : Fin k, (X - C (ρ j))) ^ 2) ((∏ j : Fin k, (X + C (ρ j))) ^ 2) :=
    (IsCoprime.prod_left fun i _ => IsCoprime.prod_right fun j _ => by
      simpa only [map_neg, sub_neg_eq_add] using
        isCoprime_X_sub_C_of_ne (a := ρ i) (b := -ρ j)
          (by linarith [hρ_pos i, hρ_pos j])).pow_left.pow_right
  rw [hQ_eq, mul_pow]
  exact hcop.mul_dvd hdvd_pos (dvd_sub hU_neg hL_neg)

/-- Exact square difference formula: `U_k - L_k = (Q_k / Q_k(0)) ^ 2` [Freud1971, §I.5]. -/
theorem markovKreinUpper_sub_lower (k : ℕ) :
    markovKreinUpper k - markovKreinLower k =
      C (((hermiteOddQuot k).eval 0 ^ 2)⁻¹) * hermiteOddQuot k ^ 2 := by
  obtain ⟨R, hR⟩ := hermiteOddQuot_sq_dvd_markovKreinUpper_sub_lower k
  have hR_ne : R ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hR
    have hev := congrArg (Polynomial.eval 0) hR
    simp only [eval_sub, markovKreinUpper_eval_zero, markovKreinLower_eval_zero, sub_zero,
      eval_zero] at hev
    norm_num at hev
  have hQ2_monic : (hermiteOddQuot k ^ 2).Monic := (hermiteOddQuot_monic k).pow 2
  have hR_deg : R.natDegree = 0 := by
    have hdeg_le : (markovKreinUpper k - markovKreinLower k).natDegree ≤ 4 * k :=
      le_trans (natDegree_sub_le _ _) (max_le (markovKreinUpper_natDegree_le k)
        (markovKreinLower_natDegree_le k))
    rw [hR, hQ2_monic.natDegree_mul' hR_ne, (hermiteOddQuot_monic k).natDegree_pow,
      hermiteOddQuot_natDegree] at hdeg_le
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg] at hR
  have hR0 : R.coeff 0 = ((hermiteOddQuot k).eval 0 ^ 2)⁻¹ := by
    have hev := congrArg (Polynomial.eval 0) hR
    simp only [eval_sub, markovKreinUpper_eval_zero, markovKreinLower_eval_zero, sub_zero,
      eval_mul, eval_pow, eval_C] at hev
    exact eq_inv_of_mul_eq_one_right hev.symm
  rw [hR, hR0, mul_comm]

/-! ### Section 3: Pointwise sandwiching on all of `ℝ` via Rolle root counting -/

private theorem exists_adj_Icc_of_strictMono' {n : ℕ} (hn : 0 < n) {c : Fin (n + 1) → ℝ}
    (hc : StrictMono c) {x : ℝ} (hlo : c 0 ≤ x) (hhi : x ≤ c ⟨n, Nat.lt_succ_self n⟩) :
    ∃ j : Fin n, c j.castSucc ≤ x ∧ x ≤ c j.succ := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact ⟨⟨0, Nat.zero_lt_one⟩, hlo, hhi⟩
    | succ r =>
      by_cases hle : x ≤ c ⟨r + 1, by omega⟩
      · let c' : Fin (r + 2) → ℝ := fun i => c i.castSucc
        have hc' : StrictMono c' := fun i j hij => hc (Fin.castSucc_lt_castSucc_iff.mpr hij)
        obtain ⟨j, hj1, hj2⟩ := ih (Nat.succ_pos r) hc' hlo hle
        exact ⟨j.castSucc, hj1, hj2⟩
      · exact ⟨⟨r + 1, Nat.lt_succ_self (r + 1)⟩, le_of_not_ge hle, hhi⟩

private def interleavedNodes {k : ℕ} (a : Fin k → ℝ) (α : Fin (k - 1) → ℝ)
    (β : Fin k → ℝ) (ρ : Fin k → ℝ) : Fin (4 * k - 1) → ℝ := fun j =>
  if hj : j.val < 2 * k - 1 then
    if hp : j.val % 2 = 0 then a ⟨j.val / 2, by omega⟩ else α ⟨j.val / 2, by omega⟩
  else
    if (j.val - (2 * k - 1)) % 2 = 0 then β ⟨(j.val - (2 * k - 1)) / 2, by omega⟩
    else ρ ⟨(j.val - (2 * k - 1)) / 2, by omega⟩

private theorem interleavedNodes_step {k : ℕ} (hk : 1 ≤ k) {a ρ β : Fin k → ℝ}
    {b : Fin (k + 1) → ℝ} {α : Fin (k - 1) → ℝ}
    (ha_neg : ∀ i, a i < 0) (hb_zero : b ⟨0, by omega⟩ = 0)
    (hb_succ : ∀ i : Fin k, b ⟨i.val + 1, by omega⟩ = ρ i)
    (hα_mem : ∀ i : Fin (k - 1), α i ∈ Set.Ioo (a ⟨i.val, by omega⟩) (a ⟨i.val + 1, by omega⟩))
    (hβ_mem : ∀ i : Fin k, β i ∈ Set.Ioo (b ⟨i.val, by omega⟩) (b ⟨i.val + 1, by omega⟩))
    (n : ℕ) (hn : n + 1 < 4 * k - 1) :
    interleavedNodes a α β ρ ⟨n, by omega⟩ < interleavedNodes a α β ρ ⟨n + 1, hn⟩ := by
  by_cases h1 : n + 1 < 2 * k - 1
  · have h0 : n < 2 * k - 1 := by omega
    simp only [interleavedNodes, h0, h1, ↓reduceDIte]
    by_cases hp : n % 2 = 0
    · have hp1 : (n + 1) % 2 ≠ 0 := by omega
      have hd : (n + 1) / 2 = n / 2 := by omega
      simp only [hp, hp1, ↓reduceDIte]
      have hidx : (⟨(n + 1) / 2, by omega⟩ : Fin (k - 1)) = ⟨n / 2, by omega⟩ := Fin.ext hd
      rw [hidx]
      exact (hα_mem ⟨n / 2, by omega⟩).left
    · have hp1 : (n + 1) % 2 = 0 := by omega
      have hd : (n + 1) / 2 = n / 2 + 1 := by omega
      simp only [hp, hp1, ↓reduceDIte]
      have hidx : (⟨(n + 1) / 2, by omega⟩ : Fin k) = ⟨n / 2 + 1, by omega⟩ := Fin.ext hd
      rw [hidx]
      exact (hα_mem ⟨n / 2, by omega⟩).right
  · by_cases h0 : n < 2 * k - 1
    · have hpe : n % 2 = 0 := by omega
      have hsub0 : (n + 1 - (2 * k - 1)) = 0 := by omega
      simp only [interleavedNodes, h0, h1, ↓reduceDIte, hpe, hsub0, Nat.zero_mod,
        Nat.zero_div, ↓reduceIte]
      have hβ0 : 0 < β ⟨0, by omega⟩ := by
        have := (hβ_mem ⟨0, by omega⟩).left
        rwa [hb_zero] at this
      exact lt_trans (ha_neg _) hβ0
    · simp only [interleavedNodes, h0, h1, ↓reduceDIte]
      by_cases hp : (n - (2 * k - 1)) % 2 = 0
      · have hp1 : (n + 1 - (2 * k - 1)) % 2 ≠ 0 := by omega
        have hd : (n + 1 - (2 * k - 1)) / 2 = (n - (2 * k - 1)) / 2 := by omega
        simp only [hp, hp1, ↓reduceIte]
        have h := (hβ_mem ⟨(n - (2 * k - 1)) / 2, by omega⟩).right
        rw [hb_succ] at h
        have hidx : (⟨(n + 1 - (2 * k - 1)) / 2, by omega⟩ : Fin k) =
            ⟨(n - (2 * k - 1)) / 2, by omega⟩ := Fin.ext hd
        rw [hidx]
        exact h
      · have hp1 : (n + 1 - (2 * k - 1)) % 2 = 0 := by omega
        have hd : (n + 1 - (2 * k - 1)) / 2 = (n - (2 * k - 1)) / 2 + 1 := by omega
        simp only [hp, hp1, ↓reduceIte]
        have h := (hβ_mem ⟨(n - (2 * k - 1)) / 2 + 1, by omega⟩).left
        dsimp only at h
        rw [hb_succ ⟨(n - (2 * k - 1)) / 2, by omega⟩] at h
        have hidx : (⟨(n + 1 - (2 * k - 1)) / 2, by omega⟩ : Fin k) =
            ⟨(n - (2 * k - 1)) / 2 + 1, by omega⟩ := Fin.ext hd
        rw [hidx]
        exact h

private theorem exists_markovKreinUpper_nodes {k : ℕ} (hk : 1 ≤ k) :
    ∃ (a ρ : Fin k → ℝ) (b : Fin (k + 1) → ℝ),
      StrictMono a ∧ (∀ i, a i < 0) ∧
      (∀ i, (markovKreinUpper k).eval (a i) = 0 ∧
        (derivative (markovKreinUpper k)).eval (a i) = 0) ∧
      b ⟨0, by omega⟩ = 0 ∧ (∀ i : Fin k, b ⟨i.val + 1, by omega⟩ = ρ i) ∧
      StrictMono b ∧ (∀ i, (markovKreinUpper k).eval (b i) = 1) ∧
      (∀ i, (derivative (markovKreinUpper k)).eval (ρ i) = 0) := by
  obtain ⟨ρ, hρ_mono, hρ_pos, hH⟩ := exists_strictMono_posRoots_hermite_odd k
  let a : Fin k → ℝ := fun i => -ρ ⟨k - 1 - i.val, by omega⟩
  have ha_mono : StrictMono a := fun i j hij =>
    neg_lt_neg (hρ_mono (Fin.mk_lt_mk.mpr (by omega)))
  have ha_neg : ∀ i : Fin k, a i < 0 := fun i => neg_lt_zero.mpr (hρ_pos _)
  have ha_val : ∀ i : Fin k, (markovKreinUpper k).eval (a i) = 0 ∧
      (derivative (markovKreinUpper k)).eval (a i) = 0 := fun i =>
    markovKreinUpper_of_root_neg (ha_neg i)
      ((eval_hermite_odd_eq_zero_iff hH _).mpr (Or.inr (Or.inr ⟨⟨k - 1 - i.val, by omega⟩, rfl⟩)))
  let b : Fin (k + 1) → ℝ := fun i => if h0 : i.val = 0 then 0 else ρ ⟨i.val - 1, by omega⟩
  have hb_zero : b ⟨0, by omega⟩ = 0 := by simp only [b, ↓reduceDIte]
  have hb_succ : ∀ i : Fin k, b ⟨i.val + 1, by omega⟩ = ρ i := fun i => by
    simp only [b, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
  have hb_mono : StrictMono b := by
    refine strictMono_fin_of_lt_succ fun n hn => ?_
    cases n with
    | zero =>
      rw [hb_zero, hb_succ ⟨0, by omega⟩]
      exact hρ_pos _
    | succ m =>
      rw [hb_succ ⟨m, by omega⟩, hb_succ ⟨m + 1, by omega⟩]
      exact hρ_mono (Fin.mk_lt_mk.mpr (by omega))
  have hb_val : ∀ i : Fin (k + 1), (markovKreinUpper k).eval (b i) = 1 := by
    intro i
    by_cases h0 : i.val = 0
    · have : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [this, hb_zero]
      exact markovKreinUpper_eval_zero k
    · have h1 : i = ⟨(i.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, hb_succ ⟨i.val - 1, by omega⟩]
      exact (markovKreinUpper_of_root_pos (hρ_pos _)
        ((eval_hermite_odd_eq_zero_iff hH _).mpr (Or.inr (Or.inl ⟨_, rfl⟩)))).left
  have hb_deriv : ∀ i : Fin k, (derivative (markovKreinUpper k)).eval (ρ i) = 0 := fun i =>
    (markovKreinUpper_of_root_pos (hρ_pos i)
      ((eval_hermite_odd_eq_zero_iff hH _).mpr (Or.inr (Or.inl ⟨i, rfl⟩)))).right
  exact ⟨a, ρ, b, ha_mono, ha_neg, ha_val, hb_zero, hb_succ, hb_mono, hb_val, hb_deriv⟩

private theorem exists_rolle_roots_markovKreinUpper {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : Fin (4 * k - 1) → ℝ, StrictMono c ∧
      (∀ j, (derivative (markovKreinUpper k)).eval (c j) = 0) ∧
      c ⟨2 * k - 2, by omega⟩ < 0 ∧ 0 < c ⟨2 * k - 1, by omega⟩ ∧
      (∀ j : Fin (4 * k - 1), j.val % 2 = 0 →
        (j.val < 2 * k - 1 → (markovKreinUpper k).eval (c j) = 0) ∧
        (2 * k - 1 ≤ j.val → (markovKreinUpper k).eval (c j) = 1)) := by
  obtain ⟨a, ρ, b, ha_mono, ha_neg, ha_val, hb_zero, hb_succ, hb_mono, hb_val, hb_deriv⟩ :=
    exists_markovKreinUpper_nodes hk
  let U : ℝ[X] := markovKreinUpper k
  have hrolle_a : ∀ i : Fin (k - 1),
      ∃ x ∈ Set.Ioo (a ⟨i.val, by omega⟩) (a ⟨i.val + 1, by omega⟩),
        (derivative U).eval x = 0 := fun i =>
    exists_hasDerivAt_eq_zero (ha_mono (Fin.mk_lt_mk.mpr (by omega))) U.continuous.continuousOn
      ((ha_val ⟨i.val, by omega⟩).left.trans (ha_val ⟨i.val + 1, by omega⟩).left.symm)
      (fun x _ => U.hasDerivAt x)
  have hrolle_b : ∀ i : Fin k,
      ∃ x ∈ Set.Ioo (b ⟨i.val, by omega⟩) (b ⟨i.val + 1, by omega⟩),
        (derivative U).eval x = 0 := fun i =>
    exists_hasDerivAt_eq_zero (hb_mono (Fin.mk_lt_mk.mpr (by omega))) U.continuous.continuousOn
      ((hb_val ⟨i.val, by omega⟩).trans (hb_val ⟨i.val + 1, by omega⟩).symm)
      (fun x _ => U.hasDerivAt x)
  choose α hα_mem hα_root using hrolle_a
  choose β hβ_mem hβ_root using hrolle_b
  let c := interleavedNodes a α β ρ
  refine ⟨c, strictMono_fin_of_lt_succ fun n hn =>
      interleavedNodes_step hk ha_neg hb_zero hb_succ hα_mem hβ_mem n hn, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j.val < 2 * k - 1
    · simp only [c, interleavedNodes, hj, ↓reduceDIte]
      split_ifs
      · exact (ha_val _).right
      · exact hα_root _
    · simp only [c, interleavedNodes, hj, ↓reduceDIte]
      split_ifs
      · exact hβ_root _
      · exact hb_deriv _
  · have hlt : 2 * k - 2 < 2 * k - 1 := by omega
    have hev : (2 * k - 2) % 2 = 0 := by omega
    simp only [c, interleavedNodes, hlt, hev, ↓reduceDIte]
    exact ha_neg _
  · have hlt : ¬(2 * k - 1 < 2 * k - 1) := lt_irrefl _
    have hsub : (2 * k - 1) - (2 * k - 1) = 0 := Nat.sub_self _
    simp only [c, interleavedNodes, hlt, ↓reduceDIte, hsub, Nat.zero_mod, Nat.zero_div, ↓reduceIte]
    have h := (hβ_mem ⟨0, by omega⟩).left
    rwa [hb_zero] at h
  · intro j hev
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · simp only [c, interleavedNodes, hlt, hev, ↓reduceDIte]
      exact (ha_val _).left
    · have hlt : ¬(j.val < 2 * k - 1) := not_lt.mpr hge
      have hodd : (j.val - (2 * k - 1)) % 2 ≠ 0 := by omega
      simp only [c, interleavedNodes, hlt, hodd, ↓reduceDIte, ↓reduceIte]
      rw [← hb_succ]
      exact hb_val _

private theorem deriv_markovKreinUpper_factored {k : ℕ} (hk : 1 ≤ k)
    {c : Fin (4 * k - 1) → ℝ} (hc_mono : StrictMono c)
    (hc_roots : ∀ j, (derivative (markovKreinUpper k)).eval (c j) = 0)
    (hc_gap_lo : c ⟨2 * k - 2, by omega⟩ < 0) (hc_gap_hi : 0 < c ⟨2 * k - 1, by omega⟩)
    (hc_gap_val : (markovKreinUpper k).eval (c ⟨2 * k - 2, by omega⟩) = 0) :
    (markovKreinUpper k).natDegree = 4 * k ∧
      0 < (derivative (markovKreinUpper k)).leadingCoeff ∧
      ∀ x : ℝ, deriv (fun t => (markovKreinUpper k).eval t) x =
        (derivative (markovKreinUpper k)).leadingCoeff * ∏ j : Fin (4 * k - 1), (x - c j) := by
  let U : ℝ[X] := markovKreinUpper k
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun x => U.eval x)
    (fun x => (derivative U).eval x) hc_gap_lo U.continuous.continuousOn (fun x _ => U.hasDerivAt x)
  have hξ_pos : 0 < (derivative U).eval ξ := by
    rw [hξ_eq, markovKreinUpper_eval_zero, hc_gap_val, sub_zero]
    exact div_pos one_pos (sub_pos.mpr hc_gap_lo)
  have hdU_ne : derivative U ≠ 0 := by
    intro h0
    rw [h0, eval_zero] at hξ_pos
    exact lt_irrefl 0 hξ_pos
  have hdU_deg_le : (derivative U).natDegree ≤ 4 * k - 1 :=
    le_trans (natDegree_derivative_le U) (Nat.sub_le_sub_right (markovKreinUpper_natDegree_le k) 1)
  obtain ⟨hdU_fac, hdU_deg⟩ := eq_C_mul_prod_X_sub_C_of_strictMono_roots hdU_ne hdU_deg_le
    hc_mono hc_roots
  have hU_deg : U.natDegree = 4 * k := by
    have h1 := natDegree_derivative_le U
    have h2 : U.natDegree ≤ 4 * k := markovKreinUpper_natDegree_le k
    omega
  have hlead_pos : 0 < (derivative U).leadingCoeff := by
    have hξ_prod : 0 < ∏ j : Fin (4 * k - 1), (ξ - c j) := by
      have hcut := sign_prod_sub_of_cut c ξ (2 * k - 1)
        (fun j hj => lt_of_le_of_lt
          (hc_mono.monotone (Fin.le_def.mpr (show j.val ≤ 2 * k - 2 by omega))) hξ_mem.left)
        (fun j hj => lt_of_lt_of_le (lt_trans hξ_mem.right hc_gap_hi)
          (hc_mono.monotone (Fin.le_def.mpr hj)))
      have hev_pow : (-1 : ℝ) ^ (4 * k - 1 - (2 * k - 1)) = 1 := by
        have : 4 * k - 1 - (2 * k - 1) = 2 * k := by omega
        rw [this, pow_mul]
        norm_num
      rwa [hev_pow, one_mul] at hcut
    have hev_ξ := congrArg (Polynomial.eval ξ) hdU_fac
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X] at hev_ξ
    rw [hev_ξ] at hξ_pos
    exact pos_of_mul_pos_left hξ_pos hξ_prod.le
  refine ⟨hU_deg, hlead_pos, fun x => ?_⟩
  rw [(U.hasDerivAt x).deriv]
  simpa only [eval_mul, eval_C, eval_prod, eval_sub, eval_X] using
    congrArg (Polynomial.eval x) hdU_fac

private theorem markovKreinUpper_outer_monotone {k : ℕ} (hk : 1 ≤ k) {U : ℝ[X]}
    {c : Fin (4 * k - 1) → ℝ} (hc_mono : StrictMono c) (hlead_pos : 0 < (derivative U).leadingCoeff)
    (hderiv_eq : ∀ x : ℝ, deriv (fun t => U.eval t) x =
      (derivative U).leadingCoeff * ∏ j : Fin (4 * k - 1), (x - c j)) :
    AntitoneOn (fun x => U.eval x) (Set.Iic (c ⟨0, by omega⟩)) ∧
      MonotoneOn (fun x => U.eval x) (Set.Ici (c ⟨4 * k - 2, by omega⟩)) := by
  constructor
  · refine antitoneOn_of_deriv_nonpos (convex_Iic _) U.continuous.continuousOn
      U.differentiable.differentiableOn fun x hx => ?_
    rw [interior_Iic] at hx
    rw [hderiv_eq]
    have hcut := sign_prod_sub_of_cut c x 0 (fun j hj => by omega)
      (fun j _ => lt_of_lt_of_le hx (hc_mono.monotone (Fin.le_def.mpr (Nat.zero_le j.val))))
    have hodd : (-1 : ℝ) ^ (4 * k - 1 - 0) = -1 := Odd.neg_one_pow ⟨2 * k - 1, by omega⟩
    rw [hodd, neg_one_mul] at hcut
    exact le_of_lt (mul_neg_of_pos_of_neg hlead_pos (by linarith))
  · refine monotoneOn_of_deriv_nonneg (convex_Ici _) U.continuous.continuousOn
      U.differentiable.differentiableOn fun x hx => ?_
    rw [interior_Ici] at hx
    rw [hderiv_eq]
    have hcut := sign_prod_sub_of_cut c x (4 * k - 1)
      (fun j _ => lt_of_le_of_lt (hc_mono.monotone (Fin.le_def.mpr (by dsimp; omega))) hx)
      (fun j hj => by omega)
    rw [Nat.sub_self, pow_zero, one_mul] at hcut
    exact le_of_lt (mul_pos hlead_pos hcut)

private theorem deriv_mid_sign {k : ℕ} (hk : 1 ≤ k) {U : ℝ[X]}
    {c : Fin (4 * k - 1) → ℝ} (hc_mono : StrictMono c) (hlead_pos : 0 < (derivative U).leadingCoeff)
    (hderiv_eq : ∀ x : ℝ, deriv (fun t => U.eval t) x =
      (derivative U).leadingCoeff * ∏ j : Fin (4 * k - 1), (x - c j))
    (j : Fin (4 * k - 2)) {x : ℝ}
    (hx : x ∈ Set.Ioo (c ⟨j.val, by omega⟩) (c ⟨j.val + 1, by omega⟩)) :
    0 < (-1 : ℝ) ^ (4 * k - 1 - (j.val + 1)) * deriv (fun t => U.eval t) x := by
  have hcut := sign_prod_sub_of_cut c x (j.val + 1)
    (fun i hi => lt_of_le_of_lt (hc_mono.monotone (Fin.le_def.mpr (by dsimp; omega))) hx.left)
    (fun i hi => lt_of_lt_of_le hx.right (hc_mono.monotone (Fin.le_def.mpr hi)))
  rw [hderiv_eq]
  have heq : (-1 : ℝ) ^ (4 * k - 1 - (j.val + 1)) *
      ((derivative U).leadingCoeff * ∏ i : Fin (4 * k - 1), (x - c i)) =
      (derivative U).leadingCoeff *
        ((-1 : ℝ) ^ (4 * k - 1 - (j.val + 1)) * ∏ i : Fin (4 * k - 1), (x - c i)) := by ring
  rw [heq]
  exact mul_pos hlead_pos hcut

private theorem markovKreinUpper_mid_monotone {k : ℕ} (hk : 1 ≤ k) {U : ℝ[X]}
    {c : Fin (4 * k - 1) → ℝ} (hc_mono : StrictMono c) (hlead_pos : 0 < (derivative U).leadingCoeff)
    (hderiv_eq : ∀ x : ℝ, deriv (fun t => U.eval t) x =
      (derivative U).leadingCoeff * ∏ j : Fin (4 * k - 1), (x - c j)) :
    (∀ j : Fin (4 * k - 2), j.val % 2 = 0 →
      MonotoneOn (fun x => U.eval x)
        (Set.Icc (c ⟨j.val, by omega⟩) (c ⟨j.val + 1, by omega⟩))) ∧
    (∀ j : Fin (4 * k - 2), j.val % 2 ≠ 0 →
      AntitoneOn (fun x => U.eval x)
        (Set.Icc (c ⟨j.val, by omega⟩) (c ⟨j.val + 1, by omega⟩))) := by
  constructor
  · intro j hev
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) U.continuous.continuousOn
      U.differentiable.differentiableOn fun x hx => ?_
    rw [interior_Icc] at hx
    have hs := deriv_mid_sign hk hc_mono hlead_pos hderiv_eq j hx
    have hev_pow : (-1 : ℝ) ^ (4 * k - 1 - (j.val + 1)) = 1 :=
      Even.neg_one_pow ⟨(4 * k - 2 - j.val) / 2, by omega⟩
    rw [hev_pow, one_mul] at hs
    exact hs.le
  · intro j hodd
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) U.continuous.continuousOn
      U.differentiable.differentiableOn fun x hx => ?_
    rw [interior_Icc] at hx
    have hs := deriv_mid_sign hk hc_mono hlead_pos hderiv_eq j hx
    have hodd_pow : (-1 : ℝ) ^ (4 * k - 1 - (j.val + 1)) = -1 :=
      Odd.neg_one_pow ⟨(4 * k - 3 - j.val) / 2, by omega⟩
    rw [hodd_pow, neg_one_mul] at hs
    linarith

private theorem markovKreinUpper_ge_one_of_nonneg_of_pieces {k : ℕ} (hk : 1 ≤ k) {U : ℝ[X]}
    (hU0 : U.eval 0 = 1) {c : Fin (4 * k - 1) → ℝ} (hc_mono : StrictMono c)
    (hc_gap_lo : c ⟨2 * k - 2, by omega⟩ < 0) (hc_gap_hi : 0 < c ⟨2 * k - 1, by omega⟩)
    (heven_val : ∀ j : Fin (4 * k - 1), j.val % 2 = 0 →
      (j.val < 2 * k - 1 → U.eval (c j) = 0) ∧ (2 * k - 1 ≤ j.val → U.eval (c j) = 1))
    (hright_mono : MonotoneOn (fun x => U.eval x) (Set.Ici (c ⟨4 * k - 2, by omega⟩)))
    (hmid_mono : ∀ j : Fin (4 * k - 2), j.val % 2 = 0 →
      MonotoneOn (fun x => U.eval x)
        (Set.Icc (c ⟨j.val, by omega⟩) (c ⟨j.val + 1, by omega⟩)))
    (hmid_anti : ∀ j : Fin (4 * k - 2), j.val % 2 ≠ 0 →
      AntitoneOn (fun x => U.eval x)
        (Set.Icc (c ⟨j.val, by omega⟩) (c ⟨j.val + 1, by omega⟩)))
    {z : ℝ} (hz : 0 ≤ z) : 1 ≤ U.eval z := by
  by_cases hhi : c ⟨4 * k - 2, by omega⟩ ≤ z
  · rw [← (heven_val ⟨4 * k - 2, by omega⟩ (by dsimp; omega)).right (by dsimp; omega)]
    exact hright_mono (le_refl _) hhi hhi
  · have hlo : c ⟨0, by omega⟩ ≤ z := by
      have hc0_neg : c ⟨0, by omega⟩ < 0 :=
        lt_of_le_of_lt (hc_mono.monotone (Fin.le_def.mpr (Nat.zero_le _))) hc_gap_lo
      linarith
    let c' : Fin ((4 * k - 2) + 1) → ℝ := fun i => c ⟨i.val, by omega⟩
    have hc'_mono : StrictMono c' := fun i j hij => hc_mono (Fin.mk_lt_mk.mpr hij)
    obtain ⟨j, hj1, hj2⟩ :=
      exists_adj_Icc_of_strictMono' (by omega) hc'_mono hlo (le_of_not_ge hhi)
    change c ⟨j.val, by omega⟩ ≤ z at hj1
    change z ≤ c ⟨j.val + 1, by omega⟩ at hj2
    by_cases hev : j.val % 2 = 0
    · by_cases hgap : j.val = 2 * k - 2
      · have h0_in : (0 : ℝ) ∈ Set.Icc (c ⟨j.val, by omega⟩) (c ⟨j.val + 1, by omega⟩) := by
          refine ⟨?_, le_of_lt ?_⟩
          · have : (⟨j.val, by omega⟩ : Fin (4 * k - 1)) = ⟨2 * k - 2, by omega⟩ := Fin.ext hgap
            rw [this]
            exact hc_gap_lo.le
          · have : (⟨j.val + 1, by omega⟩ : Fin (4 * k - 1)) = ⟨2 * k - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [this]
            exact hc_gap_hi
        rw [← hU0]
        exact hmid_mono j hev h0_in ⟨hj1, hj2⟩ hz
      · have hj_ge : 2 * k - 1 ≤ j.val := by
          by_contra hlt
          have hneg : c ⟨j.val + 1, by omega⟩ < 0 :=
            lt_of_le_of_lt (hc_mono.monotone (Fin.le_def.mpr (show j.val + 1 ≤ 2 * k - 2 by omega)))
              hc_gap_lo
          linarith [hj2]
        rw [← (heven_val ⟨j.val, by omega⟩ hev).right hj_ge]
        exact hmid_mono j hev
          (Set.left_mem_Icc.mpr (hc_mono (Fin.mk_lt_mk.mpr (by omega))).le) ⟨hj1, hj2⟩ hj1
    · have hj1_ge : 2 * k - 1 ≤ j.val + 1 := by
        by_contra hlt
        have hneg : c ⟨j.val + 1, by omega⟩ < 0 :=
          lt_of_le_of_lt (hc_mono.monotone (Fin.le_def.mpr (show j.val + 1 ≤ 2 * k - 2 by omega)))
            hc_gap_lo
        linarith [hj2]
      rw [← (heven_val ⟨j.val + 1, by omega⟩ (by dsimp; omega)).right hj1_ge]
      exact hmid_anti j hev ⟨hj1, hj2⟩
        (Set.right_mem_Icc.mpr (hc_mono (Fin.mk_lt_mk.mpr (by omega))).le) hj2

private theorem markovKreinUpper_nonneg_of_pieces {k : ℕ} (hk : 1 ≤ k) {U : ℝ[X]}
    {c : Fin (4 * k - 1) → ℝ} (hc_mono : StrictMono c)
    (hc_gap_hi : 0 < c ⟨2 * k - 1, by omega⟩)
    (heven_val : ∀ j : Fin (4 * k - 1), j.val % 2 = 0 →
      (j.val < 2 * k - 1 → U.eval (c j) = 0) ∧ (2 * k - 1 ≤ j.val → U.eval (c j) = 1))
    (hleft_anti : AntitoneOn (fun x => U.eval x) (Set.Iic (c ⟨0, by omega⟩)))
    (hmid_mono : ∀ j : Fin (4 * k - 2), j.val % 2 = 0 →
      MonotoneOn (fun x => U.eval x)
        (Set.Icc (c ⟨j.val, by omega⟩) (c ⟨j.val + 1, by omega⟩)))
    (hmid_anti : ∀ j : Fin (4 * k - 2), j.val % 2 ≠ 0 →
      AntitoneOn (fun x => U.eval x)
        (Set.Icc (c ⟨j.val, by omega⟩) (c ⟨j.val + 1, by omega⟩)))
    (hge_one : ∀ z : ℝ, 0 ≤ z → 1 ≤ U.eval z) (z : ℝ) : 0 ≤ U.eval z := by
  by_cases hz : 0 ≤ z
  · linarith [hge_one z hz]
  · by_cases hlo : z ≤ c ⟨0, by omega⟩
    · rw [← (heven_val ⟨0, by omega⟩ rfl).left (by dsimp; omega)]
      exact hleft_anti hlo (le_refl _) hlo
    · have hhi : z ≤ c ⟨4 * k - 2, by omega⟩ := by
        have : 0 < c ⟨4 * k - 2, by omega⟩ :=
          lt_of_lt_of_le hc_gap_hi (hc_mono.monotone (Fin.le_def.mpr (by dsimp; omega)))
        linarith
      let c' : Fin ((4 * k - 2) + 1) → ℝ := fun i => c ⟨i.val, by omega⟩
      have hc'_mono : StrictMono c' := fun i j hij => hc_mono (Fin.mk_lt_mk.mpr hij)
      obtain ⟨j, hj1, hj2⟩ :=
        exists_adj_Icc_of_strictMono' (by omega) hc'_mono (le_of_not_ge hlo) hhi
      change c ⟨j.val, by omega⟩ ≤ z at hj1
      change z ≤ c ⟨j.val + 1, by omega⟩ at hj2
      by_cases hev : j.val % 2 = 0
      · have hval_ge : 0 ≤ U.eval (c ⟨j.val, by omega⟩) := by
          by_cases hlt : j.val < 2 * k - 1
          · rw [(heven_val ⟨j.val, by omega⟩ hev).left hlt]
          · rw [(heven_val ⟨j.val, by omega⟩ hev).right (le_of_not_gt hlt)]
            norm_num
        exact le_trans hval_ge (hmid_mono j hev
          (Set.left_mem_Icc.mpr (hc_mono (Fin.mk_lt_mk.mpr (by omega))).le) ⟨hj1, hj2⟩ hj1)
      · have hval_ge : 0 ≤ U.eval (c ⟨j.val + 1, by omega⟩) := by
          by_cases hlt : j.val + 1 < 2 * k - 1
          · rw [(heven_val ⟨j.val + 1, by omega⟩ (by dsimp; omega)).left hlt]
          · rw [(heven_val ⟨j.val + 1, by omega⟩ (by dsimp; omega)).right (le_of_not_gt hlt)]
            norm_num
        exact le_trans hval_ge (hmid_anti j hev ⟨hj1, hj2⟩
          (Set.right_mem_Icc.mpr (hc_mono (Fin.mk_lt_mk.mpr (by omega))).le) hj2)

private theorem markovKreinUpper_deriv_factor_and_bounds {k : ℕ} (hk : 1 ≤ k) :
    (markovKreinUpper k).natDegree = 4 * k ∧
      (∀ z : ℝ, 0 ≤ (markovKreinUpper k).eval z) ∧
      (∀ z : ℝ, 0 ≤ z → 1 ≤ (markovKreinUpper k).eval z) := by
  obtain ⟨c, hc_mono, hc_roots, hc_gap_lo, hc_gap_hi, heven_val⟩ :=
    exists_rolle_roots_markovKreinUpper hk
  have hc_gap_val : (markovKreinUpper k).eval (c ⟨2 * k - 2, by omega⟩) = 0 :=
    (heven_val ⟨2 * k - 2, by omega⟩ (by dsimp; omega)).left (by dsimp; omega)
  obtain ⟨hU_deg, hlead_pos, hderiv_eq⟩ :=
    deriv_markovKreinUpper_factored hk hc_mono hc_roots hc_gap_lo hc_gap_hi hc_gap_val
  obtain ⟨hleft_anti, hright_mono⟩ :=
    markovKreinUpper_outer_monotone hk hc_mono hlead_pos hderiv_eq
  obtain ⟨hmid_mono, hmid_anti⟩ :=
    markovKreinUpper_mid_monotone hk hc_mono hlead_pos hderiv_eq
  have hge_one : ∀ z : ℝ, 0 ≤ z → 1 ≤ (markovKreinUpper k).eval z := fun z hz =>
    markovKreinUpper_ge_one_of_nonneg_of_pieces hk (markovKreinUpper_eval_zero k)
      hc_mono hc_gap_lo hc_gap_hi heven_val hright_mono hmid_mono hmid_anti hz
  exact ⟨hU_deg, markovKreinUpper_nonneg_of_pieces hk hc_mono hc_gap_hi heven_val hleft_anti
    hmid_mono hmid_anti hge_one, hge_one⟩

/-- Exact degree `(markovKreinUpper k).natDegree = 4 * k`. -/
theorem markovKreinUpper_natDegree (k : ℕ) : (markovKreinUpper k).natDegree = 4 * k := by
  cases k with
  | zero => simp only [markovKreinUpper_zero, natDegree_one, Nat.mul_zero]
  | succ m => exact (markovKreinUpper_deriv_factor_and_bounds (Nat.succ_pos m)).left

/-- Exact degree `(markovKreinLower k).natDegree = 4 * k`. -/
theorem markovKreinLower_natDegree (k : ℕ) : (markovKreinLower k).natDegree = 4 * k := by
  cases k with
  | zero => simp only [markovKreinLower_zero, natDegree_zero, Nat.mul_zero]
  | succ m =>
    rw [markovKreinLower]
    have hcomp : ((markovKreinUpper (m + 1)).comp (-X)).natDegree = 4 * (m + 1) := by
      rw [Polynomial.natDegree_comp, markovKreinUpper_natDegree]
      simp only [natDegree_neg, natDegree_X, mul_one]
    rw [sub_eq_add_neg, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · rwa [natDegree_neg]
    · rw [natDegree_one, natDegree_neg, hcomp]
      omega

/-- Global nonnegativity: `0 ≤ (markovKreinUpper k).eval z` for all `z : ℝ`. -/
theorem markovKreinUpper_nonneg (k : ℕ) (z : ℝ) : 0 ≤ (markovKreinUpper k).eval z := by
  cases k with
  | zero => simp only [markovKreinUpper_zero, eval_one, zero_le_one]
  | succ m => exact (markovKreinUpper_deriv_factor_and_bounds (Nat.succ_pos m)).right.left z

/-- Upper domination on `[0, ∞)`: `1 ≤ (markovKreinUpper k).eval z` for all `0 ≤ z`. -/
theorem one_le_markovKreinUpper_of_nonneg (k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ (markovKreinUpper k).eval z := by
  cases k with
  | zero => simp only [markovKreinUpper_zero, eval_one, le_refl]
  | succ m => exact (markovKreinUpper_deriv_factor_and_bounds (Nat.succ_pos m)).right.right z hz

/-- Global upper bound on the lower sandwich: `(markovKreinLower k).eval z ≤ 1`. -/
theorem markovKreinLower_le_one (k : ℕ) (z : ℝ) : (markovKreinLower k).eval z ≤ 1 := by
  simp only [markovKreinLower, eval_sub, eval_one, eval_comp, eval_neg, eval_X]
  linarith [markovKreinUpper_nonneg k (-z)]

/-- Lower domination on `(-∞, 0]`: `(markovKreinLower k).eval z ≤ 0` for all `z ≤ 0`. -/
theorem markovKreinLower_nonpos_of_nonpos (k : ℕ) {z : ℝ} (hz : z ≤ 0) :
    (markovKreinLower k).eval z ≤ 0 := by
  simp only [markovKreinLower, eval_sub, eval_one, eval_comp, eval_neg, eval_X]
  linarith [one_le_markovKreinUpper_of_nonneg k (neg_nonneg.mpr hz)]

/-- Global pointwise upper sandwiching: `1_{z ≥ 0} ≤ (markovKreinUpper k).eval z`
[Freud1971, §I.5] [Szego1975, §3.41]. -/
theorem indicator_Ici_le_markovKreinUpper (k : ℕ) (z : ℝ) :
    Set.indicator (Set.Ici 0) (fun _ => (1 : ℝ)) z ≤ (markovKreinUpper k).eval z := by
  by_cases hz : 0 ≤ z
  · rw [Set.indicator_of_mem hz]
    exact one_le_markovKreinUpper_of_nonneg k hz
  · rw [Set.indicator_of_notMem hz]
    exact markovKreinUpper_nonneg k z

/-- Global pointwise lower sandwiching: `(markovKreinLower k).eval z ≤ 1_{z > 0}`
[Freud1971, §I.5] [Szego1975, §3.41]. -/
theorem markovKreinLower_le_indicator_Ioi (k : ℕ) (z : ℝ) :
    (markovKreinLower k).eval z ≤ Set.indicator (Set.Ioi 0) (fun _ => (1 : ℝ)) z := by
  by_cases hz : 0 < z
  · rw [Set.indicator_of_mem hz]
    exact markovKreinLower_le_one k z
  · rw [Set.indicator_of_notMem hz]
    exact markovKreinLower_nonpos_of_nonpos k (le_of_not_gt hz)

/-! ### Section 4: Exact Wallis gap, sharp bounds, rescaling, and moment-matching fooling -/

/-- The exact Gaussian `L¹` Markov–Krein Wallis gap `4 ^ k * (k !) ^ 2 / (2 * k + 1) !`. -/
@[expose] noncomputable def wallisGap (k : ℕ) : ℝ :=
  ((4 ^ k * k.factorial ^ 2 : ℕ) : ℝ) / ((2 * k + 1).factorial : ℝ)

/-- Base value `wallisGap 0 = 1`. -/
theorem wallisGap_zero : wallisGap 0 = 1 := by
  simp only [wallisGap, pow_zero, Nat.factorial_zero, one_pow, mul_one, Nat.mul_zero, zero_add,
    Nat.factorial_one, Nat.cast_one, div_one]

/-- Positivity `0 < wallisGap k`. -/
theorem wallisGap_pos (k : ℕ) : 0 < wallisGap k := by
  rw [wallisGap]
  exact div_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos (2 * k + 1)))

/-- Exact step recurrence `wallisGap (k + 1) = ((2k + 2) / (2k + 3)) * wallisGap k`. -/
theorem wallisGap_succ (k : ℕ) :
    wallisGap (k + 1) = ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) * wallisGap k := by
  simp only [wallisGap]
  have h1 : 4 ^ (k + 1) * (k + 1).factorial ^ 2 =
      4 * (k + 1) ^ 2 * (4 ^ k * k.factorial ^ 2) := by
    rw [pow_succ, Nat.factorial_succ]
    ring
  have h2 : (2 * (k + 1) + 1).factorial =
      (2 * k + 3) * ((2 * k + 2) * (2 * k + 1).factorial) := by
    have : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
    rw [this, Nat.factorial_succ, Nat.factorial_succ]
  rw [h1, h2]
  have hden1 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
  have hden2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  have hden3 : ((2 * k + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k + 1))
  push_cast
  field_simp [hden1, hden2, hden3]
  ring

/-- `wallisGap` is strictly decreasing in `k`. -/
theorem wallisGap_strictAnti : StrictAnti wallisGap := by
  refine strictAnti_nat_of_succ_lt fun k => ?_
  rw [wallisGap_succ]
  have hlt : (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  nlinarith [wallisGap_pos k]

private theorem mul_wallisGap_sq_le_one (k : ℕ) : ((k : ℝ) + 1) * wallisGap k ^ 2 ≤ 1 := by
  induction k with
  | zero => simp only [Nat.cast_zero, zero_add, wallisGap_zero, one_pow, mul_one, le_refl]
  | succ k ih =>
    rw [wallisGap_succ]
    push_cast
    have hden : 0 < (2 * (k : ℝ) + 3) ^ 2 := by positivity
    have hratio : ((k : ℝ) + 1 + 1) * ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) ^ 2 ≤
        (k : ℝ) + 1 := by
      rw [div_pow, mul_div_assoc', div_le_iff₀ hden]
      nlinarith
    have hw0 : 0 ≤ wallisGap k ^ 2 := sq_nonneg _
    calc ((k : ℝ) + 1 + 1) * (((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) * wallisGap k) ^ 2
        = (((k : ℝ) + 1 + 1) * ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) ^ 2) * wallisGap k ^ 2 := by
            ring
      _ ≤ ((k : ℝ) + 1) * wallisGap k ^ 2 := mul_le_mul_of_nonneg_right hratio hw0
      _ ≤ 1 := ih

private theorem one_le_mul_wallisGap_sq (k : ℕ) : 1 ≤ (2 * (k : ℝ) + 1) * wallisGap k ^ 2 := by
  induction k with
  | zero => simp only [Nat.cast_zero, mul_zero, zero_add, wallisGap_zero, one_pow, mul_one, le_refl]
  | succ k ih =>
    rw [wallisGap_succ]
    push_cast
    have hden : 0 < (2 * (k : ℝ) + 3) ^ 2 := by positivity
    have hratio : (2 * (k : ℝ) + 1) ≤
        (2 * ((k : ℝ) + 1) + 1) * ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) ^ 2 := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ hden]
      nlinarith
    have hw0 : 0 ≤ wallisGap k ^ 2 := sq_nonneg _
    calc 1 ≤ (2 * (k : ℝ) + 1) * wallisGap k ^ 2 := ih
      _ ≤ ((2 * ((k : ℝ) + 1) + 1) * ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) ^ 2) *
            wallisGap k ^ 2 := mul_le_mul_of_nonneg_right hratio hw0
      _ = (2 * ((k : ℝ) + 1) + 1) *
            (((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) * wallisGap k) ^ 2 := by ring

/-- Universal `O(1 / √(k + 1))` upper bound: `wallisGap k ≤ 1 / √(k + 1)`. -/
theorem wallisGap_le_inv_sqrt (k : ℕ) : wallisGap k ≤ 1 / Real.sqrt ((k : ℝ) + 1) := by
  have hpos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ hpos]
  have hsq : (wallisGap k * Real.sqrt ((k : ℝ) + 1)) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm, one_pow]
    exact mul_wallisGap_sq_le_one k
  nlinarith [wallisGap_pos k]

/-- Matching `Ω(1 / √(2k + 1))` lower bound: `1 / √(2k + 1) ≤ wallisGap k`. -/
theorem inv_sqrt_le_wallisGap (k : ℕ) : 1 / Real.sqrt (2 * (k : ℝ) + 1) ≤ wallisGap k := by
  have hpos : 0 < Real.sqrt (2 * (k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_iff₀ hpos]
  have hsq : (1 : ℝ) ^ 2 ≤ (wallisGap k * Real.sqrt (2 * (k : ℝ) + 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm, one_pow]
    exact one_le_mul_wallisGap_sq k
  nlinarith [mul_pos (wallisGap_pos k) hpos]

/-- For every `ε > 0`, there exists `k : ℕ` with `wallisGap k < ε`. -/
theorem exists_wallisGap_lt {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, wallisGap k < ε := by
  refine ⟨Nat.ceil (1 / ε ^ 2), lt_of_le_of_lt (wallisGap_le_inv_sqrt _) ?_⟩
  have hpos : 0 < Real.sqrt ((Nat.ceil (1 / ε ^ 2) : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_iff₀ hpos]
  have hlt : 1 / ε ^ 2 < (Nat.ceil (1 / ε ^ 2) : ℝ) + 1 :=
    lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
  have hsq : (1 : ℝ) ^ 2 < (ε * Real.sqrt ((Nat.ceil (1 / ε ^ 2) : ℝ) + 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    rwa [div_lt_iff₀ hε2, mul_comm] at hlt
  nlinarith [mul_pos hε hpos]

/-- Exact Gaussian `L²` norm of the odd-Hermite quotient:
`∫ (hermiteOddQuot k)(x)^2 ∂N(0, 1) = (2k + 1)!`. -/
theorem integral_hermiteOddQuot_sq (k : ℕ) :
    ∫ x, (hermiteOddQuot k).eval x ^ 2 ∂gaussianReal 0 1 = ((2 * k + 1).factorial : ℝ) := by
  induction k with
  | zero =>
    simp only [hermiteOddQuot, eval_one, one_pow, integral_const, probReal_univ, one_smul,
      Nat.mul_zero, zero_add, Nat.factorial_one, Nat.cast_one]
  | succ k ih =>
    have hsq_eq : ∀ x : ℝ, (hermiteOddQuot (k + 1)).eval x ^ 2 =
        ((hermiteR (2 * k + 2)).eval x * (hermiteR (2 * k + 2)).eval x -
          2 * ((2 * k + 2 : ℕ) : ℝ) *
            ((hermiteOddQuot k).eval x * (hermiteR (2 * k + 2)).eval x)) +
          ((2 * k + 2 : ℕ) : ℝ) ^ 2 * (hermiteOddQuot k).eval x ^ 2 := fun x => by
      change (hermiteR (2 * k + 2) - C ((2 * k + 2 : ℕ) : ℝ) * hermiteOddQuot k).eval x ^ 2 = _
      simp only [eval_sub, eval_mul, eval_C]
      ring
    simp_rw [hsq_eq]
    have hi1 : Integrable (fun x => (hermiteR (2 * k + 2)).eval x * (hermiteR (2 * k + 2)).eval x)
        (gaussianReal 0 1) := by
      simpa only [eval_mul] using integrable_eval_gaussianReal (μ := 0) (v := 1)
        (hermiteR (2 * k + 2) * hermiteR (2 * k + 2))
    have hi2 : Integrable
        (fun x => 2 * ((2 * k + 2 : ℕ) : ℝ) *
          ((hermiteOddQuot k).eval x * (hermiteR (2 * k + 2)).eval x)) (gaussianReal 0 1) := by
      simpa only [eval_mul] using (integrable_eval_gaussianReal (μ := 0) (v := 1)
        (hermiteOddQuot k * hermiteR (2 * k + 2))).const_mul (2 * ((2 * k + 2 : ℕ) : ℝ))
    have hi3 : Integrable
        (fun x => ((2 * k + 2 : ℕ) : ℝ) ^ 2 * (hermiteOddQuot k).eval x ^ 2)
        (gaussianReal 0 1) := by
      have h := integrable_eval_gaussianReal (μ := 0) (v := 1) (hermiteOddQuot k ^ 2)
      simpa only [eval_pow] using h.const_mul (((2 * k + 2 : ℕ) : ℝ) ^ 2)
    have hi12 : Integrable
        (fun x => (hermiteR (2 * k + 2)).eval x * (hermiteR (2 * k + 2)).eval x -
          2 * ((2 * k + 2 : ℕ) : ℝ) *
            ((hermiteOddQuot k).eval x * (hermiteR (2 * k + 2)).eval x))
        (gaussianReal 0 1) := hi1.sub hi2
    rw [integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul, integral_const_mul]
    have hH2 : ∫ x, (hermiteR (2 * k + 2)).eval x * (hermiteR (2 * k + 2)).eval x
        ∂gaussianReal 0 1 = ((2 * k + 2).factorial : ℝ) := by
      simpa only [aeval_hermite_eq_eval_hermiteR, ↓reduceIte] using
        integral_aeval_hermite_mul_aeval_hermite (2 * k + 2) (2 * k + 2)
    have hcross : ∫ x, (hermiteOddQuot k).eval x * (hermiteR (2 * k + 2)).eval x
        ∂gaussianReal 0 1 = 0 := by
      have h := integral_eval_mul_aeval_hermite (hermiteOddQuot k) (2 * k + 2)
      simp only [aeval_hermite_eq_eval_hermiteR] at h
      rw [h, Polynomial.iterate_derivative_eq_zero (by rw [hermiteOddQuot_natDegree]; omega)]
      simp only [eval_zero, integral_zero]
    rw [hH2, hcross, ih]
    have hfac1 : (2 * (k + 1) + 1).factorial = (2 * k + 3) * (2 * k + 2).factorial := by
      have : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
      rw [this, Nat.factorial_succ]
    rw [hfac1, Nat.factorial_succ (2 * k + 1)]
    push_cast
    ring

/-- Exact standard Gaussian `L¹` gap:
`∫ (U_k(x) - L_k(x)) ∂N(0, 1) = wallisGap k` [Freud1971, §I.5]. -/
theorem integral_markovKreinUpper_sub_lower (k : ℕ) :
    ∫ x, ((markovKreinUpper k).eval x - (markovKreinLower k).eval x) ∂gaussianReal 0 1 =
      wallisGap k := by
  have heq : ∀ x : ℝ, (markovKreinUpper k).eval x - (markovKreinLower k).eval x =
      ((hermiteOddQuot k).eval 0 ^ 2)⁻¹ * (hermiteOddQuot k).eval x ^ 2 := by
    intro x
    have h := congrArg (Polynomial.eval x) (markovKreinUpper_sub_lower k)
    simpa only [eval_sub, eval_mul, eval_C, eval_pow] using h
  simp_rw [heq]
  rw [integral_const_mul, integral_hermiteOddQuot_sq, wallisGap]
  have hQ0 := hermiteOddQuot_eval_zero_mul k
  have hsq : (hermiteOddQuot k).eval 0 ^ 2 * ((4 ^ k * k.factorial ^ 2 : ℕ) : ℝ) =
      ((2 * k + 1).factorial : ℝ) ^ 2 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hQ0
    have h4 : (2 ^ k * k.factorial) ^ 2 = 4 ^ k * k.factorial ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    have hneg1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [mul_pow, mul_pow, hneg1, one_mul] at h
    rw [← h4]
    simpa only [Nat.cast_pow] using h
  have hq0_ne : (hermiteOddQuot k).eval 0 ^ 2 ≠ 0 :=
    pow_ne_zero 2 (hermiteOddQuot_eval_zero_ne_zero k)
  have hfac_ne : ((2 * k + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [inv_mul_eq_div, div_eq_div_iff hq0_ne hfac_ne, ← sq, ← hsq, mul_comm]

private theorem integral_markovKreinUpper_add_lower (k : ℕ) :
    ∫ x, (markovKreinUpper k).eval x ∂gaussianReal 0 1 +
      ∫ x, (markovKreinLower k).eval x ∂gaussianReal 0 1 = 1 := by
  have hneg_int :
      ∫ x, (markovKreinUpper k).eval (-x) ∂gaussianReal 0 1 =
        ∫ x, (markovKreinUpper k).eval x ∂gaussianReal 0 1 := by
    have hmap := gaussianReal_zero_map_neg (1 : NNReal)
    conv_rhs => rw [← hmap]
    exact (integral_map measurable_neg.aemeasurable
      (markovKreinUpper k).continuous.aestronglyMeasurable).symm
  have hL_int :
      ∫ x, (markovKreinLower k).eval x ∂gaussianReal 0 1 =
        1 - ∫ x, (markovKreinUpper k).eval x ∂gaussianReal 0 1 := by
    have hev : ∀ x : ℝ, (markovKreinLower k).eval x = 1 - (markovKreinUpper k).eval (-x) := fun x =>
      by simp only [markovKreinLower, eval_sub, eval_one, eval_comp, eval_neg, eval_X]
    simp_rw [hev]
    have hi : Integrable (fun x => (markovKreinUpper k).eval (-x)) (gaussianReal 0 1) := by
      simpa only [eval_comp, eval_neg, eval_X] using
        integrable_eval_gaussianReal (μ := 0) (v := 1) ((markovKreinUpper k).comp (-X))
    rw [integral_sub (integrable_const 1) hi, integral_const, probReal_univ, one_smul, hneg_int]
  linarith

/-- Exact standard Gaussian expectation of `markovKreinUpper k`: `(1 + wallisGap k) / 2`. -/
theorem integral_markovKreinUpper (k : ℕ) :
    ∫ x, (markovKreinUpper k).eval x ∂gaussianReal 0 1 = (1 + wallisGap k) / 2 := by
  have hdiff := integral_markovKreinUpper_sub_lower k
  rw [integral_sub (integrable_eval_gaussianReal _) (integrable_eval_gaussianReal _)] at hdiff
  have hsum := integral_markovKreinUpper_add_lower k
  linarith

/-- Exact standard Gaussian expectation of `markovKreinLower k`: `(1 - wallisGap k) / 2`. -/
theorem integral_markovKreinLower (k : ℕ) :
    ∫ x, (markovKreinLower k).eval x ∂gaussianReal 0 1 = (1 - wallisGap k) / 2 := by
  have hsum := integral_markovKreinUpper_add_lower k
  have hU := integral_markovKreinUpper k
  linarith

private theorem measurableSet_of_Ioi_subset_Ici {μ : ℝ} {s : Set ℝ}
    (hlo : Set.Ioi μ ⊆ s) (hhi : s ⊆ Set.Ici μ) : MeasurableSet s := by
  by_cases hμ : μ ∈ s
  · have : s = Set.Ici μ := Set.Subset.antisymm hhi fun x hx =>
      hx.eq_or_lt.elim (fun h => h ▸ hμ) (fun h => hlo h)
    exact this ▸ measurableSet_Ici
  · have : s = Set.Ioi μ := Set.Subset.antisymm
      (fun x hx => lt_of_le_of_ne (hhi hx) fun h => hμ (h ▸ hx)) hlo
    exact this ▸ measurableSet_Ioi

private theorem abs_measureReal_sub_half_le_of_sandwich {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {μ : ℝ} {s : Set ℝ} (hlo : Set.Ioi μ ⊆ s) (hhi : s ⊆ Set.Ici μ)
    {L U : ℝ[X]} {g δ : ℝ}
    (hU_int : Integrable (fun x => U.eval x) ν)
    (hL_int : Integrable (fun x => L.eval x) ν)
    (hL_le : ∀ x, L.eval x ≤ Set.indicator (Set.Ioi μ) (fun _ => (1 : ℝ)) x)
    (hU_ge : ∀ x, Set.indicator (Set.Ici μ) (fun _ => (1 : ℝ)) x ≤ U.eval x)
    (hδU : |∫ x, U.eval x ∂ν - (1 + g) / 2| ≤ δ)
    (hδL : |∫ x, L.eval x ∂ν - (1 - g) / 2| ≤ δ) :
    |ν.real s - 1 / 2| ≤ g / 2 + δ := by
  have hs : MeasurableSet s := measurableSet_of_Ioi_subset_Ici hlo hhi
  have hind_int : Integrable (Set.indicator s (fun _ => (1 : ℝ))) ν :=
    (integrable_indicator_iff hs).mpr (integrable_const (1 : ℝ)).integrableOn
  have hle_U : ν.real s ≤ ∫ x, U.eval x ∂ν := by
    rw [← integral_indicator_one hs]
    exact integral_mono hind_int hU_int fun z =>
      (Set.indicator_le_indicator_of_subset hhi (fun _ => zero_le_one) z).trans (hU_ge z)
  have hL_le_s : ∫ x, L.eval x ∂ν ≤ ν.real s := by
    rw [← integral_indicator_one hs]
    exact integral_mono hL_int hind_int fun z =>
      (hL_le z).trans (Set.indicator_le_indicator_of_subset hlo (fun _ => zero_le_one) z)
  rw [abs_le] at hδU hδL ⊢
  constructor <;> linarith

/-- Approximate sandwiching bound on `ν.real s` for any half-line `s` (`(0, ∞) ⊆ s ⊆ [0, ∞)`)
and any probability measure `ν` whose expectations of `U_k` and `L_k` are within `δ` of their
standard Gaussian expectations [KreinNudelman1977] [DiakonikolasGopalanJaiswalServedioViola2010]. -/
theorem abs_measureReal_sub_half_le_of_approx_markovKrein (k : ℕ) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {s : Set ℝ} (hlo : Set.Ioi 0 ⊆ s) (hhi : s ⊆ Set.Ici 0) {δ : ℝ}
    (hU_int : Integrable (fun x => (markovKreinUpper k).eval x) ν)
    (hL_int : Integrable (fun x => (markovKreinLower k).eval x) ν)
    (hδU : |∫ x, (markovKreinUpper k).eval x ∂ν -
        ∫ x, (markovKreinUpper k).eval x ∂gaussianReal 0 1| ≤ δ)
    (hδL : |∫ x, (markovKreinLower k).eval x ∂ν -
        ∫ x, (markovKreinLower k).eval x ∂gaussianReal 0 1| ≤ δ) :
    |ν.real s - 1 / 2| ≤ wallisGap k / 2 + δ := by
  rw [integral_markovKreinUpper] at hδU
  rw [integral_markovKreinLower] at hδL
  exact abs_measureReal_sub_half_le_of_sandwich hlo hhi hU_int hL_int
    (markovKreinLower_le_indicator_Ioi k) (indicator_Ici_le_markovKreinUpper k) hδU hδL

private theorem integrable_pow_of_even_pow {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {m : ℕ} (hm : Integrable (fun x : ℝ => x ^ (2 * m)) ν) {j : ℕ} (hj : j ≤ 2 * m) :
    Integrable (fun x : ℝ => x ^ j) ν := by
  refine ((integrable_const (1 : ℝ)).add hm).mono' (continuous_pow j).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  dsimp only [Pi.add_apply]
  have heven : |x| ^ (2 * m) = x ^ (2 * m) := by
    rw [pow_mul, sq_abs, ← pow_mul]
  rcases le_total |x| 1 with hx | hx
  · have h1 : |x| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
    have h2 : 0 ≤ x ^ (2 * m) := heven ▸ pow_nonneg (abs_nonneg x) _
    linarith
  · have h1 : |x| ^ j ≤ |x| ^ (2 * m) := pow_le_pow_right₀ hx hj
    linarith

private theorem integrable_and_integral_eval_eq_of_moment_eq {ν μ : Measure ℝ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {d : ℕ}
    (hν : ∀ j ≤ d, Integrable (fun x : ℝ => x ^ j) ν)
    (hμ : ∀ j ≤ d, Integrable (fun x : ℝ => x ^ j) μ)
    (hmom : ∀ j, 1 ≤ j → j ≤ d → ∫ x, x ^ j ∂ν = ∫ x, x ^ j ∂μ)
    {p : ℝ[X]} (hp : p.natDegree ≤ d) :
    Integrable (fun x => p.eval x) ν ∧ ∫ x, p.eval x ∂ν = ∫ x, p.eval x ∂μ := by
  have hev : ∀ x : ℝ, p.eval x = ∑ j ∈ Finset.range (d + 1), p.coeff j * x ^ j :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)
  have hν_term : ∀ j ∈ Finset.range (d + 1), Integrable (fun x : ℝ => p.coeff j * x ^ j) ν :=
    fun j hj => (hν j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_mul _
  have hμ_term : ∀ j ∈ Finset.range (d + 1), Integrable (fun x : ℝ => p.coeff j * x ^ j) μ :=
    fun j hj => (hμ j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_mul _
  have hmom0 : ∀ j ≤ d, ∫ x, x ^ j ∂ν = ∫ x, x ^ j ∂μ := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · simp only [pow_zero, integral_const, probReal_univ, one_smul]
    · exact hmom j hpos hj
  simp_rw [hev]
  refine ⟨integrable_finsetSum _ hν_term, ?_⟩
  rw [integral_finsetSum _ hν_term, integral_finsetSum _ hμ_term]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_const_mul, integral_const_mul, hmom0 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

private theorem gaussianReal_eq_map_affine (μ : ℝ) {v : NNReal} :
    Measure.map (fun x : ℝ => Real.sqrt (v : ℝ) * x + μ) (gaussianReal 0 1) =
      gaussianReal μ v := by
  have hm₁ : Measurable (fun y : ℝ => y + μ) := measurable_add_const μ
  have hm₂ : Measurable (fun x : ℝ => Real.sqrt (v : ℝ) * x) :=
    measurable_const_mul (Real.sqrt (v : ℝ))
  change Measure.map ((fun y : ℝ => y + μ) ∘ (fun x : ℝ => Real.sqrt (v : ℝ) * x))
      (gaussianReal 0 1) = gaussianReal μ v
  rw [← Measure.map_map hm₁ hm₂, gaussianReal_map_const_mul (Real.sqrt (v : ℝ)),
    gaussianReal_map_add_const μ]
  simp only [mul_zero, zero_add, mul_one]
  congr 1
  exact NNReal.eq (Real.sq_sqrt (NNReal.coe_nonneg v))

private theorem integral_comp_affine_gaussianReal (μ : ℝ) {v : NNReal} (hv : v ≠ 0) (p : ℝ[X]) :
    ∫ x, (p.comp (C (Real.sqrt (v : ℝ))⁻¹ * (X - C μ))).eval x ∂gaussianReal μ v =
      ∫ x, p.eval x ∂gaussianReal 0 1 := by
  have hσ_pos : 0 < Real.sqrt (v : ℝ) :=
    Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hmeas : Measurable (fun x : ℝ => Real.sqrt (v : ℝ) * x + μ) :=
    (measurable_const_mul (Real.sqrt (v : ℝ))).add_const μ
  rw [← gaussianReal_eq_map_affine μ (v := v),
    integral_map hmeas.aemeasurable
      (p.comp (C (Real.sqrt (v : ℝ))⁻¹ * (X - C μ))).continuous.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [eval_comp]
  congr 1
  simp only [eval_mul, eval_C, eval_sub, eval_X]
  field_simp [hσ_pos.ne']
  ring

/-- Affine-rescaled degree-`4k` Markov–Krein sandwiching polynomials around any mean `μ`
and nonzero variance `v` for `gaussianReal μ v`. -/
theorem exists_affine_markovKrein_sandwich (k : ℕ) (μ : ℝ) {v : NNReal} (hv : v ≠ 0) :
    ∃ L U : ℝ[X],
      L.natDegree = 4 * k ∧ U.natDegree = 4 * k ∧
      (∀ x : ℝ, L.eval x ≤ Set.indicator (Set.Ioi μ) (fun _ => (1 : ℝ)) x) ∧
      (∀ x : ℝ, Set.indicator (Set.Ici μ) (fun _ => (1 : ℝ)) x ≤ U.eval x) ∧
      ∫ x, U.eval x ∂gaussianReal μ v = (1 + wallisGap k) / 2 ∧
      ∫ x, L.eval x ∂gaussianReal μ v = (1 - wallisGap k) / 2 ∧
      ∫ x, (U.eval x - L.eval x) ∂gaussianReal μ v = wallisGap k := by
  have hσ_pos : 0 < Real.sqrt (v : ℝ) :=
    Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  let lin : ℝ[X] := C (Real.sqrt (v : ℝ))⁻¹ * (X - C μ)
  have hlin_deg : lin.natDegree = 1 := by
    rw [natDegree_C_mul (inv_ne_zero hσ_pos.ne'), natDegree_X_sub_C]
  have hlin_nonneg : ∀ x : ℝ, μ ≤ x ↔ 0 ≤ lin.eval x := fun x => by
    simp only [lin, eval_mul, eval_C, eval_sub, eval_X]
    rw [mul_nonneg_iff_of_pos_left (inv_pos.mpr hσ_pos), sub_nonneg]
  have hlin_pos : ∀ x : ℝ, μ < x ↔ 0 < lin.eval x := fun x => by
    simp only [lin, eval_mul, eval_C, eval_sub, eval_X]
    rw [mul_pos_iff_of_pos_left (inv_pos.mpr hσ_pos), sub_pos]
  refine ⟨(markovKreinLower k).comp lin, (markovKreinUpper k).comp lin,
    by rw [natDegree_comp, markovKreinLower_natDegree, hlin_deg, mul_one],
    by rw [natDegree_comp, markovKreinUpper_natDegree, hlin_deg, mul_one],
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have h := markovKreinLower_le_indicator_Ioi k (lin.eval x)
    rw [eval_comp]
    by_cases hx : μ < x
    · rw [Set.indicator_of_mem hx]
      rwa [Set.indicator_of_mem ((hlin_pos x).mp hx)] at h
    · rw [Set.indicator_of_notMem hx]
      rwa [Set.indicator_of_notMem (mt (hlin_pos x).mpr hx)] at h
  · intro x
    have h := indicator_Ici_le_markovKreinUpper k (lin.eval x)
    rw [eval_comp]
    by_cases hx : μ ≤ x
    · rw [Set.indicator_of_mem hx]
      rwa [Set.indicator_of_mem ((hlin_nonneg x).mp hx)] at h
    · rw [Set.indicator_of_notMem hx]
      rwa [Set.indicator_of_notMem (mt (hlin_nonneg x).mpr hx)] at h
  · rw [integral_comp_affine_gaussianReal μ hv, integral_markovKreinUpper]
  · rw [integral_comp_affine_gaussianReal μ hv, integral_markovKreinLower]
  · rw [integral_sub (integrable_eval_gaussianReal _) (integrable_eval_gaussianReal _),
      integral_comp_affine_gaussianReal μ hv, integral_comp_affine_gaussianReal μ hv,
      integral_markovKreinUpper, integral_markovKreinLower]
    ring

/-- Any probability measure `ν` with finite `(4k)`-th moment matching the first `4k` moments of
`gaussianReal μ v` (`v ≠ 0`) assigns probability within `wallisGap k / 2` of `1 / 2` to any
half-line `s` with `(μ, ∞) ⊆ s ⊆ [μ, ∞)` [KreinNudelman1977]
[DiakonikolasGopalanJaiswalServedioViola2010]. -/
theorem abs_measureReal_sub_half_le_of_gaussian_moment_eq (k : ℕ) (μ : ℝ)
    {v : NNReal} (hv : v ≠ 0) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {s : Set ℝ} (hlo : Set.Ioi μ ⊆ s) (hhi : s ⊆ Set.Ici μ)
    (hint : Integrable (fun x : ℝ => x ^ (4 * k)) ν)
    (hmom : ∀ j, 1 ≤ j → j ≤ 4 * k → ∫ x, x ^ j ∂ν = ∫ x, x ^ j ∂gaussianReal μ v) :
    |ν.real s - 1 / 2| ≤ wallisGap k / 2 := by
  obtain ⟨L, U, hL_deg, hU_deg, hL_le, hU_ge, hU_int_g, hL_int_g, -⟩ :=
    exists_affine_markovKrein_sandwich k μ hv
  have hν_int : ∀ j ≤ 4 * k, Integrable (fun x : ℝ => x ^ j) ν := fun j hj =>
    integrable_pow_of_even_pow (m := 2 * k)
      (by simpa only [show 2 * (2 * k) = 4 * k by omega] using hint) (by omega)
  have hg : ∀ j ≤ 4 * k, Integrable (fun x : ℝ => x ^ j) (gaussianReal μ v) := fun j _ => by
    simpa only [eval_pow, eval_X] using integrable_eval_gaussianReal (μ := μ) (v := v) (X ^ j)
  obtain ⟨hU_int, hU_eq⟩ := integrable_and_integral_eval_eq_of_moment_eq hν_int hg hmom hU_deg.le
  obtain ⟨hL_int, hL_eq⟩ := integrable_and_integral_eval_eq_of_moment_eq hν_int hg hmom hL_deg.le
  have hbound := abs_measureReal_sub_half_le_of_sandwich (δ := 0) hlo hhi hU_int hL_int
    hL_le hU_ge (by rw [hU_eq, hU_int_g, sub_self, abs_zero])
    (by rw [hL_eq, hL_int_g, sub_self, abs_zero])
  rwa [add_zero] at hbound

end ProbabilityTheory
