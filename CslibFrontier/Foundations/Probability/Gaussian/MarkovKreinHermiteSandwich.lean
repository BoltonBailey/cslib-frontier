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

* `Cslib.ForMathlib.ProbabilityTheory.hermiteOddQuot`: the monic degree-`2k` polynomial
  `Q_k = He_{2k+1} / X`.
* `Cslib.ForMathlib.ProbabilityTheory.markovKreinUpper`: the unique polynomial `U_k` of degree
  `≤ 4k` interpolating `1_{z ≥ 0}` with zero derivative at every nonzero root of `He_{2k+1}`
  and value `1` at `0`.
* `Cslib.ForMathlib.ProbabilityTheory.markovKreinLower`: the reflected lower sandwich
  `1 - U_k(-X)`.
* `Cslib.ForMathlib.ProbabilityTheory.wallisGap`: the exact Gaussian `L¹` gap
  `4 ^ k * (k !) ^ 2 / (2 * k + 1) !`.

## Main results

* `Cslib.ForMathlib.ProbabilityTheory.exists_strictMono_roots_hermite`,
  `Cslib.ForMathlib.ProbabilityTheory.exists_strictMono_posRoots_hermite_odd`: real simple
  splitting and symmetric odd-degree factorization of the probabilists' Hermite polynomials
  [Szego1975].
* `Cslib.ForMathlib.ProbabilityTheory.exists_unique_markovKreinUpper`,
  `Cslib.ForMathlib.ProbabilityTheory.markovKreinUpper_sub_lower`: Bézout construction, uniqueness,
  and the exact square identity `U_k - L_k = (Q_k / Q_k(0)) ^ 2` [Freud1971].
* `Cslib.ForMathlib.ProbabilityTheory.indicator_Ici_le_markovKreinUpper`,
  `Cslib.ForMathlib.ProbabilityTheory.markovKreinLower_le_indicator_Ioi`: global pointwise
  sandwiching on `ℝ` proved via Rolle root counting and derivative sign alternation.
* `Cslib.ForMathlib.ProbabilityTheory.integral_markovKreinUpper_sub_lower`,
  `Cslib.ForMathlib.ProbabilityTheory.integral_markovKreinUpper`,
  `Cslib.ForMathlib.ProbabilityTheory.integral_markovKreinLower`: exact standard Gaussian
  expectations and Wallis gap.
* `Cslib.ForMathlib.ProbabilityTheory.wallisGap_le_inv_sqrt`,
  `Cslib.ForMathlib.ProbabilityTheory.inv_sqrt_le_wallisGap`,
  `Cslib.ForMathlib.ProbabilityTheory.exists_wallisGap_lt`: sharp `Θ(1 / √(k + 1))` bounds and
  vanishing limit.
* `Cslib.ForMathlib.ProbabilityTheory.abs_measureReal_sub_half_le_of_approx_markovKrein`,
  `Cslib.ForMathlib.ProbabilityTheory.exists_affine_markovKrein_sandwich`,
  `Cslib.ForMathlib.ProbabilityTheory.abs_measureReal_sub_half_le_of_gaussian_moment_eq`:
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
open Polynomial MeasureTheory ProbabilityTheory
open Cslib.ForMathlib.Polynomial (neg_one_pow_mul_prod_sub prod_erase_sub_sign_pos)

namespace Cslib.ForMathlib.ProbabilityTheory

/-! ### Section 1: Real splitting and odd symmetry of probabilists' Hermite polynomials -/

private noncomputable abbrev hermiteR (n : ℕ) : ℝ[X] :=
  (Polynomial.hermite n).map (algebraMap ℤ ℝ)

private theorem hermiteR_monic (n : ℕ) : (hermiteR n).Monic :=
  (Polynomial.hermite_monic n).map (algebraMap ℤ ℝ)

private theorem hermiteR_natDegree (n : ℕ) : (hermiteR n).natDegree = n := by
  rw [hermiteR, (Polynomial.hermite_monic n).natDegree_map, Polynomial.natDegree_hermite]

private theorem aeval_hermite_eq_eval_hermiteR (n : ℕ) (x : ℝ) :
    Polynomial.aeval x (Polynomial.hermite n) = (hermiteR n).eval x := by
  rw [hermiteR, Polynomial.eval_map, ← Polynomial.aeval_def]

private theorem hermiteR_eval_neg (n : ℕ) (x : ℝ) :
    (hermiteR n).eval (-x) = (-1 : ℝ) ^ n * (hermiteR n).eval x := by
  simpa only [Polynomial.aeval_comp, map_neg, Polynomial.aeval_X, map_mul, map_pow, map_one,
    aeval_hermite_eq_eval_hermiteR] using
    congrArg (fun p : ℤ[X] => Polynomial.aeval x p) (Polynomial.hermite_comp_neg n)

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
  rw [(Finset.mul_prod_erase Finset.univ (fun j => X - C (r j)) (Finset.mem_univ i)).symm,
    derivative_mul]
  simp [eval_prod]

private theorem eq_C_mul_prod_X_sub_C_of_strictMono_roots {n : ℕ} {p : ℝ[X]} (hp : p ≠ 0)
    (hdeg : p.natDegree ≤ n) {t : Fin n → ℝ} (ht : StrictMono t)
    (hroots : ∀ i, p.eval (t i) = 0) :
    p = C p.leadingCoeff * ∏ i : Fin n, (X - C (t i)) ∧ p.natDegree = n := by
  let s : Finset ℝ := Finset.univ.image t
  have hcard_s : s.card = n := by
    rw [Finset.card_image_of_injective _ ht.injective, Finset.card_univ, Fintype.card_fin]
  have hle : s.val ≤ p.roots := (Multiset.le_iff_subset s.nodup).mpr fun a ha => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp ha)
    exact (Polynomial.mem_roots hp).mpr (hroots i)
  have hcard_le : n ≤ p.roots.card := hcard_s ▸ Multiset.card_le_card hle
  have hdeg_eq : p.natDegree = n := le_antisymm hdeg (hcard_le.trans (Polynomial.card_roots' p))
  have hcard_eq : p.roots.card = p.natDegree :=
    le_antisymm (Polynomial.card_roots' p) (hdeg_eq ▸ hcard_le)
  have hs_eq : s.val = p.roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [hcard_eq, hdeg_eq, ← Finset.card_def, hcard_s])
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard_eq
  rw [← hs_eq, show (Multiset.map (fun a => X - C a) s.val).prod = ∏ i : Fin n, (X - C (t i)) from
    Finset.prod_image fun _ _ _ _ hij => ht.injective hij] at hfac
  exact ⟨hfac.symm, hdeg_eq⟩

private theorem exists_large_pos_eval_hermiteR (n : ℕ) (hn : 0 < n) (M : ℝ) :
    ∃ B > M, 0 < (hermiteR n).eval B := by
  have hdeg : 0 < (hermiteR n).degree := by
    rw [Polynomial.degree_eq_natDegree (hermiteR_monic n).ne_zero, hermiteR_natDegree]
    exact_mod_cast hn
  have htend := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdeg
    ((hermiteR_monic n).leadingCoeff ▸ zero_le_one)
  obtain ⟨B₀, hB₀⟩ :=
    Filter.eventually_atTop.mp (htend.eventually (Filter.eventually_gt_atTop (0 : ℝ)))
  exact ⟨max B₀ (M + 1), lt_of_lt_of_le (lt_add_one M) (le_max_right _ _),
    hB₀ _ (le_max_left _ _)⟩

private theorem hermiteR_step_sign {m : ℕ} {r : Fin (m + 1) → ℝ} (hr : StrictMono r)
    (hH : hermiteR (m + 1) = ∏ j : Fin (m + 1), (X - C (r j))) (i : Fin (m + 1)) :
    0 < (-1 : ℝ) ^ (m + 1 - i.val) * (hermiteR (m + 2)).eval (r i) := by
  have hri : (hermiteR (m + 1)).eval (r i) = 0 := by
    rw [hH, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hev : (hermiteR (m + 2)).eval (r i) = -∏ j ∈ Finset.univ.erase i, (r i - r j) := by
    rw [hermiteR, Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_X, ← Polynomial.derivative_map]
    change (X * hermiteR (m + 1) - derivative (hermiteR (m + 1))).eval (r i) = _
    rw [eval_sub, eval_mul, hri, mul_zero, zero_sub, hH, eval_derivative_prod_X_sub_C]
  rw [hev, show m + 1 - i.val = (m - i.val) + 1 by omega, pow_succ, mul_neg_one, neg_mul_neg]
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
  have hneg1_pair (k : ℕ) : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k = -1 := by
    rw [← pow_add]
    exact Odd.neg_one_pow ⟨k, by omega⟩
  have hleft_mul :
      (hermiteR (m + 2)).eval (-A) * (hermiteR (m + 2)).eval (r ⟨0, by omega⟩) < 0 := by
    have hAneg : (-1 : ℝ) ^ (m + 2) * (hermiteR (m + 2)).eval (-A) = (hermiteR (m + 2)).eval A := by
      rw [hermiteR_eval_neg, ← mul_assoc, ← mul_pow]
      norm_num
    have hmul := mul_pos (hAneg.symm ▸ hA_pos)
      (by simpa only [Nat.sub_zero] using hsign ⟨0, by omega⟩)
    have hpow := hneg1_pair (m + 1)
    nlinarith
  have hright_mul : (hermiteR (m + 2)).eval (r ⟨m, by omega⟩) * (hermiteR (m + 2)).eval B < 0 := by
    have hm := hsign ⟨m, by omega⟩
    rw [show m + 1 - m = 1 by omega, pow_one] at hm
    nlinarith
  obtain ⟨t0, ht0_mem, ht0_root⟩ :=
    Cslib.ForMathlib.Polynomial.exists_root_Ioo_of_mul_neg (by linarith) hleft_mul
  obtain ⟨tlast, htlast_mem, htlast_root⟩ :=
    Cslib.ForMathlib.Polynomial.exists_root_Ioo_of_mul_neg hB_gt hright_mul
  have hmid (i : Fin m) : ∃ x ∈ Set.Ioo (r ⟨i.val, by omega⟩) (r ⟨i.val + 1, by omega⟩),
      (hermiteR (m + 2)).eval x = 0 := by
    have hmul := mul_pos (hsign ⟨i.val, by omega⟩) (hsign ⟨i.val + 1, by omega⟩)
    have hpow : (-1 : ℝ) ^ (m + 1 - i.val) * (-1 : ℝ) ^ (m + 1 - (i.val + 1)) = -1 := by
      rw [show m + 1 - i.val = (m - i.val) + 1 by omega,
        show m + 1 - (i.val + 1) = m - i.val by omega]
      exact hneg1_pair (m - i.val)
    exact Cslib.ForMathlib.Polynomial.exists_root_Ioo_of_mul_neg
      (hr (Fin.mk_lt_mk.mpr (by omega))) (by nlinarith)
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
  have ht_lt_r (j : Fin (m + 1)) : t j.castSucc < r j := by
    by_cases hj0 : j.val = 0
    · simp only [t, Fin.val_castSucc, hj0, ↓reduceDIte]
      rwa [show j = ⟨0, by omega⟩ from Fin.ext hj0]
    · simp only [t, Fin.val_castSucc, hj0, show j.val ≠ m + 1 by omega, ↓reduceDIte]
      have h := (htmid ⟨j.val - 1, by omega⟩).left.right
      rwa [show (⟨j.val - 1 + 1, by omega⟩ : Fin (m + 1)) = j from
        Fin.ext (show j.val - 1 + 1 = j.val by omega)] at h
  have hr_lt_t (j : Fin (m + 1)) : r j < t j.succ := by
    by_cases hjl : j.val + 1 = m + 1
    · simp only [t, Fin.val_succ, hjl, ↓reduceDIte]
      rwa [show j = ⟨m, by omega⟩ from Fin.ext (show j.val = m by omega)]
    · simp only [t, Fin.val_succ, show j.val + 1 ≠ 0 by omega, hjl, ↓reduceDIte]
      exact (htmid ⟨j.val, by omega⟩).left.left
  have ht_mono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun j =>
    (ht_lt_r j).trans (hr_lt_t j)
  have ht_roots (j : Fin (m + 2)) : (hermiteR (m + 2)).eval (t j) = 0 := by
    dsimp only [t]
    split_ifs
    · exact ht0_root
    · exact htlast_root
    · exact (htmid _).right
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
    exact ⟨Fin.elim0, fun i => i.elim0, by simp [Polynomial.hermite_zero]⟩
  | succ m ih =>
    cases m with
    | zero =>
      exact ⟨fun _ => 0, fun i j hij => by omega, by simp⟩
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
  let e : Fin (k + (1 + k)) ≃ Fin (2 * k + 1) := finCongr (by omega)
  rw [← Equiv.prod_comp e, Fin.prod_univ_add, Fin.prod_univ_add, Fin.prod_univ_one]
  have hmid : r (e (Fin.natAdd k (Fin.castAdd k 0))) = 0 := by
    rw [show e (Fin.natAdd k (Fin.castAdd k 0)) = ⟨k, by omega⟩ from Fin.ext (by simp [e]), hmid0]
  have hpPos : ∏ j : Fin k, (X - C (r (e (Fin.natAdd k (Fin.natAdd 1 j))))) =
      ∏ j : Fin k, (X - C (ρ j)) := Finset.prod_congr rfl fun j _ => by
    congr 2
    rw [show e (Fin.natAdd k (Fin.natAdd 1 j)) = ⟨k + 1 + j.val, by omega⟩ from
      Fin.ext (by simp [e, Nat.add_assoc]), hpos j]
  have hpNeg : ∏ j : Fin k, (X - C (r (e (Fin.castAdd (1 + k) j)))) =
      ∏ j : Fin k, (X + C (ρ j)) := by
    rw [← Equiv.prod_comp Fin.revPerm]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hidx : e (Fin.castAdd (1 + k) (Fin.revPerm j)) = ⟨k - 1 - j.val, by omega⟩ := by
      apply Fin.ext
      simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.revPerm_apply, Fin.val_rev]
      omega
    rw [hidx, hneg j, map_neg, sub_neg_eq_add]
  rw [hmid, map_zero, sub_zero, hpPos, hpNeg]
  ring

/-- Every odd-degree probabilists' Hermite polynomial `He_{2k+1}` factors symmetrically over `ℝ`
as `X * (∏ j, (X - C (ρ j))) * (∏ j, (X + C (ρ j)))` with `0 < ρ 0 < ... < ρ (k - 1)`
[Szego1975, §3.3]. -/
theorem exists_strictMono_posRoots_hermite_odd (k : ℕ) :
    ∃ ρ : Fin k → ℝ, StrictMono ρ ∧ (∀ j, 0 < ρ j) ∧
      (Polynomial.hermite (2 * k + 1)).map (algebraMap ℤ ℝ) =
        X * (∏ j : Fin k, (X - C (ρ j))) * (∏ j : Fin k, (X + C (ρ j))) := by
  obtain ⟨r, hr, hH⟩ := exists_strictMono_roots_hermite (2 * k + 1)
  let r' : Fin (2 * k + 1) → ℝ := fun i => -r i.rev
  have hr' : StrictMono r' := fun _ _ hij => neg_lt_neg (hr (Fin.rev_lt_rev.mpr hij))
  have hroot_iff (x : ℝ) : (hermiteR (2 * k + 1)).eval x = 0 ↔ x ∈ Finset.univ.image r := by
    rw [hermiteR, hH, eval_prod, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero, Finset.mem_image]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
  have him : Finset.univ.image r = Finset.univ.image r' := by
    refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by
      rw [Finset.card_image_of_injective _ hr.injective,
        Finset.card_image_of_injective _ hr'.injective])).symm
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    rw [← hroot_iff, hermiteR_eval_neg,
      (hroot_iff _).mpr (Finset.mem_image_of_mem r (Finset.mem_univ i.rev)), mul_zero]
  have hsym : r = r' := strictMono_eq_of_image_eq hr hr' him
  have hmid0 : r ⟨k, by omega⟩ = 0 := by
    have h := congrFun hsym ⟨k, by omega⟩
    dsimp only [r'] at h
    rw [show (⟨k, by omega⟩ : Fin (2 * k + 1)).rev = ⟨k, by omega⟩ from Fin.ext (by
      simp only [Fin.val_rev]
      omega)] at h
    linarith
  let ρ : Fin k → ℝ := fun j => r ⟨k + 1 + j.val, by omega⟩
  refine ⟨ρ, fun _ _ hij => hr (Fin.mk_lt_mk.mpr (by omega)),
    fun _ => hmid0 ▸ hr (Fin.mk_lt_mk.mpr (by omega)),
    hH.trans (prod_X_sub_C_split_odd hmid0 (fun _ => rfl) fun j => ?_)⟩
  have h := congrFun hsym ⟨k - 1 - j.val, by omega⟩
  simpa only [r', ρ, show (⟨k - 1 - j.val, by omega⟩ : Fin (2 * k + 1)).rev =
    ⟨k + 1 + j.val, by omega⟩ from Fin.ext (by
      simp only [Fin.val_rev]
      omega)] using h

/-! ### Section 2: Canonical Markov–Krein Hermite interpolation and exact difference -/

private theorem sq_X_sub_C_dvd_iff (p : ℝ[X]) (r : ℝ) :
    (X - C r) ^ 2 ∣ p ↔ p.eval r = 0 ∧ (derivative p).eval r = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    simp [sq, derivative_mul]
  · rintro ⟨hr, hdr⟩
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    have hq0 : q.eval r = 0 := by
      have hd := congrArg (Polynomial.eval r ∘ derivative) hq
      simpa [derivative_mul, hdr] using hd.symm
    obtain ⟨s, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hq0
    refine ⟨s, ?_⟩
    rw [hq]
    ring

private theorem isCoprime_X_mul_pos_sq_neg_sq {k : ℕ} {ρ : Fin k → ℝ} (hρ_pos : ∀ j, 0 < ρ j) :
    IsCoprime (X * (∏ j : Fin k, (X - C (ρ j))) ^ 2) ((∏ j : Fin k, (X + C (ρ j))) ^ 2) := by
  have hX : IsCoprime (X : ℝ[X]) (∏ j : Fin k, (X + C (ρ j))) :=
    IsCoprime.prod_right fun j _ => by
      simpa only [map_zero, sub_zero, map_neg, sub_neg_eq_add] using
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (a := (0 : ℝ)) (b := -ρ j)
          (Ne.isUnit (by linarith [hρ_pos j]))
  have hP : IsCoprime (∏ i : Fin k, (X - C (ρ i))) (∏ j : Fin k, (X + C (ρ j))) :=
    IsCoprime.prod_left fun i _ => IsCoprime.prod_right fun j _ => by
      simpa only [map_neg, sub_neg_eq_add] using
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (a := ρ i) (b := -ρ j)
          (Ne.isUnit (by linarith [hρ_pos i, hρ_pos j]))
  exact hX.pow_right.mul_left hP.pow_left.pow_right

private theorem exists_bezout_upper {k : ℕ} {ρ : Fin k → ℝ} (hρ_pos : ∀ j, 0 < ρ j) :
    ∃ U : ℝ[X], U.natDegree ≤ 4 * k ∧
      (∏ j : Fin k, (X + C (ρ j))) ^ 2 ∣ U ∧
      X * (∏ j : Fin k, (X - C (ρ j))) ^ 2 ∣ U - 1 := by
  let Ppos : ℝ[X] := ∏ j : Fin k, (X - C (ρ j))
  let Pneg : ℝ[X] := ∏ j : Fin k, (X + C (ρ j))
  have hPpos_monic : Ppos.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hPpos_deg : Ppos.natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp
  have hPneg_deg : Pneg.natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _]
    simp
  let D : ℝ[X] := X * Ppos ^ 2
  have hD_monic : D.Monic := monic_X.mul (hPpos_monic.pow 2)
  have hD_deg : D.natDegree = 2 * k + 1 := by
    rw [monic_X.natDegree_mul (hPpos_monic.pow 2), natDegree_X, hPpos_monic.natDegree_pow,
      hPpos_deg]
    omega
  have hD_ne_one : D ≠ 1 := fun h => by
    have := congrArg Polynomial.natDegree h
    rw [hD_deg, natDegree_one] at this
    omega
  obtain ⟨A, B, hAB⟩ := isCoprime_X_mul_pos_sq_neg_sq hρ_pos
  have hB₀_lt : (B %ₘ D).natDegree < 2 * k + 1 :=
    hD_deg ▸ Polynomial.natDegree_modByMonic_lt B hD_monic hD_ne_one
  refine ⟨B %ₘ D * Pneg ^ 2, by nat_degree, ⟨B %ₘ D, mul_comm _ _⟩,
    ⟨-(A + (B /ₘ D) * Pneg ^ 2), ?_⟩⟩
  linear_combination (Polynomial.modByMonic_add_div B D) * Pneg ^ 2 + hAB

private theorem eval_hermite_odd_eq_zero_iff {k : ℕ} {ρ : Fin k → ℝ}
    (hH : hermiteR (2 * k + 1) = X * (∏ j : Fin k, (X - C (ρ j))) * (∏ j : Fin k, (X + C (ρ j))))
    (x : ℝ) :
    Polynomial.aeval x (Polynomial.hermite (2 * k + 1)) = 0 ↔
      x = 0 ∨ (∃ j : Fin k, x = ρ j) ∨ (∃ j : Fin k, x = -ρ j) := by
  rw [aeval_hermite_eq_eval_hermiteR, hH]
  simp only [eval_mul, eval_X, eval_prod, eval_sub, eval_add, eval_C, mul_eq_zero,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero, add_eq_zero_iff_eq_neg,
    or_assoc]

private theorem dvd_sq_prod_of_roots_deriv {k : ℕ} {a : Fin k → ℝ} (ha : Function.Injective a)
    (p : ℝ[X]) (h : ∀ j : Fin k, p.eval (a j) = 0 ∧ (derivative p).eval (a j) = 0) :
    (∏ j : Fin k, (X - C (a j))) ^ 2 ∣ p := by
  rw [← Finset.prod_pow]
  exact Finset.prod_dvd_of_coprime
    (fun _ _ _ _ hij => (Polynomial.pairwise_coprime_X_sub_C ha hij).pow_left.pow_right)
    fun j _ => (sq_X_sub_C_dvd_iff p (a j)).mpr (h j)

private theorem dvd_sq_neg_prod_of_roots_deriv {k : ℕ} {ρ : Fin k → ℝ} (hρ : Function.Injective ρ)
    (p : ℝ[X]) (h : ∀ j : Fin k, p.eval (-ρ j) = 0 ∧ (derivative p).eval (-ρ j) = 0) :
    (∏ j : Fin k, (X + C (ρ j))) ^ 2 ∣ p := by
  simpa only [Function.comp_apply, map_neg, sub_neg_eq_add] using
    dvd_sq_prod_of_roots_deriv (neg_injective.comp hρ) p h

private theorem natDegree_X_mul_pos_sq_neg_sq {k : ℕ} (ρ : Fin k → ℝ) :
    ((X * (∏ j : Fin k, (X - C (ρ j))) ^ 2) * (∏ j : Fin k, (X + C (ρ j))) ^ 2).natDegree =
      4 * k + 1 := by
  have hPneg_monic : (∏ j : Fin k, (X + C (ρ j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _
  have hPpos_monic : (∏ j : Fin k, (X - C (ρ j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  rw [(monic_X.mul (hPpos_monic.pow 2)).natDegree_mul (hPneg_monic.pow 2),
    monic_X.natDegree_mul (hPpos_monic.pow 2), natDegree_X,
    hPpos_monic.natDegree_pow, hPneg_monic.natDegree_pow,
    Polynomial.natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _,
    Polynomial.natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _]
  simp only [natDegree_X_sub_C, natDegree_X_add_C, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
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
    rw [show p - U = (p - 1) - (U - 1) by ring]
    refine dvd_sub ?_ hU_pos
    have hX_dvd : X ∣ p - 1 := by
      rw [← sub_zero (X : ℝ[X]), ← map_zero C, Polynomial.dvd_iff_isRoot, IsRoot.def,
        eval_sub, eval_one, hp0, sub_self]
    have hP_dvd : (∏ j : Fin k, (X - C (ρ j))) ^ 2 ∣ p - 1 :=
      dvd_sq_prod_of_roots_deriv hρ_mono.injective (p - 1) fun j => by
        have ⟨h1, h2⟩ := hp_pos (ρ j) (hρ_pos j)
          ((eval_hermite_odd_eq_zero_iff hH _).mpr (Or.inr (Or.inl ⟨j, rfl⟩)))
        exact ⟨by simp [h1], by simp [h2]⟩
    have hcop : IsCoprime (X : ℝ[X]) ((∏ j : Fin k, (X - C (ρ j))) ^ 2) :=
      (IsCoprime.prod_right fun j _ => by
        simpa only [map_zero, sub_zero] using
          Polynomial.isCoprime_X_sub_C_of_isUnit_sub (a := (0 : ℝ)) (b := ρ j)
            (Ne.isUnit (by linarith [hρ_pos j]))).pow_right
    exact hcop.mul_dvd hX_dvd hP_dvd
  have hall_dvd := (isCoprime_X_mul_pos_sq_neg_sq hρ_pos).mul_dvd hpos_dvd hneg_dvd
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
  refine ⟨U, ⟨hU_deg, ?_, ?_, ?_⟩, fun p ⟨hp_deg, hp0, hp_neg, hp_pos⟩ =>
    markovKreinUpper_eq_of_spec hρ_mono hρ_pos hH hU_deg hU_neg hU_pos hp_deg hp0 hp_neg hp_pos⟩
  · have hX : X - C (0 : ℝ) ∣ U - 1 := by
      simpa only [map_zero, sub_zero] using dvd_trans (dvd_mul_right X _) hU_pos
    simpa only [IsRoot.def, eval_sub, eval_one, sub_eq_zero] using Polynomial.dvd_iff_isRoot.mp hX
  · intro r hr hroot
    rcases (eval_hermite_odd_eq_zero_iff hH r).mp hroot with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact absurd hr (lt_irrefl 0)
    · exact absurd (hρ_pos j) (not_lt.mpr hr.le)
    · refine (sq_X_sub_C_dvd_iff U (-ρ j)).mp (dvd_trans ?_ hU_neg)
      rw [map_neg, sub_neg_eq_add, ← Finset.prod_pow]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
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
theorem markovKreinUpper_zero : markovKreinUpper 0 = 1 :=
  (markovKreinUpper_unique (by simp only [natDegree_one, Nat.zero_le]) (by simp only [eval_one])
    (fun _ hr hroot =>
      absurd (by simpa only [Nat.mul_zero, zero_add, hermite_one, aeval_X] using hroot) hr.ne)
    (fun _ hr hroot =>
      absurd (by simpa only [Nat.mul_zero, zero_add, hermite_one, aeval_X] using hroot)
        hr.ne')).symm

/-- Base case `k = 0`: `markovKreinLower 0 = 0`. -/
theorem markovKreinLower_zero : markovKreinLower 0 = 0 := by
  simp only [markovKreinLower, markovKreinUpper_zero, one_comp, sub_self]

/-- Exact quotient identity `X * hermiteOddQuot k = He_{2k+1}`. -/
theorem X_mul_hermiteOddQuot (k : ℕ) :
    X * hermiteOddQuot k = (Polynomial.hermite (2 * k + 1)).map (algebraMap ℤ ℝ) := by
  induction k with
  | zero => simp [hermiteOddQuot]
  | succ k ih =>
    have hrec := congrArg (Polynomial.map (algebraMap ℤ ℝ))
      (Polynomial.hermite_succ_succ (2 * k + 1))
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_add,
      Polynomial.map_natCast, Polynomial.map_one] at hrec
    change X * (hermiteR (2 * k + 2) - C ((2 * k + 2 : ℕ) : ℝ) * hermiteOddQuot k) =
      hermiteR (2 * k + 3)
    dsimp only [hermiteR]
    rw [show 2 * k + 3 = 2 * k + 1 + 2 by omega, hrec, mul_sub, ← ih, map_natCast]
    push_cast
    ring

private theorem hermiteOddQuot_monic (k : ℕ) : (hermiteOddQuot k).Monic :=
  monic_X.of_mul_monic_left (X_mul_hermiteOddQuot k ▸ hermiteR_monic (2 * k + 1))

private theorem hermiteOddQuot_natDegree (k : ℕ) : (hermiteOddQuot k).natDegree = 2 * k := by
  have hdeg := congrArg Polynomial.natDegree (X_mul_hermiteOddQuot k)
  rw [monic_X.natDegree_mul (hermiteOddQuot_monic k), natDegree_X, hermiteR_natDegree] at hdeg
  omega

private theorem hermiteOddQuot_eval_zero_mul (k : ℕ) :
    (hermiteOddQuot k).eval 0 * ((2 ^ k * k.factorial : ℕ) : ℝ) =
      (-1 : ℝ) ^ k * ((2 * k + 1).factorial : ℝ) := by
  have hq0 : (hermiteOddQuot k).eval 0 = ((Polynomial.hermite (2 * k + 1)).coeff 1 : ℝ) := by
    simpa only [coeff_X_mul, coeff_zero_eq_eval_zero, coeff_map, eq_intCast] using
      congrArg (fun p : ℝ[X] => p.coeff 1) (X_mul_hermiteOddQuot k)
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
  exact (mul_ne_zero (pow_ne_zero k (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) h.symm

private theorem comp_neg_X_prod_X_sub_C_sq {k : ℕ} (a : Fin k → ℝ) :
    ((∏ j : Fin k, (X - C (a j))) ^ 2).comp (-X) = (∏ j : Fin k, (X + C (a j))) ^ 2 := by
  have h : ∏ j : Fin k, (X - C (a j)).comp (-X) =
      (-1 : ℝ[X]) ^ k * ∏ j : Fin k, (X + C (a j)) := by
    calc ∏ j : Fin k, (X - C (a j)).comp (-X)
        = ∏ j : Fin k, -(X + C (a j)) := Finset.prod_congr rfl fun _ _ => by
            simp only [sub_comp, X_comp, C_comp]
            ring
      _ = (-1 : ℝ[X]) ^ k * ∏ j : Fin k, (X + C (a j)) := by
            rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
  rw [pow_comp, prod_comp, h, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq,
    one_pow, one_mul]

private theorem hermiteOddQuot_sq_dvd_markovKreinUpper_sub_lower (k : ℕ) :
    hermiteOddQuot k ^ 2 ∣ markovKreinUpper k - markovKreinLower k := by
  obtain ⟨ρ, hρ_mono, hρ_pos, hH⟩ := exists_strictMono_posRoots_hermite_odd k
  have hQ_eq : hermiteOddQuot k =
      (∏ j : Fin k, (X - C (ρ j))) * (∏ j : Fin k, (X + C (ρ j))) :=
    mul_left_cancel₀ (X_ne_zero (R := ℝ)) (by rw [X_mul_hermiteOddQuot, hH, mul_assoc])
  have hU_neg : (∏ j : Fin k, (X + C (ρ j))) ^ 2 ∣ markovKreinUpper k :=
    dvd_sq_neg_prod_of_roots_deriv hρ_mono.injective (markovKreinUpper k) fun j =>
      markovKreinUpper_of_root_neg (neg_lt_zero.mpr (hρ_pos j))
        ((eval_hermite_odd_eq_zero_iff hH _).mpr (Or.inr (Or.inr ⟨j, rfl⟩)))
  have hU_pos : (∏ j : Fin k, (X - C (ρ j))) ^ 2 ∣ markovKreinUpper k - 1 :=
    dvd_sq_prod_of_roots_deriv hρ_mono.injective (markovKreinUpper k - 1) fun j => by
      have ⟨h1, h2⟩ := markovKreinUpper_of_root_pos (hρ_pos j)
        ((eval_hermite_odd_eq_zero_iff hH _).mpr (Or.inr (Or.inl ⟨j, rfl⟩)))
      exact ⟨by simp [h1], by simp [h2]⟩
  have hL_neg : (∏ j : Fin k, (X + C (ρ j))) ^ 2 ∣ markovKreinLower k := by
    obtain ⟨q, hq⟩ := hU_pos
    refine ⟨-q.comp (-X), ?_⟩
    have hc := congrArg (fun f : ℝ[X] => f.comp (-X)) hq
    simp only [sub_comp, one_comp, mul_comp, comp_neg_X_prod_X_sub_C_sq ρ] at hc
    rw [markovKreinLower]
    linear_combination -hc
  have hL_pos : (∏ j : Fin k, (X - C (ρ j))) ^ 2 ∣ markovKreinLower k - 1 := by
    obtain ⟨q, hq⟩ := hU_neg
    refine ⟨-q.comp (-X), ?_⟩
    have hc := congrArg (fun f : ℝ[X] => f.comp (-X)) hq
    have hcomp_neg : ((∏ j : Fin k, (X + C (ρ j))) ^ 2).comp (-X) =
        (∏ j : Fin k, (X - C (ρ j))) ^ 2 := by
      simpa only [map_neg, sub_neg_eq_add, ← sub_eq_add_neg] using
        comp_neg_X_prod_X_sub_C_sq (fun j => -ρ j)
    simp only [mul_comp, hcomp_neg] at hc
    rw [markovKreinLower]
    linear_combination -hc
  have hdvd_pos : (∏ j : Fin k, (X - C (ρ j))) ^ 2 ∣ markovKreinUpper k - markovKreinLower k := by
    rw [show markovKreinUpper k - markovKreinLower k =
      (markovKreinUpper k - 1) - (markovKreinLower k - 1) by ring]
    exact dvd_sub hU_pos hL_pos
  rw [hQ_eq, mul_pow]
  exact (isCoprime_X_mul_pos_sq_neg_sq hρ_pos).of_mul_left_right.mul_dvd hdvd_pos
    (dvd_sub hU_neg hL_neg)

/-- Exact square difference formula: `U_k - L_k = (Q_k / Q_k(0)) ^ 2` [Freud1971, §I.5]. -/
theorem markovKreinUpper_sub_lower (k : ℕ) :
    markovKreinUpper k - markovKreinLower k =
      C (((hermiteOddQuot k).eval 0 ^ 2)⁻¹) * hermiteOddQuot k ^ 2 := by
  obtain ⟨R, hR⟩ := hermiteOddQuot_sq_dvd_markovKreinUpper_sub_lower k
  have hR_ne : R ≠ 0 := fun h0 => by
    have hev := congrArg (Polynomial.eval 0) hR
    simp [h0, markovKreinUpper_eval_zero, markovKreinLower_eval_zero] at hev
  have hR_deg : R.natDegree = 0 := by
    have hdeg_le : (markovKreinUpper k - markovKreinLower k).natDegree ≤ 4 * k :=
      (natDegree_sub_le _ _).trans (max_le (markovKreinUpper_natDegree_le k)
        (markovKreinLower_natDegree_le k))
    rw [hR, ((hermiteOddQuot_monic k).pow 2).natDegree_mul' hR_ne,
      (hermiteOddQuot_monic k).natDegree_pow, hermiteOddQuot_natDegree] at hdeg_le
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg] at hR
  have hR0 : R.coeff 0 = ((hermiteOddQuot k).eval 0 ^ 2)⁻¹ := by
    have hev := congrArg (Polynomial.eval 0) hR
    simp only [eval_sub, markovKreinUpper_eval_zero, markovKreinLower_eval_zero, sub_zero,
      eval_mul, eval_pow, eval_C] at hev
    exact eq_inv_of_mul_eq_one_right hev.symm
  rw [hR, hR0, mul_comm]

/-! ### Section 3: Pointwise sandwiching on all of `ℝ` via Rolle root counting -/

private theorem exists_adj_Icc_of_bounds {n : ℕ} (hn : 0 < n) {c : Fin (n + 1) → ℝ}
    {x : ℝ} (hlo : c 0 ≤ x) (hhi : x ≤ c ⟨n, Nat.lt_succ_self n⟩) :
    ∃ j : Fin n, c j.castSucc ≤ x ∧ x ≤ c j.succ := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact ⟨⟨0, Nat.zero_lt_one⟩, hlo, hhi⟩
    | succ r =>
      by_cases hle : x ≤ c ⟨r + 1, by omega⟩
      · obtain ⟨j, hj1, hj2⟩ := ih (Nat.succ_pos r) (c := fun i => c i.castSucc) hlo hle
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
  · simp only [interleavedNodes, show n < 2 * k - 1 by omega, h1, ↓reduceDIte]
    by_cases hp : n % 2 = 0
    · simp only [hp, show (n + 1) % 2 ≠ 0 by omega, ↓reduceDIte]
      convert (hα_mem ⟨n / 2, by omega⟩).left using 2
      exact Fin.ext (show (n + 1) / 2 = n / 2 by omega)
    · simp only [hp, show (n + 1) % 2 = 0 by omega, ↓reduceDIte]
      convert (hα_mem ⟨n / 2, by omega⟩).right using 2
      exact Fin.ext (show (n + 1) / 2 = n / 2 + 1 by omega)
  · by_cases h0 : n < 2 * k - 1
    · simp only [interleavedNodes, h0, h1, ↓reduceDIte, show n % 2 = 0 by omega,
        show n + 1 - (2 * k - 1) = 0 by omega, Nat.zero_mod, Nat.zero_div, ↓reduceIte]
      exact (ha_neg _).trans (hb_zero ▸ (hβ_mem ⟨0, by omega⟩).left)
    · simp only [interleavedNodes, h0, h1, ↓reduceDIte]
      by_cases hp : (n - (2 * k - 1)) % 2 = 0
      · simp only [hp, show (n + 1 - (2 * k - 1)) % 2 ≠ 0 by omega, ↓reduceIte]
        have h := (hβ_mem ⟨(n - (2 * k - 1)) / 2, by omega⟩).right
        rw [hb_succ] at h
        convert h using 2
        exact Fin.ext (show (n + 1 - (2 * k - 1)) / 2 = (n - (2 * k - 1)) / 2 by omega)
      · simp only [hp, show (n + 1 - (2 * k - 1)) % 2 = 0 by omega, ↓reduceIte]
        have h := (hβ_mem ⟨(n - (2 * k - 1)) / 2 + 1, by omega⟩).left
        rw [hb_succ ⟨(n - (2 * k - 1)) / 2, by omega⟩] at h
        convert h using 2
        exact Fin.ext (show (n + 1 - (2 * k - 1)) / 2 = (n - (2 * k - 1)) / 2 + 1 by omega)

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
  let b : Fin (k + 1) → ℝ := fun i => if h0 : i.val = 0 then 0 else ρ ⟨i.val - 1, by omega⟩
  have hb_zero : b ⟨0, by omega⟩ = 0 := by simp only [b, ↓reduceDIte]
  have hb_succ (i : Fin k) : b ⟨i.val + 1, by omega⟩ = ρ i := by
    simp only [b, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
  have hpos_spec (i : Fin k) := markovKreinUpper_of_root_pos (hρ_pos i)
    ((eval_hermite_odd_eq_zero_iff hH _).mpr (Or.inr (Or.inl ⟨i, rfl⟩)))
  refine ⟨a, ρ, b, fun _ _ hij => neg_lt_neg (hρ_mono (Fin.mk_lt_mk.mpr (by omega))),
    fun _ => neg_lt_zero.mpr (hρ_pos _),
    fun i => markovKreinUpper_of_root_neg (neg_lt_zero.mpr (hρ_pos _))
      ((eval_hermite_odd_eq_zero_iff hH _).mpr (Or.inr (Or.inr ⟨⟨k - 1 - i.val, by omega⟩, rfl⟩))),
    hb_zero, hb_succ, Fin.strictMono_iff_lt_succ.mpr fun j => ?_, fun i => ?_,
    fun i => (hpos_spec i).right⟩
  · cases hj : j.val with
    | zero =>
      rw [show j.castSucc = ⟨0, by omega⟩ from Fin.ext hj, hb_zero,
        show j.succ = ⟨0 + 1, by omega⟩ from Fin.ext (by simp [hj]), hb_succ ⟨0, by omega⟩]
      exact hρ_pos _
    | succ m =>
      rw [show j.castSucc = ⟨m + 1, by omega⟩ from Fin.ext hj, hb_succ ⟨m, by omega⟩,
        show j.succ = ⟨(m + 1) + 1, by omega⟩ from Fin.ext (by simp [hj]),
        hb_succ ⟨m + 1, by omega⟩]
      exact hρ_mono (Fin.mk_lt_mk.mpr (by omega))
  · by_cases h0 : i.val = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, hb_zero]
      exact markovKreinUpper_eval_zero k
    · rw [show i = ⟨(i.val - 1) + 1, by omega⟩ from
          Fin.ext (show i.val = (i.val - 1) + 1 by omega),
        hb_succ ⟨i.val - 1, by omega⟩]
      exact (hpos_spec _).left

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
  have hrolle_a (i : Fin (k - 1)) :
      ∃ x ∈ Set.Ioo (a ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩)
          (a ⟨i.val + 1, Nat.lt_sub_iff_add_lt.mp i.isLt⟩),
        (derivative U).eval x = 0 :=
    exists_hasDerivAt_eq_zero (ha_mono (Fin.mk_lt_mk.mpr (by omega))) U.continuous.continuousOn
      ((ha_val ⟨i.val, by omega⟩).left.trans (ha_val ⟨i.val + 1, by omega⟩).left.symm)
      (fun x _ => U.hasDerivAt x)
  have hrolle_b (i : Fin k) :
      ∃ x ∈ Set.Ioo (b ⟨i.val, by omega⟩) (b ⟨i.val + 1, by omega⟩),
        (derivative U).eval x = 0 :=
    exists_hasDerivAt_eq_zero (hb_mono (Fin.mk_lt_mk.mpr (by omega))) U.continuous.continuousOn
      ((hb_val ⟨i.val, by omega⟩).trans (hb_val ⟨i.val + 1, by omega⟩).symm)
      (fun x _ => U.hasDerivAt x)
  choose α hα_mem hα_root using hrolle_a
  choose β hβ_mem hβ_root using hrolle_b
  let c := interleavedNodes a α β ρ
  have hc_mono : StrictMono c := by
    let e : Fin ((4 * k - 2) + 1) ≃o Fin (4 * k - 1) := Fin.castOrderIso (by omega)
    have hce : StrictMono (c ∘ e) := Fin.strictMono_iff_lt_succ.mpr fun j =>
      interleavedNodes_step hk ha_neg hb_zero hb_succ hα_mem hβ_mem j.val (by omega)
    intro i j hij
    simpa only [Function.comp_apply, OrderIso.apply_symm_apply] using
      hce (e.symm.strictMono hij)
  refine ⟨c, hc_mono, fun j => ?_, ?_, ?_, fun j hev => ⟨fun hlt => ?_, fun hge => ?_⟩⟩
  · dsimp only [c, interleavedNodes]
    split_ifs
    · exact (ha_val _).right
    · exact hα_root _
    · exact hβ_root _
    · exact hb_deriv _
  · simp only [c, interleavedNodes, show 2 * k - 2 < 2 * k - 1 by omega,
      show (2 * k - 2) % 2 = 0 by omega, ↓reduceDIte]
    exact ha_neg _
  · simp only [c, interleavedNodes, lt_irrefl, ↓reduceDIte, Nat.sub_self, Nat.zero_mod,
      Nat.zero_div, ↓reduceIte]
    exact hb_zero ▸ (hβ_mem ⟨0, by omega⟩).left
  · simp only [c, interleavedNodes, hlt, hev, ↓reduceDIte]
    exact (ha_val _).left
  · simp only [c, interleavedNodes, not_lt.mpr hge, show (j.val - (2 * k - 1)) % 2 ≠ 0 by omega,
      ↓reduceDIte, ↓reduceIte]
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
  have hdU_ne : derivative U ≠ 0 := fun h0 => by
    rw [h0, eval_zero] at hξ_pos
    exact lt_irrefl 0 hξ_pos
  have hdU_deg_le : (derivative U).natDegree ≤ 4 * k - 1 :=
    (natDegree_derivative_le U).trans (Nat.sub_le_sub_right (markovKreinUpper_natDegree_le k) 1)
  obtain ⟨hdU_fac, hdU_deg⟩ := eq_C_mul_prod_X_sub_C_of_strictMono_roots hdU_ne hdU_deg_le
    hc_mono hc_roots
  have hU_deg : U.natDegree = 4 * k := by
    have h1 := natDegree_derivative_le U
    have h2 : U.natDegree ≤ 4 * k := markovKreinUpper_natDegree_le k
    omega
  have hlead_pos : 0 < (derivative U).leadingCoeff := by
    have hξ_prod : 0 < ∏ j : Fin (4 * k - 1), (ξ - c j) := by
      have hcut := sign_prod_sub_of_cut c ξ (2 * k - 1)
        (fun j hj => (hc_mono.monotone (Fin.le_def.mpr (show j.val ≤ 2 * k - 2 by omega))).trans_lt
          hξ_mem.left)
        (fun j hj => (hξ_mem.right.trans hc_gap_hi).trans_le (hc_mono.monotone (Fin.le_def.mpr hj)))
      rwa [show 4 * k - 1 - (2 * k - 1) = 2 * k by omega, pow_mul, neg_one_sq, one_pow,
        one_mul] at hcut
    have hev_ξ := congrArg (Polynomial.eval ξ) hdU_fac
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X] at hev_ξ
    exact pos_of_mul_pos_left (hev_ξ ▸ hξ_pos) hξ_prod.le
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
  refine ⟨antitoneOn_of_deriv_nonpos (convex_Iic _) U.continuous.continuousOn
      U.differentiable.differentiableOn fun x hx => ?_,
    monotoneOn_of_deriv_nonneg (convex_Ici _) U.continuous.continuousOn
      U.differentiable.differentiableOn fun x hx => ?_⟩
  · rw [interior_Iic] at hx
    rw [hderiv_eq]
    have hcut := sign_prod_sub_of_cut c x 0 (fun _ hj => by omega)
      (fun j _ => hx.trans_le (hc_mono.monotone (Fin.le_def.mpr (Nat.zero_le j.val))))
    rw [Odd.neg_one_pow ⟨2 * k - 1, by omega⟩, neg_one_mul] at hcut
    nlinarith
  · rw [interior_Ici] at hx
    rw [hderiv_eq]
    have hcut := sign_prod_sub_of_cut c x (4 * k - 1)
      (fun j _ => (hc_mono.monotone (Fin.le_def.mpr (show j.val ≤ 4 * k - 2 by omega))).trans_lt hx)
      (fun _ hj => by omega)
    rw [Nat.sub_self, pow_zero, one_mul] at hcut
    exact (mul_pos hlead_pos hcut).le

private theorem deriv_mid_sign {k : ℕ} (hk : 1 ≤ k) {U : ℝ[X]}
    {c : Fin (4 * k - 1) → ℝ} (hc_mono : StrictMono c) (hlead_pos : 0 < (derivative U).leadingCoeff)
    (hderiv_eq : ∀ x : ℝ, deriv (fun t => U.eval t) x =
      (derivative U).leadingCoeff * ∏ j : Fin (4 * k - 1), (x - c j))
    (j : Fin (4 * k - 2)) {x : ℝ}
    (hx : x ∈ Set.Ioo (c ⟨j.val, by omega⟩) (c ⟨j.val + 1, by omega⟩)) :
    0 < (-1 : ℝ) ^ (4 * k - 1 - (j.val + 1)) * deriv (fun t => U.eval t) x := by
  have hcut := sign_prod_sub_of_cut c x (j.val + 1)
    (fun i hi => (hc_mono.monotone (Fin.le_def.mpr (show i.val ≤ j.val by omega))).trans_lt hx.left)
    (fun _ hi => hx.right.trans_le (hc_mono.monotone (Fin.le_def.mpr hi)))
  rw [hderiv_eq, mul_left_comm]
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
  refine ⟨fun j hev => monotoneOn_of_deriv_nonneg (convex_Icc _ _) U.continuous.continuousOn
      U.differentiable.differentiableOn fun x hx => ?_,
    fun j hodd => antitoneOn_of_deriv_nonpos (convex_Icc _ _) U.continuous.continuousOn
      U.differentiable.differentiableOn fun x hx => ?_⟩
  · rw [interior_Icc] at hx
    have hs := deriv_mid_sign hk hc_mono hlead_pos hderiv_eq j hx
    rw [Even.neg_one_pow ⟨(4 * k - 2 - j.val) / 2, by omega⟩, one_mul] at hs
    exact hs.le
  · rw [interior_Icc] at hx
    have hs := deriv_mid_sign hk hc_mono hlead_pos hderiv_eq j hx
    rw [Odd.neg_one_pow ⟨(4 * k - 3 - j.val) / 2, by omega⟩, neg_one_mul] at hs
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
  · rw [← (heven_val ⟨4 * k - 2, by omega⟩ (show (4 * k - 2) % 2 = 0 by omega)).right
      (show 2 * k - 1 ≤ 4 * k - 2 by omega)]
    exact hright_mono (le_refl _) hhi hhi
  · have hlo : c ⟨0, by omega⟩ ≤ z := by
      have := (hc_mono.monotone (show (⟨0, by omega⟩ : Fin (4 * k - 1)) ≤ ⟨2 * k - 2, by omega⟩ from
        Fin.le_def.mpr (Nat.zero_le _))).trans_lt hc_gap_lo
      linarith
    obtain ⟨j, hj1, hj2⟩ := exists_adj_Icc_of_bounds (n := 4 * k - 2) (by omega)
      (c := fun i => c ⟨i.val, by omega⟩) hlo (le_of_not_ge hhi)
    change c ⟨j.val, by omega⟩ ≤ z at hj1
    change z ≤ c ⟨j.val + 1, by omega⟩ at hj2
    have hge_of_not_le : ¬(j.val + 1 ≤ 2 * k - 2) := fun hle => by
      have := (hc_mono.monotone (show (⟨j.val + 1, by omega⟩ : Fin (4 * k - 1)) ≤
        ⟨2 * k - 2, by omega⟩ from Fin.le_def.mpr hle)).trans_lt hc_gap_lo
      linarith
    by_cases hev : j.val % 2 = 0
    · by_cases hgap : j.val = 2 * k - 2
      · have h0_in : (0 : ℝ) ∈ Set.Icc (c ⟨j.val, by omega⟩) (c ⟨j.val + 1, by omega⟩) :=
          ⟨(show (⟨j.val, by omega⟩ : Fin (4 * k - 1)) = ⟨2 * k - 2, by omega⟩ from
              Fin.ext hgap) ▸ hc_gap_lo.le,
            (show (⟨j.val + 1, by omega⟩ : Fin (4 * k - 1)) = ⟨2 * k - 1, by omega⟩ from
              Fin.ext (show j.val + 1 = 2 * k - 1 by omega)) ▸ hc_gap_hi.le⟩
        rw [← hU0]
        exact hmid_mono j hev h0_in ⟨hj1, hj2⟩ hz
      · rw [← (heven_val ⟨j.val, by omega⟩ hev).right (show 2 * k - 1 ≤ j.val by omega)]
        exact hmid_mono j hev
          (Set.left_mem_Icc.mpr (hc_mono (Fin.mk_lt_mk.mpr (by omega))).le) ⟨hj1, hj2⟩ hj1
    · rw [← (heven_val ⟨j.val + 1, by omega⟩ (show (j.val + 1) % 2 = 0 by omega)).right
        (show 2 * k - 1 ≤ j.val + 1 by omega)]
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
    · rw [← (heven_val ⟨0, by omega⟩ rfl).left (show 0 < 2 * k - 1 by omega)]
      exact hleft_anti hlo (le_refl _) hlo
    · have hhi : z ≤ c ⟨4 * k - 2, by omega⟩ := by
        have := hc_gap_hi.trans_le (hc_mono.monotone
          (show (⟨2 * k - 1, by omega⟩ : Fin (4 * k - 1)) ≤ ⟨4 * k - 2, by omega⟩ from
            Fin.le_def.mpr (show 2 * k - 1 ≤ 4 * k - 2 by omega)))
        linarith
      obtain ⟨j, hj1, hj2⟩ := exists_adj_Icc_of_bounds (n := 4 * k - 2) (by omega)
        (c := fun i => c ⟨i.val, by omega⟩) (le_of_not_ge hlo) hhi
      change c ⟨j.val, by omega⟩ ≤ z at hj1
      change z ≤ c ⟨j.val + 1, by omega⟩ at hj2
      have hev_nonneg (i : Fin (4 * k - 1)) (hi : i.val % 2 = 0) : 0 ≤ U.eval (c i) := by
        by_cases hlt : i.val < 2 * k - 1
        · rw [(heven_val i hi).left hlt]
        · rw [(heven_val i hi).right (le_of_not_gt hlt)]
          exact zero_le_one
      by_cases hev : j.val % 2 = 0
      · exact (hev_nonneg ⟨j.val, by omega⟩ hev).trans (hmid_mono j hev
          (Set.left_mem_Icc.mpr (hc_mono (Fin.mk_lt_mk.mpr (by omega))).le) ⟨hj1, hj2⟩ hj1)
      · exact (hev_nonneg ⟨j.val + 1, by omega⟩ (show (j.val + 1) % 2 = 0 by omega)).trans
          (hmid_anti j hev ⟨hj1, hj2⟩
            (Set.right_mem_Icc.mpr (hc_mono (Fin.mk_lt_mk.mpr (by omega))).le) hj2)

private theorem markovKreinUpper_deriv_factor_and_bounds {k : ℕ} (hk : 1 ≤ k) :
    (markovKreinUpper k).natDegree = 4 * k ∧
      (∀ z : ℝ, 0 ≤ (markovKreinUpper k).eval z) ∧
      (∀ z : ℝ, 0 ≤ z → 1 ≤ (markovKreinUpper k).eval z) := by
  obtain ⟨c, hc_mono, hc_roots, hc_gap_lo, hc_gap_hi, heven_val⟩ :=
    exists_rolle_roots_markovKreinUpper hk
  have hc_gap_val : (markovKreinUpper k).eval (c ⟨2 * k - 2, by omega⟩) = 0 :=
    (heven_val ⟨2 * k - 2, by omega⟩ (show (2 * k - 2) % 2 = 0 by omega)).left
      (show 2 * k - 2 < 2 * k - 1 by omega)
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
theorem wallisGap_zero : wallisGap 0 = 1 := by simp [wallisGap]

/-- Positivity `0 < wallisGap k`. -/
theorem wallisGap_pos (k : ℕ) : 0 < wallisGap k := by
  unfold wallisGap
  positivity

/-- Exact step recurrence `wallisGap (k + 1) = ((2k + 2) / (2k + 3)) * wallisGap k`. -/
theorem wallisGap_succ (k : ℕ) :
    wallisGap (k + 1) = ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) * wallisGap k := by
  simp only [wallisGap]
  rw [show 4 ^ (k + 1) * (k + 1).factorial ^ 2 = 4 * (k + 1) ^ 2 * (4 ^ k * k.factorial ^ 2) by
      rw [pow_succ, Nat.factorial_succ]
      ring,
    show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- `wallisGap` is strictly decreasing in `k`. -/
theorem wallisGap_strictAnti : StrictAnti wallisGap :=
  strictAnti_nat_of_succ_lt fun k => by
    rw [wallisGap_succ]
    have hlt : (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith [wallisGap_pos k]

private theorem mul_wallisGap_sq_le_one (k : ℕ) : ((k : ℝ) + 1) * wallisGap k ^ 2 ≤ 1 := by
  induction k with
  | zero => simp [wallisGap_zero]
  | succ k ih =>
    rw [wallisGap_succ]
    push_cast
    have hratio :
        ((k : ℝ) + 1 + 1) * ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) ^ 2 ≤ (k : ℝ) + 1 := by
      rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc ((k : ℝ) + 1 + 1) * (((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) * wallisGap k) ^ 2
        = ((k : ℝ) + 1 + 1) * ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) ^ 2 *
            wallisGap k ^ 2 := by ring
      _ ≤ ((k : ℝ) + 1) * wallisGap k ^ 2 := by gcongr
      _ ≤ 1 := ih

private theorem one_le_mul_wallisGap_sq (k : ℕ) : 1 ≤ (2 * (k : ℝ) + 1) * wallisGap k ^ 2 := by
  induction k with
  | zero => simp [wallisGap_zero]
  | succ k ih =>
    rw [wallisGap_succ]
    push_cast
    have hratio : 2 * (k : ℝ) + 1 ≤
        (2 * ((k : ℝ) + 1) + 1) * ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) ^ 2 := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith
    calc 1 ≤ (2 * (k : ℝ) + 1) * wallisGap k ^ 2 := ih
      _ ≤ (2 * ((k : ℝ) + 1) + 1) * ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) ^ 2 *
            wallisGap k ^ 2 := by
            gcongr
      _ = (2 * ((k : ℝ) + 1) + 1) *
            (((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3)) * wallisGap k) ^ 2 := by ring

/-- Universal `O(1 / √(k + 1))` upper bound: `wallisGap k ≤ 1 / √(k + 1)`. -/
theorem wallisGap_le_inv_sqrt (k : ℕ) : wallisGap k ≤ 1 / Real.sqrt ((k : ℝ) + 1) := by
  rw [le_div_iff₀ (by positivity)]
  have hsq : (wallisGap k * Real.sqrt ((k : ℝ) + 1)) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
    exact mul_wallisGap_sq_le_one k
  nlinarith [wallisGap_pos k]

/-- Matching `Ω(1 / √(2k + 1))` lower bound: `1 / √(2k + 1) ≤ wallisGap k`. -/
theorem inv_sqrt_le_wallisGap (k : ℕ) : 1 / Real.sqrt (2 * (k : ℝ) + 1) ≤ wallisGap k := by
  have hpos : 0 < Real.sqrt (2 * (k : ℝ) + 1) := by positivity
  rw [div_le_iff₀ hpos]
  have hsq : 1 ≤ (wallisGap k * Real.sqrt (2 * (k : ℝ) + 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
    exact one_le_mul_wallisGap_sq k
  nlinarith [mul_pos (wallisGap_pos k) hpos]

/-- For every `ε > 0`, there exists `k : ℕ` with `wallisGap k < ε`. -/
theorem exists_wallisGap_lt {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, wallisGap k < ε := by
  refine ⟨Nat.ceil (1 / ε ^ 2), (wallisGap_le_inv_sqrt _).trans_lt ?_⟩
  have hpos : 0 < Real.sqrt ((Nat.ceil (1 / ε ^ 2) : ℝ) + 1) := by positivity
  rw [div_lt_iff₀ hpos]
  have hlt : 1 / ε ^ 2 < (Nat.ceil (1 / ε ^ 2) : ℝ) + 1 :=
    (Nat.le_ceil _).trans_lt (lt_add_one _)
  rw [div_lt_iff₀ (by positivity), mul_comm] at hlt
  have hsq : 1 < (ε * Real.sqrt ((Nat.ceil (1 / ε ^ 2) : ℝ) + 1)) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [mul_pos hε hpos]

/-- Exact Gaussian `L²` norm of the odd-Hermite quotient:
`∫ (hermiteOddQuot k)(x)^2 ∂N(0, 1) = (2k + 1)!`. -/
theorem integral_hermiteOddQuot_sq (k : ℕ) :
    ∫ x, (hermiteOddQuot k).eval x ^ 2 ∂gaussianReal 0 1 = ((2 * k + 1).factorial : ℝ) := by
  induction k with
  | zero => simp [hermiteOddQuot]
  | succ k ih =>
    let p1 : ℝ[X] := hermiteR (2 * k + 2) * hermiteR (2 * k + 2)
    let p2 : ℝ[X] := C (2 * ((2 * k + 2 : ℕ) : ℝ)) * (hermiteOddQuot k * hermiteR (2 * k + 2))
    let p3 : ℝ[X] := C (((2 * k + 2 : ℕ) : ℝ) ^ 2) * hermiteOddQuot k ^ 2
    have hpoly : hermiteOddQuot (k + 1) ^ 2 = (p1 - p2) + p3 := by
      change (hermiteR (2 * k + 2) - C ((2 * k + 2 : ℕ) : ℝ) * hermiteOddQuot k) ^ 2 = _
      simp only [p1, p2, p3, map_mul, map_ofNat, map_pow]
      ring
    have hev (x : ℝ) : (hermiteOddQuot (k + 1)).eval x ^ 2 =
        (p1 - p2).eval x + p3.eval x := by
      simpa only [eval_pow, eval_add] using congrArg (Polynomial.eval x) hpoly
    simp_rw [hev]
    rw [integral_add (integrable_eval_gaussianReal _) (integrable_eval_gaussianReal _)]
    simp only [eval_sub, p1, p2, p3]
    rw [integral_sub (integrable_eval_gaussianReal _) (integrable_eval_gaussianReal _)]
    simp only [eval_mul, eval_C, eval_pow, integral_const_mul]
    have hH2 : ∫ x, (hermiteR (2 * k + 2)).eval x * (hermiteR (2 * k + 2)).eval x
        ∂gaussianReal 0 1 = ((2 * k + 2).factorial : ℝ) := by
      simpa only [aeval_hermite_eq_eval_hermiteR, ↓reduceIte] using
        integral_aeval_hermite_mul_aeval_hermite (2 * k + 2) (2 * k + 2)
    have hcross : ∫ x, (hermiteOddQuot k).eval x * (hermiteR (2 * k + 2)).eval x
        ∂gaussianReal 0 1 = 0 := by
      have h := integral_eval_mul_aeval_hermite (hermiteOddQuot k) (2 * k + 2)
      simp only [aeval_hermite_eq_eval_hermiteR] at h
      rw [h, Polynomial.iterate_derivative_eq_zero (by linarith [hermiteOddQuot_natDegree k])]
      simp
    rw [hH2, hcross, ih, show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega,
      Nat.factorial_succ (2 * k + 2), Nat.factorial_succ (2 * k + 1)]
    push_cast
    ring

/-- Exact standard Gaussian `L¹` gap:
`∫ (U_k(x) - L_k(x)) ∂N(0, 1) = wallisGap k` [Freud1971, §I.5]. -/
theorem integral_markovKreinUpper_sub_lower (k : ℕ) :
    ∫ x, ((markovKreinUpper k).eval x - (markovKreinLower k).eval x) ∂gaussianReal 0 1 =
      wallisGap k := by
  have heq (x : ℝ) : (markovKreinUpper k).eval x - (markovKreinLower k).eval x =
      ((hermiteOddQuot k).eval 0 ^ 2)⁻¹ * (hermiteOddQuot k).eval x ^ 2 := by
    simpa only [eval_sub, eval_mul, eval_C, eval_pow] using
      congrArg (Polynomial.eval x) (markovKreinUpper_sub_lower k)
  simp_rw [heq]
  rw [integral_const_mul, integral_hermiteOddQuot_sq, wallisGap]
  have hsq : (hermiteOddQuot k).eval 0 ^ 2 * ((4 ^ k * k.factorial ^ 2 : ℕ) : ℝ) =
      ((2 * k + 1).factorial : ℝ) ^ 2 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (hermiteOddQuot_eval_zero_mul k)
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow, one_mul,
      ← Nat.cast_pow, show (2 ^ k * k.factorial) ^ 2 = 4 ^ k * k.factorial ^ 2 by
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
        norm_num] at h
    exact h
  have hq0_ne : (hermiteOddQuot k).eval 0 ^ 2 ≠ 0 :=
    pow_ne_zero 2 (hermiteOddQuot_eval_zero_ne_zero k)
  have hfac_ne : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [inv_mul_eq_div, div_eq_div_iff hq0_ne hfac_ne, ← sq, ← hsq, mul_comm]

private theorem integral_markovKreinUpper_add_lower (k : ℕ) :
    ∫ x, (markovKreinUpper k).eval x ∂gaussianReal 0 1 +
      ∫ x, (markovKreinLower k).eval x ∂gaussianReal 0 1 = 1 := by
  have hneg_int : ∫ x, (markovKreinUpper k).eval (-x) ∂gaussianReal 0 1 =
      ∫ x, (markovKreinUpper k).eval x ∂gaussianReal 0 1 := by
    have hmap : Measure.map Neg.neg (gaussianReal 0 1) = gaussianReal 0 1 := by
      simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)
    conv_rhs => rw [← hmap]
    exact (integral_map (by fun_prop) (markovKreinUpper k).continuous.aestronglyMeasurable).symm
  have hev (x : ℝ) : (markovKreinLower k).eval x = 1 - (markovKreinUpper k).eval (-x) := by
    simp only [markovKreinLower, eval_sub, eval_one, eval_comp, eval_neg, eval_X]
  simp_rw [hev]
  have hi : Integrable (fun x => (markovKreinUpper k).eval (-x)) (gaussianReal 0 1) := by
    simpa only [eval_comp, eval_neg, eval_X] using
      integrable_eval_gaussianReal (μ := 0) (v := 1) ((markovKreinUpper k).comp (-X))
  rw [integral_sub (integrable_const 1) hi, integral_const, probReal_univ, one_smul, hneg_int]
  ring

/-- Exact standard Gaussian expectation of `markovKreinUpper k`: `(1 + wallisGap k) / 2`. -/
theorem integral_markovKreinUpper (k : ℕ) :
    ∫ x, (markovKreinUpper k).eval x ∂gaussianReal 0 1 = (1 + wallisGap k) / 2 := by
  have hdiff := integral_markovKreinUpper_sub_lower k
  rw [integral_sub (integrable_eval_gaussianReal _) (integrable_eval_gaussianReal _)] at hdiff
  linarith [integral_markovKreinUpper_add_lower k]

/-- Exact standard Gaussian expectation of `markovKreinLower k`: `(1 - wallisGap k) / 2`. -/
theorem integral_markovKreinLower (k : ℕ) :
    ∫ x, (markovKreinLower k).eval x ∂gaussianReal 0 1 = (1 - wallisGap k) / 2 := by
  linarith [integral_markovKreinUpper_add_lower k, integral_markovKreinUpper k]

private theorem measurableSet_of_Ioi_subset_Ici {μ : ℝ} {s : Set ℝ}
    (hlo : Set.Ioi μ ⊆ s) (hhi : s ⊆ Set.Ici μ) : MeasurableSet s := by
  by_cases hμ : μ ∈ s
  · rw [Set.Subset.antisymm hhi fun _ hx => hx.eq_or_lt.elim (· ▸ hμ) (hlo ·)]
    exact measurableSet_Ici
  · rw [Set.Subset.antisymm (fun x hx => lt_of_le_of_ne (hhi hx) fun h => hμ (h ▸ hx)) hlo]
    exact measurableSet_Ioi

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
    |ν.real s - 1 / 2| ≤ wallisGap k / 2 + δ :=
  abs_measureReal_sub_half_le_of_sandwich hlo hhi hU_int hL_int
    (markovKreinLower_le_indicator_Ioi k) (indicator_Ici_le_markovKreinUpper k)
    (integral_markovKreinUpper k ▸ hδU) (integral_markovKreinLower k ▸ hδL)

private theorem integrable_pow_of_even_pow {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {m : ℕ} (hm : Integrable (fun x : ℝ => x ^ (2 * m)) ν) {j : ℕ} (hj : j ≤ 2 * m) :
    Integrable (fun x : ℝ => x ^ j) ν := by
  refine ((integrable_const (1 : ℝ)).fun_add hm).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have heven : |x| ^ (2 * m) = x ^ (2 * m) := by rw [pow_mul, sq_abs, ← pow_mul]
  rcases le_total |x| 1 with hx | hx
  · linarith [pow_le_one₀ (n := j) (abs_nonneg x) hx, heven ▸ pow_nonneg (abs_nonneg x) (2 * m)]
  · linarith [pow_le_pow_right₀ hx hj]

private theorem integrable_and_integral_eval_eq_of_moment_eq {ν μ : Measure ℝ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {d : ℕ}
    (hν : ∀ j ≤ d, Integrable (fun x : ℝ => x ^ j) ν)
    (hμ : ∀ j ≤ d, Integrable (fun x : ℝ => x ^ j) μ)
    (hmom : ∀ j, 1 ≤ j → j ≤ d → ∫ x, x ^ j ∂ν = ∫ x, x ^ j ∂μ)
    {p : ℝ[X]} (hp : p.natDegree ≤ d) :
    Integrable (fun x => p.eval x) ν ∧ ∫ x, p.eval x ∂ν = ∫ x, p.eval x ∂μ := by
  have hν_term (j : ℕ) (hj : j ∈ Finset.range (d + 1)) :=
    (hν j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_mul (p.coeff j)
  have hμ_term (j : ℕ) (hj : j ∈ Finset.range (d + 1)) :=
    (hμ j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_mul (p.coeff j)
  simp_rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  refine ⟨integrable_finsetSum _ hν_term, ?_⟩
  rw [integral_finsetSum _ hν_term, integral_finsetSum _ hμ_term]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_const_mul, integral_const_mul]
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · simp
  · rw [hmom j hpos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

private theorem gaussianReal_eq_map_affine (μ : ℝ) {v : NNReal} :
    Measure.map (fun x : ℝ => Real.sqrt (v : ℝ) * x + μ) (gaussianReal 0 1) =
      gaussianReal μ v := by
  change Measure.map ((fun y : ℝ => y + μ) ∘ (fun x : ℝ => Real.sqrt (v : ℝ) * x))
      (gaussianReal 0 1) = gaussianReal μ v
  rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const]
  simp only [mul_zero, zero_add, mul_one]
  congr 1
  exact NNReal.eq (Real.sq_sqrt (NNReal.coe_nonneg v))

private theorem integral_comp_affine_gaussianReal (μ : ℝ) {v : NNReal} (hv : v ≠ 0) (p : ℝ[X]) :
    ∫ x, (p.comp (C (Real.sqrt (v : ℝ))⁻¹ * (X - C μ))).eval x ∂gaussianReal μ v =
      ∫ x, p.eval x ∂gaussianReal 0 1 := by
  have hσ_pos : 0 < Real.sqrt (v : ℝ) :=
    Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  rw [← gaussianReal_eq_map_affine μ (v := v),
    integral_map (by fun_prop)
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
  refine ⟨(markovKreinLower k).comp lin, (markovKreinUpper k).comp lin,
    by rw [natDegree_comp, markovKreinLower_natDegree, hlin_deg, mul_one],
    by rw [natDegree_comp, markovKreinUpper_natDegree, hlin_deg, mul_one],
    fun x => ?_, fun x => ?_,
    by rw [integral_comp_affine_gaussianReal μ hv, integral_markovKreinUpper],
    by rw [integral_comp_affine_gaussianReal μ hv, integral_markovKreinLower],
    by
      rw [integral_sub (integrable_eval_gaussianReal _) (integrable_eval_gaussianReal _),
        integral_comp_affine_gaussianReal μ hv, integral_comp_affine_gaussianReal μ hv,
        integral_markovKreinUpper, integral_markovKreinLower]
      ring⟩
  · have hiff : μ < x ↔ 0 < lin.eval x := by
      simp only [lin, eval_mul, eval_C, eval_sub, eval_X,
        mul_pos_iff_of_pos_left (inv_pos.mpr hσ_pos), sub_pos]
    simpa only [Set.indicator, Set.mem_Ioi, hiff, eval_comp] using
      markovKreinLower_le_indicator_Ioi k (lin.eval x)
  · have hiff : μ ≤ x ↔ 0 ≤ lin.eval x := by
      simp only [lin, eval_mul, eval_C, eval_sub, eval_X,
        mul_nonneg_iff_of_pos_left (inv_pos.mpr hσ_pos), sub_nonneg]
    simpa only [Set.indicator, Set.mem_Ici, hiff, eval_comp] using
      indicator_Ici_le_markovKreinUpper k (lin.eval x)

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

end Cslib.ForMathlib.ProbabilityTheory
