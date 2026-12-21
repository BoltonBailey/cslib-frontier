/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Foundations.BooleanAnalysis.Tribes
public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.Or
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import CslibFrontier.Foundations.BooleanAnalysis.BernsteinMajority
import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Polynomial
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.MvPolynomial.HessianChainRule
import CslibFrontier.Foundations.Data.MvPolynomial.IndividualDegreeEval
import CslibFrontier.Foundations.Data.MvPolynomial.PolynomialEvaluationBounds
import CslibFrontier.Foundations.Data.Polynomial.CoeffNorm1
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Sym.Card
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sherstov's Noise-Robust Polynomials and Log-Free Approximate-Degree Composition

Formalizes Sherstov's noise-robustification theorem ([Sherstov][Sherstov2013]): every bounded
degree-`d` polynomial on the Boolean cube can be made robust to constant-magnitude coordinatewise
noise `e ∈ [-1/3, 1/3]^n` to arbitrary error `ε > 0` with total degree `O(d + log(1/ε))`,
eliminating the logarithmic overhead of naive bit-by-bit error reduction.

1. **Chebyshev extremal growth and multivariate coefficient bounds (internal):**
   - Any univariate real polynomial `h` of degree at most `d` bounded by `1` on `[-1, 1]`
     satisfies `|h(x)| ≤ T_d(x)` for all `x ≥ 1` (by sign alternations at Chebyshev extrema and
     the Intermediate Value Theorem), with `T_d(5 / 4) ≤ 2 ^ d`.
   - Expanding in the tensor Chebyshev basis and applying discrete cosine orthogonality on
     `2 d + 2` angles bounds every monomial coefficient of an `L`-variate degree-`d` polynomial
     `F` with `|F| ≤ M` on `∏ [-R_j, R_j]` by `|coeff a F| · ∏ R_j ^ (a j) ≤ M · 2^(L+d) · 6^d`.
2. **Multilinear sign extension and expanded-box bounds (internal):**
   - For any `p ∈ lowDegree ℝ (Fin n) d` with `|p x| ≤ 1` on `{0, 1}^n`, its multilinear sign
     extension satisfies `|q(y)| ≤ 1` on `[-1, 1]^n`, `|q(y)| ≤ 2 ^ d` on `[-5/4, 5/4]^n`, and
     `|q(y) - p(x)| ≤ 4 · 8 ^ d · α` whenever `|y_i - signVal (x i)| ≤ α ≤ 1 / 8`.
3. **Univariate majority/sign-approximating polynomials (via `Cslib.BitString.majPoly`):**
   - Degree `≤ 2 m + 1`, bounded in `[-1, 1]` on `[-1, 1]`, and within `(1 - c ^ 2) ^ m` of `±1` on
     `[-1, -c] ∪ [c, 1]`.
4. **Sherstov's Robust Polynomial Theorem (`exists_robust_mvPolynomial_sign`,
   `exists_robust_mvPolynomial`, `exists_robust_mvPolynomial_eps`, [Sherstov][Sherstov2013]):**
   - Expanding `q(Δ_0(z) + ∑_j t_j Δ_j(z))` in scale variables `t_1, …, t_L` with dyadic degrees
     `m_j = 144 · 2^j`, bounding each `t^a`-coefficient via the multivariate box bound,
     and truncating to weighted scale degree `∑ a_j · 2^j ≤ 8 d + 2 k + 24` constructs
     `P : MvPolynomial (Fin n) ℝ` of degree `≤ 289 * (9 * d + 2 * k + 24)` with
     `|MvPolynomial.eval (fun i => bitVal ℝ (x i) + e i) P - p x| ≤ (1 / 2) ^ k` for all
     `x : BitString n` and `|e i| ≤ 1 / 3`.
5. **Applications to canonical `Cslib.QueryComplexity.approxDegree`:**
   - Error reduction (`QueryComplexity.approxDegree_pow_half_le`):
     `approxDegree (2 ^ (-k)) f ≤ (36 * k + 1) * approxDegree (1 / 3) f`.
   - **Log-free composition (`QueryComplexity.approxDegree_comp_le`,
     `QueryComplexity.approxDegree_comp_pow_half_le`):**
     `approxDegree (1 / 3) (f ∘ g) ≤ O(approxDegree (1 / 3) f · approxDegree (1 / 3) g)`.
   - **Optimal `O(√(m · n))` approximate degree for `AND_m ∘ OR_n` and canonical
     `Cslib.BitString.tribes w s`** (`QueryComplexity.approxDegree_andOfOr_le_sqrt`,
     `QueryComplexity.approxDegree_tribes_le_sqrt`), composing with
     `QueryComplexity.approxDegree_threshold_one_right_le_sqrt`.

The full journal text of [Sherstov2013] was not directly consulted for theorem-level locators;
the statements below are presented as self-contained formalizations in this library's exact models.

## Main results

* `Cslib.BitString.exists_robust_mvPolynomial_sign`,
  `Cslib.BitString.exists_robust_mvPolynomial`,
  `Cslib.BitString.exists_robust_mvPolynomial_eps`: Sherstov's `O(d + log(1/ε))` noise-robust
  polynomial theorem [Sherstov2013].
* `Cslib.QueryComplexity.approxDegree_pow_half_le`: error reduction for `approxDegree`.
* `Cslib.QueryComplexity.approxDegree_comp_le`,
  `Cslib.QueryComplexity.approxDegree_comp_pow_half_le`: log-free approximate-degree
  composition [Sherstov2013].
* `Cslib.QueryComplexity.approxDegree_andOfOr_le_sqrt`,
  `Cslib.QueryComplexity.approxDegree_tribes_le_sqrt`: optimal `O(√(m · n))` approximate degree
  for `AND_m ∘ OR_n` and `BitString.tribes`.

## References

* [A. A. Sherstov, *Making Polynomials Robust to Noise*][Sherstov2013]
* [N. Nisan and M. Szegedy, *On the degree of Boolean functions as real
  polynomials*][NisanSzegedy1994]
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

open Cslib.ForMathlib.Polynomial (totalDegree_aeval_mvPolynomial_le)
open Cslib.ForMathlib.MvPolynomial (one_sub_sum_le_prod_one_sub)

namespace Cslib.BitString

open Finset Polynomial
open scoped BigOperators NNReal

/-! ### Section 1: Chebyshev Extremal Growth and Multivariate Box-to-Coefficient Bound -/

/-- Exact evaluation of Chebyshev polynomials at `(c + c⁻¹) / 2`:
`T_d((c + c⁻¹) / 2) = (c^d + c⁻ᵈ) / 2` for every `c ≠ 0`. -/
private theorem eval_T_half_add_inv : ∀ (d : ℕ) {c : ℝ}, c ≠ 0 →
    (Polynomial.Chebyshev.T ℝ d).eval ((c + c⁻¹) / 2) = (c ^ d + c⁻¹ ^ d) / 2
  | 0, _, _ => by simp
  | 1, _, _ => by simp [Polynomial.Chebyshev.T_one]
  | k + 2, c, hc => by
    rw [Nat.cast_add, Nat.cast_ofNat, Polynomial.Chebyshev.T_add_two, ← Nat.cast_succ]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X,
      eval_T_half_add_inv (k + 1) hc, eval_T_half_add_inv k hc, inv_pow]
    field_simp
    ring

/-- Explicit bound `T_d(5 / 4) ≤ 2 ^ d` for every `d : ℕ`. -/
private theorem eval_T_five_fourths_le (d : ℕ) :
    (Polynomial.Chebyshev.T ℝ d).eval (5 / 4 : ℝ) ≤ (2 : ℝ) ^ d := by
  rw [show (5 / 4 : ℝ) = ((2 : ℝ) + (2 : ℝ)⁻¹) / 2 by norm_num,
    eval_T_half_add_inv d (by norm_num)]
  linarith [pow_le_pow_left₀ (by positivity) (by norm_num : (2 : ℝ)⁻¹ ≤ 2) d]

/-- If a real polynomial `r` strictly alternates sign on `d + 1` strictly increasing points `pts`,
then `r` has `d` strictly increasing roots `z i ∈ (pts i.castSucc, pts i.succ)`. -/
private theorem exists_strictMono_roots_of_sign_alternation {d : ℕ} {r : ℝ[X]}
    {pts : Fin (d + 1) → ℝ} (hpts : StrictMono pts)
    (hsign : ∀ k : Fin (d + 1), 0 < (-1 : ℝ) ^ (d - k.val) * r.eval (pts k)) :
    ∃ z : Fin d → ℝ, StrictMono z ∧
      (∀ i : Fin d, z i ∈ Set.Ioo (pts i.castSucc) (pts i.succ)) ∧
      (∀ i : Fin d, r.eval (z i) = 0) := by
  have hex (i : Fin d) : ∃ z ∈ Set.Ioo (pts i.castSucc) (pts i.succ), r.eval z = 0 := by
    have hlt : pts i.castSucc < pts i.succ := hpts Fin.castSucc_lt_succ
    have h1 := hsign i.castSucc
    have h2 := hsign i.succ
    rw [show d - i.castSucc.val = d - i.succ.val + 1 by fin_index, pow_succ] at h1
    rcases neg_one_pow_eq_or ℝ (d - i.succ.val) with h | h <;> rw [h] at h1 h2
    · exact intermediate_value_Ioo hlt.le r.continuous.continuousOn ⟨by linarith, by linarith⟩
    · exact intermediate_value_Ioo' hlt.le r.continuous.continuousOn ⟨by linarith, by linarith⟩
  choose z hzIoo hzroot using hex
  exact ⟨z, fun i j hij =>
    ((hzIoo i).2.trans_le (hpts.monotone (by fin_index : i.succ ≤ j.castSucc))).trans (hzIoo j).1,
    hzIoo, hzroot⟩

/-- **Chebyshev extremal growth inequality**: if `h : ℝ[X]` has degree at most `d` and satisfies
`|h(t)| ≤ 1` on `[-1, 1]`, then `|h(x)| ≤ T_d(x)` for every `x ≥ 1`. -/
private theorem abs_eval_le_eval_T_of_abs_eval_le_one {d : ℕ} {h : ℝ[X]} (hdeg : h.natDegree ≤ d)
    (hbd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |h.eval t| ≤ 1) {x : ℝ} (hx : 1 ≤ x) :
    |h.eval x| ≤ (Polynomial.Chebyshev.T ℝ d).eval x := by
  have hT_ge : 1 ≤ (Polynomial.Chebyshev.T ℝ d).eval x :=
    Polynomial.Chebyshev.one_le_eval_T_real d hx
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hdeg)] at hbd ⊢
    simpa only [eval_C] using (hbd 0 ⟨by norm_num, by norm_num⟩).trans hT_ge
  rcases hx.eq_or_lt with rfl | hx_gt
  · exact (hbd 1 ⟨by norm_num, le_rfl⟩).trans hT_ge
  suffices ∀ g : ℝ[X], g.natDegree ≤ d → (∀ t ∈ Set.Icc (-1 : ℝ) 1, |g.eval t| ≤ 1) →
      g.eval x ≤ (Polynomial.Chebyshev.T ℝ d).eval x from
    abs_le.mpr ⟨neg_le.mp (by
        simpa only [eval_neg] using
          this (-h) (by simpa using hdeg) fun t ht => by simpa using hbd t ht),
      this h hdeg hbd⟩
  intro g hg_deg hg_bd
  by_contra! hgt
  have hgx_pos : 0 < g.eval x := by linarith
  let α : ℝ := (Polynomial.Chebyshev.T ℝ d).eval x / g.eval x
  have hα_pos : 0 < α := div_pos (by linarith) hgx_pos
  have hα_lt : α < 1 := (div_lt_one hgx_pos).mpr hgt
  let r : ℝ[X] := Polynomial.Chebyshev.T ℝ d - C α * g
  have hTdeg : (Polynomial.Chebyshev.T ℝ d).natDegree = d := by
    rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
  have hr_deg : r.natDegree ≤ d := by
    dsimp only [r]
    nat_degree
  let θ : Fin (d + 1) → ℝ := fun k => ((d - k.val : ℕ) : ℝ) * Real.pi / d
  have hθ_mem (k : Fin (d + 1)) : θ k ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, (div_le_iff₀ (Nat.cast_pos.mpr hd_pos)).mpr <|
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le d k.val)) Real.pi_pos.le).trans_eq
        (mul_comm _ _)⟩
  have hpts_mono : StrictMono (fun k => Real.cos (θ k)) := fun i j hij =>
    Real.strictAntiOn_cos (hθ_mem j) (hθ_mem i) <|
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
        (Nat.cast_lt.mpr (by fin_index)) Real.pi_pos)
        (Nat.cast_pos.mpr hd_pos)
  have hr_sign (k : Fin (d + 1)) : 0 < (-1 : ℝ) ^ (d - k.val) * r.eval (Real.cos (θ k)) := by
    have hTval : (Polynomial.Chebyshev.T ℝ d).eval (Real.cos (θ k)) = (-1 : ℝ) ^ (d - k.val) := by
      simpa only [θ, Int.cast_negOnePow_natCast] using
        Polynomial.Chebyshev.eval_T_real_cos_int_mul_pi_div (k := d - k.val) (n := d) hd_pos.ne'
    have hgb := abs_le.mp (hg_bd (Real.cos (θ k)) (Real.cos_mem_Icc _))
    simp only [r, eval_sub, eval_mul, eval_C, hTval]
    rcases neg_one_pow_eq_or ℝ (d - k.val) with h | h <;> rw [h] <;> nlinarith
  have hr_ne : r ≠ 0 := fun h0 => by simpa [h0] using hr_sign ⟨0, Nat.succ_pos d⟩
  obtain ⟨z, hz_mono, hzIoo, hzroot⟩ :=
    exists_strictMono_roots_of_sign_alternation hpts_mono hr_sign
  have hx_not_mem : x ∉ Finset.univ.image z := by
    intro hx_mem
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx_mem
    linarith [(hzIoo i).2, Real.cos_le_one (θ i.succ)]
  have hsub : insert x (Finset.univ.image z) ⊆ r.roots.toFinset :=
    insert_subset (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr_ne).mpr <| by
        simp only [Polynomial.IsRoot, r, α, eval_sub, eval_mul, eval_C,
          div_mul_cancel₀ _ hgx_pos.ne', sub_self]))
      (image_subset_iff.mpr fun i _ =>
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr_ne).mpr (hzroot i)))
  have hcard := (card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' r))
  rw [card_insert_of_notMem hx_not_mem, card_image_of_injective _ hz_mono.injective,
    card_univ, Fintype.card_fin] at hcard
  omega

/-- `ℓ₁` coefficient norm of the integer Chebyshev polynomial `T_r` is at most `3 ^ r`. -/
private theorem coeffNorm1_T_le : ∀ r : ℕ, (Polynomial.Chebyshev.T ℤ r).coeffNorm1 ≤ 3 ^ r
  | 0 => by simp [Polynomial.coeffNorm1_one]
  | 1 => by
    rw [Nat.cast_one, Polynomial.Chebyshev.T_one, ← mul_one (X : ℤ[X]),
      Polynomial.coeffNorm1_X_mul, Polynomial.coeffNorm1_one]
    omega
  | m + 2 => by
    rw [Nat.cast_add, Nat.cast_ofNat, Polynomial.Chebyshev.T_add_two, ← Nat.cast_succ,
      show (2 : ℤ[X]) * X * Polynomial.Chebyshev.T ℤ ((m + 1 : ℕ) : ℤ) =
        C 2 * (X * Polynomial.Chebyshev.T ℤ ((m + 1 : ℕ) : ℤ)) by rw [map_ofNat, mul_assoc]]
    refine (Polynomial.coeffNorm1_sub_le _ _).trans ?_
    have h1 := Polynomial.coeffNorm1_C_mul_le (2 : ℤ)
      (X * Polynomial.Chebyshev.T ℤ ((m + 1 : ℕ) : ℤ))
    rw [Polynomial.coeffNorm1_X_mul] at h1
    change _ ≤ 2 * _ at h1
    have := coeffNorm1_T_le (m + 1)
    have := coeffNorm1_T_le m
    have : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1)
    have : 3 ^ m ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
    omega

private theorem abs_coeff_T_le (r k : ℕ) :
    |(Polynomial.Chebyshev.T ℝ r).coeff k| ≤ (3 : ℝ) ^ r := by
  rw [← Polynomial.Chebyshev.map_T (Int.castRingHom ℝ) r, Polynomial.coeff_map, Int.coe_castRingHom]
  simpa only [Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow, Nat.cast_ofNat] using
    (Nat.cast_le (α := ℝ)).mpr
      ((Polynomial.natAbs_coeff_le_coeffNorm1 _ k).trans (coeffNorm1_T_le r))

/-- Every real polynomial of degree at most `k` is a real linear combination of `T_0, …, T_k`. -/
private theorem exists_chebyshev_expansion_poly :
    ∀ k : ℕ, ∀ p : ℝ[X], p.natDegree ≤ k →
      ∃ w : ℕ → ℝ, p = ∑ r ∈ range (k + 1), C (w r) * Polynomial.Chebyshev.T ℝ r
  | 0, p, hp =>
    ⟨fun _ => p.coeff 0, by simpa using Polynomial.eq_C_of_natDegree_le_zero hp⟩
  | k + 1, p, hp => by
    have hTdeg : (Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)).natDegree = k + 1 := by
      rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    have hTlc : (Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)).coeff (k + 1) ≠ 0 := by
      have hlc := Polynomial.Chebyshev.leadingCoeff_T (R := ℝ) ((k + 1 : ℕ) : ℤ)
      rw [Polynomial.leadingCoeff, hTdeg] at hlc
      rw [hlc]
      positivity
    let a : ℝ := p.coeff (k + 1) / (Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)).coeff (k + 1)
    let q : ℝ[X] := p - C a * Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)
    have hq_deg : q.natDegree ≤ k :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
        simp only [q, coeff_sub, coeff_C_mul]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with rfl | hgt
        · rw [div_mul_cancel₀ _ hTlc, sub_self]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hgt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega :
              (Polynomial.Chebyshev.T ℝ (k + 1 : ℕ)).natDegree < j), mul_zero, sub_self]
    obtain ⟨w, hw⟩ := exists_chebyshev_expansion_poly k q hq_deg
    refine ⟨Function.update w (k + 1) a, ?_⟩
    rw [Finset.sum_range_succ, Function.update_self,
      sum_congr rfl fun r hr => by rw [Function.update_of_ne (mem_range.mp hr).ne], ← hw]
    dsimp only [q]
    ring

/-- Every monomial `X ^ k` is a real linear combination of Chebyshev polynomials `T_0, …, T_k`. -/
private theorem exists_chebyshev_expansion_pow (k : ℕ) :
    ∃ w : ℕ → ℝ, (X : ℝ[X]) ^ k = ∑ r ∈ range (k + 1), C (w r) * Polynomial.Chebyshev.T ℝ r :=
  exists_chebyshev_expansion_poly k (X ^ k) (Polynomial.natDegree_X_pow_le k)

/-- Real discrete cosine sum: `∑ m ∈ range N, cos (q * 2 π m / N) = if q = 0 then N else 0`
for `|q| < N`. -/
private theorem sum_cos_int_mul {N : ℕ} (hN : 0 < N) {q : ℤ} (hqN : |q| < N) :
    ∑ m ∈ range N, Real.cos ((q : ℝ) * (2 * Real.pi * (m : ℝ) / N)) =
      if q = 0 then (N : ℝ) else 0 := by
  split_ifs with hq0
  · simp [hq0]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h := Real.sum_cos N (a := (q : ℝ) * (2 * Real.pi / N)) (fun k hk => by
    have hq_int : q = (N : ℤ) * k := by
      exact_mod_cast (by
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp at hk
        nlinarith : (q : ℝ) = (N : ℝ) * (k : ℝ))
    have hk_ne : k ≠ 0 := fun hk0 => hq0 (by simp [hq_int, hk0])
    have : |q| = (N : ℤ) * |k| := by rw [hq_int, abs_mul, abs_of_pos (by omega)]
    nlinarith [Int.one_le_abs hk_ne]) 0
  simp_rw [show ∀ m : ℕ, (q : ℝ) * (2 * Real.pi * (m : ℝ) / N) =
    (q : ℝ) * (2 * Real.pi / N) * m + 0 from fun m => by ring]
  rw [h, show (N : ℝ) * ((q : ℝ) * (2 * Real.pi / N)) / 2 = (q : ℝ) * Real.pi by field_simp,
    Real.sin_int_mul_pi, zero_mul, zero_div]

/-- Discrete Chebyshev orthogonality on `N = 2 d + 2` equally spaced angles. -/
private theorem sum_eval_T_cos_mul {d r s : ℕ} (hr : r ≤ d) (hs : s ≤ d) :
    ∑ m ∈ range (2 * d + 2),
        (Polynomial.Chebyshev.T ℝ r).eval (Real.cos (2 * Real.pi * (m : ℝ) / (2 * d + 2))) *
        (Polynomial.Chebyshev.T ℝ s).eval (Real.cos (2 * Real.pi * (m : ℝ) / (2 * d + 2))) =
      if r = s then (if r = 0 then (2 * d + 2 : ℝ) else (d + 1 : ℝ)) else 0 := by
  set N : ℕ := 2 * d + 2
  have hN_eq : (2 * (d : ℝ) + 2) = N := by
    push_cast [N]
    ring
  have hpt (m : ℕ) :
      (Polynomial.Chebyshev.T ℝ r).eval (Real.cos (2 * Real.pi * (m : ℝ) / N)) *
      (Polynomial.Chebyshev.T ℝ s).eval (Real.cos (2 * Real.pi * (m : ℝ) / N)) =
        (1 / 2 : ℝ) * Real.cos (((r + s : ℤ) : ℝ) * (2 * Real.pi * (m : ℝ) / N)) +
        (1 / 2 : ℝ) * Real.cos ((((r : ℤ) - s : ℤ) : ℝ) * (2 * Real.pi * (m : ℝ) / N)) := by
    rw [Polynomial.Chebyshev.T_real_cos, Polynomial.Chebyshev.T_real_cos]
    push_cast
    rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
    ring
  simp_rw [hN_eq, hpt]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_cos_int_mul (by omega) (abs_lt.mpr ⟨by omega, by omega⟩ : |(r + s : ℤ)| < N),
    sum_cos_int_mul (by omega) (abs_lt.mpr ⟨by omega, by omega⟩ : |(r : ℤ) - s| < N)]
  dsimp only [N]
  push_cast
  split_ifs <;> first | omega | ring

/-- Multi-indices `b : Fin L → Fin (d + 1)` with total degree `∑ j, b j ≤ d`. -/
private def multiIdx (L d : ℕ) : Finset (Fin L → Fin (d + 1)) :=
  Finset.univ.filter fun b => ∑ j : Fin L, (b j).val ≤ d

/-- Counting multi-indices `b : Fin L → ℕ` with `∑ j, b j ≤ d`: at most `2 ^ (L + d)`. -/
private theorem card_multiIndex_sum_le (L d : ℕ) :
    #(multiIdx L d) ≤ 2 ^ (L + d) := by
  classical
  let toSym (b : Fin L → Fin (d + 1)) : Sym (Option (Fin L)) d :=
    if h : ∑ j : Fin L, (b j).val ≤ d then
      ⟨(∑ j : Fin L, Multiset.replicate (b j).val (some j)) +
        Multiset.replicate (d - ∑ j : Fin L, (b j).val) none, by
        simp only [Multiset.card_add, Multiset.card_sum, Multiset.card_replicate]
        omega⟩
    else Sym.replicate d none
  have hcount {b} (hb : b ∈ multiIdx L d) (j : Fin L) :
      Multiset.count (some j) (toSym b).val = (b j).val := by
    have hle : ∑ i : Fin L, (b i).val ≤ d := (mem_filter.mp hb).2
    simp [toSym, hle, Multiset.count_sum', Multiset.count_replicate]
  calc #(multiIdx L d) ≤ #(Finset.univ : Finset (Sym (Option (Fin L)) d)) :=
        card_le_card_of_injOn toSym (fun _ _ => mem_univ _) fun a ha b hb hab =>
          funext fun j => Fin.ext (by rw [← hcount ha j, ← hcount hb j, hab])
    _ = (L + d).choose d := by
        rw [card_univ, Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin]
        congr 1
        omega
    _ ≤ 2 ^ (L + d) := Nat.choose_le_two_pow _ _

/-- Tensor Chebyshev basis polynomial `∏ j, T_{b j}(X j)`. -/
private noncomputable def tensorChebyshev {L d : ℕ} (b : Fin L → Fin (d + 1)) :
    MvPolynomial (Fin L) ℝ :=
  ∏ j : Fin L, Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin L) ℝ)
    (Polynomial.Chebyshev.T ℝ (b j).val)

/-- Any `L`-variate polynomial `G` of total degree at most `d` expands in the tensor Chebyshev
basis over multi-indices `b` with `∑ j, b j ≤ d`. -/
private theorem exists_tensor_chebyshev_expansion {L d : ℕ} (G : MvPolynomial (Fin L) ℝ)
    (hG_deg : G.totalDegree ≤ d) :
    ∃ c : (Fin L → Fin (d + 1)) → ℝ,
      G = ∑ b ∈ multiIdx L d, MvPolynomial.C (c b) * tensorChebyshev b := by
  classical
  have hmon_exp (s : Fin L →₀ ℕ) (hs : s.sum (fun _ k => k) ≤ d) :
      ∃ c : (Fin L → Fin (d + 1)) → ℝ,
        MvPolynomial.monomial s (1 : ℝ) =
          ∑ b ∈ multiIdx L d, MvPolynomial.C (c b) * tensorChebyshev b := by
    choose w hw using fun j : Fin L => exists_chebyshev_expansion_pow (s j)
    let cw (b : Fin L → Fin (d + 1)) : ℝ :=
      ∏ j : Fin L, if (b j).val ≤ s j then w j (b j).val else 0
    refine ⟨cw, ?_⟩
    have hmon_prod : MvPolynomial.monomial s (1 : ℝ) =
        ∏ j : Fin L, (MvPolynomial.X j : MvPolynomial (Fin L) ℝ) ^ s j := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_of_support_subset _ (subset_univ _) _ (fun _ _ => pow_zero _)]
    have hfac' (j : Fin L) :
        (MvPolynomial.X j : MvPolynomial (Fin L) ℝ) ^ s j =
          ∑ r : Fin (d + 1), MvPolynomial.C (if r.val ≤ s j then w j r.val else 0) *
            Polynomial.aeval (MvPolynomial.X j) (Polynomial.Chebyshev.T ℝ r.val) := by
      have hsj : s j ≤ d :=
        (single_le_sum (f := fun l : Fin L => s l) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
          (by simpa [Finsupp.sum_fintype] using hs)
      have h1 := congrArg (Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin L) ℝ)) (hw j)
      simp only [map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C,
        MvPolynomial.algebraMap_eq] at h1
      rw [h1, Fin.sum_univ_eq_sum_range (fun r : ℕ =>
          MvPolynomial.C (if r ≤ s j then w j r else 0) *
            Polynomial.aeval (MvPolynomial.X j) (Polynomial.Chebyshev.T ℝ r)) (d + 1),
        ← Finset.sum_subset (range_mono (Nat.succ_le_succ hsj))]
      · exact sum_congr rfl fun r hr => by simp [Nat.lt_succ_iff.mp (mem_range.mp hr)]
      · intro r _ hr
        simp [show ¬ r ≤ s j from fun h => hr (mem_range.mpr (Nat.lt_succ_of_le h))]
    rw [hmon_prod]
    simp_rw [hfac']
    rw [Fintype.prod_sum]
    trans ∑ b : Fin L → Fin (d + 1), MvPolynomial.C (cw b) * tensorChebyshev b
    · exact sum_congr rfl fun b _ => by simp only [cw, tensorChebyshev, map_prod, prod_mul_distrib]
    refine (sum_subset (subset_univ (multiIdx L d)) fun b _ hb => ?_).symm
    obtain ⟨j, hj⟩ : ∃ j : Fin L, ¬ (b j).val ≤ s j := by
      by_contra! hall
      exact hb (mem_filter.mpr ⟨mem_univ _,
        (sum_le_sum fun j _ => hall j).trans (by simpa [Finsupp.sum_fintype] using hs)⟩)
    have h0 : cw b = 0 := prod_eq_zero (mem_univ j) (by simp [hj])
    simp only [h0, map_zero, zero_mul]
  choose cs hcs using fun s : {s // s ∈ G.support} =>
    hmon_exp s.val ((MvPolynomial.le_totalDegree s.property).trans hG_deg)
  refine ⟨fun b => ∑ s ∈ G.support.attach, G.coeff s.val * cs s b, ?_⟩
  conv_lhs => rw [G.as_sum, ← Finset.sum_attach G.support]
  simp_rw [show ∀ s : {s // s ∈ G.support}, MvPolynomial.monomial s.val (G.coeff s.val) =
    MvPolynomial.C (G.coeff s.val) * MvPolynomial.monomial s.val 1 from
    fun s => by rw [MvPolynomial.C_mul_monomial, mul_one], hcs, mul_sum, ← mul_assoc, ← map_mul]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => by simp only [map_sum, sum_mul]

/-- Evaluation of `tensorChebyshev b` factors coordinatewise into univariate Chebyshev evaluations.
-/
private theorem eval_tensorChebyshev {L d : ℕ} (b : Fin L → Fin (d + 1)) (x : Fin L → ℝ) :
    MvPolynomial.eval x (tensorChebyshev b) =
      ∏ j : Fin L, (Polynomial.Chebyshev.T ℝ (b j).val).eval (x j) := by
  simp only [tensorChebyshev, map_prod, Polynomial.aeval_def]
  exact prod_congr rfl fun j _ => by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
    simp

/-- Discrete cosine orthogonality bound on tensor Chebyshev coefficients: if
`G = ∑ b ∈ multiIdx L d, C (c b) * tensorChebyshev b` satisfies `|G u| ≤ M` on `[-1, 1]^L`, then
`|c b| ≤ 2 ^ d * M` for every `b ∈ multiIdx L d`. -/
private theorem abs_tensor_chebyshev_coeff_le {L d : ℕ} {G : MvPolynomial (Fin L) ℝ}
    {c : (Fin L → Fin (d + 1)) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hG_eq : G = ∑ b ∈ multiIdx L d, MvPolynomial.C (c b) * tensorChebyshev b)
    (hG_bd : ∀ u : Fin L → ℝ, (∀ j, |u j| ≤ 1) → |MvPolynomial.eval u G| ≤ M)
    {b : Fin L → Fin (d + 1)} (hb : ∑ j : Fin L, (b j).val ≤ d) :
    |c b| ≤ (2 : ℝ) ^ d * M := by
  classical
  set N : ℕ := 2 * d + 2
  let Tval (r m : ℕ) : ℝ :=
    (Polynomial.Chebyshev.T ℝ r).eval (Real.cos (2 * Real.pi * (m : ℝ) / N))
  let wnorm (r : ℕ) : ℝ := if r = 0 then (N : ℝ) else (d + 1 : ℝ)
  have horth1 (r s : Fin (d + 1)) :
      ∑ m : Fin N, Tval r.val m.val * Tval s.val m.val =
        if r.val = s.val then wnorm r.val else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => Tval r.val m * Tval s.val m) N]
    simpa [Tval, N, wnorm] using
      sum_eval_T_cos_mul (Nat.lt_succ_iff.mp r.isLt) (Nat.lt_succ_iff.mp s.isLt)
  have horth :
      ∑ m : Fin L → Fin N,
          MvPolynomial.eval (fun j => Real.cos (2 * Real.pi * ((m j).val : ℝ) / N)) G *
            ∏ j : Fin L, Tval (b j).val (m j).val =
        c b * ∏ j : Fin L, wnorm (b j).val := by
    rw [hG_eq]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_tensorChebyshev, sum_mul]
    rw [sum_comm]
    trans ∑ b' ∈ multiIdx L d, c b' * ∏ j : Fin L, ∑ m : Fin N,
        Tval (b' j).val m.val * Tval (b j).val m.val
    · exact sum_congr rfl fun _ _ => by
        simp_rw [Tval, mul_assoc, ← prod_mul_distrib, ← mul_sum, Fintype.prod_sum]
    rw [Finset.sum_eq_single b]
    · exact congrArg (c b * ·) (prod_congr rfl fun j _ => by simpa using horth1 (b j) (b j))
    · intro b' _ hne
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      rw [prod_eq_zero (mem_univ j) (by simpa [Fin.val_ne_of_ne hj] using horth1 (b' j) (b j)),
        mul_zero]
    · exact fun hnot => absurd (mem_filter.mpr ⟨mem_univ b, hb⟩) hnot
  have hLHS_le :
      |∑ m : Fin L → Fin N,
          MvPolynomial.eval (fun j => Real.cos (2 * Real.pi * ((m j).val : ℝ) / N)) G *
            ∏ j : Fin L, Tval (b j).val (m j).val| ≤ (N : ℝ) ^ L * M := by
    refine (abs_sum_le_sum_abs _ _).trans <|
      (sum_le_sum (g := fun _ => M) fun m _ => ?_).trans_eq (by simp [Fintype.card_fin])
    rw [abs_mul, Finset.abs_prod]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ =>
        Polynomial.Chebyshev.abs_eval_T_real_le_one _ (Real.abs_cos_le_one _))).trans
      (hG_bd _ fun j => Real.abs_cos_le_one _)
  have hN_le : (N : ℝ) ^ L ≤ (2 : ℝ) ^ d * ∏ j : Fin L, wnorm (b j).val :=
    calc (N : ℝ) ^ L = ∏ _j : Fin L, (N : ℝ) := by simp
      _ ≤ ∏ j : Fin L, ((2 : ℝ) ^ (b j).val * wnorm (b j).val) :=
          prod_le_prod₀ (fun _ _ => by positivity) fun j _ => by
            dsimp only [wnorm]
            split_ifs with hj
            · simp [hj]
            · push_cast [N]
              nlinarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
                (Nat.one_le_iff_ne_zero.mpr hj), pow_one (2 : ℝ)]
      _ = (2 : ℝ) ^ (∑ j : Fin L, (b j).val) * ∏ j : Fin L, wnorm (b j).val := by
          rw [prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      _ ≤ (2 : ℝ) ^ d * ∏ j : Fin L, wnorm (b j).val :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hb) (by positivity)
  have hprod_pos : 0 < ∏ j : Fin L, wnorm (b j).val := prod_pos fun j _ => by
    dsimp only [wnorm]
    split_ifs <;> positivity
  rw [horth, abs_mul, abs_of_pos hprod_pos] at hLHS_le
  exact le_of_mul_le_mul_right
    (hLHS_le.trans <| (mul_le_mul_of_nonneg_right hN_le hM).trans_eq (by ring)) hprod_pos

/-- Monomial coefficient bound for tensor Chebyshev polynomials: for `∑ j, b j ≤ d`,
`|(tensorChebyshev b).coeff a| ≤ 3 ^ d`. -/
private theorem abs_coeff_tensorChebyshev_le {L d : ℕ} {b : Fin L → Fin (d + 1)}
    (hb : ∑ j : Fin L, (b j).val ≤ d) (a : Fin L →₀ ℕ) :
    |(tensorChebyshev b).coeff a| ≤ (3 : ℝ) ^ d := by
  classical
  have hfactor (j : Fin L) :
      Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin L) ℝ)
          (Polynomial.Chebyshev.T ℝ (b j).val) =
        ∑ k ∈ range (max (b j).val (a j) + 1),
          MvPolynomial.monomial (Finsupp.single j k)
            ((Polynomial.Chebyshev.T ℝ (b j).val).coeff k) := by
    conv_lhs =>
      rw [Polynomial.as_sum_range' (Polynomial.Chebyshev.T ℝ (b j).val) (max (b j).val (a j) + 1)
        (by
          rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
          omega)]
    simp only [map_sum, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C,
      map_pow, Polynomial.aeval_X]
    exact sum_congr rfl fun k _ => by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_single_index] <;> simp
  have hcoeff_eq :
      (tensorChebyshev b).coeff a =
        ∏ j : Fin L, (Polynomial.Chebyshev.T ℝ (b j).val).coeff (a j) := by
    simp only [tensorChebyshev, hfactor, Finset.prod_univ_sum, MvPolynomial.coeff_sum]
    simp_rw [← MvPolynomial.monomial_sum_prod, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single (fun j : Fin L => a j)]
    · have heq : ∑ j : Fin L, Finsupp.single j (a j) = a := Finsupp.ext fun j => by simp
      simp [heq]
    · intro f _ hne
      have hne' : ∑ j : Fin L, Finsupp.single j (f j) ≠ a := fun heq => hne <| funext fun j => by
        simpa [sum_apply, Finsupp.single_apply] using DFunLike.congr_fun heq j
      simp [hne'.symm]
    · intro hnot
      exact absurd (Fintype.mem_piFinset.mpr fun j => mem_range.mpr (by omega)) hnot
  rw [hcoeff_eq, Finset.abs_prod]
  calc ∏ j : Fin L, |(Polynomial.Chebyshev.T ℝ (b j).val).coeff (a j)|
      ≤ ∏ j : Fin L, (3 : ℝ) ^ (b j).val :=
        prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => abs_coeff_T_le _ _
    _ = (3 : ℝ) ^ ∑ j : Fin L, (b j).val := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (3 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hb

/-- **Multivariate Chebyshev box-to-coefficient bound**: if `F : MvPolynomial (Fin L) ℝ` has total
degree at most `d` and satisfies `|F(t)| ≤ M` on the box `∏ [-R_j, R_j]` (`R_j > 0`, `M ≥ 0`), then
for every exponent `a : Fin L →₀ ℕ` with `∑ a_j ≤ d`,
`|coeff a F| * ∏ R_j ^ (a j) ≤ M * 2 ^ (L + d) * 6 ^ d`. -/
private theorem abs_coeff_le_of_abs_eval_le_on_box {L d : ℕ} (F : MvPolynomial (Fin L) ℝ)
    (hdeg : F.totalDegree ≤ d) {R : Fin L → ℝ} (hR : ∀ j, 0 < R j) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ t : Fin L → ℝ, (∀ j, |t j| ≤ R j) → |MvPolynomial.eval t F| ≤ M)
    (a : Fin L →₀ ℕ) :
    |F.coeff a| * (∏ j : Fin L, R j ^ a j) ≤ M * (2 : ℝ) ^ (L + d) * (6 : ℝ) ^ d := by
  classical
  let G : MvPolynomial (Fin L) ℝ :=
    MvPolynomial.aeval (fun j : Fin L => MvPolynomial.C (R j) * MvPolynomial.X j) F
  have hG_bd (u : Fin L → ℝ) (hu : ∀ j, |u j| ≤ 1) : |MvPolynomial.eval u G| ≤ M := by
    rw [MvPolynomial.eval_aeval]
    simpa only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] using hbd (fun j => R j * u j)
      fun j => by
        rw [abs_mul, abs_of_pos (hR j)]
        exact mul_le_of_le_one_right (hR j).le (hu j)
  have hG_coeff (e : Fin L →₀ ℕ) : G.coeff e = F.coeff e * ∏ j : Fin L, R j ^ e j := by
    have hmon (s : Fin L →₀ ℕ) :
        MvPolynomial.aeval (fun j : Fin L => MvPolynomial.C (R j) * MvPolynomial.X j)
            (MvPolynomial.monomial s (F.coeff s)) =
          MvPolynomial.monomial s (F.coeff s * ∏ j : Fin L, R j ^ s j) := by
      rw [MvPolynomial.aeval_monomial, Finsupp.prod, MvPolynomial.algebraMap_eq,
        MvPolynomial.monomial_eq, Finsupp.prod, map_mul, mul_assoc]
      simp only [mul_pow, ← map_pow, prod_mul_distrib, ← map_prod,
        ← Finsupp.prod_of_support_subset s (subset_univ _) (fun j k => R j ^ k)
          (fun _ _ => pow_zero _)]
      rfl
    conv_lhs => rw [show G = MvPolynomial.aeval
      (fun j : Fin L => MvPolynomial.C (R j) * MvPolynomial.X j) F from rfl,
      F.as_sum, map_sum, MvPolynomial.coeff_sum]
    simp_rw [hmon, MvPolynomial.coeff_monomial, Finset.sum_ite_eq, MvPolynomial.mem_support_iff]
    split_ifs with he <;> simp_all
  have hG_deg : G.totalDegree ≤ d := Finset.sup_le fun e he =>
    (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr
      (left_ne_zero_of_mul (hG_coeff e ▸ MvPolynomial.mem_support_iff.mp he)))).trans hdeg
  obtain ⟨c, hG_eq⟩ := exists_tensor_chebyshev_expansion G hG_deg
  rw [← abs_of_pos (prod_pos fun j _ => pow_pos (hR j) _), ← abs_mul, ← hG_coeff, hG_eq,
    MvPolynomial.coeff_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ b ∈ multiIdx L d, |(MvPolynomial.C (c b) * tensorChebyshev b).coeff a|
      ≤ ∑ _b ∈ multiIdx L d, ((2 : ℝ) ^ d * M * (3 : ℝ) ^ d) := sum_le_sum fun b hb => by
          rw [MvPolynomial.coeff_C_mul, abs_mul]
          exact mul_le_mul (abs_tensor_chebyshev_coeff_le hM hG_eq hG_bd (mem_filter.mp hb).2)
            (abs_coeff_tensorChebyshev_le (mem_filter.mp hb).2 a) (abs_nonneg _) (by positivity)
    _ ≤ (2 : ℝ) ^ (L + d) * ((2 : ℝ) ^ d * M * (3 : ℝ) ^ d) := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_multiIndex_sum_le L d)
            (by positivity)
    _ = M * (2 : ℝ) ^ (L + d) * (6 : ℝ) ^ d := by
          rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]
          ring

/-! ### Section 2: Multilinear Sign Extension and Expanded-Box Bounds -/

/-- The canonical multilinear polynomial in `±1` coordinates extending `p : BitString n → ℝ`
up to degree `d`. -/
private noncomputable def multilinearSignPoly {n : ℕ} (d : ℕ) (p : BitString n → ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => #S ≤ d),
    MvPolynomial.C (fourierCoeff p S) * ∏ i ∈ S, MvPolynomial.X i

private theorem eval_signVal_multilinearSignPoly {n d : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) (x : BitString n) :
    MvPolynomial.eval (fun i => signVal (x i)) (multilinearSignPoly d p) = p x := by
  rw [← sum_fourierCoeff_mul_chi p x]
  simp only [multilinearSignPoly, map_sum, map_mul, MvPolynomial.eval_C, map_prod,
    MvPolynomial.eval_X]
  refine (sum_congr rfl fun S _ => by simp [chi, signVal_eq_neg_one_pow]).trans
    (Finset.sum_subset (filter_subset _ _) fun S _ hnot => ?_)
  have hgt : d < #S := by
    simp only [mem_filter, mem_univ, true_and, not_le] at hnot
    exact hnot
  simp [mem_lowDegree_iff_fourierCoeff_eq_zero.mp hp S hgt]

/-- Coordinatewise affine interpolation for the multilinear polynomial `multilinearSignPoly d p`:
evaluating at `y` is the convex combination
`θ * eval (update y i₀ r) + (1 - θ) * eval (update y i₀ (-r))` for `θ = (r + y i₀) / (2 * r)`. -/
private theorem eval_multilinearSignPoly_affine_update {n d : ℕ} (p : BitString n → ℝ)
    (y : Fin n → ℝ) (i₀ : Fin n) {r : ℝ} (hr : 0 < r) :
    let θ : ℝ := (r + y i₀) / (2 * r)
    MvPolynomial.eval y (multilinearSignPoly d p) =
      θ * MvPolynomial.eval (Function.update y i₀ r) (multilinearSignPoly d p) +
      (1 - θ) * MvPolynomial.eval (Function.update y i₀ (-r)) (multilinearSignPoly d p) := by
  classical
  intro θ
  simp only [multilinearSignPoly, map_sum, map_mul, MvPolynomial.eval_C, map_prod,
    MvPolynomial.eval_X, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases hmem : i₀ ∈ S
  · have hsplit (c : ℝ) : ∏ i ∈ S, Function.update y i₀ c i = c * ∏ i ∈ S.erase i₀, y i := by
      rw [← Finset.mul_prod_erase S _ hmem, Function.update_self]
      exact congrArg (c * ·)
        (prod_congr rfl fun i hi => Function.update_of_ne (mem_erase.mp hi).1 c y)
    rw [← Finset.mul_prod_erase S y hmem, hsplit r, hsplit (-r)]
    have hy_comb : y i₀ = θ * r + (1 - θ) * (-r) := by
      dsimp only [θ]
      field_simp
      ring
    rw [hy_comb]
    ring
  · have hsame (c : ℝ) : ∏ i ∈ S, Function.update y i₀ c i = ∏ i ∈ S, y i :=
      prod_congr rfl fun i hi => Function.update_of_ne (fun h => hmem (by rwa [← h])) c y
    rw [hsame r, hsame (-r)]
    ring

/-- Multilinear convexity on any symmetric box `[-r, r]^n`: `|multilinearSignPoly d p|` attains
its maximum over `[-r, r]^n` on the Boolean corners `{±r}^n`. -/
private theorem abs_eval_multilinearSignPoly_le_of_corners {n d : ℕ} (p : BitString n → ℝ)
    {r M : ℝ} (hr : 0 ≤ r)
    (hcorners : ∀ x : BitString n,
      |MvPolynomial.eval (fun i => r * signVal (x i)) (multilinearSignPoly d p)| ≤ M)
    {y : Fin n → ℝ} (hy : ∀ i, |y i| ≤ r) :
    |MvPolynomial.eval y (multilinearSignPoly d p)| ≤ M := by
  classical
  suffices ∀ (s : Finset (Fin n)) (y : Fin n → ℝ), (∀ i, |y i| ≤ r) →
      (∀ i ∉ s, y i = r ∨ y i = -r) → |MvPolynomial.eval y (multilinearSignPoly d p)| ≤ M from
    this Finset.univ y hy fun i hi => absurd (mem_univ i) hi
  intro s
  induction s using Finset.induction with
  | empty =>
    intro y _ hcorner
    let x : BitString n := fun i => decide (y i = -r)
    have hy_eq : y = fun i => r * signVal (x i) := funext fun i => by
      rcases hcorner i (notMem_empty i) with h | h <;> simp [x, h, signVal]
    exact hy_eq ▸ hcorners x
  | @insert i₀ s hi₀ ih =>
    intro y hy hcorner
    by_cases hr0 : r = 0
    · exact ih y hy fun i _ => Or.inl (abs_nonpos_iff.mp (hr0 ▸ hy i) ▸ hr0.symm)
    have hr_pos : 0 < r := hr.lt_of_ne' hr0
    let θ : ℝ := (r + y i₀) / (2 * r)
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith [(abs_le.mp (hy i₀)).1]) (by linarith)
    have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [(abs_le.mp (hy i₀)).2])
    have hupd (c : ℝ) (hc : c = r ∨ c = -r) :
        |MvPolynomial.eval (Function.update y i₀ c) (multilinearSignPoly d p)| ≤ M :=
      ih _ (fun i => by
        by_cases h : i = i₀ <;> rcases hc with rfl | rfl <;> simp [h, abs_of_nonneg hr, hy i])
        fun i hi => by
          by_cases h : i = i₀
          · subst h
            simpa using hc
          · rw [Function.update_of_ne h]
            exact hcorner i (by simp [hi, h])
    rw [eval_multilinearSignPoly_affine_update p y i₀ hr_pos]
    have h1 := abs_add_le
      (θ * MvPolynomial.eval (Function.update y i₀ r) (multilinearSignPoly d p))
      ((1 - θ) * MvPolynomial.eval (Function.update y i₀ (-r)) (multilinearSignPoly d p))
    rw [abs_mul, abs_mul, abs_of_nonneg hθ0, abs_of_nonneg (sub_nonneg.mpr hθ1)] at h1
    nlinarith [hupd r (.inl rfl), hupd (-r) (.inr rfl)]

/-- Boundedness on the unit cube `[-1, 1]^n`: if `|p x| ≤ 1` on `{0, 1}^n`, then
`|multilinearSignPoly d p (y)| ≤ 1` for all `y ∈ [-1, 1]^n`. -/
private theorem abs_eval_multilinearSignPoly_le_one {n d : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) (hbd : ∀ x : BitString n, |p x| ≤ 1)
    {y : Fin n → ℝ} (hy : ∀ i, |y i| ≤ 1) :
    |MvPolynomial.eval y (multilinearSignPoly d p)| ≤ 1 :=
  abs_eval_multilinearSignPoly_le_of_corners p zero_le_one
    (fun x => by simpa only [one_mul, eval_signVal_multilinearSignPoly hp] using hbd x) hy

private theorem totalDegree_multilinearSignPoly_le {n : ℕ} (d : ℕ) (p : BitString n → ℝ) :
    (multilinearSignPoly d p).totalDegree ≤ d := by
  dsimp only [multilinearSignPoly]
  refine MvPolynomial.totalDegree_finsetSum_le fun S hS => ?_
  have hS_le : #S ≤ d := (mem_filter.mp hS).2
  total_degree

/-- Expanded-box growth bound: if `p ∈ lowDegree ℝ (Fin n) d` and `|p x| ≤ 1` on `{0, 1}^n`, then
`|multilinearSignPoly d p (y)| ≤ 2 ^ d` for every `y ∈ [-5/4, 5/4]^n`. -/
private theorem abs_eval_multilinearSignPoly_le_two_pow {n d : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) (hbd : ∀ x : BitString n, |p x| ≤ 1)
    {y : Fin n → ℝ} (hy : ∀ i, |y i| ≤ 5 / 4) :
    |MvPolynomial.eval y (multilinearSignPoly d p)| ≤ (2 : ℝ) ^ d := by
  refine abs_eval_multilinearSignPoly_le_of_corners p (by norm_num) (fun x => ?_) hy
  let slice : ℝ[X] :=
    MvPolynomial.aeval (fun i : Fin n => C (signVal (x i)) * X) (multilinearSignPoly d p)
  have hslice_eval (t : ℝ) :
      slice.eval t = MvPolynomial.eval (fun i => t * signVal (x i)) (multilinearSignPoly d p) := by
    simp only [slice, Cslib.ForMathlib.MvPolynomial.eval_polynomial_aeval, eval_mul, eval_C,
      eval_X, mul_comm]
  have hslice_deg : slice.natDegree ≤ d :=
    (MvPolynomial.natDegree_aeval_le_mul (k := 1) (fun _ => by nat_degree) _).trans
      (by simpa only [mul_one] using totalDegree_multilinearSignPoly_le d p)
  rw [← hslice_eval (5 / 4)]
  refine (abs_eval_le_eval_T_of_abs_eval_le_one hslice_deg (fun t ht => ?_) (by norm_num)).trans
    (eval_T_five_fourths_le d)
  rw [hslice_eval t]
  refine abs_eval_multilinearSignPoly_le_one hp hbd fun i => ?_
  rw [abs_mul, abs_signVal, mul_one]
  exact abs_le.mpr ht

/-- Small-noise perturbation bound: if `p ∈ lowDegree ℝ (Fin n) d` is bounded by `1` on `{0, 1}^n`,
`0 ≤ α ≤ 1 / 8`, and `|y_i - signVal (x i)| ≤ α` for all `i`, then
`|multilinearSignPoly d p (y) - p x| ≤ 4 * 8 ^ d * α` (via Markov's inequality and MVT). -/
private theorem abs_eval_multilinearSignPoly_sub_le {n d : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) (hbd : ∀ x : BitString n, |p x| ≤ 1)
    {x : BitString n} {y : Fin n → ℝ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 8)
    (hy : ∀ i, |y i - signVal (x i)| ≤ α) :
    |MvPolynomial.eval y (multilinearSignPoly d p) - p x| ≤ 4 * (8 : ℝ) ^ d * α := by
  rcases hα0.eq_or_lt with rfl | hα_pos
  · have hy_eq : y = fun i => signVal (x i) := funext fun i => by
      simpa [sub_eq_zero] using le_antisymm (hy i) (abs_nonneg _)
    simp [hy_eq, eval_signVal_multilinearSignPoly hp]
  let g : ℝ[X] :=
    MvPolynomial.aeval (fun i : Fin n => C (signVal (x i)) + C (y i - signVal (x i)) * X)
      (multilinearSignPoly d p)
  have hg_eval (t : ℝ) :
      g.eval t = MvPolynomial.eval (fun i => signVal (x i) + (y i - signVal (x i)) * t)
        (multilinearSignPoly d p) := by
    simp only [g, Cslib.ForMathlib.MvPolynomial.eval_polynomial_aeval, eval_add, eval_mul,
      eval_C, eval_X]
  have hg_deg : g.natDegree ≤ d :=
    (MvPolynomial.natDegree_aeval_le_mul (k := 1) (fun _ => by nat_degree) _).trans
      (by simpa only [mul_one] using totalDegree_multilinearSignPoly_le d p)
  let R : ℝ := 1 / (4 * α)
  have hR_ge : 2 ≤ R := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hg_bd (t : ℝ) (ht : t ∈ Set.Icc (-R) R) : |g.eval t| ≤ (2 : ℝ) ^ d := by
    rw [hg_eval t]
    refine abs_eval_multilinearSignPoly_le_two_pow hp hbd fun i => ?_
    have h1 : |y i - signVal (x i)| * |t| ≤ α * R :=
      mul_le_mul (hy i) (abs_le.mpr ht) (abs_nonneg _) hα_pos.le
    have h2 : α * R = 1 / 4 := by
      dsimp only [R]
      field_simp
    linarith [abs_add_le (signVal (x i)) ((y i - signVal (x i)) * t), abs_signVal (x i),
      abs_mul (y i - signVal (x i)) t]
  have hderiv_bd (t : ℝ) (ht : t ∈ Set.Icc (-R) R) :
      ‖(Polynomial.derivative g).eval t‖ ≤ 4 * (d : ℝ) ^ 2 * (2 : ℝ) ^ d * α := by
    have hmarkov := Polynomial.sub_mul_abs_eval_derivative_le hg_deg (by linarith) hg_bd ht
    have h2R : R - -R = 1 / (2 * α) := by
      dsimp only [R]
      field_simp
      ring
    rw [h2R, one_div_mul_eq_div, div_le_iff₀ (by positivity)] at hmarkov
    rw [Real.norm_eq_abs]
    linarith
  have hmvt := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => g.eval t) (fun t _ => (g.hasDerivAt t).hasDerivWithinAt) hderiv_bd
    (x := 0) (y := 1) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  simp only [hg_eval, mul_one, add_sub_cancel, mul_zero, add_zero,
    eval_signVal_multilinearSignPoly hp, Real.norm_eq_abs, sub_zero, abs_one] at hmvt
  have hd_sq : (d : ℝ) ^ 2 ≤ (4 : ℝ) ^ d := by
    exact_mod_cast (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := d)).le 2).trans_eq
      (pow_right_comm 2 d 2)
  calc |MvPolynomial.eval y (multilinearSignPoly d p) - p x|
      ≤ 4 * (4 : ℝ) ^ d * (2 : ℝ) ^ d * α := hmvt.trans (by gcongr)
    _ = 4 * (8 : ℝ) ^ d * α := by
        rw [show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]
        ring

/-! ### Section 3: Univariate Sign-Approximating Polynomial (`majSignPoly`) -/

/-- The odd univariate sign-approximating polynomial `S_m(z) = 2 B_m((1 + z) / 2) - 1`
of degree at most `2 m + 1`. -/
private noncomputable def majSignPoly (m : ℕ) : ℝ[X] :=
  C 2 * (majPoly m).comp (C (1 / 2 : ℝ) * (1 + X)) - 1

private theorem natDegree_majSignPoly_le (m : ℕ) : (majSignPoly m).natDegree ≤ 2 * m + 1 := by
  have _ := natDegree_majPoly_le m
  dsimp only [majSignPoly]
  nat_degree

private theorem eval_majSignPoly (m : ℕ) (z : ℝ) :
    (majSignPoly m).eval z = 2 * (majPoly m).eval ((1 + z) / 2) - 1 := by
  simp only [majSignPoly, eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_one, eval_X]
  rw [show (1 / 2 : ℝ) * (1 + z) = (1 + z) / 2 by ring]

private theorem abs_eval_majSignPoly_le_one (m : ℕ) {z : ℝ} (hz : |z| ≤ 1) :
    |(majSignPoly m).eval z| ≤ 1 := by
  rw [eval_majSignPoly, abs_le]
  have := abs_le.mp hz
  exact ⟨by linarith [eval_majPoly_nonneg m (u := (1 + z) / 2) (by linarith) (by linarith)],
    by linarith [eval_majPoly_le_one m (u := (1 + z) / 2) (by linarith) (by linarith)]⟩

/-- Exponential sign-approximation guarantee for `majSignPoly m`:
if `s ∈ {-1, 1}`, `|z| ≤ 1`, and `c ≤ s * z` (`0 ≤ c`), then
`|(majSignPoly m).eval z - s| ≤ (1 - c ^ 2) ^ m`. -/
private theorem abs_eval_majSignPoly_sub_sign_le (m : ℕ) {s z c : ℝ}
    (hs : s = 1 ∨ s = -1) (hz : |z| ≤ 1) (hc : 0 ≤ c) (hcz : c ≤ s * z) :
    |(majSignPoly m).eval z - s| ≤ (1 - c ^ 2) ^ m := by
  have hz' := abs_le.mp hz
  let u : ℝ := (1 - s * z) / 2
  have hu0 : 0 ≤ u := by rcases hs with rfl | rfl <;> dsimp only [u] <;> linarith
  have hu1 : u ≤ 1 / 2 := by
    dsimp only [u]
    linarith
  have habs : |(majSignPoly m).eval z - s| = 2 * (majPoly m).eval u := by
    have hnn := eval_majPoly_nonneg m hu0 (by linarith)
    rw [eval_majSignPoly]
    rcases hs with rfl | rfl
    · have hadd := eval_majPoly_add_one_sub m ((1 + z) / 2)
      rw [show 1 - (1 + z) / 2 = (1 - 1 * z) / 2 by ring] at hadd
      rw [show 2 * (majPoly m).eval ((1 + z) / 2) - 1 - 1 = -(2 * (majPoly m).eval u) by linarith,
        abs_neg, abs_of_nonneg (by linarith)]
    · rw [show (1 + z) / 2 = (1 - -1 * z) / 2 by ring,
        show 2 * (majPoly m).eval u - 1 - -1 = 2 * (majPoly m).eval u by ring,
        abs_of_nonneg (by linarith)]
  have h4u : 4 * u * (1 - u) ≤ 1 - c ^ 2 := by
    rcases hs with rfl | rfl <;> dsimp only [u] <;> nlinarith
  have htail := eval_majPoly_le_of_le_half m hu0 hu1
  have hpow := pow_le_pow_left₀ (by nlinarith : 0 ≤ 4 * u * (1 - u)) h4u m
  nlinarith [pow_nonneg (by nlinarith : 0 ≤ 4 * u * (1 - u)) m]

/-! ### Section 4: Sherstov's Noise-Robust Polynomial Theorem -/

/-- Exponent `Finsupp` associated to a multi-index `a : Fin L → Fin (d + 1)`. -/
private noncomputable def toExp {L d : ℕ} (a : Fin L → Fin (d + 1)) : Fin L →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (a j).val

private theorem toExp_apply {L d : ℕ} (a : Fin L → Fin (d + 1)) (j : Fin L) :
    toExp a j = (a j).val := rfl

private theorem two_pow_mul_half_pow_add (a b : ℕ) :
    (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (a + b) = (1 / 2 : ℝ) ^ b := by
  rw [pow_add, ← mul_assoc, ← mul_pow]
  norm_num

private theorem one_sub_inv_five_sq_pow_le (t : ℕ) :
    (1 - (1 / 5 : ℝ) ^ 2) ^ (18 * t) ≤ (1 / 2 : ℝ) ^ t := by
  rw [show (1 - (1 / 5 : ℝ) ^ 2) = 24 / 25 by norm_num, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) t

/-- Multi-indices in `multiIdx L d` with weighted dyadic degree at most `K`. -/
private def keepIdx (L d K : ℕ) : Finset (Fin L → Fin (d + 1)) :=
  (multiIdx L d).filter fun a => ∑ j : Fin L, (a j).val * 2 ^ (j.val + 1) ≤ K

/-- Multi-indices in `multiIdx L d` with weighted dyadic degree exceeding `K`. -/
private def dropIdx (L d K : ℕ) : Finset (Fin L → Fin (d + 1)) :=
  (multiIdx L d).filter fun a => ¬ ∑ j : Fin L, (a j).val * 2 ^ (j.val + 1) ≤ K

/-- Weighted geometric series bound over all `L`-tuples `a : Fin L → ℕ` with `∑ a_j ≤ d`:
`∑_{∑ a_j ≤ d} ∏_{j : Fin L} (2 ^ (-2 ^ (j + 1))) ^ (a j) ≤ 2`. -/
private theorem sum_weighted_dyadic_pow_le_two (L d : ℕ) :
    ∑ a ∈ multiIdx L d,
        ∏ j : Fin L, ((1 / 2 : ℝ) ^ (2 ^ (j.val + 1))) ^ (a j).val ≤ 2 := by
  have hgeom (j : Fin L) :
      ∑ k : Fin (d + 1), ((1 / 2 : ℝ) ^ (2 ^ (j.val + 1))) ^ k.val ≤
        (1 - (1 / 2 : ℝ) ^ (2 ^ (j.val + 1)))⁻¹ := by
    set r : ℝ := (1 / 2 : ℝ) ^ (2 ^ (j.val + 1))
    have hr1 : r < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
    rw [Fin.sum_univ_eq_sum_range, ← one_div, le_div_iff₀ (by linarith), geom_sum_mul_neg]
    linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ r) (d + 1)]
  have hsum_le : ∑ j : Fin L, (1 / 2 : ℝ) ^ (2 ^ (j.val + 1)) ≤ 1 / 2 :=
    calc ∑ j : Fin L, (1 / 2 : ℝ) ^ (2 ^ (j.val + 1))
        ≤ ∑ j : Fin L, (1 / 2 : ℝ) ^ (j.val + 2) := sum_le_sum fun j _ =>
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_two_pow_self (n := j.val + 1))
      _ = (1 / 4 : ℝ) * ∑ m ∈ range L, (1 / 2 : ℝ) ^ m := by
          rw [Fin.sum_univ_eq_sum_range (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 2)) L, mul_sum]
          exact sum_congr rfl fun m _ => by
            rw [pow_add]
            ring
      _ ≤ 1 / 2 := by linarith [sum_geometric_two_le L]
  have hprod_ge : (1 / 2 : ℝ) ≤ ∏ j : Fin L, (1 - (1 / 2 : ℝ) ^ (2 ^ (j.val + 1))) :=
    (by linarith : (1 / 2 : ℝ) ≤ 1 - ∑ j : Fin L, (1 / 2 : ℝ) ^ (2 ^ (j.val + 1))).trans <|
      one_sub_sum_le_prod_one_sub (R := ℝ) Finset.univ
        (fun j : Fin L => (1 / 2 : ℝ) ^ (2 ^ (j.val + 1)))
        (fun _ _ => by positivity) (fun _ _ => pow_le_one₀ (by norm_num) (by norm_num))
  calc ∑ a ∈ multiIdx L d, ∏ j : Fin L, ((1 / 2 : ℝ) ^ (2 ^ (j.val + 1))) ^ (a j).val
      ≤ ∏ j : Fin L, ∑ k : Fin (d + 1), ((1 / 2 : ℝ) ^ (2 ^ (j.val + 1))) ^ k.val := by
        rw [Fintype.prod_sum]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ ≤ ∏ j : Fin L, (1 - (1 / 2 : ℝ) ^ (2 ^ (j.val + 1)))⁻¹ :=
        prod_le_prod₀ (fun _ _ => by positivity) fun j _ => hgeom j
    _ = (∏ j : Fin L, (1 - (1 / 2 : ℝ) ^ (2 ^ (j.val + 1))))⁻¹ := by rw [Finset.prod_inv_distrib]
    _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hprod_ge
    _ = 2 := by norm_num

/-- **Degree bound on `t^a`-coefficients of a multilinear scale expansion**:
if each `Δ_0 i` has degree `≤ D_0` and each `Δ_j i` has degree `≤ D j`, then the coefficient of
`t^a` in `∏_{i ∈ S} (Δ_0 i + ∑_j t_j Δ_j i)` has total degree at most
`#S * D_0 + ∑_j (a j) * D j`. -/
private theorem totalDegree_coeff_prod_scale_le {n L : ℕ}
    (Δ₀ : Fin n → MvPolynomial (Fin n) ℝ) (Δ : Fin L → Fin n → MvPolynomial (Fin n) ℝ)
    (D₀ : ℕ) (D : Fin L → ℕ)
    (hD₀ : ∀ i, (Δ₀ i).totalDegree ≤ D₀) (hD : ∀ j i, (Δ j i).totalDegree ≤ D j) :
    ∀ (S : Finset (Fin n)) (a : Fin L →₀ ℕ),
      ((∏ i ∈ S, (MvPolynomial.C (Δ₀ i) +
          ∑ j : Fin L, MvPolynomial.X j * MvPolynomial.C (Δ j i))).coeff a).totalDegree ≤
        #S * D₀ + a.sum (fun j k => k * D j) := by
  classical
  intro S
  induction S using Finset.induction with
  | empty =>
    intro a
    simp only [prod_empty, MvPolynomial.coeff_one, card_empty, zero_mul, zero_add]
    split_ifs <;> simp
  | @insert i₀ S hi₀ ih =>
    intro a
    rw [prod_insert hi₀, card_insert_of_notMem hi₀, add_mul, AddMonoidAlgebra.coeff_add,
      add_apply, sum_mul, MvPolynomial.coeff_sum]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.coeff_C_mul]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have := hD₀ i₀
      have := ih a
      rw [Nat.add_mul, one_mul]
      omega
    · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
      rw [mul_assoc, MvPolynomial.coeff_X_mul']
      split_ifs with hj
      · rw [MvPolynomial.coeff_C_mul]
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have hsum_sub : (a - Finsupp.single j 1).sum (fun l k => k * D l) + D j =
            a.sum (fun l k => k * D l) := by
          have hle : Finsupp.single j 1 ≤ a :=
            Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj))
          conv_rhs => rw [← tsub_add_cancel_of_le hle,
            Finsupp.sum_add_index (fun _ _ => zero_mul _) (fun _ _ _ _ => add_mul _ _ _)]
          simp
        have := hD j i₀
        have := ih (a - Finsupp.single j 1)
        rw [Nat.add_mul, one_mul]
        omega
      · simp

/-- Univariate dyadic sign-approximating step `S_r(z_i)` at scaled coordinate `(3 / 5) * X_i`. -/
private noncomputable def robustSignStep (n r : ℕ) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  Polynomial.aeval (MvPolynomial.C (3 / 5 : ℝ) * MvPolynomial.X i) (majSignPoly (144 * 2 ^ r))

/-- Dyadic telescoping increment `S_{r + 1}(z_i) - S_r(z_i)`. -/
private noncomputable def robustSignDelta (n r : ℕ) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  robustSignStep n (r + 1) i - robustSignStep n r i

/-- Sherstov scale-generating polynomial `q(Δ_0(z) + ∑_j t_j Δ_j(z))`. -/
private noncomputable def scaleGenPoly {n : ℕ} (d L : ℕ) (p : BitString n → ℝ) :
    MvPolynomial (Fin L) (MvPolynomial (Fin n) ℝ) :=
  MvPolynomial.aeval
    (fun i : Fin n => MvPolynomial.C (robustSignStep n 0 i) +
      ∑ j : Fin L, MvPolynomial.X j * MvPolynomial.C (robustSignDelta n j.val i))
    (multilinearSignPoly d p)

private theorem totalDegree_robustSignStep_le (n r : ℕ) (i : Fin n) :
    (robustSignStep n r i).totalDegree ≤ 289 * 2 ^ r := by
  have h1 : (MvPolynomial.C (3 / 5 : ℝ) * MvPolynomial.X i).totalDegree ≤ 1 := by total_degree
  have h2 := (totalDegree_aeval_mvPolynomial_le (majSignPoly (144 * 2 ^ r)) _).trans
    (Nat.mul_le_mul (natDegree_majSignPoly_le _) h1)
  have := Nat.one_le_pow r 2 (by omega)
  exact h2.trans (by omega)

/-- Pointwise accuracy and telescoping-increment bounds for `robustSignStep` under noise
`|e i| ≤ 2 / 3`. -/
private theorem robustSignStep_eval_bounds {n : ℕ} (x : BitString n) {e : Fin n → ℝ}
    (he : ∀ i, |e i| ≤ 2 / 3) (r : ℕ) (i : Fin n) :
    let y : Fin n → ℝ := fun j => signVal (x j) + e j
    |MvPolynomial.eval y (robustSignStep n r i)| ≤ 1 ∧
      |MvPolynomial.eval y (robustSignStep n r i) - signVal (x i)| ≤ ((1 / 2 : ℝ) ^ 8) ^ (2 ^ r) ∧
      |MvPolynomial.eval y (robustSignDelta n r i)| ≤
        2 * ((1 / 2 : ℝ) ^ 4) ^ (2 ^ (r + 1)) := by
  intro y
  let z : ℝ := (3 / 5 : ℝ) * y i
  have hz_le1 : |z| ≤ 1 := by
    rw [show z = (3 / 5 : ℝ) * y i from rfl, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]
    linarith [abs_add_le (signVal (x i)) (e i), abs_signVal (x i), he i]
  have hsz_ge : (1 / 5 : ℝ) ≤ signVal (x i) * z := by
    have habs : |signVal (x i) * e i| ≤ 2 / 3 := by
      rw [abs_mul, abs_signVal, one_mul]
      exact he i
    have hprod : signVal (x i) * z = (3 / 5 : ℝ) * (1 + signVal (x i) * e i) := by
      dsimp only [z, y]
      rw [← mul_assoc, mul_comm (signVal (x i)), mul_assoc, mul_add, signVal_mul_self]
    linarith [(abs_le.mp habs).1]
  have hS_eval (m : ℕ) :
      MvPolynomial.eval y (robustSignStep n m i) = (majSignPoly (144 * 2 ^ m)).eval z := by
    simp only [robustSignStep, z, Polynomial.aeval_def, Polynomial.eval_eq_sum_range,
      Polynomial.eval₂_eq_sum_range]
    simp
  have hS_err (m : ℕ) :
      |MvPolynomial.eval y (robustSignStep n m i) - signVal (x i)| ≤
        ((1 / 2 : ℝ) ^ 8) ^ (2 ^ m) := by
    rw [hS_eval]
    have hs : signVal (x i) = 1 ∨ signVal (x i) = -1 := by cases x i <;> simp [signVal]
    refine (abs_eval_majSignPoly_sub_sign_le (144 * 2 ^ m) hs hz_le1 (by norm_num) hsz_ge).trans ?_
    rw [show 144 * 2 ^ m = 18 * (8 * 2 ^ m) by ring, ← pow_mul]
    exact one_sub_inv_five_sq_pow_le _
  refine ⟨(hS_eval r).symm ▸ abs_eval_majSignPoly_le_one _ hz_le1, hS_err r, ?_⟩
  rw [robustSignDelta, map_sub]
  have hpow_eq : ((1 / 2 : ℝ) ^ 8) ^ (2 ^ r) = ((1 / 2 : ℝ) ^ 4) ^ (2 ^ (r + 1)) := by
    rw [← pow_mul, ← pow_mul, pow_succ]
    congr 1
    ring
  have hpow_le : ((1 / 2 : ℝ) ^ 8) ^ (2 ^ (r + 1)) ≤ ((1 / 2 : ℝ) ^ 8) ^ (2 ^ r) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num)
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  linarith [abs_sub_le (MvPolynomial.eval y (robustSignStep n (r + 1) i)) (signVal (x i))
      (MvPolynomial.eval y (robustSignStep n r i)),
    abs_sub_comm (signVal (x i)) (MvPolynomial.eval y (robustSignStep n r i)),
    hS_err (r + 1), hS_err r]

/-- Degree bounds for the Sherstov scale-generating polynomial `scaleGenPoly d L p` and its
weighted-degree-`K` truncation `∑ a ∈ keepIdx L d K, (scaleGenPoly d L p).coeff (toExp a)`. -/
private theorem totalDegree_scaleGen_and_trunc {n d L K : ℕ} (p : BitString n → ℝ) :
    (scaleGenPoly d L p).totalDegree ≤ d ∧
      (∑ a ∈ keepIdx L d K, (scaleGenPoly d L p).coeff (toExp a)).totalDegree ≤ 289 * (d + K) := by
  classical
  have hΔ₀_deg (i : Fin n) : (robustSignStep n 0 i).totalDegree ≤ 289 := by
    simpa using totalDegree_robustSignStep_le n 0 i
  have hΔ_deg (j : Fin L) (i : Fin n) :
      (robustSignDelta n j.val i).totalDegree ≤ 289 * 2 ^ (j.val + 1) :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (totalDegree_robustSignStep_le n (j.val + 1) i)
      ((totalDegree_robustSignStep_le n j.val i).trans
        (Nat.mul_le_mul_left 289 (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))))
  constructor
  · exact (Cslib.Tactic.TotalDegree.totalDegree_aeval_le_mul (k := 1) (fun _ => by total_degree)
      _).trans (by simpa only [mul_one] using totalDegree_multilinearSignPoly_le d p)
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
    have hF_coeff :
        ((scaleGenPoly d L p).coeff (toExp a)).totalDegree ≤
          d * 289 + (toExp a).sum (fun j m => m * (289 * 2 ^ (j.val + 1))) := by
      simp only [scaleGenPoly, multilinearSignPoly, map_sum, map_mul, MvPolynomial.aeval_C,
        map_prod, MvPolynomial.aeval_X, MvPolynomial.coeff_sum]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun S hS => ?_)
      rw [IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin n) ℝ),
        MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul]
      refine (MvPolynomial.totalDegree_C_mul_le _ _).trans ?_
      exact (totalDegree_coeff_prod_scale_le (robustSignStep n 0) (fun j => robustSignDelta n j.val)
        289 (fun j => 289 * 2 ^ (j.val + 1)) hΔ₀_deg hΔ_deg S (toExp a)).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right 289 (mem_filter.mp hS).2) _)
    have hsum_eq : (toExp a).sum (fun j m => m * (289 * 2 ^ (j.val + 1))) =
        289 * ∑ j : Fin L, (a j).val * 2 ^ (j.val + 1) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp), mul_sum]
      exact sum_congr rfl fun j _ => by
        rw [toExp_apply]
        ring
    have haK := (mem_filter.mp ha).2
    rw [hsum_eq] at hF_coeff
    nlinarith

/-- Box bound and dropped-tail bound for the specialized scale polynomial `Fy` in Sherstov's
robust polynomial theorem. -/
private theorem abs_sum_drop_scalePoly_le {d k : ℕ}
    {Fy : MvPolynomial (Fin (d + k + 10)) ℝ} (hFy_deg : Fy.totalDegree ≤ d)
    (hFy_bd : ∀ t : Fin (d + k + 10) → ℝ,
      (∀ j, |t j| ≤ (2 : ℝ) ^ (2 * 2 ^ (j.val + 1))) → |MvPolynomial.eval t Fy| ≤ (2 : ℝ) ^ d) :
    |∑ a ∈ dropIdx (d + k + 10) d (8 * d + 2 * k + 24), Fy.coeff (toExp a)| ≤
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
  let L := d + k + 10
  let K := 8 * d + 2 * k + 24
  let R : Fin L → ℝ := fun j => (2 : ℝ) ^ (2 * 2 ^ (j.val + 1))
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm (a : Fin L → Fin (d + 1)) (ha : a ∈ dropIdx L d K) :
      |Fy.coeff (toExp a)| ≤
        ((2 : ℝ) ^ d * (2 : ℝ) ^ (L + d) * (6 : ℝ) ^ d * (1 / 2 : ℝ) ^ K) *
          ∏ j : Fin L, ((1 / 2 : ℝ) ^ (2 ^ (j.val + 1))) ^ (a j).val := by
    set W := ∑ j : Fin L, (a j).val * 2 ^ (j.val + 1)
    have hbox := abs_coeff_le_of_abs_eval_le_on_box Fy hFy_deg (fun _ => by positivity)
      (by positivity) hFy_bd (toExp a)
    have hRprod : ∏ j : Fin L, R j ^ (toExp a j) = (2 : ℝ) ^ (2 * W) := by
      simp only [R, toExp_apply, ← pow_mul, Finset.prod_pow_eq_pow_sum, W, mul_sum]
      congr 1
      exact sum_congr rfl fun j _ => by ring
    have hWprod : ∏ j : Fin L, ((1 / 2 : ℝ) ^ (2 ^ (j.val + 1))) ^ (a j).val =
        ((2 : ℝ) ^ W)⁻¹ := by
      simp only [← pow_mul, one_div, inv_pow, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum,
        W]
      congr 2
      exact sum_congr rfl fun j _ => mul_comm _ _
    have h2K : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ W :=
      pow_le_pow_right₀ (by norm_num) (Nat.lt_of_not_ge (mem_filter.mp ha).2).le
    rw [hRprod] at hbox
    rw [hWprod, one_div, inv_pow, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
    have hle : (2 : ℝ) ^ K * (2 : ℝ) ^ W ≤ (2 : ℝ) ^ (2 * W) := by
      rw [Nat.two_mul W, pow_add (2 : ℝ) W W]
      exact mul_le_mul_of_nonneg_right h2K (by positivity)
    refine ((le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * W))).mpr hbox).trans ?_
    gcongr
  have h6 : (6 : ℝ) ^ d ≤ (2 : ℝ) ^ (3 * d) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) d
  calc ∑ a ∈ dropIdx L d K, |Fy.coeff (toExp a)|
      ≤ ((2 : ℝ) ^ d * (2 : ℝ) ^ (L + d) * (6 : ℝ) ^ d * (1 / 2 : ℝ) ^ K) * 2 :=
        ((sum_le_sum hterm).trans_eq (mul_sum ..).symm).trans <|
          mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun _ _ _ => by positivity).trans (sum_weighted_dyadic_pow_le_two L d)) (by positivity)
    _ ≤ ((2 : ℝ) ^ d * (2 : ℝ) ^ (L + d) * (2 : ℝ) ^ (3 * d) * (1 / 2 : ℝ) ^ K) * 2 := by
        gcongr
    _ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
        have hnum : (2 : ℝ) ^ d * (2 : ℝ) ^ (L + d) * (2 : ℝ) ^ (3 * d) * 2 =
            (2 : ℝ) ^ (6 * d + k + 11) := by
          rw [← pow_add, ← pow_add, ← pow_succ]
          congr 1
          dsimp only [L]
          omega
        rw [mul_right_comm, hnum,
          show K = (6 * d + k + 11) + (2 * d + k + 13) from by omega, two_pow_mul_half_pow_add]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := pow_succ' _ _

/-- Box bound for the specialized scale polynomial `Fy` on `∏ j, [-2^(2*2^(j+1)), 2^(2*2^(j+1))]`.
-/
private theorem abs_eval_scalePoly_le_two_pow {n d L : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) (hbd : ∀ x : BitString n, |p x| ≤ 1)
    (x : BitString n) {e : Fin n → ℝ} (he : ∀ i, |e i| ≤ 2 / 3) (t : Fin L → ℝ)
    (ht : ∀ j, |t j| ≤ (2 : ℝ) ^ (2 * 2 ^ (j.val + 1))) :
    let y : Fin n → ℝ := fun i => signVal (x i) + e i
    |MvPolynomial.eval (fun i => MvPolynomial.eval y (robustSignStep n 0 i) +
        ∑ j : Fin L, t j * MvPolynomial.eval y (robustSignDelta n j.val i))
        (multilinearSignPoly d p)| ≤ (2 : ℝ) ^ d := by
  intro y
  refine abs_eval_multilinearSignPoly_le_two_pow hp hbd fun i => ?_
  have htail : |∑ j : Fin L, t j * MvPolynomial.eval y (robustSignDelta n j.val i)| ≤ 1 / 4 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm (j : Fin L) :
        |t j * MvPolynomial.eval y (robustSignDelta n j.val i)| ≤
          (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ j.val := by
      have hexp : j.val + 4 ≤ 2 * 2 ^ (j.val + 1) := by
        have := Nat.lt_two_pow_self (n := j.val + 1)
        omega
      calc |t j * MvPolynomial.eval y (robustSignDelta n j.val i)|
          ≤ (2 : ℝ) ^ (2 * 2 ^ (j.val + 1)) * (2 * ((1 / 2 : ℝ) ^ 4) ^ (2 ^ (j.val + 1))) := by
            rw [abs_mul]
            exact mul_le_mul (ht j) (robustSignStep_eval_bounds x he j.val i).2.2
              (abs_nonneg _) (by positivity)
        _ = 2 * (1 / 2 : ℝ) ^ (2 * 2 ^ (j.val + 1)) := by
            rw [← pow_mul, show 4 * 2 ^ (j.val + 1) = 2 * 2 ^ (j.val + 1) + 2 * 2 ^ (j.val + 1) by
                ring,
              mul_left_comm, two_pow_mul_half_pow_add]
        _ ≤ 2 * (1 / 2 : ℝ) ^ (j.val + 4) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp)
              (by norm_num)
        _ = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ j.val := by
            rw [pow_add]
            ring
    calc ∑ j : Fin L, |t j * MvPolynomial.eval y (robustSignDelta n j.val i)|
        ≤ (1 / 8 : ℝ) * ∑ m ∈ range L, (1 / 2 : ℝ) ^ m := by
          rw [← Fin.sum_univ_eq_sum_range (fun m : ℕ => (1 / 2 : ℝ) ^ m) L, mul_sum]
          exact sum_le_sum fun j _ => hterm j
      _ ≤ 1 / 4 := by linarith [sum_geometric_two_le L]
  exact (abs_add_le _ _).trans <| by
    linarith [(robustSignStep_eval_bounds x he 0 i).1, htail]

/-- Splitting `eval 1 Fy` into kept and dropped weighted-degree monomials. -/
private theorem eval_one_eq_keep_add_drop {L d K : ℕ} (Fy : MvPolynomial (Fin L) ℝ)
    (hFy_deg : Fy.totalDegree ≤ d) :
    MvPolynomial.eval (fun _ : Fin L => (1 : ℝ)) Fy =
      (∑ a ∈ keepIdx L d K, Fy.coeff (toExp a)) + ∑ a ∈ dropIdx L d K, Fy.coeff (toExp a) := by
  classical
  have hinj : Set.InjOn (toExp (L := L) (d := d)) (multiIdx L d) := fun a _ b _ h =>
    funext fun j => Fin.ext (DFunLike.congr_fun h j)
  have hsub : Fy.support ⊆ (multiIdx L d).image toExp := fun s hs => by
    have hsd : ∑ j : Fin L, s j ≤ d := by
      simpa [Finsupp.sum_fintype] using (MvPolynomial.le_totalDegree hs).trans hFy_deg
    have hsj (j : Fin L) : s j < d + 1 :=
      Nat.lt_succ_of_le ((single_le_sum (f := fun l : Fin L => s l) (fun _ _ => Nat.zero_le _)
        (mem_univ j)).trans hsd)
    exact mem_image.mpr ⟨fun j => ⟨s j, hsj j⟩, mem_filter.mpr ⟨mem_univ _, hsd⟩,
      Finsupp.ext fun _ => rfl⟩
  dsimp only [keepIdx, dropIdx]
  rw [Finset.sum_filter_add_sum_filter_not (multiIdx L d)
    (fun a => ∑ j : Fin L, (a j).val * 2 ^ (j.val + 1) ≤ K),
    Fy.as_sum, map_sum, Finset.sum_subset hsub]
  · rw [Finset.sum_image hinj]
    exact sum_congr rfl fun _ _ => by simp [MvPolynomial.eval_monomial]
  · intro s _ hs
    simp [MvPolynomial.notMem_support_iff.mp hs]

/-- **Sherstov's Robust Polynomial Theorem (`±1`-coordinate form)** [Sherstov2013]:
for any `p ∈ lowDegree ℝ (Fin n) d` bounded by `1` on `{0, 1}^n` and any `k : ℕ`, there exists
`P : MvPolynomial (Fin n) ℝ` of total degree `≤ 289 * (9 * d + 2 * k + 24)` such that for every
`x : BitString n` and every noise vector `e : Fin n → ℝ` with `∀ i, |e i| ≤ 2 / 3`,
`|MvPolynomial.eval (fun i => signVal (x i) + e i) P - p x| ≤ (1 / 2) ^ k`. -/
theorem exists_robust_mvPolynomial_sign {n d : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) (hbd : ∀ x : BitString n, |p x| ≤ 1) (k : ℕ) :
    ∃ P : MvPolynomial (Fin n) ℝ,
      P.totalDegree ≤ 289 * (9 * d + 2 * k + 24) ∧
      ∀ (x : BitString n) (e : Fin n → ℝ), (∀ i, |e i| ≤ 2 / 3) →
        |MvPolynomial.eval (fun i => signVal (x i) + e i) P - p x| ≤ (1 / 2 : ℝ) ^ k := by
  classical
  let L : ℕ := d + k + 10
  let K : ℕ := 8 * d + 2 * k + 24
  let P : MvPolynomial (Fin n) ℝ := ∑ a ∈ keepIdx L d K, (scaleGenPoly d L p).coeff (toExp a)
  obtain ⟨hFdeg, hPdeg⟩ := totalDegree_scaleGen_and_trunc (L := L) (K := K) (d := d) p
  refine ⟨P, hPdeg.trans (show 289 * (d + K) ≤ 289 * (9 * d + 2 * k + 24) from by omega),
    fun x e he => ?_⟩
  let y : Fin n → ℝ := fun i => signVal (x i) + e i
  let Fy : MvPolynomial (Fin L) ℝ := MvPolynomial.map (MvPolynomial.eval y) (scaleGenPoly d L p)
  have hFy_deg : Fy.totalDegree ≤ d := (MvPolynomial.totalDegree_map_le _ _).trans hFdeg
  have hFy_eval (t : Fin L → ℝ) :
      MvPolynomial.eval t Fy =
        MvPolynomial.eval (fun i => MvPolynomial.eval y (robustSignStep n 0 i) +
            ∑ j : Fin L, t j * MvPolynomial.eval y (robustSignDelta n j.val i))
          (multilinearSignPoly d p) := by
    simp only [Fy, scaleGenPoly, multilinearSignPoly, map_sum, map_mul, map_prod,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.map_C, MvPolynomial.map_X,
      MvPolynomial.eval_C, MvPolynomial.eval_X, map_add,
      IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin n) ℝ), MvPolynomial.algebraMap_eq]
  have hFy_one : MvPolynomial.eval (fun _ : Fin L => (1 : ℝ)) Fy =
      MvPolynomial.eval (fun i => MvPolynomial.eval y (robustSignStep n L i))
        (multilinearSignPoly d p) := by
    rw [hFy_eval]
    refine congrArg (fun v => MvPolynomial.eval v _) (funext fun i => ?_)
    simp only [one_mul, robustSignDelta, map_sub]
    rw [Fin.sum_univ_eq_sum_range (fun m : ℕ =>
      MvPolynomial.eval y (robustSignStep n (m + 1) i) -
        MvPolynomial.eval y (robustSignStep n m i)) L,
      Finset.sum_range_sub (fun m => MvPolynomial.eval y (robustSignStep n m i)) L]
    ring
  have hFy_sum : MvPolynomial.eval (fun _ : Fin L => (1 : ℝ)) Fy =
      MvPolynomial.eval y P + ∑ a ∈ dropIdx L d K, Fy.coeff (toExp a) := by
    simpa only [P, Fy, map_sum, MvPolynomial.coeff_map] using
      eval_one_eq_keep_add_drop (K := K) Fy hFy_deg
  have herr1 : |MvPolynomial.eval (fun i => MvPolynomial.eval y (robustSignStep n L i))
      (multilinearSignPoly d p) - p x| ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    have hα_le : ((1 / 2 : ℝ) ^ 8) ^ (2 ^ L) ≤ 1 / 8 :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.one_le_pow L 2 (by omega))).trans
        (by norm_num)
    refine (abs_eval_multilinearSignPoly_sub_le hp hbd (by positivity) hα_le
      fun i => (robustSignStep_eval_bounds x he L i).2.1).trans ?_
    have hL : (2 + 3 * d) + (k + 1) ≤ 8 * 2 ^ L := by
      have := Nat.lt_two_pow_self (n := L)
      omega
    calc 4 * (8 : ℝ) ^ d * ((1 / 2 : ℝ) ^ 8) ^ (2 ^ L)
        ≤ (2 : ℝ) ^ (2 + 3 * d) * (1 / 2 : ℝ) ^ ((2 + 3 * d) + (k + 1)) := by
          rw [show 4 * (8 : ℝ) ^ d = (2 : ℝ) ^ (2 + 3 * d) by norm_num [pow_add, pow_mul],
            ← pow_mul]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hL) (by positivity)
      _ = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by rw [two_pow_mul_half_pow_add, pow_succ']
  have herr2 : |∑ a ∈ dropIdx L d K, Fy.coeff (toExp a)| ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
    abs_sum_drop_scalePoly_le hFy_deg fun t ht =>
      hFy_eval t ▸ abs_eval_scalePoly_le_two_pow hp hbd x he t ht
  rw [show MvPolynomial.eval y P - p x =
      (MvPolynomial.eval (fun i => MvPolynomial.eval y (robustSignStep n L i))
          (multilinearSignPoly d p) - p x) -
        ∑ a ∈ dropIdx L d K, Fy.coeff (toExp a) by linarith [hFy_one, hFy_sum]]
  exact (abs_sub _ _).trans (by linarith)

/-- **Sherstov's Robust Polynomial Theorem (`{0, 1}`-cube form)** [Sherstov2013]:
for any `p ∈ lowDegree ℝ (Fin n) d` bounded by `1` on `{0, 1}^n` and any `k : ℕ`, there exists
`P : MvPolynomial (Fin n) ℝ` of total degree `≤ 289 * (9 * d + 2 * k + 24)` such that for every
`x : BitString n` and every noise vector `e : Fin n → ℝ` with `∀ i, |e i| ≤ 1 / 3`,
`|MvPolynomial.eval (fun i => bitVal ℝ (x i) + e i) P - p x| ≤ (1 / 2) ^ k`. -/
theorem exists_robust_mvPolynomial {n d : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) (hbd : ∀ x : BitString n, |p x| ≤ 1) (k : ℕ) :
    ∃ P : MvPolynomial (Fin n) ℝ,
      P.totalDegree ≤ 289 * (9 * d + 2 * k + 24) ∧
      ∀ (x : BitString n) (e : Fin n → ℝ), (∀ i, |e i| ≤ 1 / 3) →
        |MvPolynomial.eval (fun i => bitVal ℝ (x i) + e i) P - p x| ≤ (1 / 2 : ℝ) ^ k := by
  obtain ⟨Q, hQdeg, hQerr⟩ := exists_robust_mvPolynomial_sign hp hbd k
  refine ⟨MvPolynomial.aeval (fun i : Fin n => 1 - MvPolynomial.C (2 : ℝ) * MvPolynomial.X i) Q,
    (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le (fun _ => by total_degree) Q).trans hQdeg,
    fun x e he => ?_⟩
  rw [MvPolynomial.eval_aeval]
  have hfun : (fun i : Fin n => MvPolynomial.eval (fun j => bitVal ℝ (x j) + e j)
      (1 - MvPolynomial.C (2 : ℝ) * MvPolynomial.X i)) = fun i => signVal (x i) + (-2 * e i) :=
    funext fun i => by
      simp only [map_sub, map_one, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        signVal_eq_one_sub_two_mul_bitVal]
      ring
  rw [hfun]
  refine hQerr x (fun i => -2 * e i) fun i => ?_
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [he i]

/-- Arbitrary positive error `ε > 0` form of Sherstov's Robust Polynomial Theorem [Sherstov2013]. -/
theorem exists_robust_mvPolynomial_eps {n d : ℕ} {p : BitString n → ℝ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) (hbd : ∀ x : BitString n, |p x| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin n) ℝ,
      P.totalDegree ≤ 289 * (9 * d + 2 * Nat.clog 2 ⌈ε⁻¹⌉₊ + 24) ∧
      ∀ (x : BitString n) (e : Fin n → ℝ), (∀ i, |e i| ≤ 1 / 3) →
        |MvPolynomial.eval (fun i => bitVal ℝ (x i) + e i) P - p x| ≤ ε := by
  obtain ⟨P, hdeg, herr⟩ := exists_robust_mvPolynomial hp hbd (Nat.clog 2 ⌈ε⁻¹⌉₊)
  refine ⟨P, hdeg, fun x e he => (herr x e he).trans ?_⟩
  rw [one_div, inv_pow]
  exact (inv_le_comm₀ (by positivity) hε).mpr
    ((Nat.le_ceil ε⁻¹).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) ⌈ε⁻¹⌉₊))

end Cslib.BitString

/-! ### Section 5: Applications to Canonical `Cslib.QueryComplexity.approxDegree` -/

namespace Cslib.QueryComplexity

open Finset BitString Polynomial
open scoped BigOperators NNReal

/-- Evaluating a polynomial `P : MvPolynomial (Fin m) ℝ` of total degree `≤ D` at `m` functions
`q_j ∈ lowDegree ℝ (Fin n) d_g` produces a function in `lowDegree ℝ (Fin n) (D * d_g)`. -/
private theorem eval_mvPoly_mem_lowDegree {m n D d_g : ℕ}
    (P : MvPolynomial (Fin m) ℝ) (hP : P.totalDegree ≤ D)
    (q : Fin m → BitString n → ℝ) (hq : ∀ j, q j ∈ lowDegree ℝ (Fin n) d_g) :
    (fun x : BitString n => MvPolynomial.eval (fun j => q j x) P) ∈
      lowDegree ℝ (Fin n) (D * d_g) := by
  classical
  have hrew : (fun x : BitString n => MvPolynomial.eval (fun j => q j x) P) =
      ∑ s ∈ P.support, P.coeff s • ∏ j ∈ s.support, (q j) ^ s j := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_apply, Pi.pow_apply]
    conv_lhs => rw [P.as_sum, map_sum]
    exact sum_congr rfl fun s _ => by rw [MvPolynomial.eval_monomial, Finsupp.prod]
  rw [hrew]
  refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
  have hprod_mem :
      ∏ j ∈ s.support, (q j) ^ s j ∈ lowDegree ℝ (Fin n) ((∑ j ∈ s.support, s j) * d_g) := by
    induction s.support using Finset.induction with
    | empty => simpa using one_mem_lowDegree (R := ℝ) (ι := Fin n) 0
    | @insert j t hj ih =>
      rw [prod_insert hj, sum_insert hj, add_mul]
      exact mul_mem_lowDegree (pow_mem_lowDegree (hq j) (s j)) ih
  exact lowDegree_mono (Nat.mul_le_mul_right d_g ((MvPolynomial.le_totalDegree hs).trans hP))
    hprod_mem

/-- **Univariate polynomial error reduction for `approxDegree`**:
boosting constant error `1 / 3` to `2 ^ (-k)` increases degree by at most `36 * k + 1`, with the
approximating polynomial taking values in `[0, 1]` everywhere on the cube. -/
private theorem exists_mem_lowDegree_zero_one_pow_half {n : ℕ} (f : BooleanFunction n) (k : ℕ) :
    ∃ p ∈ lowDegree ℝ (Fin n) ((36 * k + 1) * approxDegree (1 / 3) f),
      (∀ x, 0 ≤ p x ∧ p x ≤ 1) ∧
      ∀ x, |p x - bitVal ℝ (f x)| ≤ (1 / 2 : ℝ) ^ k := by
  obtain ⟨q, hq_deg, hq_err⟩ := exists_mem_lowDegree_approxDegree (ε := 1 / 3) (f := f)
  let m : ℕ := 18 * k
  let R : ℝ[X] := C (1 / 2 : ℝ) * (1 + (majSignPoly m).comp (C (3 / 5 : ℝ) * (C 2 * X - 1)))
  have hR_deg : R.natDegree ≤ 36 * k + 1 := by
    have _ := natDegree_majSignPoly_le m
    dsimp only [R, m]
    nat_degree
  have hlin_bd (x : BitString n) :
      let z := (3 / 5 : ℝ) * (2 * q x - 1)
      let s := 2 * bitVal ℝ (f x) - 1
      (s = 1 ∨ s = -1) ∧ |z| ≤ 1 ∧ (1 / 5 : ℝ) ≤ s * z := by
    have hqe := abs_le.mp (by simpa using hq_err x : |q x - bitVal ℝ (f x)| ≤ 1 / 3)
    cases hf : f x <;> simp only [hf, bitVal_false, bitVal_true] at hqe ⊢ <;>
      exact ⟨by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩
  have hR_eval (x : BitString n) :
      R.eval (q x) = (1 / 2 : ℝ) * (1 + (majSignPoly m).eval ((3 / 5 : ℝ) * (2 * q x - 1))) := by
    simp only [R, eval_mul, eval_C, eval_add, eval_one, eval_comp, eval_sub, eval_X]
  refine ⟨fun x => R.eval (q x), polynomial_eval_mem_lowDegree hq_deg hR_deg, fun x => ?_,
    fun x => ?_⟩
  · have hS1 := abs_le.mp (abs_eval_majSignPoly_le_one m (hlin_bd x).2.1)
    exact ⟨by linarith [hR_eval x], by linarith [hR_eval x]⟩
  · obtain ⟨hs, hz1, hsz⟩ := hlin_bd x
    have hSerr := (abs_eval_majSignPoly_sub_sign_le m hs hz1 (by norm_num) hsz).trans
      (one_sub_inv_five_sq_pow_le k)
    have hp_eq : R.eval (q x) - bitVal ℝ (f x) =
        (1 / 2 : ℝ) * ((majSignPoly m).eval ((3 / 5 : ℝ) * (2 * q x - 1)) -
          (2 * bitVal ℝ (f x) - 1)) := by
      rw [hR_eval]
      ring
    rw [hp_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]

/-- Error reduction for canonical `QueryComplexity.approxDegree`:
`approxDegree (2 ^ (-k)) f ≤ (36 * k + 1) * approxDegree (1 / 3) f`. -/
theorem approxDegree_pow_half_le {n : ℕ} (f : BooleanFunction n) (k : ℕ) :
    approxDegree ⟨(1 / 2 : ℝ) ^ k, by positivity⟩ f ≤ (36 * k + 1) * approxDegree (1 / 3) f := by
  obtain ⟨p, hp_deg, _, hp_err⟩ := exists_mem_lowDegree_zero_one_pow_half f k
  exact approxDegree_le_of_mem_lowDegree hp_deg hp_err

private theorem approxDegree_comp_of_robust {m n D d_g : ℕ} (ε : ℝ≥0) (ε_in ε_out : ℝ)
    {f : BooleanFunction m} (g : Fin m → BooleanFunction n)
    (hg : ∀ j, approxDegree (1 / 3) (g j) ≤ d_g)
    (pf : BitString m → ℝ) (P : MvPolynomial (Fin m) ℝ) (hP_deg : P.totalDegree ≤ D)
    (hP_err : ∀ u : BitString m, ∀ e : Fin m → ℝ, (∀ j, |e j| ≤ 1 / 3) →
      |MvPolynomial.eval (fun j => bitVal ℝ (u j) + e j) P - pf u| ≤ ε_in)
    (hpf_err : ∀ u : BitString m, |pf u - bitVal ℝ (f u)| ≤ ε_out)
    (hsum : ε_in + ε_out ≤ (ε : ℝ)) :
    approxDegree ε (fun x : BitString n => f fun j => g j x) ≤ D * d_g := by
  have hq_ex (j : Fin m) : ∃ q ∈ lowDegree ℝ (Fin n) d_g,
      ∀ x : BitString n, |q x - bitVal ℝ (g j x)| ≤ 1 / 3 := by
    obtain ⟨q, hdeg, herr⟩ := exists_mem_lowDegree_approxDegree (ε := 1 / 3) (f := g j)
    exact ⟨q, lowDegree_mono (hg j) hdeg, fun x => by simpa using herr x⟩
  choose q hq_deg hq_err using hq_ex
  refine approxDegree_le_of_mem_lowDegree (eval_mvPoly_mem_lowDegree P hP_deg q hq_deg) fun x => ?_
  let u : BitString m := fun j => g j x
  let e : Fin m → ℝ := fun j => q j x - bitVal ℝ (g j x)
  have hq_eq : (fun j => q j x) = fun j => bitVal ℝ (u j) + e j := funext fun j => by
    dsimp only [u, e]
    ring
  rw [hq_eq]
  exact (abs_sub_le _ (pf u) _).trans <|
    (add_le_add (hP_err u e fun j => hq_err j x) (hpf_err u)).trans hsum

/-- **Sherstov's Log-Free Approximate-Degree Composition Theorem (`1 / 3` error)** [Sherstov2013]:
for any outer function `f : BooleanFunction m` and inner functions `g : Fin m → BooleanFunction n`
with `∀ j, approxDegree (1 / 3) (g j) ≤ d_g`,
`approxDegree (1 / 3) (f ∘ g) ≤ 289 * (9 * (109 * approxDegree (1 / 3) f) + 30) * d_g`
(`O(approxDegree (1 / 3) f · d_g)` with zero logarithmic overhead). -/
theorem approxDegree_comp_le {m n d_g : ℕ} (f : BooleanFunction m)
    (g : Fin m → BooleanFunction n) (hg : ∀ j, approxDegree (1 / 3) (g j) ≤ d_g) :
    approxDegree (1 / 3) (fun x : BitString n => f fun j => g j x) ≤
      289 * (9 * (109 * approxDegree (1 / 3) f) + 30) * d_g := by
  obtain ⟨pf, hpf_deg, hpf_01, hpf_err⟩ := exists_mem_lowDegree_zero_one_pow_half f 3
  obtain ⟨P, hP_deg, hP_err⟩ := exists_robust_mvPolynomial hpf_deg
    (fun u => (abs_of_nonneg (hpf_01 u).1).trans_le (hpf_01 u).2) 3
  exact approxDegree_comp_of_robust (1 / 3) ((1 / 2 : ℝ) ^ 3) ((1 / 2 : ℝ) ^ 3)
    g hg pf P (by simpa using hP_deg) hP_err hpf_err (by norm_num)

/-- **Arbitrary-error `2 ^ (-k)` log-free composition theorem** [Sherstov2013]:
`approxDegree (2 ^ (-k)) (f ∘ g) ≤`
`289 * (9 * approxDegree (2 ^ (-(k + 1))) f + 2 * k + 28) * d_g`. -/
theorem approxDegree_comp_pow_half_le {m n d_g : ℕ} (f : BooleanFunction m)
    (g : Fin m → BooleanFunction n) (hg : ∀ j, approxDegree (1 / 3) (g j) ≤ d_g) (k : ℕ) :
    approxDegree ⟨(1 / 2 : ℝ) ^ k, by positivity⟩ (fun x : BitString n => f fun j => g j x) ≤
      289 * (9 * approxDegree ⟨(1 / 2 : ℝ) ^ (k + 1), by positivity⟩ f + 2 * k + 28) * d_g := by
  obtain ⟨pf, hpf_deg, hpf_err⟩ :=
    exists_mem_lowDegree_approxDegree (ε := ⟨(1 / 2 : ℝ) ^ (k + 1), by positivity⟩) (f := f)
  have hpf2_bd (u : BitString m) : |((1 / 2 : ℝ) • pf) u| ≤ 1 := by
    have hbit : |bitVal ℝ (f u)| ≤ 1 := by cases f u <;> norm_num [bitVal]
    have herr : |pf u - bitVal ℝ (f u)| ≤ 1 :=
      (hpf_err u).trans (pow_le_one₀ (by norm_num) (by norm_num))
    have hpf2 : |pf u| ≤ 2 := by
      simpa only [sub_add_cancel] using
        (abs_add_le (pf u - bitVal ℝ (f u)) (bitVal ℝ (f u))).trans (by linarith)
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  obtain ⟨P, hP_deg, hP_err⟩ :=
    exists_robust_mvPolynomial (Submodule.smul_mem _ (1 / 2 : ℝ) hpf_deg) hpf2_bd (k + 2)
  refine approxDegree_comp_of_robust ⟨(1 / 2 : ℝ) ^ k, by positivity⟩
    ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ (k + 1))
    g hg pf (MvPolynomial.C 2 * P) (by total_degree) (fun u e he => ?_) hpf_err ?_
  · have hrew : MvPolynomial.eval (fun j => bitVal ℝ (u j) + e j) (MvPolynomial.C 2 * P) - pf u =
        2 * (MvPolynomial.eval (fun j => bitVal ℝ (u j) + e j) P - ((1 / 2 : ℝ) • pf) u) := by
      simp only [map_mul, MvPolynomial.eval_C, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hP_err u e he, pow_succ' (1 / 2 : ℝ) (k + 1)]
  · change (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k
    linarith [pow_succ' (1 / 2 : ℝ) k]

/-- Negating every input bit preserves `approxDegree`. -/
private theorem approxDegree_comp_not {n : ℕ} (ε : ℝ≥0) (f : BooleanFunction n) :
    approxDegree ε (fun x => f fun i => !x i) = approxDegree ε f := by
  have key (g : BooleanFunction n) :
      approxDegree ε (fun x => g fun i => !x i) ≤ approxDegree ε g :=
    let ⟨_, hp, hpg⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := g)
    approxDegree_le_of_mem_lowDegree (comp_not_mem_lowDegree hp) fun x => hpg fun i => !x i
  exact le_antisymm (key f) (by simpa only [Bool.not_not] using key fun x => f fun i => !x i)

/-- Reindexing inputs via a function `φ : Fin n → Fin N` does not increase `approxDegree`. -/
private theorem approxDegree_comp_reindex {n N : ℕ} (ε : ℝ≥0) (f : BooleanFunction n)
    (φ : Fin n → Fin N) :
    approxDegree ε (fun x : BitString N => f fun i => x (φ i)) ≤ approxDegree ε f := by
  obtain ⟨_, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
  exact approxDegree_le_of_mem_lowDegree
    (comp_mem_lowDegree (fun i => bitVal_mem_lowDegree (φ i)) hp) fun x => hpf fun i => x (φ i)

/-- Conjunction `AND_m = threshold m m` has approximate degree `≤ ⌊√(2 m)⌋ + 1`. -/
private theorem approxDegree_threshold_self_le_sqrt (m : ℕ) :
    approxDegree (1 / 3) (threshold m m) ≤ Nat.sqrt (2 * m) + 1 := by
  have hdemorgan : threshold m m = fun x => !(threshold m 1 fun i => !x i) := funext fun x => by
    rw [threshold_self, threshold_one_right, Bool.eq_iff_iff, Bool.not_eq_true',
      decide_eq_true_iff, decide_eq_false_iff_not]
    simp
  rw [hdemorgan, approxDegree_not, approxDegree_comp_not]
  exact approxDegree_threshold_one_right_le_sqrt

/-- Block composition of two Boolean functions along `finProdFinEquiv`. -/
private theorem approxDegree_comp_prod_le {m n df dg : ℕ}
    (f : BooleanFunction m) (g : BooleanFunction n)
    (hf : approxDegree (1 / 3) f ≤ df) (hg : approxDegree (1 / 3) g ≤ dg) :
    approxDegree (1 / 3)
        (fun x : BitString (m * n) => f fun j => g fun i => x (finProdFinEquiv (j, i))) ≤
      289 * (9 * (109 * df) + 30) * dg :=
  (approxDegree_comp_le f _ fun j =>
    (approxDegree_comp_reindex (1 / 3) g (fun i => finProdFinEquiv (j, i))).trans hg).trans
    (by gcongr)

/-- **Optimal `O(√(m · n))` approximate degree for `AND_m ∘ OR_n`** [Sherstov2013]:
composing `approxDegree_comp_le` with `approxDegree_threshold_one_right_le_sqrt` eliminates the
logarithmic factor of naive composition. -/
theorem approxDegree_andOfOr_le_sqrt (m n : ℕ) :
    approxDegree (1 / 3)
        (fun x : BitString (m * n) =>
          threshold m m fun j : Fin m =>
            threshold n 1 fun i : Fin n => x (finProdFinEquiv (j, i))) ≤
      289 * (9 * (109 * (Nat.sqrt (2 * m) + 1)) + 30) * (Nat.sqrt (2 * n) + 1) :=
  approxDegree_comp_prod_le (threshold m m) (threshold n 1)
    (approxDegree_threshold_self_le_sqrt m) approxDegree_threshold_one_right_le_sqrt

/-- **Optimal `O(√(s · w))` approximate degree for canonical `Cslib.BitString.tribes w s`**
[Sherstov2013]: `OR_s ∘ AND_w` has `1/3`-approximate degree `O(√(s · w))`. -/
theorem approxDegree_tribes_le_sqrt (w s : ℕ) :
    approxDegree (1 / 3) (tribes w s) ≤
      289 * (9 * (109 * (Nat.sqrt (2 * s) + 1)) + 30) * (Nat.sqrt (2 * w) + 1) := by
  have htribes : tribes w s = fun x : BitString (s * w) =>
      threshold s 1 fun j : Fin s =>
        threshold w w fun i : Fin w => x (finProdFinEquiv (j, i)) := funext fun x => by
    rw [Bool.eq_iff_iff, tribes_eq_true_iff, threshold_one_right, decide_eq_true_eq]
    simp only [threshold_self, decide_eq_true_eq]
  rw [htribes]
  exact approxDegree_comp_prod_le (threshold s 1) (threshold w w)
    approxDegree_threshold_one_right_le_sqrt (approxDegree_threshold_self_le_sqrt w)

end Cslib.QueryComplexity
