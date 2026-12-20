/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Real-Stable Multivariate Polynomials and Bivariate Logarithmic Derivatives

Defines `Cslib.ForMathlib.MvPolynomial.IsRealStable` and provides the shared univariate upper
half-plane core: bounded-degree polynomial Hurwitz's theorem along an arbitrary nontrivial filter,
real splitting from upper half-plane zero-freeness, univariate Gauss–Lucas, coordinate-slice
stability via `mvLine`, preservation of `Cslib.ForMathlib.MvPolynomial.IsRealStable` under
`1 + c ∂_k`, and bivariate logarithmic-derivative monotonicity along positive rays.

## Main definitions

* `Cslib.ForMathlib.MvPolynomial.IsRealStable`: real stability of a real multivariate polynomial
  (either `0` or zero-free on the product of open upper half-planes `{z : ℂ | 0 < z.im}`).
* `Cslib.RealStable.mvLine`: univariate specialization of `MvPolynomial` along one coordinate.

## Main results

* `Cslib.RealStable.polynomial_hurwitz_upperHalf`: bounded-degree univariate complex Hurwitz lemma
  on the open upper half-plane along a nontrivial filter.
* `Cslib.RealStable.splits_of_upperHalf_ne_zero`: zero-freeness on `ℋ` implies `Polynomial.Splits`
  over `ℝ`.
* `Cslib.RealStable.gaussLucas_upperHalf`: univariate Gauss–Lucas lemma on `ℋ`.
* `Cslib.RealStable.mvLine_upperHalf_ne_zero`: nonzero coordinate slice of a real-stable polynomial
  is zero-free on `ℋ`.
* `Cslib.RealStable.isRealStable_add_mul_pderiv`: `1 + c ∂_k` preserves
  `Cslib.ForMathlib.MvPolynomial.IsRealStable` for every `c : ℝ`.
* `Cslib.RealStable.biv_logDeriv_im_nonpos`, `Cslib.RealStable.biv_logDeriv_antitone`:
  logarithmic-derivative imaginary-part and ray-monotonicity bounds.
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

/-- A real multivariate polynomial `p` is *real-stable* if either `p = 0` or `p` has no zeros with
all coordinates in the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
@[expose] def IsRealStable {σ : Type*} (p : MvPolynomial σ ℝ) : Prop :=
  p = 0 ∨ ∀ z : σ → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.aeval z p ≠ 0

end Cslib.ForMathlib.MvPolynomial

namespace Cslib.RealStable

open Finset Filter Metric Topology Polynomial MvPolynomial Complex
open Cslib.ForMathlib.MvPolynomial (IsRealStable)
open scoped BigOperators

section HurwitzAndRealRooted

private theorem uniform_poly_tendsto {α : Type*} {l : Filter α}
    {P : α → Polynomial ℂ} {P₀ : Polynomial ℂ} {D : ℕ}
    (hdeg : ∀ᶠ a in l, (P a).natDegree ≤ D) (hP₀deg : P₀.natDegree ≤ D)
    (hcoeff : ∀ i, Tendsto (fun a => (P a).coeff i) l (𝓝 (P₀.coeff i)))
    (w₀ : ℂ) {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) :
    ∀ᶠ a in l, ∀ z ∈ closedBall w₀ r, ‖(P a).eval z - P₀.eval z‖ < δ := by
  set R : ℝ := ‖w₀‖ + r + 1
  have hR1 : 1 ≤ R := by linarith [norm_nonneg w₀]
  have hB : 0 < ((D + 1 : ℕ) : ℝ) * R ^ D := by positivity
  filter_upwards [hdeg, (Filter.eventually_all_finset (range (D + 1))).mpr fun i _ =>
      (tendsto_iff_norm_sub_tendsto_zero.mp (hcoeff i)).eventually (gt_mem_nhds (div_pos hδ hB))]
    with a ha_deg ha_coeff z hz
  have hzR : ‖z‖ ≤ R := (norm_le_norm_add_norm_sub' z w₀).trans <| by
    linarith [mem_closedBall_iff_norm.mp hz]
  rw [← eval_sub, eval_eq_sum_range' (Nat.lt_succ_of_le
    ((natDegree_sub_le _ _).trans (max_le ha_deg hP₀deg)))]
  refine (norm_sum_le _ _).trans_lt <| (Finset.sum_lt_sum_of_nonempty
      (g := fun _ => δ / (((D + 1 : ℕ) : ℝ) * R ^ D) * R ^ D)
      ⟨0, mem_range.mpr (Nat.succ_pos D)⟩ fun i hi => ?_).trans_le ?_
  · rw [coeff_sub, norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hzR i).trans
      (pow_le_pow_right₀ hR1 (Nat.lt_succ_iff.mp (mem_range.mp hi)))) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right (ha_coeff i hi) (by positivity))
  · rw [Finset.sum_const, card_range, nsmul_eq_mul, mul_comm (δ / _), ← mul_assoc,
      mul_div_cancel₀ _ hB.ne']

/-- **Polynomial Hurwitz's theorem** on the open upper half-plane `{z : ℂ | 0 < z.im}`: if a
family `P` of complex polynomials of eventually bounded degree has no zeros in the open upper
half-plane and converges coefficientwise along a nontrivial filter `l` to a nonzero polynomial
`P₀`, then `P₀` has no zeros in the open upper half-plane. -/
theorem polynomial_hurwitz_upperHalf {α : Type*} {l : Filter α} [l.NeBot]
    {P : α → Polynomial ℂ} {P₀ : Polynomial ℂ} {D : ℕ}
    (hP₀ : P₀ ≠ 0) (hdeg : ∀ᶠ a in l, (P a).natDegree ≤ D)
    (hcoeff : ∀ i, Tendsto (fun a => (P a).coeff i) l (𝓝 (P₀.coeff i)))
    (hzero : ∀ᶠ a in l, ∀ z : ℂ, 0 < z.im → (P a).eval z ≠ 0) :
    ∀ z : ℂ, 0 < z.im → P₀.eval z ≠ 0 := by
  intro w₀ hw₀im hPw₀
  obtain ⟨r, ⟨hr, hrim⟩, hnb⟩ := ((Set.Ioo_infinite hw₀im).sdiff
    (P₀.roots.toFinset.finite_toSet.image (dist · w₀))).nonempty
  obtain ⟨z_min, hz_min_sp, hz_min⟩ := (isCompact_sphere w₀ r).exists_isMinOn
    ⟨w₀ + (r : ℂ), by simp [mem_sphere_iff_norm, abs_of_pos hr]⟩ P₀.continuous.norm.continuousOn
  have hδ : 0 < ‖P₀.eval z_min‖ := norm_pos_iff.mpr fun h0 =>
    hnb ⟨z_min, Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP₀).mpr h0)),
      mem_sphere.mp hz_min_sp⟩
  obtain ⟨a, ha, ha_zero⟩ := ((uniform_poly_tendsto (D := max D P₀.natDegree)
    (hdeg.mono fun _ h => h.trans (le_max_left _ _)) (le_max_right _ _)
    hcoeff w₀ hr.le (half_pos hδ)).and hzero).exists
  have hPa_ne : ∀ z ∈ closedBall w₀ r, (P a).eval z ≠ 0 := fun z hz => ha_zero z <| by
    have hdz : |w₀.im - z.im| ≤ dist w₀ z :=
      (Complex.abs_im_le_norm (w₀ - z)).trans_eq (dist_eq_norm _ _).symm
    linarith [(abs_le.mp (hdz.trans (dist_comm z w₀ ▸ mem_closedBall.mp hz))).2]
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => ((P a).eval z)⁻¹)
    isBounded_ball
    ⟨fun z hz => ((P a).differentiableAt.inv
        (hPa_ne z (ball_subset_closedBall hz))).differentiableWithinAt,
      closure_ball w₀ hr.ne' ▸ (P a).continuous.continuousOn.inv₀ hPa_ne⟩
    (fun z hz => by
      have hzs := frontier_ball_subset_sphere hz
      have hm : ‖P₀.eval z_min‖ ≤ ‖P₀.eval z‖ := hz_min hzs
      rw [norm_inv]
      exact inv_anti₀ (half_pos hδ) <| by
        linarith [norm_sub_norm_le (P₀.eval z) ((P a).eval z),
          (norm_sub_rev (P₀.eval z) ((P a).eval z)).trans_lt (ha z (sphere_subset_closedBall hzs))])
    (subset_closure (mem_ball_self hr))
  have hw0_lt : ‖(P a).eval w₀‖ < ‖P₀.eval z_min‖ / 2 := by
    simpa only [hPw₀, sub_zero] using ha w₀ (mem_closedBall_self hr.le)
  linarith [(inv_le_inv₀ (norm_pos_iff.mpr (hPa_ne w₀ (mem_closedBall_self hr.le)))
    (half_pos hδ)).mp (norm_inv ((P a).eval w₀) ▸ hmax)]

/-- Any real polynomial with no complex roots in the open upper half-plane splits over `ℝ`. -/
theorem splits_of_upperHalf_ne_zero {q : Polynomial ℝ}
    (hzero : ∀ z : ℂ, 0 < z.im → (q.map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    q.Splits := by
  have hqC : q.map (algebraMap ℝ ℂ) ≠ 0 := fun h => hzero Complex.I (by simp) (by simp [h])
  refine Polynomial.Splits.of_splits_map_of_injective Complex.ofReal_injective
    (IsAlgClosed.splits (q.map (algebraMap ℝ ℂ))) fun r hr => ?_
  have hr0 : (q.map (algebraMap ℝ ℂ)).eval r = 0 := (Polynomial.mem_roots hqC).mp hr
  have hle : r.im ≤ 0 := not_lt.mp fun h => hzero r h hr0
  have hge : 0 ≤ r.im := not_lt.mp fun h => hzero (starRingEnd ℂ r) (by simpa using h) <| by
    simpa [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_conj] using
      congrArg (starRingEnd ℂ) hr0
  exact ⟨r.re, Complex.ext rfl (by simp [le_antisymm hle hge])⟩

private theorem eval_logDeriv_im {f : Polynomial ℂ} {z : ℂ} (hz : f.eval z ≠ 0) :
    (f.derivative.eval z / f.eval z).im =
      (f.roots.map fun r => (r.im - z.im) / Complex.normSq (z - r)).sum := by
  rw [(IsAlgClosed.splits f).eval_derivative_div_eval_of_ne_zero hz, ← Complex.coe_imAddGroupHom,
    map_multiset_sum Complex.imAddGroupHom, Complex.coe_imAddGroupHom, Multiset.map_map]
  exact congrArg Multiset.sum <| Multiset.map_congr rfl fun r _ => by
    simp only [Function.comp_apply, one_div, Complex.inv_im, Complex.sub_im, neg_sub]

private theorem logDeriv_im_neg_of_upperHalf_ne_zero {f : Polynomial ℂ}
    (hf : ∀ z : ℂ, 0 < z.im → f.eval z ≠ 0) (hd : f.derivative ≠ 0)
    {z : ℂ} (hz : 0 < z.im) :
    (f.derivative.eval z / f.eval z).im < 0 := by
  have hf0 : f ≠ 0 := fun h => hd (by rw [h, Polynomial.derivative_zero])
  have hroots_ne : f.roots ≠ 0 := fun h0 => hd <| by
    have heq := (IsAlgClosed.splits f).eq_prod_roots
    simp only [h0, Multiset.map_zero, Multiset.prod_zero, mul_one] at heq
    rw [heq, Polynomial.derivative_C]
  rw [eval_logDeriv_im (hf z hz)]
  have hterm : ∀ r ∈ f.roots, (r.im - z.im) / Complex.normSq (z - r) < 0 := fun r hr => by
    have hrim : r.im ≤ 0 := not_lt.mp fun h => hf r h ((Polynomial.mem_roots hf0).mp hr)
    exact div_neg_of_neg_of_pos (by linarith) <|
      Complex.normSq_pos.mpr (sub_ne_zero.mpr fun h => by linarith [congrArg Complex.im h])
  obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
  obtain ⟨m, hm⟩ := Multiset.exists_cons_of_mem hr₀
  rw [hm, Multiset.map_cons, Multiset.sum_cons]
  exact add_neg_of_neg_of_nonpos (hterm r₀ hr₀) <|
    Multiset.sum_nonneg (α := ℝᵒᵈ) fun y hy => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
      exact (hterm r (hm ▸ Multiset.mem_cons_of_mem hr)).le

/-- Univariate Gauss–Lucas lemma on the open upper half-plane: if `f : Polynomial ℂ` has no zeros
with strictly positive imaginary part and `f.derivative ≠ 0`, then `f.derivative` also has no zeros
with strictly positive imaginary part. -/
theorem gaussLucas_upperHalf {f : Polynomial ℂ}
    (hf : ∀ z : ℂ, 0 < z.im → f.eval z ≠ 0) (hd : f.derivative ≠ 0)
    {z : ℂ} (hz : 0 < z.im) : f.derivative.eval z ≠ 0 :=
  fun hdz => (logDeriv_im_neg_of_upperHalf_ne_zero hf hd hz).ne (by simp [hdz])

end HurwitzAndRealRooted

section LineAndDerivative

/-- Univariate specialization of `p : MvPolynomial σ R` along coordinate `k` at `u`. -/
@[expose] noncomputable def mvLine {R σ : Type*} [CommRing R] [DecidableEq σ]
    (p : MvPolynomial σ R) (k : σ) (u : σ → R) : Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = k then Polynomial.X else Polynomial.C (u j)) p

/-- Evaluating `mvLine p k u` at `t` evaluates `p` at `Function.update u k t`. -/
theorem eval_mvLine {R σ : Type*} [CommRing R] [DecidableEq σ]
    (p : MvPolynomial σ R) (k : σ) (u : σ → R) (t : R) :
    (mvLine p k u).eval t = MvPolynomial.eval (Function.update u k t) p :=
  RingHom.congr_fun (f := (Polynomial.evalRingHom t).comp (MvPolynomial.eval₂Hom Polynomial.C
    (fun j => if j = k then Polynomial.X else Polynomial.C (u j))))
    (MvPolynomial.ringHom_ext (fun _ => by simp) fun j => by by_cases h : j = k <;> simp [h]) p

/-- The univariate derivative of `mvLine p k u` is the coordinate slice of `pderiv k p`. -/
theorem derivative_mvLine {R σ : Type*} [CommRing R] [DecidableEq σ]
    (p : MvPolynomial σ R) (k : σ) (u : σ → R) :
    (mvLine p k u).derivative = mvLine (MvPolynomial.pderiv k p) k u := by
  dsimp only [mvLine]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j h =>
    simp only [MvPolynomial.coe_eval₂Hom] at h
    rcases eq_or_ne j k with rfl | hjk
    · simp [derivative_mul, h, mul_comm]
    · simp [hjk, derivative_mul, MvPolynomial.pderiv_X_of_ne hjk, h, mul_comm]

private theorem map_mvLine {R S σ : Type*} [CommRing R] [CommRing S] [DecidableEq σ] (φ : R →+* S)
    (p : MvPolynomial σ R) (k : σ) (u : σ → R) :
    (mvLine p k u).map φ = mvLine (MvPolynomial.map φ p) k (fun j => φ (u j)) :=
  RingHom.congr_fun (f := (Polynomial.mapRingHom φ).comp (MvPolynomial.eval₂Hom Polynomial.C
    (fun j => if j = k then Polynomial.X else Polynomial.C (u j))))
    (g := (MvPolynomial.eval₂Hom Polynomial.C
      (fun j => if j = k then Polynomial.X else Polynomial.C (φ (u j)))).comp (MvPolynomial.map φ))
    (by ext j <;> simp [apply_ite]) p

private theorem mvLine_eq_sum_monomial {R σ : Type*} [CommRing R] [DecidableEq σ]
    (p : MvPolynomial σ R) (k : σ) (u : σ → R) :
    mvLine p k u = ∑ m ∈ p.support,
      Polynomial.C (p.coeff m * ∏ j ∈ m.support.erase k, u j ^ m j) * Polynomial.X ^ m k := by
  conv_lhs => rw [mvLine, p.as_sum, map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, Finsupp.prod, map_prod, map_mul,
    mul_assoc]
  congr 1
  have herase : ∏ x ∈ m.support.erase k,
      (if x = k then Polynomial.X else Polynomial.C (u x)) ^ m x =
      Polynomial.C (∏ j ∈ m.support.erase k, u j ^ m j) := by
    rw [map_prod]
    exact prod_congr rfl fun x hx => by rw [ite_eq_right (Finset.ne_of_mem_erase hx), map_pow]
  simp only [map_pow, MvPolynomial.eval₂Hom_X']
  by_cases hmk : k ∈ m.support
  · rw [← Finset.mul_prod_erase m.support _ hmk, ite_eq_left rfl, herase, mul_comm]
  · rw [← herase, Finset.erase_eq_of_notMem hmk,
      Finsupp.notMem_support_iff.mp hmk, pow_zero, mul_one]

private theorem natDegree_mvLine_le {R σ : Type*} [CommRing R] [DecidableEq σ]
    (p : MvPolynomial σ R) (k : σ) (u : σ → R) :
    (mvLine p k u).natDegree ≤ p.support.sup fun m => m k := by
  rw [mvLine_eq_sum_monomial]
  exact (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_X_pow_le _).trans
      (Finset.le_sup (f := fun m => m k) hm)))

private theorem tendsto_coeff_mvLine {α σ : Type*} [DecidableEq σ] {l : Filter α}
    (p : MvPolynomial σ ℂ) (k : σ) (u_a : α → σ → ℂ) (u : σ → ℂ)
    (hu : ∀ j, Tendsto (fun a => u_a a j) l (𝓝 (u j))) (i : ℕ) :
    Tendsto (fun a => (mvLine p k (u_a a)).coeff i) l (𝓝 ((mvLine p k u).coeff i)) := by
  have heq (v : σ → ℂ) : (mvLine p k v).coeff i =
      ∑ m ∈ p.support,
        if i = m k then p.coeff m * ∏ j ∈ m.support.erase k, v j ^ m j else 0 := by
    rw [mvLine_eq_sum_monomial, ← Polynomial.lcoeff_apply, map_sum]
    exact sum_congr rfl fun m _ => by
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  simp_rw [heq]
  refine tendsto_finsetSum _ fun m _ => ?_
  split_ifs
  · exact tendsto_const_nhds.mul (tendsto_finsetProd _ fun j _ => (hu j).pow _)
  · exact tendsto_const_nhds

private theorem mvLineC_upperHalf_ne_zero {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ ℝ}
    (hp : IsRealStable p) (k : σ) (u : σ → ℂ) (hu : ∀ i, 0 ≤ (u i).im)
    (hpu : mvLine (MvPolynomial.map (algebraMap ℝ ℂ) p) k u ≠ 0) :
    ∀ w : ℂ, 0 < w.im → (mvLine (MvPolynomial.map (algebraMap ℝ ℂ) p) k u).eval w ≠ 0 := by
  rcases hp with rfl | hp_uh
  · exact absurd (by simp [mvLine]) hpu
  let pC := MvPolynomial.map (algebraMap ℝ ℂ) p
  let uε : ℝ → σ → ℂ := fun ε j => u j + (ε : ℂ) * Complex.I
  refine polynomial_hurwitz_upperHalf (l := 𝓝[>] (0 : ℝ)) (P := fun ε => mvLine pC k (uε ε)) hpu
    (Filter.Eventually.of_forall fun ε => natDegree_mvLine_le pC k (uε ε))
    (fun i => tendsto_coeff_mvLine pC k uε u (fun j => by
      simpa only [uε, Complex.ofReal_zero, zero_mul, add_zero] using
        (tendsto_const_nhds (x := u j)).add
          (((Complex.continuous_ofReal.tendsto 0).mono_left
            nhdsWithin_le_nhds).mul_const Complex.I))
      i)
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) w hw => by
      rw [eval_mvLine, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
      exact hp_uh _ fun j => by
        rcases eq_or_ne j k with rfl | hjk
        · simpa only [Function.update_self] using hw
        · simp only [Function.update_of_ne hjk, uε, Complex.add_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re,
            mul_zero, add_zero]; linarith [hu j])

/-- Univariate specialization along `k` of a real-stable polynomial is nonzero on `ℋ`
whenever it is not identically zero. -/
theorem mvLine_upperHalf_ne_zero {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ ℝ}
    (hp : IsRealStable p) (k : σ) (u : σ → ℝ) (hpu : mvLine p k u ≠ 0) :
    ∀ z : ℂ, 0 < z.im → ((mvLine p k u).map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  have hPne : (mvLine p k u).map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hpu
  rw [map_mvLine] at hPne ⊢
  exact mvLineC_upperHalf_ne_zero hp k _ (fun _ => by simp) hPne

/-- The differential operator `1 + c ∂_k` preserves `Cslib.ForMathlib.MvPolynomial.IsRealStable`
for all `c : ℝ`. -/
theorem isRealStable_add_mul_pderiv {σ : Type*} {p : MvPolynomial σ ℝ} (hp : IsRealStable p)
    (k : σ) (c : ℝ) : IsRealStable (p + MvPolynomial.C c * MvPolynomial.pderiv k p) := by
  classical
  rcases hp with rfl | hp_uh
  · exact Or.inl (by simp)
  by_cases hc : c = 0
  · exact Or.inr (by simpa [hc] using hp_uh)
  refine Or.inr fun z hz hzero => ?_
  let P := mvLine (MvPolynomial.map (algebraMap ℝ ℂ) p) k z
  have hP_uh : ∀ w : ℂ, 0 < w.im → P.eval w ≠ 0 := fun w hw => by
    rw [eval_mvLine, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact hp_uh _ fun i => by by_cases hik : i = k <;> simp [hik, hw, hz i]
  have hsum : P.eval (z k) + (c : ℂ) * P.derivative.eval (z k) = 0 := by
    simpa only [P, derivative_mvLine, eval_mvLine, Function.update_eq_self, MvPolynomial.pderiv_map,
      MvPolynomial.eval_map, ← MvPolynomial.aeval_def, map_add, map_mul, MvPolynomial.aeval_C,
      Complex.coe_algebraMap] using hzero
  by_cases hd : P.derivative = 0
  · exact hP_uh (z k) (hz k)
      (by simpa only [hd, Polynomial.eval_zero, mul_zero, add_zero] using hsum)
  · have hdiv : (1 : ℂ) + (c : ℂ) * (P.derivative.eval (z k) / P.eval (z k)) = 0 := by
      rw [← div_self (hP_uh (z k) (hz k)), ← mul_div_assoc, ← add_div, hsum, zero_div]
    exact mul_ne_zero hc (logDeriv_im_neg_of_upperHalf_ne_zero hP_uh hd (hz k)).ne
      (by simpa using congrArg Complex.im hdiv)

/-- For a real-stable polynomial `p` and distinct coordinates `k ≠ j`, the logarithmic derivative
`∂_k p / p` along a nonzero slice in coordinate `j` has nonpositive imaginary part on `ℋ`. -/
theorem biv_logDeriv_im_nonpos {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ ℝ}
    (hp : IsRealStable p) {k j : σ} (hkj : k ≠ j) (u : σ → ℝ) (hq0 : mvLine p j u ≠ 0) :
    ∀ z : ℂ, 0 < z.im →
      (((mvLine (MvPolynomial.pderiv k p) j u).map (algebraMap ℝ ℂ)).eval z /
        ((mvLine p j u).map (algebraMap ℝ ℂ)).eval z).im ≤ 0 := by
  intro z hz
  let u_z : σ → ℂ := Function.update (fun i => (u i : ℂ)) j z
  let P := mvLine (MvPolynomial.map (algebraMap ℝ ℂ) p) k u_z
  have hupd : Function.update u_z k (u k : ℂ) = u_z :=
    Function.update_eq_self_iff.mpr (by simp [u_z, Function.update_of_ne hkj])
  have hqC_uh := mvLine_upperHalf_ne_zero hp j u hq0 z hz
  have hPzk : P.eval (u k : ℂ) = ((mvLine p j u).map (algebraMap ℝ ℂ)).eval z := by
    simp only [P, map_mvLine, eval_mvLine, hupd, u_z, Complex.coe_algebraMap]
  have hPne : P ≠ 0 := fun h0 => hqC_uh (by simpa only [h0, Polynomial.eval_zero] using hPzk.symm)
  have hPuh : ∀ w : ℂ, 0 < w.im → P.eval w ≠ 0 :=
    mvLineC_upperHalf_ne_zero hp k u_z (fun l => by
      by_cases hlj : l = j <;> simp [u_z, hlj, hz.le]) hPne
  have hPder : P.derivative.eval (u k : ℂ) =
      ((mvLine (MvPolynomial.pderiv k p) j u).map (algebraMap ℝ ℂ)).eval z := by
    simp only [P, derivative_mvLine, map_mvLine, eval_mvLine, MvPolynomial.pderiv_map, hupd,
      u_z, Complex.coe_algebraMap]
  rw [← hPder, ← hPzk, eval_logDeriv_im (hPzk ▸ hqC_uh)]
  refine Multiset.sum_nonneg (α := ℝᵒᵈ) fun y hy => ?_
  obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.mp hy
  exact show (ζ.im - (u k : ℂ).im) / Complex.normSq _ ≤ 0 by
    simpa only [Complex.ofReal_im, sub_zero] using div_nonpos_of_nonpos_of_nonneg
      (not_lt.mp fun h => hPuh ζ h ((Polynomial.mem_roots hPne).mp hζ)) (Complex.normSq_nonneg _)

/-- Bivariate logarithmic-derivative monotonicity along a coordinate ray. -/
theorem biv_logDeriv_antitone {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ ℝ}
    (hp : IsRealStable p) {k j : σ} (hkj : k ≠ j) (u : σ → ℝ)
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 < MvPolynomial.eval (Function.update u j t) p) :
    AntitoneOn (fun t : ℝ =>
      MvPolynomial.eval (Function.update u j t) (MvPolynomial.pderiv k p) /
        MvPolynomial.eval (Function.update u j t) p) (Set.Ici 0) := by
  let q := mvLine p j u
  let r := mvLine (MvPolynomial.pderiv k p) j u
  have hqpos (t : ℝ) (ht : 0 ≤ t) : 0 < q.eval t := (eval_mvLine p j u t).symm ▸ hpos t ht
  have hq0 : q ≠ 0 := fun h => (hqpos 0 le_rfl).ne' (by simp [h])
  simp_rw [← eval_mvLine p j u, ← eval_mvLine (MvPolynomial.pderiv k p) j u]
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (r.continuous.continuousOn.div q.continuous.continuousOn fun t ht => (hqpos t ht).ne')
    (fun t ht => (r.differentiableAt.div q.differentiableAt
      (hqpos t (interior_subset ht)).ne').differentiableWithinAt) fun t₀ ht₀ => ?_
  have hq0t : q.eval t₀ ≠ 0 := (hqpos t₀ (interior_subset ht₀)).ne'
  have hevC (P : Polynomial ℝ) :
      (P.map (algebraMap ℝ ℂ)).eval (t₀ : ℂ) = ((P.eval t₀ : ℝ) : ℂ) := by
    simpa only [Complex.coe_algebraMap] using
      Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := P) (x := t₀)
  let d₀ := (r.derivative.eval t₀ * q.eval t₀ - r.eval t₀ * q.derivative.eval t₀) / q.eval t₀ ^ 2
  rw [show deriv (fun t => (mvLine (MvPolynomial.pderiv k p) j u).eval t /
      (mvLine p j u).eval t) t₀ = d₀ from ((r.hasDerivAt t₀).fun_div (q.hasDerivAt t₀) hq0t).deriv]
  let γ : ℝ → ℂ := fun s => (t₀ : ℂ) + (s : ℂ) * Complex.I
  have hd_ℂ : HasDerivAt (fun z => (r.map (algebraMap ℝ ℂ)).eval z /
      (q.map (algebraMap ℝ ℂ)).eval z) (d₀ : ℂ) (γ 0) := by
    simpa only [γ, d₀, Complex.ofReal_zero, zero_mul, add_zero, Polynomial.derivative_map, hevC,
      Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow] using
      ((r.map (algebraMap ℝ ℂ)).hasDerivAt (t₀ : ℂ)).fun_div
        ((q.map (algebraMap ℝ ℂ)).hasDerivAt (t₀ : ℂ))
        (hevC q ▸ Complex.ofReal_ne_zero.mpr hq0t)
  have hpath : HasDerivAt γ Complex.I 0 := by
    simpa only [γ, Complex.ofRealCLM_apply, one_mul, Complex.ofReal_one] using
      (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).const_add (t₀ : ℂ)
  have htend :=
    (Complex.continuous_im.tendsto _).comp (hd_ℂ.scomp (0 : ℝ) hpath).tendsto_slope_zero_right
  have him0 :
      ((r.map (algebraMap ℝ ℂ)).eval (γ 0) / (q.map (algebraMap ℝ ℂ)).eval (γ 0)).im = 0 := by
    simp [γ, hevC, ← Complex.ofReal_div]
  refine le_of_tendsto (by simpa only [Function.comp_def, slope_def_module, Complex.smul_im,
      Complex.sub_im, him0, sub_zero, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul, zero_add, add_zero] using htend) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hs).le
    (biv_logDeriv_im_nonpos hp hkj u hq0 _ (by simp [γ, hs]))

end LineAndDerivative

end Cslib.RealStable
