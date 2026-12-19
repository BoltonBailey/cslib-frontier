/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic

import CslibFrontier.Computability.Circuit.Arithmetic.BaurStrassenDegreeBound.Internal
import CslibFrontier.Foundations.Data.MvPolynomial.LinearSubstitution
import CslibFrontier.Foundations.Data.MvPolynomial.LowestComponent
import Mathlib.Tactic.Ring

/-!
# Smooth-fibre tangent-space linear independence (internal)

Internal multivariate-polynomial tangent-expansion and Lagrange-separator linear independence
used by `BaurStrassenDegreeBound.DegreeBound` to establish Strassen's smooth-fibre Bézout bound.
Imported privately so these helpers do not leak into the public API of `BaurStrassenDegreeBound`.
-/

public section

namespace Cslib.Circuits.BaurStrassenDegreeBound.Internal

open MvPolynomial

private theorem homogeneousComponent_one_eq_sum_pderiv {K : Type*} [CommRing K] {n : ℕ}
    (g : MvPolynomial (Fin n) K) :
    homogeneousComponent 1 g = ∑ j : Fin n, C ((pderiv j g).coeff 0) * X j := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    rw [homogeneousComponent_of_mem (isHomogeneous_C (Fin n) a)]
    simp
  | add p q hp hq =>
    simp only [← MvPolynomial.constantCoeff_eq, map_add, add_mul, Finset.sum_add_distrib, hp, hq]
  | mul_X p k _ =>
    rw [mul_comm, homogeneousComponent_mul_of_isHomogeneous_ge (isHomogeneous_X K k) le_rfl,
      Nat.sub_self, homogeneousComponent_zero, mul_comm, Finset.sum_eq_single k]
    · simp [← MvPolynomial.constantCoeff_eq, pderiv_X]
    · intro j _ hjk
      simp [← MvPolynomial.constantCoeff_eq, pderiv_X, hjk]
    · exact fun h => absurd (Finset.mem_univ k) h

private theorem homogeneousComponent_one_shift {K : Type*} [CommRing K] {n : ℕ}
    (x : Fin n → K) (f : MvPolynomial (Fin n) K) :
    homogeneousComponent 1 (MvPolynomial.shift x f) =
      ∑ j : Fin n, C ((pderiv j f).eval x) * X j := by
  rw [homogeneousComponent_one_eq_sum_pderiv]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MvPolynomial.pderiv_shift, MvPolynomial.coeff_zero_shift]

private theorem homogeneousComponent_aeval_lower {K : Type*} [CommRing K] {n : ℕ}
    (q : Fin n → MvPolynomial (Fin n) K) (hq0 : ∀ i, homogeneousComponent 0 (q i) = 0)
    (Q : MvPolynomial (Fin n) K) (k : ℕ) (hk : ∀ d ∈ Q.support, k ≤ d.degree) :
    (∀ t < k, homogeneousComponent t (aeval q Q) = 0) ∧
    homogeneousComponent k (aeval q Q) =
      aeval (fun i => homogeneousComponent 1 (q i)) (homogeneousComponent k Q) := by
  let S : MvPolynomial (Fin n) K →ₐ[K] Polynomial (MvPolynomial (Fin n) K) :=
    aeval fun i => Polynomial.X * Polynomial.C (X i)
  let r (i : Fin n) : Polynomial (MvPolynomial (Fin n) K) := (S (q i)).divX
  have hS_q (i : Fin n) : S (q i) = Polynomial.X * r i := by
    have h := Polynomial.X_mul_divX_add (S (q i))
    have hc0 : (S (q i)).coeff 0 = 0 := (coeff_aeval_scale_X (q i) 0).trans (hq0 i)
    simpa [r, hc0] using h.symm
  have hr0 (i : Fin n) : Polynomial.constantCoeff (r i) = homogeneousComponent 1 (q i) := by
    rw [Polynomial.constantCoeff_apply, Polynomial.coeff_divX, coeff_aeval_scale_X]
  have hS_aeval : S (aeval q Q) = ∑ d ∈ Q.support,
      Polynomial.X ^ d.degree * aeval r (monomial d (Q.coeff d)) := by
    rw [← AlgHom.comp_apply, comp_aeval, show (fun i => S (q i)) = fun i => Polynomial.X * r i from
      funext hS_q]
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ => aeval_mul_left_monomial Polynomial.X r d (Q.coeff d)
  have hcoeff (t : ℕ) : homogeneousComponent t (aeval q Q) =
      ∑ d ∈ Q.support, if d.degree ≤ t then (aeval r (monomial d (Q.coeff d))).coeff (t - d.degree)
        else 0 := by
    rw [← coeff_aeval_scale_X, hS_aeval, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_comm, Polynomial.coeff_mul_X_pow']
  constructor
  · intro t ht
    rw [hcoeff t]
    exact Finset.sum_eq_zero fun d hd =>
      ite_eq_right (Nat.not_le.mpr (lt_of_lt_of_le ht (hk d hd)))
  · rw [hcoeff k, homogeneousComponent_apply, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    by_cases hdk : d.degree = k
    · simp only [hdk, le_rfl, ↓reduceIte, Nat.sub_self]
      have hev0 (P : Polynomial (MvPolynomial (Fin n) K)) :
          Polynomial.aeval (0 : MvPolynomial (Fin n) K) P = P.coeff 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Algebra.algebraMap_self,
          RingHom.id_apply]
      have hcomp := DFunLike.congr_fun
        (comp_aeval (R := K) (f := r)
          ((Polynomial.aeval (0 : MvPolynomial (Fin n) K)).restrictScalars K))
        (monomial d (Q.coeff d))
      simpa only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', Function.comp_def, hev0,
        ← Polynomial.constantCoeff_apply, hr0] using hcomp
    · have hlt : ¬ d.degree ≤ k := Nat.not_le.mpr (lt_of_le_of_ne (hk d hd) (Ne.symm hdk))
      simp [hdk, hlt]

private noncomputable def lagrangeSeparator {K : Type*} [Field K] {n D : ℕ}
    (pts : Fin D → Fin n → K) (hpts : Function.Injective pts) (b : Fin D) :
    MvPolynomial (Fin n) K :=
  ∏ a ∈ (Finset.univ.erase b).attach,
    let i := Classical.choose (Function.ne_iff.mp (hpts.ne (Finset.ne_of_mem_erase a.property)))
    C ((pts b i - pts a.val i)⁻¹) * (X i - C (pts a.val i))

private theorem lagrangeSeparator_eval {K : Type*} [Field K] {n D : ℕ}
    (pts : Fin D → Fin n → K) (hpts : Function.Injective pts) (a b : Fin D) :
    MvPolynomial.eval (pts a) (lagrangeSeparator pts hpts b) = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, lagrangeSeparator, map_prod]
    refine Finset.prod_eq_one fun u _ => ?_
    have hne : pts a _ ≠ pts u.val _ :=
      Ne.symm (Classical.choose_spec (Function.ne_iff.mp (hpts.ne (Finset.ne_of_mem_erase
        u.property))))
    simp only [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr hne)
  · simp only [hab, ↓reduceIte, lagrangeSeparator, map_prod]
    refine Finset.prod_eq_zero
      (Finset.mem_attach _ ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩⟩) ?_
    simp [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]

private theorem smoothFiber_minDegree_spec {K : Type*} [CommRing K] {n D : ℕ}
    (Q : Fin D → MvPolynomial (Fin n) K) {a₁ : Fin D} (hQ_ne : Q a₁ ≠ 0) :
    ∃ (k_min : ℕ) (a₀ : Fin D) (d₀ : Fin n →₀ ℕ),
      d₀ ∈ (Q a₀).support ∧ d₀.degree = k_min ∧
      ∀ a : Fin D, ∀ d ∈ (Q a).support, k_min ≤ d.degree := by
  let degs : Finset ℕ := Finset.univ.biUnion fun a : Fin D => (Q a).support.image Finsupp.degree
  have hdegs_ne : degs.Nonempty := by
    obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hQ_ne
    exact ⟨d.degree, Finset.mem_biUnion.mpr ⟨a₁, Finset.mem_univ _, Finset.mem_image_of_mem _ hd⟩⟩
  obtain ⟨a₀, -, ha₀_mem⟩ := Finset.mem_biUnion.mp (Finset.min'_mem degs hdegs_ne)
  obtain ⟨d₀, hd₀_supp, hd₀_deg⟩ := Finset.mem_image.mp ha₀_mem
  exact ⟨degs.min' hdegs_ne, a₀, d₀, hd₀_supp, hd₀_deg, fun a d hd =>
    Finset.min'_le degs d.degree
      (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_image_of_mem _ hd⟩)⟩

private theorem smoothFiber_rel_eq {K : Type*} [CommRing K] {n D : ℕ}
    (h : Fin D → MvPolynomial (Fin n) K) (p : Fin n → MvPolynomial (Fin n) K) (val : Fin n → K)
    (s : Finset (Fin D × (Fin n → ℕ))) (coeff : Fin D × (Fin n → ℕ) → K)
    (hg : ∑ x ∈ s, coeff x • (h x.1 * ∏ i : Fin n, p i ^ x.2 i) = 0) :
    ∑ a : Fin D, h a * aeval (fun i => p i - C (val i))
      (MvPolynomial.shift val (∑ x ∈ s with x.1 = a,
        monomial (Finsupp.equivFunOnFinite.symm x.2) (coeff x))) = 0 := by
  have ha_eq (a : Fin D) : h a * aeval (fun i => p i - C (val i))
      (MvPolynomial.shift val (∑ x ∈ s with x.1 = a,
        monomial (Finsupp.equivFunOnFinite.symm x.2) (coeff x))) =
      ∑ x ∈ s with x.1 = a, coeff x • (h x.1 * ∏ i : Fin n, p i ^ x.2 i) := by
    have haev : aeval (fun i => p i - C (val i))
        (MvPolynomial.shift val (∑ x ∈ s with x.1 = a,
          monomial (Finsupp.equivFunOnFinite.symm x.2) (coeff x))) =
        aeval p (∑ x ∈ s with x.1 = a,
          monomial (Finsupp.equivFunOnFinite.symm x.2) (coeff x)) := by
      dsimp only [MvPolynomial.shift]
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      congr 2
      funext i
      simp
    rw [haev, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), (Finset.mem_filter.mp hx).2,
      Algebra.smul_def, MvPolynomial.algebraMap_eq]
    change h a * (C (coeff x) * ∏ i : Fin n, p i ^ x.2 i) =
      C (coeff x) * (h a * ∏ i : Fin n, p i ^ x.2 i)
    ring
  simp_rw [ha_eq]
  simpa [← Finset.sum_fiberwise s Prod.fst] using hg

/-- Smooth-fibre linear independence: if `pts a` (`a < D`) are distinct points in a common fibre
`p(pts a) = val` where each Jacobian `J_p(pts a)` is invertible, then there exist separator
polynomials `h : Fin D → MvPolynomial (Fin n) K` such that the products `h a * ∏ p_i ^ β_i`
are `K`-linearly independent. -/
theorem smoothFiber_linearIndependent {K : Type*} [Field K] {n D : ℕ}
    (p : Fin n → MvPolynomial (Fin n) K) (pts : Fin D → Fin n → K)
    (hpts : Function.Injective pts) (val : Fin n → K)
    (hp_val : ∀ a i, MvPolynomial.eval (pts a) (p i) = val i)
    (hjac : ∀ a, Matrix.det (fun i j => MvPolynomial.eval (pts a) (pderiv j (p i))) ≠ 0) :
    ∃ h : Fin D → MvPolynomial (Fin n) K,
      LinearIndependent K fun x : Fin D × (Fin n → ℕ) =>
        h x.1 * ∏ i : Fin n, p i ^ x.2 i := by
  refine ⟨lagrangeSeparator pts hpts, ?_⟩
  set h := lagrangeSeparator pts hpts
  rw [linearIndependent_iff']
  intro s coeff hg
  by_contra hne_all
  push Not at hne_all
  obtain ⟨x₀, hx₀s, hx₀ne⟩ := hne_all
  let P (a : Fin D) : MvPolynomial (Fin n) K :=
    ∑ x ∈ s with x.1 = a, monomial (Finsupp.equivFunOnFinite.symm x.2) (coeff x)
  let Q (a : Fin D) : MvPolynomial (Fin n) K := MvPolynomial.shift val (P a)
  have hQ_ne : Q x₀.1 ≠ 0 := fun h0 => hx₀ne (fiberPoly_coeff_eq_zero hx₀s
    (MvPolynomial.shift_injective Function.injective_id val (h0.trans (map_zero _).symm)))
  obtain ⟨k_min, a₀, d₀, hd₀_supp, hd₀_deg, hk_le⟩ := smoothFiber_minDegree_spec Q hQ_ne
  let q (i : Fin n) : MvPolynomial (Fin n) K := p i - C (val i)
  let τ := MvPolynomial.shift (R := K) (A := K) (pts a₀)
  have hrel_τ : ∑ a : Fin D, τ (h a) * aeval (fun i => τ (q i)) (Q a) = 0 := by
    have h0 := congrArg τ (smoothFiber_rel_eq h p val s coeff hg)
    rw [map_zero, map_sum] at h0
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h0
    rw [map_mul]
    congr 1
    exact ((AlgHom.comp_apply τ (aeval q) (Q a)).symm.trans
      (by rw [MvPolynomial.comp_aeval])).symm
  have hq_zero (i : Fin n) : homogeneousComponent 0 (τ (q i)) = 0 := by
    rw [homogeneousComponent_zero, MvPolynomial.coeff_zero_shift]
    simp [q, hp_val a₀ i]
  have hq_one (i : Fin n) : homogeneousComponent 1 (τ (q i)) =
      ∑ j : Fin n, C ((pderiv j (p i)).eval (pts a₀)) * X j := by
    dsimp only [q, τ]
    rw [map_sub, map_sub, homogeneousComponent_one_shift, homogeneousComponent_one_shift]
    simp
  have hhom_k := congrArg (homogeneousComponent k_min) hrel_τ
  rw [map_zero, map_sum] at hhom_k
  have hterm (a : Fin D) : homogeneousComponent k_min (τ (h a) * aeval (fun i => τ (q i)) (Q a)) =
      MvPolynomial.eval (pts a₀) (h a) •
        aeval (fun i => homogeneousComponent 1 (τ (q i))) (homogeneousComponent k_min (Q a)) := by
    have hlow := homogeneousComponent_aeval_lower (fun i => τ (q i)) hq_zero (Q a) k_min (hk_le a)
    rw [Cslib.ForMathlib.MvPolynomial.homogeneousComponent_mul hlow.1 (τ (h a)),
      MvPolynomial.coeff_zero_shift, hlow.2]
  simp_rw [hterm, h, lagrangeSeparator_eval] at hhom_k
  rw [Finset.sum_eq_single a₀] at hhom_k
  · simp only [↓reduceIte, one_smul] at hhom_k
    have hQ0 : homogeneousComponent k_min (Q a₀) = 0 :=
      Cslib.ForMathlib.MvPolynomial.linearSubst_injective
        (A := Matrix.of fun i j => MvPolynomial.eval (pts a₀) (pderiv j (p i)))
        (IsUnit.mk0 _ (hjac a₀))
        (by simpa [Cslib.ForMathlib.MvPolynomial.linearSubst, hq_one] using hhom_k)
    have hc_d0 := congrArg (fun f : MvPolynomial (Fin n) K => f.coeff d₀) hQ0
    simp only [AddMonoidAlgebra.coeff_zero, coeff_homogeneousComponent, hd₀_deg,
      ↓reduceIte] at hc_d0
    exact (MvPolynomial.mem_support_iff.mp hd₀_supp) hc_d0
  · intro a _ ha
    simp [Ne.symm ha]
  · exact fun hmem => absurd (Finset.mem_univ a₀) hmem

end Cslib.Circuits.BaurStrassenDegreeBound.Internal
