/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp

/-!
# Bounded relations among rational functions

Consider formal monomials with each exponent bounded by `M`.
Multiplying their evaluations by a fixed denominator power maps their span into
a space of smaller dimension. A nonzero element of the kernel gives a relation
of degree at most `M` times the number of functions.

For the image of a hypersurface, include its defining function in the family.
Remove the lowest power of its indeterminate and retain the resulting constant
coefficient in that indeterminate.

## Main definitions

* `Cslib.ForMathlib.MvPolynomial.rationalRelationDegreeBound` gives the cutoff for the monomial
  count.

## Main results

* `Cslib.ForMathlib.MvPolynomial.exists_bounded_rational_relation` bounds the degree of a relation
  via `Cslib.ForMathlib.MvPolynomial.rationalRelationDegreeBound`.
* `Cslib.ForMathlib.MvPolynomial.exists_bounded_relation_mod_span_singleton` gives a relation modulo
  one equation.
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial Finset

variable {k : Type*} [Field k]

/-- The degree budget obtained by counting monomials with bounded individual exponents.
Here `h` counts the independent variables, `r` counts the functions, and `D` bounds
the degrees of their common denominator and all numerators. -/
@[expose] def rationalRelationDegreeBound (h r D : ℕ) : ℕ :=
  r * (D * r + 1) ^ h

private theorem finrank_restrictDegree_eq {σ : Type*} [Fintype σ] (N : ℕ) :
    Module.finrank k (restrictDegree σ k N) = (N + 1) ^ Fintype.card σ := by
  classical
  let e : {m : σ →₀ ℕ // ∀ j, m j ≤ N} ≃ (σ → Fin (N + 1)) :=
    { toFun := fun m j => ⟨m.val j, Nat.lt_succ_of_le (m.property j)⟩
      invFun := fun v => ⟨Finsupp.equivFunOnFinite.symm (fun j => (v j).val),
        fun j => Nat.le_of_lt_succ (v j).isLt⟩
      left_inv := fun m => Subtype.ext (Finsupp.ext fun _ => rfl)
      right_inv := fun v => funext fun _ => Fin.ext rfl }
  unfold restrictDegree
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport k _)]
  change Nat.card {m : σ →₀ ℕ // ∀ j, m j ≤ N} = _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp

/-- When the number of rational functions exceeds the number of variables, they
satisfy a nonzero polynomial relation of explicitly bounded degree. -/
theorem exists_bounded_rational_relation {σ ι L : Type*} [Fintype σ] [Fintype ι]
    [Field L] [Algebra k L] (e : MvPolynomial σ k →ₐ[k] L)
    (P : ι → MvPolynomial σ k) (Q : MvPolynomial σ k) (hQ : e Q ≠ 0)
    (hr : Fintype.card σ < Fintype.card ι) (D : ℕ) (hP : ∀ i, (P i).totalDegree ≤ D)
    (hq : Q.totalDegree ≤ D) :
    ∃ F : MvPolynomial ι k, F ≠ 0 ∧
      F.totalDegree ≤ rationalRelationDegreeBound (Fintype.card σ) (Fintype.card ι) D ∧
      aeval (fun i => e (P i) / e Q) F = 0 := by
  classical
  let M := (D * Fintype.card ι + 1) ^ Fintype.card σ
  let B := Fintype.card ι * M
  have hM : 0 < M := pow_pos (Nat.succ_pos _) _
  have hbox (m : ι →₀ ℕ) (hm : ∀ i, m i ≤ M) : ∑ i, m i ≤ B :=
    (sum_le_card_nsmul _ _ M (fun i _ => hm i)).trans_eq (by simp [B])
  -- Clear all denominators at once. It suffices to bound the image of each monomial.
  let y (i : ι) := e (P i) / e Q
  let T : MvPolynomial ι k →ₗ[k] L := e Q ^ B • (aeval y).toLinearMap
  let U := restrictDegree ι k M
  let V := restrictDegree σ k (D * B)
  have hrange : LinearMap.range (T.domRestrict U) ≤ V.map e.toLinearMap := by
    dsimp only [U]
    rw [LinearMap.range_domRestrict, restrictDegree, restrictSupport_eq_span,
      Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    have hb := hbox m hm
    refine ⟨(∏ i, P i ^ m i) * Q ^ (B - ∑ i, m i), ?_, ?_⟩
    · apply restrictTotalDegree_le_restrictDegree
      rw [mem_restrictTotalDegree]
      refine (totalDegree_mul ..).trans ((Nat.add_le_add
        (totalDegree_finsetProd _ _) (totalDegree_pow _ _)).trans ?_)
      calc
        _ ≤ (∑ i, m i * D) + (B - ∑ i, m i) * D :=
          Nat.add_le_add (sum_le_sum fun i _ =>
            (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hP i))) (Nat.mul_le_mul_left _ hq)
        _ = _ := by rw [← sum_mul, ← add_mul, Nat.add_sub_of_le hb, mul_comm]
    · change e _ = e Q ^ B * aeval y (monomial m 1)
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [y, div_pow, prod_div_distrib, prod_pow_eq_pow_sum, map_one, one_mul, map_mul,
        map_prod, map_pow]
      rw [show e Q ^ B = e Q ^ (B - ∑ i, m i) * e Q ^ ∑ i, m i by
        rw [← pow_add, Nat.sub_add_cancel hb]]
      field_simp
  -- The box of input monomials has larger dimension than the image.
  have hker : LinearMap.ker (T.domRestrict U) ≠ ⊥ := by
    intro he
    have h := (Submodule.finrank_mono hrange).trans (Submodule.finrank_map_le e.toLinearMap V)
    rw [LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp he)] at h
    dsimp only [U, V] at h
    rw [finrank_restrictDegree_eq, finrank_restrictDegree_eq] at h
    refine (not_lt_of_ge h) ?_
    calc
      (D * B + 1) ^ Fintype.card σ ≤ ((D * Fintype.card ι + 1) * M) ^ Fintype.card σ := by
        apply Nat.pow_le_pow_left
        rw [add_mul, one_mul, mul_assoc]
        exact Nat.add_le_add_left hM _
      _ = M ^ (Fintype.card σ + 1) := by rw [mul_pow, pow_succ, mul_comm]
      _ ≤ M ^ Fintype.card ι := Nat.pow_le_pow_right hM hr
      _ < (M + 1) ^ Fintype.card ι := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)
  obtain ⟨F, hF, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨F.val, fun h => hne (Subtype.ext h), ?_, ?_⟩
  · rw [totalDegree, Finset.sup_le_iff]
    intro m hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact hbox m ((mem_restrictDegree _ _ _).mp F.property m hm)
  · change e Q ^ B * aeval y F.val = 0 at hF
    exact (mul_eq_zero.mp hF).resolve_left (pow_ne_zero _ hQ)

/-- A relation involving a nonzero function `b` gives a relation among the other
functions modulo `b`, with no increase in total degree. -/
theorem exists_relation_mod_span_singleton_of_aeval_eq_zero
    {k R ι : Type*} [CommRing k] [CommRing R] [NoZeroDivisors R] [Algebra k R]
    (f : ι → R) {b : R} (hb : b ≠ 0)
    (F : MvPolynomial (Option ι) k) (hF : F ≠ 0)
    (hzero : aeval (fun i => i.elim b f) F = 0) :
    ∃ G : MvPolynomial ι k, G ≠ 0 ∧ G.totalDegree ≤ F.totalDegree ∧
      aeval f G ∈ Ideal.span {b} := by
  let P := optionEquivLeft k ι F
  have hP : P ≠ 0 := (map_ne_zero_iff _ (optionEquivLeft k ι).injective).mpr hF
  let n := P.natTrailingDegree
  let e : Polynomial (MvPolynomial ι k) →ₐ[k] R := Polynomial.aevalTower (aeval f) b
  have he : e.comp (optionEquivLeft k ι).toAlgHom = aeval (fun i => i.elim b f) := by
    apply algHom_ext
    rintro (_ | i) <;> simp [e]
  have hz : e P = 0 := DFunLike.congr_fun he F ▸ hzero
  have hdvd : (Polynomial.X : Polynomial (MvPolynomial ι k)) ^ n ∣ P :=
    Polynomial.X_pow_dvd_iff.mpr (fun _ hi => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi)
  obtain ⟨Q, hQ⟩ := hdvd
  have hqz : e Q = 0 := by
    rw [hQ, map_mul, map_pow, Polynomial.aevalTower_X] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hb)
  have hcoeff : P.coeff n = Q.coeff 0 := by
    rw [hQ]
    simpa only [Nat.zero_add] using Polynomial.coeff_X_pow_mul Q n 0
  refine ⟨P.coeff n, Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP,
    totalDegree_coeff_optionEquivLeft_le k ι F n, ?_⟩
  rw [hcoeff, Ideal.mem_span_singleton]
  have hd := congrArg e (Polynomial.X_mul_divX_add Q)
  rw [map_add, map_mul, Polynomial.aevalTower_X, Polynomial.aevalTower_C, hqz] at hd
  exact ⟨-e Q.divX, (eq_neg_of_add_eq_zero_right hd).trans (mul_neg _ _).symm⟩

/-- A family with at least as many functions as variables admits a bounded relation
modulo a nonzero element defined by a bounded rational function. The functions
are elements of a commutative ring embedded in the field used to represent their
rational expressions. The relation holds modulo the principal hypersurface ideal. -/
theorem exists_bounded_relation_mod_span_singleton
    {σ ι R L : Type*} [Fintype σ] [Fintype ι] [CommRing R] [Algebra k R]
    [Field L] [Algebra k L] (e : MvPolynomial σ k →ₐ[k] L)
    (φ : R →ₐ[k] L) (hφ : Function.Injective φ) (f : ι → R) {b : R} (hb : b ≠ 0)
    (P : Option ι → MvPolynomial σ k) (Q : MvPolynomial σ k) (D : ℕ)
    (hQ : e Q ≠ 0)
    (hr : Fintype.card σ ≤ Fintype.card ι)
    (hP : ∀ i, (P i).totalDegree ≤ D) (hq : Q.totalDegree ≤ D)
    (hfrac : ∀ i : Option ι, φ (i.elim b f) = e (P i) / e Q) :
    ∃ G : MvPolynomial ι k, G ≠ 0 ∧
      G.totalDegree ≤ rationalRelationDegreeBound (Fintype.card σ) (Fintype.card (Option ι)) D ∧
      aeval f G ∈ Ideal.span {b} := by
  obtain ⟨F, hF, hdeg, hf⟩ := exists_bounded_rational_relation e P Q hQ
    (by simpa only [Fintype.card_option, Nat.lt_succ_iff] using hr) D hP hq
  have hz : aeval (fun i => i.elim b f) F = 0 := by
    apply hφ
    rw [map_zero, comp_aeval_apply]
    exact (funext hfrac).symm ▸ hf
  have : NoZeroDivisors R := hφ.noZeroDivisors φ (map_zero φ) (map_mul φ)
  obtain ⟨G, hG, hGdeg, hg⟩ := exists_relation_mod_span_singleton_of_aeval_eq_zero f hb F hF hz
  exact ⟨G, hG, hGdeg.trans hdeg, hg⟩

end Cslib.ForMathlib.MvPolynomial
