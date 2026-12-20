/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.RingTheory.MvPolynomial.HyperplaneFiltration
public import Mathlib.RingTheory.LaurentSeries

/-!
# Pole order and the Hilbert function of a parametrized curve

If the dimension of the degree-N coordinate functions is bounded by DN+C, a quotient
of degree-e polynomials has pole order at most eD at a normalized branch. The proof
counts independent elements with distinct orders after clearing common denominators.
This gives the local pole estimate used in Section 18 of [OpenAI2026HamiltonianPermanent].
-/

public section

open scoped LaurentSeries
open Finset MvPolynomial Cslib.ForMathlib.MvPolynomial

namespace Cslib.ForMathlib.LaurentSeries

variable {k κ I σ : Type*} [Field k] [Field κ] [Algebra k κ⸨X⸩]

private theorem independent_of_orders [Finite I] (w : I → κ⸨X⸩) (hw : ∀ i, w i ≠ 0)
    (ho : Function.Injective fun i => (w i).order)
    (hc : ∀ a : k, a ≠ 0 → (algebraMap k κ⸨X⸩ a).order = 0) : LinearIndependent k w := by
  classical
  let := Fintype.ofFinite I
  refine Fintype.linearIndependent_iff.mpr fun c he i => ?_
  by_contra hi
  let S := univ.filter fun j => c j ≠ 0
  have hiS : i ∈ S := mem_filter.mpr ⟨mem_univ _, hi⟩
  obtain ⟨j, hj, hmin⟩ := S.exists_min_image (fun a => (w a).order) ⟨i, hiS⟩
  have hne : c j ≠ 0 := (mem_filter.mp hj).2
  have ord (a : I) (ha : c a ≠ 0) :
      (c a • w a).order = (w a).order := by
    have hca : algebraMap k κ⸨X⸩ (c a) ≠ 0 := (map_ne_zero _).mpr ha
    rw [Algebra.smul_def, HahnSeries.order_mul hca (hw a), hc _ ha, zero_add]
  have he' := congrArg (fun x : κ⸨X⸩ => x.coeff (w j).order) he
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at he'
  rw [Finset.sum_eq_single j] at he'
  · rw [← ord j hne, HahnSeries.coeff_order_eq_zero, smul_eq_zero] at he'
    exact he'.elim hne (hw j)
  · intro a _ haj
    by_cases ha : c a = 0
    · simp [ha]
    · apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [ord a ha]
      exact lt_of_le_of_ne (hmin a (mem_filter.mpr ⟨mem_univ _, ha⟩)) (fun h => haj (ho h).symm)
  · simp

private theorem card_le_of_order_family [Fintype I] [Finite σ] (x : σ → κ⸨X⸩)
    (P : I → MvPolynomial σ k) (N : ℕ) (hN : ∀ i, (P i).totalDegree ≤ N)
    (hnz : ∀ i, aeval x (P i) ≠ 0) (hinj : Function.Injective fun i => (aeval x (P i)).order)
    (hc : ∀ a : k, a ≠ 0 → (algebraMap k κ⸨X⸩ a).order = 0) :
    Fintype.card I ≤ Module.finrank k (evalFiltration k x N) := by
  let W := evalFiltration k x N
  let f (i : I) : W := ⟨aeval x (P i), P i, (mem_restrictTotalDegree _ _ _).mpr (hN i), rfl⟩
  have hlin : LinearIndependent k f := .of_comp W.subtype (independent_of_orders _ hnz hinj hc)
  have : Module.Finite k W := inferInstanceAs (Module.Finite k (Submodule.map _ _))
  exact hlin.fintype_card_le_finrank

private noncomputable def powerPair (P Q : MvPolynomial σ k) (n i : ℕ) := P ^ i * Q ^ (n - i)

private theorem degree_powerPair {P Q : MvPolynomial σ k} {e n i : ℕ} (hi : i ≤ n)
    (hp : P.totalDegree ≤ e) (hq : Q.totalDegree ≤ e) :
    (powerPair P Q n i).totalDegree ≤ n * e := by
  apply (totalDegree_mul _ _).trans
  grw [totalDegree_pow, totalDegree_pow, hp, hq, ← Nat.add_mul, Nat.add_sub_of_le hi]

private theorem order_powerPair (x : σ → κ⸨X⸩) (P Q : MvPolynomial σ k)
    (hp : aeval x P ≠ 0) (hq : aeval x Q ≠ 0) {n i : ℕ} (hi : i ≤ n) :
    (aeval x (powerPair P Q n i)).order =
      n * (aeval x Q).order + i * ((aeval x P).order - (aeval x Q).order) := by
  simp only [powerPair, map_mul, map_pow,
    HahnSeries.order_mul (pow_ne_zero _ hp) (pow_ne_zero _ hq),
    HahnSeries.order_pow, nsmul_eq_mul, Nat.cast_sub hi]
  ring

private theorem distinct_orders (A n : ℕ) (hA : 0 < A) (B : ℤ) :
    Function.Injective fun i : Fin (n + 1) × Fin A => B - (i.1 : ℕ) * (A : ℤ) + (i.2 : ℕ) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ he
  dsimp at he
  have h : -(i : ℤ) * A + j = -(i' : ℤ) * A + j' := by linarith
  have hm := congrArg (fun z : ℤ => z % A) h
  have hj : (j : ℤ) = j' := by
    have hj0 (l : Fin A) : (l : ℤ) % (A : ℤ) = l :=
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast l.isLt)
    simpa only [Int.add_comm (_ * _), Int.add_mul_emod_self_right, hj0] using hm
  have hi : (i : ℤ) * A = (i' : ℤ) * A := by linarith
  exact Prod.ext (Fin.ext (by exact_mod_cast (mul_right_cancel₀ (by positivity : (A : ℤ) ≠ 0) hi)))
    (Fin.ext (by exact_mod_cast hj))

/-- A slope bound D for the Hilbert function of the branch coordinate ring bounds the
pole order of a quotient of degree-e polynomials by De. A uniformizer is given as a
quotient of two coordinate polynomials, with no restriction on their degrees. -/
theorem pole_order_le_of_hilbert_bound [Finite σ] (x : σ → κ⸨X⸩) {D C e : ℕ}
    (hHilb : ∀ N, Module.finrank k (evalFiltration k x N) ≤ D * N + C)
    (hc : ∀ a : k, a ≠ 0 → (algebraMap k κ⸨X⸩ a).order = 0)
    (U V : MvPolynomial σ k) (hu : aeval x U ≠ 0) (hv : aeval x V ≠ 0)
    (hs : (aeval x U).order - (aeval x V).order = 1)
    (P Q : MvPolynomial σ k) (hp : P.totalDegree ≤ e) (hq : Q.totalDegree ≤ e)
    (hne : aeval x Q ≠ 0) : -(D * e : ℕ) ≤ (aeval x P / aeval x Q).order := by
  classical
  by_cases hP : aeval x P = 0
  · rw [hP, zero_div, HahnSeries.order_zero]; exact neg_nonpos.mpr (by positivity)
  let z := aeval x P / aeval x Q
  have hz : z ≠ 0 := div_ne_zero hP hne
  have hdiff : (aeval x P).order - (aeval x Q).order = z.order := by
    have h := HahnSeries.order_mul hz hne
    rw [show z * aeval x Q = aeval x P from div_mul_cancel₀ _ hne] at h
    omega
  by_contra! bad
  let A := (-z.order).toNat
  have hbad : D * e < A := by dsimp [A, z]; omega
  have hA : 0 < A := by omega
  have hcast : (A : ℤ) = -z.order := Int.toNat_of_nonneg (by dsimp [z]; omega)
  let b := max U.totalDegree V.totalDegree
  let n := D * (A * b) + C + 1
  let F (i : Fin (n + 1) × Fin A) := powerPair P Q n i.1 * powerPair U V A i.2
  have bound (i) : (F i).totalDegree ≤ n * e + A * b :=
    (totalDegree_mul _ _).trans (add_le_add (degree_powerPair (by omega : i.1.val ≤ n) hp hq)
      (degree_powerPair i.2.isLt.le (le_max_left ..) (le_max_right ..)))
  have hnz (i) : aeval x (F i) ≠ 0 := by simp [F, powerPair, hP, hne, hu, hv]
  let B := n * (aeval x Q).order + A * (aeval x V).order
  have order (i) : (aeval x (F i)).order = B - i.1.val * (A : ℤ) + i.2.val := by
    rw [show F i = _ from rfl, map_mul, HahnSeries.order_mul (by simp [powerPair, hP, hne])
      (by simp [powerPair, hu, hv]), order_powerPair x P Q hP hne (by omega),
      order_powerPair x U V hu hv i.2.isLt.le, hdiff, hs]
    dsimp [B]
    rw [hcast]
    ring
  have hinj : Function.Injective fun i => (aeval x (F i)).order := by
    intro i j h
    exact distinct_orders A n hA B ((order i).symm.trans (h.trans (order j)))
  have h := (card_le_of_order_family x F _ bound hnz hinj hc).trans (hHilb _)
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  have lower := Nat.mul_le_mul_left n hbad
  dsimp only [n] at h lower
  nlinarith

end Cslib.ForMathlib.LaurentSeries
