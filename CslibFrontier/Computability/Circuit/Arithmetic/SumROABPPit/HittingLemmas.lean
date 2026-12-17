/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Defs
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Generator
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.IndividualDegreeEval
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Pairwise Algebraic Independence and Deterministic Simplex-Grid Hitting

This module establishes the two foundational algebraic hitting lemmas used across all fields
(zero characteristic, prime characteristic including `ZMod 2`, and imperfect fields such as
`FractionRing (ZMod p)[X]`):

1. **Pairwise Algebraic Independence:** `algebraicIndependent_pair_of_linearIndependent`,
   yielding `svGen_pair_algebraicIndependent` and `svGen_coord_transcendental`.
2. **Deterministic Simplex-Grid Hitting:** `exists_simplex_eval_ne_zero` and
   `isHittingSet_svHittingSet_of_aeval_ne_zero`.

## Main definitions

* `zTotalDegree`: total degree restricted to the `z`-variables (`Sum.inr`) of
  `MvPolynomial (Fin K ⊕ Fin K) E`.

## Main results

* `algebraicIndependent_pair_of_linearIndependent`: for `E`-linearly independent `p₁, p₂ ∈ E[X]`
  and any shifts `b₁, b₂ ∈ E`, `v * p₁(u) + b₁` and `v * p₂(u) + b₂` are algebraically
  independent over `E` (handling the `m' = 0` leading-term case explicitly).
* `svGen_pair_algebraicIndependent`: distinct coordinates of `svGen α K` (`1 ≤ K`, injective `α`)
  are pairwise algebraically independent over `E`.
* `exists_simplex_eval_ne_zero`: every nonzero `P ∈ E[Fin K ⊕ Fin K]` with individual `y`-degree
  `≤ D_y` and total `z`-degree `≤ D_z` does not vanish on `A^K × simplexFinset K D_z` when
  `D_y + 1 ≤ A.card` and `b` is injective on `Finset.range (D_z + 1)`.
* `isHittingSet_svHittingSet_of_aeval_ne_zero`: turns formal nonvanishing on `svGen α K` into
  canonical `IsHittingSet (svHittingSet α K D A b)`.
-/

public section

open scoped Polynomial BigOperators

namespace Cslib.Circuits.Arithmetic.SumROABPPit

open Finset MvPolynomial

/-! ### §1. Pairwise Algebraic Independence (All Fields) -/

private theorem homogeneous_relation_eq_zero {E : Type*} [Field E] {p₁ p₂ : E[X]}
    (hli : LinearIndependent E ![p₁, p₂]) (m : ℕ) (c : ℕ → E)
    (hrel : ∑ a ∈ Finset.range (m + 1), Polynomial.C (c a) * p₁ ^ a * p₂ ^ (m - a) = 0) :
    ∀ a ≤ m, c a = 0 := by
  classical
  have hp₁ : p₁ ≠ 0 := hli.ne_zero 0
  have hp₂ : p₂ ≠ 0 := hli.ne_zero 1
  set g : E[X] := EuclideanDomain.gcd p₁ p₂
  have hg_ne : g ≠ 0 := fun h => hp₁ (EuclideanDomain.gcd_eq_zero_iff.1 h).1
  obtain ⟨f, hf⟩ := EuclideanDomain.gcd_dvd_left p₁ p₂
  obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right p₁ p₂
  have hq_ne : q ≠ 0 := fun h => hp₂ (by rw [hq, h, mul_zero])
  have hcop : IsCoprime q f := by
    refine ⟨EuclideanDomain.gcdB p₁ p₂, EuclideanDomain.gcdA p₁ p₂, ?_⟩
    apply mul_left_cancel₀ hg_ne
    rw [mul_one, mul_add]
    calc
      g * (EuclideanDomain.gcdB p₁ p₂ * q) + g * (EuclideanDomain.gcdA p₁ p₂ * f)
          = (g * f) * EuclideanDomain.gcdA p₁ p₂ + (g * q) * EuclideanDomain.gcdB p₁ p₂ := by ring
      _ = p₁ * EuclideanDomain.gcdA p₁ p₂ + p₂ * EuclideanDomain.gcdB p₁ p₂ := by rw [← hf, ← hq]
      _ = g := (EuclideanDomain.gcd_eq_gcd_ab p₁ p₂).symm
  have hfq : ∑ a ∈ Finset.range (m + 1), Polynomial.C (c a) * f ^ a * q ^ (m - a) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero m hg_ne)
    rw [mul_zero, Finset.mul_sum, ← hrel]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ham : a ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have hpow : g ^ a * g ^ (m - a) = g ^ m := by rw [← pow_add, Nat.add_sub_cancel' ham]
    rw [show p₁ = g * f from hf, show p₂ = g * q from hq, mul_pow, mul_pow, ← hpow]
    ring
  by_contra hne
  push Not at hne
  set S : Finset ℕ := (Finset.range (m + 1)).filter fun a => c a ≠ 0
  have hSne : S.Nonempty := let ⟨a, ham, hca⟩ := hne
    ⟨a, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le ham), hca⟩⟩
  set m' := S.max' hSne
  have hm'_mem : m' ∈ S := Finset.max'_mem S hSne
  have hm'_le : m' ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hm'_mem).1)
  have hcm' : c m' ≠ 0 := (Finset.mem_filter.1 hm'_mem).2
  have htrunc : ∑ a ∈ Finset.range (m' + 1), Polynomial.C (c a) * f ^ a * q ^ (m' - a) = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero (m - m') hq_ne)
    rw [zero_mul, Finset.sum_mul, ← hfq,
      ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm'_le))]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have ha' : a ≤ m' := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      rw [mul_assoc, ← pow_add, show m' - a + (m - m') = m - a by omega]
    · intro a ha han
      have hca0 : c a = 0 := by_contra fun hca =>
        not_le.2 (by simp only [Finset.mem_range] at han; omega : m' < a)
          (Finset.le_max' S a (Finset.mem_filter.2 ⟨ha, hca⟩))
      rw [hca0, map_zero, zero_mul, zero_mul]
  cases hm'0 : m' with
  | zero =>
    rw [hm'0, Finset.sum_range_one, pow_zero, pow_zero, mul_one, mul_one,
      Polynomial.C_eq_zero] at htrunc
    exact hcm' (hm'0 ▸ htrunc)
  | succ k =>
    rw [hm'0, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at htrunc
    have hck1 : c (k + 1) ≠ 0 := hm'0 ▸ hcm'
    have hqdvd_f : q ∣ f ^ (k + 1) := by
      refine ((Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hck1)).dvd_mul_left).1 ?_
      rw [eq_neg_of_add_eq_zero_right htrunc]
      refine dvd_neg.2 (Finset.dvd_sum fun a ha => ?_)
      have hak : a ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      rw [show k + 1 - a = (k - a) + 1 by omega, pow_succ]
      exact dvd_mul_of_dvd_right (dvd_mul_left q _) _
    have hq_deg : q.natDegree = 0 := by
      obtain ⟨u, v, huv⟩ := hcop.pow_right (n := k + 1)
      exact Polynomial.natDegree_eq_zero_of_isUnit
        (isUnit_of_dvd_one (huv ▸ dvd_add (dvd_mul_left q u) (dvd_mul_of_dvd_right hqdvd_f v)))
    have hf_deg_pos : 1 ≤ f.natDegree := by
      by_contra hfd
      have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
      have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
      have hq0 : q.coeff 0 ≠ 0 := fun h => hq_ne (by rw [hqC, h, map_zero])
      have hdep := Fintype.linearIndependent_iff.1 hli ![q.coeff 0, -f.coeff 0] (by
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Polynomial.smul_eq_C_mul, map_neg]
        set fc : E := f.coeff 0
        set qc : E := q.coeff 0
        rw [show p₁ = g * Polynomial.C fc by rw [hf, hfC],
          show p₂ = g * Polynomial.C qc by rw [hq, hqC]]
        ring)
      exact hq0 (hdep 0)
    have htop_deg : (Polynomial.C (c (k + 1)) * f ^ (k + 1)).natDegree = (k + 1) * f.natDegree := by
      rw [Polynomial.natDegree_C_mul hck1, Polynomial.natDegree_pow]
    have hrest_deg : (∑ a ∈ Finset.range (k + 1),
        Polynomial.C (c a) * f ^ a * q ^ (k + 1 - a)).natDegree < (k + 1) * f.natDegree := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨by positivity, fun a ha => ?_⟩
      have hak : a ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      have hterm : (Polynomial.C (c a) * f ^ a * q ^ (k + 1 - a)).natDegree ≤ a * f.natDegree := by
        nat_degree
      exact hterm.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    have hdeg_eq : (Polynomial.C (c (k + 1)) * f ^ (k + 1)).natDegree =
        (∑ a ∈ Finset.range (k + 1), Polynomial.C (c a) * f ^ a * q ^ (k + 1 - a)).natDegree := by
      rw [eq_neg_of_add_eq_zero_right htrunc, Polynomial.natDegree_neg]
    omega

private theorem fin2_finsupp_eq_single_add (d : Fin 2 →₀ ℕ) :
    Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 1) = d := by
  ext i
  fin_cases i <;> simp

private theorem fin2_single_add_inj {a b c d : ℕ} :
    Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b =
      Finsupp.single 0 c + Finsupp.single 1 d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp only [add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add, add_zero] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **Pairwise algebraic independence (all fields):** For any field `E`, any `E`-linearly
independent polynomials `p₁, p₂ ∈ E[X]`, and any shifts `b₁, b₂ ∈ E`, `v * p₁(u) + b₁` and
`v * p₂(u) + b₂` in `E[u, v]` are algebraically independent over `E`. -/
theorem algebraicIndependent_pair_of_linearIndependent {E : Type*} [Field E]
    {p₁ p₂ : E[X]} (hli : LinearIndependent E ![p₁, p₂]) (b₁ b₂ : E) :
    AlgebraicIndependent E ![(X 1 : MvPolynomial (Fin 2) E) * Polynomial.aeval (X 0) p₁ + C b₁,
        (X 1 : MvPolynomial (Fin 2) E) * Polynomial.aeval (X 0) p₂ + C b₂] := by
  classical
  rw [algebraicIndependent_iff]
  intro H hH
  set H' : MvPolynomial (Fin 2) E := MvPolynomial.aeval ![X 0 + C b₁, X 1 + C b₂] H
  have hH'_eval : MvPolynomial.aeval ![(X 1 : MvPolynomial (Fin 2) E) * Polynomial.aeval (X 0) p₁,
        (X 1 : MvPolynomial (Fin 2) E) * Polynomial.aeval (X 0) p₂] H' = 0 := by
    rw [← hH, ← AlgHom.comp_apply]
    exact congrArg (fun f : MvPolynomial (Fin 2) E →ₐ[E] _ => f H)
      (MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp)
  have hcs : ∀ (q : E[X]) (r k m : ℕ),
      ((X 1 : MvPolynomial (Fin 2) E) ^ r * Polynomial.aeval (X 0) q).coeff
        (Finsupp.single 0 k + Finsupp.single 1 m) = if r = m then q.coeff k else 0 := by
    intro q r k m
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      have hadd : (X 1 ^ r * Polynomial.aeval (X 0) (q₁ + q₂) : MvPolynomial (Fin 2) E) =
          X 1 ^ r * Polynomial.aeval (X 0) q₁ + X 1 ^ r * Polynomial.aeval (X 0) q₂ := by
        rw [map_add, mul_add]
      rw [hadd, AddMonoidAlgebra.coeff_add, add_apply, ih₁, ih₂, Polynomial.coeff_add]
      split_ifs <;> simp
    | monomial j c =>
      rw [Polynomial.aeval_monomial, algebraMap_eq, C_mul_X_pow_eq_monomial,
        X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_comm (Finsupp.single (1 : Fin 2) r),
        coeff_monomial, Polynomial.coeff_monomial]
      simp only [fin2_single_add_inj]
      by_cases hrm : m = r
      · subst hrm; simp [Finsupp.single_apply]
      · simp [hrm, Ne.symm hrm]
  have hH'_zero : H' = 0 := by
    ext d
    change H'.coeff d = 0
    set m : ℕ := d 0 + d 1
    have hrel : ∑ a ∈ Finset.range (m + 1),
        Polynomial.C (H'.coeff (Finsupp.single 0 a + Finsupp.single 1 (m - a))) *
          p₁ ^ a * p₂ ^ (m - a) = 0 := by
      ext k
      rw [Polynomial.coeff_zero]
      have hk := congrArg (fun Q : MvPolynomial (Fin 2) E =>
        Q.coeff (Finsupp.single 0 k + Finsupp.single 1 m)) hH'_eval
      rw [show (0 : MvPolynomial (Fin 2) E).coeff _ = 0 from rfl,
        MvPolynomial.as_sum H', map_sum, coeff_sum] at hk
      have hterm : ∀ e : Fin 2 →₀ ℕ, (MvPolynomial.aeval
            ![(X 1 : MvPolynomial (Fin 2) E) * Polynomial.aeval (X 0) p₁,
              (X 1 : MvPolynomial (Fin 2) E) * Polynomial.aeval (X 0) p₂]
            (monomial e (H'.coeff e))).coeff (Finsupp.single 0 k + Finsupp.single 1 m) =
          if e 0 + e 1 = m then (Polynomial.C (H'.coeff e) * p₁ ^ (e 0) * p₂ ^ (e 1)).coeff k
          else 0 := fun e => by
        rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_pow]
        set poly0 : E[X] := Polynomial.C (H'.coeff e) * p₁ ^ (e 0) * p₂ ^ (e 1)
        have hrew : C (H'.coeff e) *
            ((X 1 : MvPolynomial (Fin 2) E) ^ (e 0) * Polynomial.aeval (X 0) p₁ ^ (e 0) *
              (X 1 ^ (e 1) * Polynomial.aeval (X 0) p₂ ^ (e 1))) =
            X 1 ^ (e 0 + e 1) * Polynomial.aeval (X 0) poly0 := by
          simp only [poly0, map_mul, map_pow, Polynomial.aeval_C, algebraMap_eq, pow_add]
          ring
        rw [hrew, hcs poly0 (e 0 + e 1) k m]
      simp_rw [hterm] at hk
      rw [show (∑ a ∈ Finset.range (m + 1),
          Polynomial.C (H'.coeff (Finsupp.single 0 a + Finsupp.single 1 (m - a))) *
            p₁ ^ a * p₂ ^ (m - a)).coeff k = ∑ a ∈ Finset.range (m + 1),
          (Polynomial.C (H'.coeff (Finsupp.single 0 a + Finsupp.single 1 (m - a))) *
            p₁ ^ a * p₂ ^ (m - a)).coeff k from map_sum (Polynomial.lcoeff E k) _ _, ← hk]
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij_ne_zero (fun e _ _ => e 0)
        (fun e he _ => Finset.mem_range.2 (by have := (Finset.mem_filter.1 he).2; omega))
        (fun e₁ he₁ _ e₂ he₂ _ h0 => Finsupp.ext fun i => by
          have hm₁ := (Finset.mem_filter.1 he₁).2
          have hm₂ := (Finset.mem_filter.1 he₂).2
          fin_cases i
          · exact h0
          · change e₁ 1 = e₂ 1
            omega)
        (fun a ha hne => by
          let e : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 (m - a)
          have ham : a ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
          have he0 : e 0 = a := by simp [e]
          have he1 : e 1 = m - a := by simp [e]
          have hce : H'.coeff e ≠ 0 := fun hz =>
            hne (by rw [hz, map_zero, zero_mul, zero_mul, Polynomial.coeff_zero])
          exact ⟨e, Finset.mem_filter.2 ⟨mem_support_iff.2 hce, by omega⟩, by rwa [he0, he1], he0⟩)
        (fun e he _ => by
          have hm' := (Finset.mem_filter.1 he).2
          rw [show m - e 0 = e 1 by omega, fin2_finsupp_eq_single_add e])
    have h0 := homogeneous_relation_eq_zero hli m
      (fun a => H'.coeff (Finsupp.single 0 a + Finsupp.single 1 (m - a))) hrel
      (d 0) (Nat.le_add_right _ _)
    rwa [show m - d 0 = d 1 by omega, fin2_finsupp_eq_single_add d] at h0
  have hinv : MvPolynomial.aeval ![X 0 - C b₁, X 1 - C b₂] H' = H := by
    dsimp only [H']
    rw [← AlgHom.comp_apply,
      show (MvPolynomial.aeval ![X 0 - C b₁, X 1 - C b₂]).comp
        (MvPolynomial.aeval ![X 0 + C b₁, X 1 + C b₂]) = AlgHom.id E (MvPolynomial (Fin 2) E) from
          MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp, AlgHom.id_apply]
  rw [← hinv, hH'_zero, map_zero]

/-- Distinct Lagrange basis polynomials for injective `α` are `E`-linearly independent. -/
private theorem linearIndependent_lagrangeBasis_pair {E : Type*} [Field E] {n : ℕ}
    {α : Fin n → E} (hα : Function.Injective α) {i j : Fin n} (hij : i ≠ j) :
    LinearIndependent E ![lagrangeBasis α i, lagrangeBasis α j] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h1 := congrArg (Polynomial.eval (α i)) hg
  have h2 := congrArg (Polynomial.eval (α j)) hg
  rw [Fin.sum_univ_two] at h1 h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_zero,
    lagrangeBasis_eval_self, lagrangeBasis_eval_ne α hij, lagrangeBasis_eval_ne α hij.symm,
    mul_zero, add_zero, zero_add] at h1 h2
  intro k
  fin_cases k
  · exact (mul_eq_zero.1 h1).resolve_right (lagrangeScale_ne_zero hα i)
  · exact (mul_eq_zero.1 h2).resolve_right (lagrangeScale_ne_zero hα j)

/-- For distinct `i ≠ j` and any `K ≥ 1`, `svGen α K i` and `svGen α K j` are algebraically
independent over `E`. -/
theorem svGen_pair_algebraicIndependent {E : Type*} [Field E] {n K : ℕ} (hK : 1 ≤ K)
    {α : Fin n → E} (hα : Function.Injective α) {i j : Fin n} (hij : i ≠ j) :
    AlgebraicIndependent E ![svGen α K i, svGen α K j] := by
  rw [algebraicIndependent_iff]
  intro H hH
  let proj : MvPolynomial (Fin K ⊕ Fin K) E →ₐ[E] MvPolynomial (Fin 2) E :=
    MvPolynomial.aeval fun v =>
      match v with
      | Sum.inl k => if k.val = 0 then X 0 else 0
      | Sum.inr k => if k.val = 0 then X 1 else 0
  have hproj_sv : ∀ r : Fin n, proj (svGen α K r) =
      (X 1 : MvPolynomial (Fin 2) E) * Polynomial.aeval (X 0) (lagrangeBasis α r) := by
    intro r
    rw [svGen, map_sum, Finset.sum_eq_single (⟨0, hK⟩ : Fin K)]
    · rw [map_mul]
      simp only [proj, aeval_X, ↓reduceIte]
      congr 1
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
        Polynomial.eval₂_eq_sum_range, map_sum]
      exact Finset.sum_congr rfl fun k _ => by simp [algebraMap_eq]
    · intro k _ hk
      have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
      simp [proj, hk0]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  have h0 : MvPolynomial.aeval
      ![(X 1 : MvPolynomial (Fin 2) E) * Polynomial.aeval (X 0) (lagrangeBasis α i) + C 0,
        (X 1 : MvPolynomial (Fin 2) E) * Polynomial.aeval (X 0) (lagrangeBasis α j) + C 0]
      H = 0 := by
    have hcomp := congrArg proj hH
    rw [map_zero, ← AlgHom.comp_apply] at hcomp
    convert hcomp using 1
    congr 1
    ext k
    fin_cases k <;> simp [hproj_sv]
  exact (algebraicIndependent_iff.1 (algebraicIndependent_pair_of_linearIndependent
      (linearIndependent_lagrangeBasis_pair hα hij) 0 0)) H h0

/-- For any coordinate `i` and any `K ≥ 1`, `svGen α K i` is transcendental over `E`. -/
theorem svGen_coord_transcendental {E : Type*} [Field E] {n K : ℕ} (hK : 1 ≤ K)
    {α : Fin n → E} (hα : Function.Injective α) (i : Fin n) {q : E[X]} (hq : q ≠ 0) :
    Polynomial.aeval (svGen α K i) q ≠ 0 := by
  let proj : MvPolynomial (Fin K ⊕ Fin K) E →ₐ[E] E[X] := MvPolynomial.aeval fun v =>
      match v with
      | Sum.inl k => if k.val = 0 then Polynomial.C (α i) else 0
      | Sum.inr k => if k.val = 0 then Polynomial.C (lagrangeScale α i)⁻¹ * Polynomial.X else 0
  have hproj : proj (svGen α K i) = Polynomial.X := by
    rw [svGen, map_sum, Finset.sum_eq_single (⟨0, hK⟩ : Fin K)]
    · rw [map_mul]
      have hpe : proj (Polynomial.aeval (X (Sum.inl ⟨0, hK⟩)) (lagrangeBasis α i)) =
          Polynomial.C (lagrangeScale α i) := by
        rw [← lagrangeBasis_eval_self, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
          Polynomial.eval_eq_sum_range, map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => by simp [proj, algebraMap_eq]
      rw [hpe]
      simp only [proj, aeval_X, ↓reduceIte]
      calc
        Polynomial.C (lagrangeScale α i)⁻¹ * Polynomial.X * Polynomial.C (lagrangeScale α i)
            = Polynomial.C ((lagrangeScale α i)⁻¹ * lagrangeScale α i) * Polynomial.X := by
              rw [map_mul]
              ring
        _ = Polynomial.X := by
              rw [inv_mul_cancel₀ (lagrangeScale_ne_zero hα i), map_one, one_mul]
    · intro k _ hk
      have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
      simp [proj, hk0]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  intro hzero
  apply hq
  have hp := congrArg proj hzero
  rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum] at hp
  have hsum : ∑ k ∈ Finset.range (q.natDegree + 1), Polynomial.C (q.coeff k) * Polynomial.X ^ k =
      0 := by
    refine (Finset.sum_congr rfl fun k _ => ?_).trans hp
    simp only [map_mul, map_pow, algebraMap_eq, hproj, proj, aeval_C]
    rfl
  rwa [← Polynomial.as_sum_range_C_mul_X_pow q] at hsum

/-! ### §2. Deterministic Simplex-Grid Hitting Lemma -/

private theorem exists_eval_ne_zero_of_image {α R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] (q : R[X]) (hq : q ≠ 0) (s : Finset α) (f : α → R)
    (hcard : q.natDegree < (s.image f).card) : ∃ x ∈ s, q.eval (f x) ≠ 0 := by
  by_contra hall
  push Not at hall
  refine hq (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q (s.image f) ?_ hcard)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  exact hall x hx

private theorem exists_box_eval_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {K D_y : ℕ} {P : MvPolynomial (Fin K) R} (hP : P ≠ 0)
    (hdeg : ∀ j : Fin K, P.degreeOf j ≤ D_y) {A : Finset R} (hA : D_y + 1 ≤ A.card) :
    ∃ a : Fin K → R, (∀ j, a j ∈ A) ∧ MvPolynomial.eval a P ≠ 0 := by
  classical
  have hpos : 0 < ((Fintype.piFinset fun _ : Fin K => A).filter fun z =>
      MvPolynomial.eval z P ≠ 0).card :=
    lt_of_lt_of_le
      (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ =>
        Nat.ne_of_gt (Nat.sub_pos_of_lt (Nat.lt_of_succ_le hA))))
      (MvPolynomial.card_filter_eval_ne_zero_piFinset_ge A hP hdeg)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter, Fintype.mem_piFinset] at ha
  exact ⟨a, ha.1, ha.2⟩

private theorem exists_simplex_z_eval_ne_zero {E : Type*} [CommRing E] [IsDomain E]
    {K D_z : ℕ} {Q : MvPolynomial (Fin K) E} (hQ : Q ≠ 0) (hdeg : Q.totalDegree ≤ D_z)
    {b : ℕ → E} (hb : Set.InjOn b (Finset.range (D_z + 1))) :
    ∃ e ∈ simplexFinset K D_z, MvPolynomial.eval (fun j => b (e j)) Q ≠ 0 := by
  classical
  induction K generalizing D_z with
  | zero =>
    refine ⟨Fin.elim0, mem_simplexFinset_iff.2 (by simp), fun hz => hQ ?_⟩
    rw [MvPolynomial.eq_C_of_isEmpty Q] at hz ⊢
    rw [eval_C] at hz
    rw [hz, map_zero]
  | succ K ih =>
    set q : Polynomial (MvPolynomial (Fin K) E) := MvPolynomial.finSuccEquiv E K Q
    have hq_ne : q ≠ 0 := fun h => hQ ((MvPolynomial.finSuccEquiv E K).injective
      (by rw [map_zero]; exact h))
    set m := q.natDegree
    have hqm : q.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hq_ne
    have hqm_deg : ∀ s ∈ (q.coeff m).support, m + s.sum (fun _ v => v) ≤ D_z := fun s hs => by
      have hmem : Finsupp.cons m s ∈ Q.support := by
        rw [mem_support_iff] at hs ⊢
        simpa only [q, MvPolynomial.finSuccEquiv_coeff_coeff] using hs
      have hle : (Finsupp.cons m s).sum (fun _ v => v) ≤ Q.totalDegree :=
        Finset.le_sup (f := fun d : Fin (K + 1) →₀ ℕ => d.sum fun _ v => v) hmem
      have hsum : (Finsupp.cons m s).sum (fun _ v => v) = m + s.sum (fun _ v => v) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
          Fin.sum_univ_succ]
        simp only [Finsupp.cons_zero, Finsupp.cons_succ]
      omega
    have hm_le : m ≤ D_z := by
      obtain ⟨s, hs⟩ := support_nonempty.2 hqm
      have := hqm_deg s hs
      omega
    have hcoeff_tot : (q.coeff m).totalDegree ≤ D_z - m :=
      Finset.sup_le fun s hs => by have := hqm_deg s hs; omega
    obtain ⟨e', he', hne'⟩ := ih hqm hcoeff_tot
      (hb.mono (Finset.coe_subset.2 (Finset.range_mono (by omega))))
    set u : E[X] := q.map (MvPolynomial.eval (fun j => b (e' j)))
    have hu_ne : u ≠ 0 := fun hz => hne' (by
      have := congrArg (fun p : E[X] => p.coeff m) hz
      rwa [Polynomial.coeff_zero, Polynomial.coeff_map] at this)
    have hrc : ((Finset.range (m + 1)).image b).card = m + 1 := by
      rw [Finset.card_image_of_injOn
        (hb.mono (Finset.coe_subset.2 (Finset.range_mono (by omega)))), Finset.card_range]
    obtain ⟨e₀, he₀, hu_eval⟩ := exists_eval_ne_zero_of_image u hu_ne (Finset.range (m + 1)) b
      (lt_of_le_of_lt Polynomial.natDegree_map_le (by omega))
    have he₀_le : e₀ ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 he₀)
    refine ⟨Fin.cons e₀ e', mem_simplexFinset_iff.2 ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have := mem_simplexFinset_iff.1 he'
      omega
    · have hfn : (fun j : Fin (K + 1) => b (Fin.cons (α := fun _ => ℕ) e₀ e' j)) =
          Fin.cons (α := fun _ => E) (b e₀) (fun j => b (e' j)) := funext fun j => by
        cases j using Fin.cases with
        | zero => rfl
        | succ j => rfl
      rw [hfn, MvPolynomial.eval_eq_eval_mv_eval']
      exact hu_eval

/-- Total degree of `P ∈ E[Fin K ⊕ Fin K]` restricted to the `z`-variables (`Sum.inr`). -/
@[expose] def zTotalDegree {E : Type*} [CommSemiring E] {K : ℕ}
    (P : MvPolynomial (Fin K ⊕ Fin K) E) : ℕ := P.support.sup fun m => ∑ j : Fin K, m (Sum.inr j)

/-- **Deterministic simplex-grid hitting lemma (all fields):** For any field `E`, nonzero
`P : MvPolynomial (Fin K ⊕ Fin K) E` with `degreeOf (Sum.inl j) P ≤ D_y` for all `j` and
`zTotalDegree P ≤ D_z`, finite `A` with `D_y + 1 ≤ A.card`, and `b : ℕ → E` injective on
`Finset.range (D_z + 1)`, there exist `a ∈ A^K` and `e ∈ simplexFinset K D_z` with
`eval (Sum.elim a (b ∘ e)) P ≠ 0`. -/
theorem exists_simplex_eval_ne_zero {E : Type*} [Field E] {K D_y D_z : ℕ}
    {P : MvPolynomial (Fin K ⊕ Fin K) E} (hP : P ≠ 0)
    (hDy : ∀ j : Fin K, P.degreeOf (Sum.inl j) ≤ D_y)
    (hDz : zTotalDegree P ≤ D_z)
    {A : Finset E} (hA : D_y + 1 ≤ A.card)
    {b : ℕ → E} (hb : Set.InjOn b (Finset.range (D_z + 1))) :
    ∃ (a : Fin K → E) (e : Fin K → ℕ), (∀ j, a j ∈ A) ∧ e ∈ simplexFinset K D_z ∧
      MvPolynomial.eval (Sum.elim a (fun j => b (e j))) P ≠ 0 := by
  classical
  let toOutY : MvPolynomial (Fin K ⊕ Fin K) E →ₐ[E] MvPolynomial (Fin K) (MvPolynomial (Fin K) E) :=
    MvPolynomial.aeval (Sum.elim (fun j => X j) (fun j => C (X j)))
  have htoOutY_inj : Function.Injective toOutY := by
    let back : MvPolynomial (Fin K) (MvPolynomial (Fin K) E) →+* MvPolynomial (Fin K ⊕ Fin K) E :=
      MvPolynomial.eval₂Hom (MvPolynomial.aeval (fun j => X (Sum.inr j))).toRingHom
        (fun j => X (Sum.inl j))
    exact Function.LeftInverse.injective (g := back) fun Q =>
      congrFun (congrArg DFunLike.coe (MvPolynomial.ringHom_ext (f := back.comp toOutY.toRingHom)
        (g := RingHom.id _)
        (fun r => by
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, toOutY, back,
            aeval_C, IsScalarTower.algebraMap_apply E (MvPolynomial (Fin K) E)
              (MvPolynomial (Fin K) (MvPolynomial (Fin K) E)),
            algebraMap_eq, eval₂Hom_C, RingHom.id_apply])
        (fun v => by cases v <;> simp [toOutY, back]))) Q
  have hPout_ne : toOutY P ≠ 0 := fun h => hP (htoOutY_inj (by rw [h, map_zero]))
  have hPout_deg : ∀ j : Fin K, (toOutY P).degreeOf j ≤ D_y := by
    intro j
    rw [MvPolynomial.as_sum P, map_sum]
    refine (MvPolynomial.degreeOf_sum_le j _ _).trans (Finset.sup_le fun m hm => ?_)
    rw [aeval_monomial, IsScalarTower.algebraMap_apply E (MvPolynomial (Fin K) E)
        (MvPolynomial (Fin K) (MvPolynomial (Fin K) E)), algebraMap_eq, algebraMap_eq]
    have hprod : m.prod (fun v k =>
        (Sum.elim (fun i => (X i : MvPolynomial (Fin K) (MvPolynomial (Fin K) E)))
          (fun i => C (X i)) v) ^ k) =
        C (∏ i : Fin K, (X i : MvPolynomial (Fin K) E) ^ m (Sum.inr i)) *
          ∏ i : Fin K, (X i : MvPolynomial (Fin K) (MvPolynomial (Fin K) E)) ^ m (Sum.inl i) := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_prod, mul_comm]
    rw [hprod, ← mul_assoc, ← map_mul]
    refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, zero_add]
    refine (MvPolynomial.degreeOf_prod_le j _ _).trans ?_
    calc
      ∑ i : Fin K, ((X i : MvPolynomial (Fin K) (MvPolynomial (Fin K) E)) ^
          m (Sum.inl i)).degreeOf j
          ≤ m (Sum.inl j) := by
            rw [Finset.sum_eq_single j]
            · exact (MvPolynomial.degreeOf_X_self_pow j _).le
            · intro i _ hij
              exact MvPolynomial.degreeOf_X_pow_of_ne _ hij.symm
            · intro habs
              exact absurd (Finset.mem_univ j) habs
      _ ≤ P.degreeOf (Sum.inl j) := by
            rw [MvPolynomial.degreeOf_eq_sup]
            exact Finset.le_sup (f := fun s : Fin K ⊕ Fin K →₀ ℕ => s (Sum.inl j)) hm
      _ ≤ D_y := hDy j
  obtain ⟨aC, haC, hQa⟩ := exists_box_eval_ne_zero hPout_ne hPout_deg
    (by rwa [Finset.card_image_of_injective A (C_injective (Fin K) E)])
  choose a ha_mem ha_eq using fun j => Finset.mem_image.1 (haC j)
  set Q : MvPolynomial (Fin K) E := MvPolynomial.eval aC (toOutY P)
  have hQ_eq : Q = MvPolynomial.aeval (Sum.elim (fun j => C (a j)) (fun j => X j)) P :=
    congrFun (congrArg DFunLike.coe (MvPolynomial.ringHom_ext
      (f := (MvPolynomial.eval aC).comp toOutY.toRingHom)
      (g := (MvPolynomial.aeval (Sum.elim (fun j => C (a j)) (fun j => X j))).toRingHom)
      (fun r => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, toOutY, aeval_C,
          IsScalarTower.algebraMap_apply E (MvPolynomial (Fin K) E)
            (MvPolynomial (Fin K) (MvPolynomial (Fin K) E)),
          algebraMap_eq, eval_C])
      (fun v => by cases v <;> simp [toOutY, ← ha_eq]))) P
  have hQ_deg : Q.totalDegree ≤ D_z := by
    rw [hQ_eq, MvPolynomial.as_sum P, map_sum]
    refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_prod, ← mul_assoc, ← map_mul]
    have htd : (C (P.coeff m * ∏ i : Fin K, a i ^ m (Sum.inl i)) *
        ∏ j : Fin K, (X j : MvPolynomial (Fin K) E) ^ m (Sum.inr j)).totalDegree ≤
          ∑ j : Fin K, m (Sum.inr j) := by
      total_degree
    exact htd.trans ((Finset.le_sup
      (f := fun s : Fin K ⊕ Fin K →₀ ℕ => ∑ j : Fin K, s (Sum.inr j)) hm).trans hDz)
  obtain ⟨e, he, hQeval⟩ := exists_simplex_z_eval_ne_zero hQa hQ_deg hb
  refine ⟨a, e, ha_mem, he, ?_⟩
  have hfin : MvPolynomial.eval (Sum.elim a (fun j => b (e j))) P =
      MvPolynomial.eval (fun j => b (e j))
        (MvPolynomial.aeval (Sum.elim (fun j => C (a j)) (fun j => X j)) P) :=
    congrFun (congrArg DFunLike.coe (MvPolynomial.ringHom_ext
      (f := MvPolynomial.eval (Sum.elim a (fun j => b (e j))))
      (g := (MvPolynomial.eval (fun j => b (e j))).comp
        (MvPolynomial.aeval (Sum.elim (fun j => C (a j)) (fun j => X j))).toRingHom)
      (fun r => by simp)
      (fun v => by cases v <;> simp))) P
  rwa [hfin, ← hQ_eq]

private theorem zTotalDegree_sum_le {E : Type*} [CommSemiring E] {K : ℕ} {ι : Type}
    (s : Finset ι) (f : ι → MvPolynomial (Fin K ⊕ Fin K) E) :
    zTotalDegree (∑ i ∈ s, f i) ≤ s.sup (fun i => zTotalDegree (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zTotalDegree]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    dsimp only [zTotalDegree]
    refine (Finset.sup_le fun m hm => ?_).trans (max_le_max le_rfl ih)
    rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h1 | h2
    · exact le_max_of_le_left
        (Finset.le_sup (f := fun d : Fin K ⊕ Fin K →₀ ℕ => ∑ j : Fin K, d (Sum.inr j)) h1)
    · exact le_max_of_le_right
        (Finset.le_sup (f := fun d : Fin K ⊕ Fin K →₀ ℕ => ∑ j : Fin K, d (Sum.inr j)) h2)

private theorem zTotalDegree_mul_le {E : Type*} [CommSemiring E] {K : ℕ}
    (p q : MvPolynomial (Fin K ⊕ Fin K) E) :
    zTotalDegree (p * q) ≤ zTotalDegree p + zTotalDegree q := by
  classical
  refine Finset.sup_le fun m hm => ?_
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hm)
  simp only [add_apply, Finset.sum_add_distrib]
  exact Nat.add_le_add
    (Finset.le_sup (f := fun s : Fin K ⊕ Fin K →₀ ℕ => ∑ j : Fin K, s (Sum.inr j)) hm₁)
    (Finset.le_sup (f := fun s : Fin K ⊕ Fin K →₀ ℕ => ∑ j : Fin K, s (Sum.inr j)) hm₂)

private theorem zTotalDegree_C {E : Type*} [CommSemiring E] {K : ℕ} (r : E) :
    zTotalDegree (C r : MvPolynomial (Fin K ⊕ Fin K) E) = 0 := by
  classical
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
  have h0 : m = 0 := by
    rw [mem_support_iff, coeff_C] at hm
    by_contra hne
    exact hm (ite_eq_right hne)
  subst h0
  simp

private theorem zTotalDegree_pow_le {E : Type*} [CommSemiring E] {K : ℕ}
    (p : MvPolynomial (Fin K ⊕ Fin K) E) (k : ℕ) :
    zTotalDegree (p ^ k) ≤ k * zTotalDegree p := by
  induction k with
  | zero => simpa only [pow_zero, zero_mul, ← map_one C] using (zTotalDegree_C (K := K) (1 : E)).le
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (zTotalDegree_mul_le _ _).trans (Nat.add_le_add ih le_rfl)

/-- Degree bounds on `aeval (svGen α K) g` for `g.totalDegree ≤ D`. -/
private theorem svGen_degree_bounds {E : Type*} [Field E] {n K D : ℕ}
    (α : Fin n → E) {g : MvPolynomial (Fin n) E} (hg : g.totalDegree ≤ D) :
    (∀ j : Fin K, (MvPolynomial.aeval (svGen α K) g).degreeOf (Sum.inl j) ≤ D * (n - 1)) ∧
    zTotalDegree (MvPolynomial.aeval (svGen α K) g) ≤ D := by
  classical
  have hsv_y : ∀ (i : Fin n) (j : Fin K), (svGen α K i).degreeOf (Sum.inl j) ≤ n - 1 := by
    intro i j
    rw [svGen]
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_X_of_ne (by simp), zero_add, Polynomial.aeval_def,
      Polynomial.eval₂_eq_sum_range]
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun r hr => ?_)
    have hrle : r ≤ n - 1 := by
      have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
      have := natDegree_lagrangeBasis_le α i
      omega
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    rw [algebraMap_eq, MvPolynomial.degreeOf_C, zero_add]
    exact (MvPolynomial.degreeOf_pow_le _ _ _).trans
      (by rw [MvPolynomial.degreeOf_X]; split_ifs <;> omega)
  have hz_sv : ∀ i : Fin n, zTotalDegree (svGen α K i) ≤ 1 := fun i => by
    rw [svGen]
    refine (zTotalDegree_sum_le _ _).trans
      (Finset.sup_le fun k _ => (zTotalDegree_mul_le _ _).trans ?_)
    have hx : zTotalDegree (X (Sum.inr k) : MvPolynomial (Fin K ⊕ Fin K) E) ≤ 1 := by
      rw [zTotalDegree, MvPolynomial.support_X, Finset.sup_singleton, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        exact Finsupp.single_eq_of_ne fun h => hjk (Sum.inr.inj h)
      · intro habs
        exact absurd (Finset.mem_univ k) habs
    have hq0 : zTotalDegree (Polynomial.aeval (X (Sum.inl k) : MvPolynomial (Fin K ⊕ Fin K) E)
        (lagrangeBasis α i)) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      refine Nat.eq_zero_of_le_zero ((zTotalDegree_sum_le _ _).trans (Finset.sup_le fun r _ => ?_))
      refine (zTotalDegree_mul_le _ _).trans ?_
      rw [algebraMap_eq, zTotalDegree_C, zero_add]
      refine (zTotalDegree_pow_le _ _).trans ?_
      have hx0 : zTotalDegree (X (Sum.inl k) : MvPolynomial (Fin K ⊕ Fin K) E) = 0 := by
        simp [zTotalDegree, MvPolynomial.support_X, Finsupp.single_eq_of_ne]
      rw [hx0, mul_zero]
    omega
  constructor
  · intro j
    rw [MvPolynomial.as_sum g, map_sum]
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => ?_)
    rw [aeval_monomial, algebraMap_eq]
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, zero_add, Finsupp.prod]
    refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
    calc
      ∑ i ∈ m.support, (svGen α K i ^ m i).degreeOf (Sum.inl j)
          ≤ ∑ i ∈ m.support, m i * (n - 1) := Finset.sum_le_sum fun i _ =>
            (MvPolynomial.degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (hsv_y i j))
      _ = (m.sum fun _ v => v) * (n - 1) := by rw [← Finset.sum_mul, Finsupp.sum]
      _ ≤ g.totalDegree * (n - 1) := Nat.mul_le_mul_right _
            (Finset.le_sup (f := fun d : Fin n →₀ ℕ => d.sum fun _ v => v) hm)
      _ ≤ D * (n - 1) := Nat.mul_le_mul_right _ hg
  · rw [MvPolynomial.as_sum g, map_sum]
    refine (zTotalDegree_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
    rw [aeval_monomial, algebraMap_eq]
    refine (zTotalDegree_mul_le _ _).trans ?_
    rw [zTotalDegree_C, zero_add, Finsupp.prod]
    have hz_prod : ∀ s : Finset (Fin n),
        zTotalDegree (∏ i ∈ s, svGen α K i ^ m i) ≤ ∑ i ∈ s, m i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty, Finset.sum_empty, ← map_one C] using
          (zTotalDegree_C (K := K) (1 : E)).le
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        exact (zTotalDegree_mul_le _ _).trans (Nat.add_le_add
          ((zTotalDegree_pow_le _ _).trans ((Nat.mul_le_mul_left (m a) (hz_sv a)).trans (by omega)))
          ih)
    exact (hz_prod m.support).trans
      ((Finset.le_sup (f := fun d : Fin n →₀ ℕ => d.sum fun _ v => v) hm).trans hg)

/-- Lift formal nonvanishing on `svGen α K` to canonical `IsHittingSet (svHittingSet α K D A b)`
over an extension field `E`. -/
theorem isHittingSet_svHittingSet_of_aeval_ne_zero {F E : Type*} [Field F] [Field E]
    [Algebra F E] {n K D : ℕ} {α : Fin n → E} {A : Finset E} {b : ℕ → E}
    (hA : D * (n - 1) + 1 ≤ A.card)
    (hb : Set.InjOn b (Finset.range (D + 1)))
    {𝒞 : Set (MvPolynomial (Fin n) F)}
    (hdeg : ∀ f ∈ 𝒞, f.totalDegree ≤ D)
    (hhit : ∀ f ∈ 𝒞, f ≠ 0 →
      MvPolynomial.aeval (svGen α K) (MvPolynomial.map (algebraMap F E) f) ≠ 0) :
    IsHittingSet (svHittingSet α K D A b) (MvPolynomial.map (algebraMap F E) '' 𝒞) := by
  classical
  rintro g ⟨f, hf, rfl⟩ hg0
  have hf0 : f ≠ 0 := fun h => hg0 (by rw [h, map_zero])
  have hmap_deg : (MvPolynomial.map (algebraMap F E) f).totalDegree ≤ D := by
    rw [MvPolynomial.totalDegree]
    exact Finset.sup_le fun m hm =>
      (Finset.le_sup (f := fun d : Fin n →₀ ℕ => d.sum fun _ v => v)
        (MvPolynomial.support_map_subset (algebraMap F E) f hm)).trans (hdeg f hf)
  obtain ⟨hDy, hDz⟩ := svGen_degree_bounds α hmap_deg
  obtain ⟨a, e, ha, he, heval⟩ := exists_simplex_eval_ne_zero (hhit f hf hf0) hDy hDz hA hb
  refine ⟨svGenEval α K a (fun j => b (e j)), ?_, ?_⟩
  · exact Finset.mem_image.2 ⟨⟨a, e⟩, Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 ha, he⟩, rfl⟩
  · rwa [← eval_aeval_svGen]

end Cslib.Circuits.Arithmetic.SumROABPPit
