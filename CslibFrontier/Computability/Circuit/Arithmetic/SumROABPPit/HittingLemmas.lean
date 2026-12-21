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
open Cslib.ForMathlib.MvPolynomial (card_filter_eval_ne_zero_piFinset_ge)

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
  have hcop : IsCoprime q f := ⟨EuclideanDomain.gcdB p₁ p₂, EuclideanDomain.gcdA p₁ p₂,
    mul_left_cancel₀ hg_ne <| by
      rw [mul_add, mul_left_comm, ← hq, mul_left_comm g, ← hf, mul_comm _ p₂, mul_comm _ p₁,
        add_comm, ← EuclideanDomain.gcd_eq_gcd_ab, mul_one]⟩
  have hfq : ∑ a ∈ Finset.range (m + 1), Polynomial.C (c a) * f ^ a * q ^ (m - a) = 0 :=
    mul_left_cancel₀ (pow_ne_zero m hg_ne) <| by
      rw [mul_zero, Finset.mul_sum, ← hrel]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hpow : g ^ a * g ^ (m - a) = g ^ m := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))]
      rw [show p₁ = g * f from hf, show p₂ = g * q from hq, mul_pow, mul_pow, ← hpow]
      ring
  clear hrel
  induction m with
  | zero =>
    intro a ha
    rw [Nat.le_zero.mp ha]
    simpa only [Nat.zero_add, Finset.sum_range_one, Nat.sub_self, pow_zero, mul_one,
      Polynomial.C_eq_zero] using hfq
  | succ k ih =>
    by_cases hck : c (k + 1) = 0
    · rw [Finset.sum_range_succ, hck, map_zero, zero_mul, zero_mul, add_zero] at hfq
      have hfq' : ∑ a ∈ Finset.range (k + 1), Polynomial.C (c a) * f ^ a * q ^ (k - a) = 0 :=
        mul_right_cancel₀ hq_ne <| by
          rw [zero_mul, Finset.sum_mul, ← hfq]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hak : a ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
          rw [mul_assoc, ← pow_succ, show k - a + 1 = k + 1 - a by omega]
      intro a ha
      rcases eq_or_lt_of_le ha with rfl | hlt
      · exact hck
      · exact ih hfq' a (Nat.lt_succ_iff.1 hlt)
    · exfalso
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hfq
      have hqdvd : q ∣ f ^ (k + 1) :=
        (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hck)).dvd_mul_left.1 <|
          eq_neg_of_add_eq_zero_right hfq ▸ dvd_neg.2 (Finset.dvd_sum fun a ha => by
            have hak : a ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
            rw [show k + 1 - a = (k - a) + 1 by omega, pow_succ]
            exact dvd_mul_of_dvd_right (dvd_mul_left q _) _)
      obtain ⟨u, v, huv⟩ := hcop.pow_right (n := k + 1)
      have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero <|
        Polynomial.natDegree_eq_zero_of_isUnit <|
          isUnit_of_dvd_one (huv ▸ dvd_add (dvd_mul_left q u) (dvd_mul_of_dvd_right hqdvd v))
      let R : E[X] := ∑ a ∈ Finset.range (k + 2),
        Polynomial.C (c a * q.coeff 0 ^ (k + 1 - a)) * Polynomial.X ^ a
      have hRcomp : R.comp f = 0 := by
        simp only [R, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow]
        simp only [← hqC]
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, ← hfq]
        exact congrArg (· + _) (Finset.sum_congr rfl fun a _ => by ring)
      have hRdeg : k + 1 ≤ R.natDegree := Polynomial.le_natDegree_of_ne_zero <| by
        have hcoeff : R.coeff (k + 1) = ∑ a ∈ Finset.range (k + 2),
            (Polynomial.C (c a * q.coeff 0 ^ (k + 1 - a)) * Polynomial.X ^ a).coeff (k + 1) :=
          map_sum (Polynomial.lcoeff E (k + 1)) _ _
        rw [hcoeff]
        simpa only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_self, ↓reduceIte,
          Nat.sub_self, pow_zero, mul_one] using hck
      have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero <|
        (mul_eq_zero.mp ((Polynomial.natDegree_comp.symm.trans
          (congrArg Polynomial.natDegree hRcomp)).trans Polynomial.natDegree_zero)).resolve_left
            (by omega)
      have hdep := Fintype.linearIndependent_iff.1 hli ![q.coeff 0, -f.coeff 0] <| by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Polynomial.smul_eq_C_mul, map_neg]
        rw [hf.trans (congrArg (g * ·) hfC), hq.trans (congrArg (g * ·) hqC)]
        ring
      exact hq_ne (by rw [hqC, show q.coeff 0 = 0 from hdep 0, map_zero])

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
  let φ : MvPolynomial (Fin 2) E →ₐ[E] Polynomial E[X] :=
    MvPolynomial.aeval ![Polynomial.C p₁ * Polynomial.X, Polynomial.C p₂ * Polynomial.X]
  have hφH' : φ H' = 0 := by
    let ψ : MvPolynomial (Fin 2) E →ₐ[E] Polynomial E[X] :=
      MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]
    have hψp : ∀ p : E[X], ψ (Polynomial.aeval (X 0) p) = Polynomial.C p := fun p => by
      rw [← Polynomial.aeval_algHom_apply]
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [hp, hq]
      | monomial k c =>
        simp [ψ, IsScalarTower.algebraMap_apply E E[X] E[X][X], Polynomial.algebraMap_eq,
          ← map_pow, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
    have hcomp : φ.comp (MvPolynomial.aeval ![X 0 + C b₁, X 1 + C b₂]) =
        ψ.comp (MvPolynomial.aeval
          ![(X 1 : MvPolynomial (Fin 2) E) * Polynomial.aeval (X 0) p₁ + C b₁,
            (X 1 : MvPolynomial (Fin 2) E) * Polynomial.aeval (X 0) p₂ + C b₂]) :=
      MvPolynomial.algHom_ext fun i => by
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, AlgHom.comp_apply, aeval_X, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, map_mul, hψp] <;>
          simp only [φ, ψ, aeval_X, aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one] <;>
          ring
    simpa [H', hH] using AlgHom.congr_fun hcomp H
  have hH'_zero : H' = 0 := by
    ext d
    change H'.coeff d = 0
    set m : ℕ := d 0 + d 1
    let f : ℕ → Fin 2 →₀ ℕ := fun a => Finsupp.single 0 a + Finsupp.single 1 (m - a)
    have hfd : ∀ e : Fin 2 →₀ ℕ, e 0 + e 1 = m → f (e 0) = e := fun e hm => by
      ext i
      fin_cases i
      · simp [f]
      · simp [f]
        omega
    have hcoeff : ∀ P : MvPolynomial (Fin 2) E, (φ P).coeff m =
        ∑ a ∈ Finset.range (m + 1), Polynomial.C (P.coeff (f a)) * p₁ ^ a * p₂ ^ (m - a) :=
      fun P => by
      induction P using MvPolynomial.induction_on' with
      | add p q hp hq =>
        simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq, add_mul,
          Finset.sum_add_distrib]
      | monomial e r =>
        have hmon : φ (monomial e r) =
            Polynomial.C (Polynomial.C r * p₁ ^ e 0 * p₂ ^ e 1) * Polynomial.X ^ (e 0 + e 1) := by
          rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            IsScalarTower.algebraMap_apply E E[X] E[X][X], Polynomial.algebraMap_eq,
            mul_pow, map_mul, map_pow, pow_add]
          ring
        rw [hmon, Polynomial.coeff_C_mul_X_pow]
        split_ifs with hm
        · rw [Finset.sum_eq_single (e 0)]
          · rw [hfd e hm.symm, coeff_monomial, ite_eq_left rfl, show m - e 0 = e 1 by omega]
          · intro a _ hne
            have : f a ≠ e := fun h => hne (by simpa [f] using congrArg (· 0) h)
            simp [coeff_monomial, this]
          · exact fun hmem => absurd (Finset.mem_range.2 (by omega)) hmem
        · refine (Finset.sum_eq_zero fun a ha => ?_).symm
          have : f a ≠ e := fun h => hm <| by
            have := congrArg (fun u : Fin 2 →₀ ℕ => u 0 + u 1) h
            have ham := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
            simp only [f, add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at this
            omega
          simp [coeff_monomial, this]
    have hrel : ∑ a ∈ Finset.range (m + 1),
        Polynomial.C (H'.coeff (f a)) * p₁ ^ a * p₂ ^ (m - a) = 0 := by
      rw [← hcoeff H', hφH', Polynomial.coeff_zero]
    have h0 := homogeneous_relation_eq_zero hli m (fun a => H'.coeff (f a)) hrel
      (d 0) (Nat.le_add_right _ _)
    rwa [hfd d rfl] at h0
  have hinv : (MvPolynomial.aeval ![X 0 - C b₁, X 1 - C b₂]).comp
      (MvPolynomial.aeval ![X 0 + C b₁, X 1 + C b₂]) = AlgHom.id E (MvPolynomial (Fin 2) E) :=
    MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp
  simpa [H', hH'_zero] using (AlgHom.congr_fun hinv H).symm

/-- Distinct Lagrange basis polynomials for injective `α` are `E`-linearly independent. -/
private theorem linearIndependent_lagrangeBasis_pair {E : Type*} [Field E] {n : ℕ}
    {α : Fin n → E} (hα : Function.Injective α) {i j : Fin n} (hij : i ≠ j) :
    LinearIndependent E ![lagrangeBasis α i, lagrangeBasis α j] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  fin_cases k
  · exact (mul_eq_zero.1 <| by
      simpa [Fin.sum_univ_two, lagrangeBasis_eval_self, lagrangeBasis_eval_ne α hij] using
        congrArg (Polynomial.eval (α i)) hg).resolve_right (lagrangeScale_ne_zero hα i)
  · exact (mul_eq_zero.1 <| by
      simpa [Fin.sum_univ_two, lagrangeBasis_eval_self, lagrangeBasis_eval_ne α hij.symm] using
        congrArg (Polynomial.eval (α j)) hg).resolve_right (lagrangeScale_ne_zero hα j)

/-- Evaluating `svGen α K i` by keeping only the `0`-th coordinate `(x, y)` collapses the sum to
`y * aeval x (lagrangeBasis α i)`. -/
private theorem aeval_svGen_zero_coord {E R : Type*} [Field E] [CommRing R] [Algebra E R]
    {n K : ℕ} (hK : 1 ≤ K) (α : Fin n → E) (x y : R) (i : Fin n) :
    MvPolynomial.aeval (Sum.elim (fun k : Fin K => if k.val = 0 then x else 0)
      (fun k : Fin K => if k.val = 0 then y else 0)) (svGen α K i) =
      y * Polynomial.aeval x (lagrangeBasis α i) := by
  rw [svGen, map_sum, Finset.sum_eq_single (⟨0, hK⟩ : Fin K)]
  · rw [map_mul, ← Polynomial.aeval_algHom_apply]
    simp
  · intro k _ hk
    simp [show k.val ≠ 0 from fun h => hk (Fin.ext h)]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- For distinct `i ≠ j` and any `K ≥ 1`, `svGen α K i` and `svGen α K j` are algebraically
independent over `E`. -/
theorem svGen_pair_algebraicIndependent {E : Type*} [Field E] {n K : ℕ} (hK : 1 ≤ K)
    {α : Fin n → E} (hα : Function.Injective α) {i j : Fin n} (hij : i ≠ j) :
    AlgebraicIndependent E ![svGen α K i, svGen α K j] := by
  rw [algebraicIndependent_iff]
  intro H hH
  let proj : MvPolynomial (Fin K ⊕ Fin K) E →ₐ[E] MvPolynomial (Fin 2) E :=
    MvPolynomial.aeval (Sum.elim (fun k => if k.val = 0 then X 0 else 0)
      (fun k => if k.val = 0 then X 1 else 0))
  have h0 : MvPolynomial.aeval
      ![(X 1 : MvPolynomial (Fin 2) E) * Polynomial.aeval (X 0) (lagrangeBasis α i) + C 0,
        (X 1 : MvPolynomial (Fin 2) E) * Polynomial.aeval (X 0) (lagrangeBasis α j) + C 0]
      H = 0 := by
    have hcomp := congrArg proj hH
    rw [map_zero, ← AlgHom.comp_apply] at hcomp
    convert hcomp using 1
    congr 1
    ext k
    fin_cases k <;> simp [proj, aeval_svGen_zero_coord hK]
  exact algebraicIndependent_iff.1 (algebraicIndependent_pair_of_linearIndependent
    (linearIndependent_lagrangeBasis_pair hα hij) 0 0) H h0

/-- For any coordinate `i` and any `K ≥ 1`, `svGen α K i` is transcendental over `E`. -/
theorem svGen_coord_transcendental {E : Type*} [Field E] {n K : ℕ} (hK : 1 ≤ K)
    {α : Fin n → E} (hα : Function.Injective α) (i : Fin n) {q : E[X]} (hq : q ≠ 0) :
    Polynomial.aeval (svGen α K i) q ≠ 0 := by
  let proj : MvPolynomial (Fin K ⊕ Fin K) E →ₐ[E] E[X] :=
    MvPolynomial.aeval (Sum.elim (fun k => if k.val = 0 then Polynomial.C (α i) else 0)
      (fun k => if k.val = 0 then Polynomial.C (lagrangeScale α i)⁻¹ * Polynomial.X else 0))
  have hproj : proj (svGen α K i) = Polynomial.X := by
    rw [aeval_svGen_zero_coord hK, ← Polynomial.algebraMap_eq,
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, Polynomial.algebraMap_eq,
      lagrangeBasis_eval_self, mul_right_comm, ← map_mul,
      inv_mul_cancel₀ (lagrangeScale_ne_zero hα i), map_one, one_mul]
  intro hzero
  have hp := congrArg proj hzero
  rw [← Polynomial.aeval_algHom_apply, hproj, Polynomial.aeval_X_left_apply, map_zero] at hp
  exact hq hp

/-! ### §2. Deterministic Simplex-Grid Hitting Lemma -/

private theorem exists_box_eval_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {K D_y : ℕ} {P : MvPolynomial (Fin K) R} (hP : P ≠ 0)
    (hdeg : ∀ j : Fin K, P.degreeOf j ≤ D_y) {A : Finset R} (hA : D_y + 1 ≤ A.card) :
    ∃ a : Fin K → R, (∀ j, a j ∈ A) ∧ MvPolynomial.eval a P ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp <| lt_of_lt_of_le
    (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => by omega))
    (card_filter_eval_ne_zero_piFinset_ge A hP hdeg)
  exact ⟨a, Fintype.mem_piFinset.1 (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2⟩

private theorem exists_simplex_z_eval_ne_zero {E : Type*} [CommRing E] [IsDomain E]
    {K D_z : ℕ} {Q : MvPolynomial (Fin K) E} (hQ : Q ≠ 0) (hdeg : Q.totalDegree ≤ D_z)
    {b : ℕ → E} (hb : Set.InjOn b (Finset.range (D_z + 1))) :
    ∃ e ∈ simplexFinset K D_z, MvPolynomial.eval (fun j => b (e j)) Q ≠ 0 := by
  classical
  induction K generalizing D_z with
  | zero =>
    refine ⟨Fin.elim0, mem_simplexFinset_iff.2 (by simp), fun hz => hQ ?_⟩
    rw [MvPolynomial.eq_C_of_isEmpty Q] at hz ⊢
    simpa using hz
  | succ K ih =>
    set q : Polynomial (MvPolynomial (Fin K) E) := MvPolynomial.finSuccEquiv E K Q
    have hq_ne : q ≠ 0 := fun h => hQ ((MvPolynomial.finSuccEquiv E K).injective (by simp [q, h]))
    set m := q.natDegree
    have hqm : q.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hq_ne
    have hqm_deg : ∀ s ∈ (q.coeff m).support, m + s.sum (fun _ v => v) ≤ D_z := fun s hs => by
      have hle := MvPolynomial.le_totalDegree (mem_support_iff.2 (by
        simpa only [q, MvPolynomial.finSuccEquiv_coeff_coeff] using mem_support_iff.1 hs) :
        Finsupp.cons m s ∈ Q.support)
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ] at hle
      simp only [Finsupp.cons_zero, Finsupp.cons_succ] at hle
      rw [← Finsupp.sum_fintype s (fun _ v => v) (fun _ => rfl)] at hle
      omega
    have hm_le : m ≤ D_z := by
      obtain ⟨s, hs⟩ := support_nonempty.2 hqm
      have := hqm_deg s hs
      omega
    have hcoeff_tot : (q.coeff m).totalDegree ≤ D_z - m := Finset.sup_le fun s hs => by
      have := hqm_deg s hs
      omega
    obtain ⟨e', he', hne'⟩ := ih hqm hcoeff_tot
      (hb.mono (Finset.coe_subset.2 (Finset.range_mono (by omega))))
    set u : E[X] := q.map (MvPolynomial.eval (fun j => b (e' j)))
    have hu_ne : u ≠ 0 := fun hz => hne' (by
      simpa only [u, Polynomial.coeff_zero, Polynomial.coeff_map] using
        congrArg (fun p : E[X] => p.coeff m) hz)
    have hcard : u.natDegree < ((Finset.range (m + 1)).image b).card := by
      rw [Finset.card_image_of_injOn
        (hb.mono (Finset.coe_subset.2 (Finset.range_mono (by omega)))), Finset.card_range]
      exact lt_of_le_of_lt Polynomial.natDegree_map_le (by omega)
    obtain ⟨e₀, he₀, hu_eval⟩ : ∃ e₀ ∈ Finset.range (m + 1), u.eval (b e₀) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu_ne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' u _
        (fun y hy => (Finset.mem_image.1 hy).elim fun e₀ ⟨he₀, h⟩ => h ▸ hall e₀ he₀) hcard)
    refine ⟨Fin.cons e₀ e', mem_simplexFinset_iff.2 ?_, ?_⟩
    · have := Nat.lt_succ_iff.1 (Finset.mem_range.1 he₀)
      have := mem_simplexFinset_iff.1 he'
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      omega
    · change MvPolynomial.eval (b ∘ Fin.cons e₀ e') Q ≠ 0
      rw [Fin.comp_cons, MvPolynomial.eval_eq_eval_mv_eval']
      exact hu_eval

/-- Total degree of `P ∈ E[Fin K ⊕ Fin K]` restricted to the `z`-variables (`Sum.inr`). -/
@[expose] def zTotalDegree {E : Type*} [CommSemiring E] {K : ℕ}
    (P : MvPolynomial (Fin K ⊕ Fin K) E) : ℕ := P.support.sup fun m => ∑ j : Fin K, m (Sum.inr j)

/-- View `E[Fin K ⊕ Fin K]` as polynomials in the `z`-variables (`Sum.inr`) over `E[Fin K]`
(the `y`-variables `Sum.inl`). -/
private noncomputable def toOutZ {E : Type*} [CommSemiring E] {K : ℕ} :
    MvPolynomial (Fin K ⊕ Fin K) E ≃ₐ[E] MvPolynomial (Fin K) (MvPolynomial (Fin K) E) :=
  (MvPolynomial.renameEquiv E (Equiv.sumComm (Fin K) (Fin K))).trans
    (MvPolynomial.sumAlgEquiv E (Fin K) (Fin K))

private theorem zTotalDegree_eq_totalDegree_toOutZ {E : Type*} [CommSemiring E] {K : ℕ}
    (P : MvPolynomial (Fin K ⊕ Fin K) E) :
    zTotalDegree P = (toOutZ P).totalDegree := by
  classical
  have hcoeff : ∀ (mz my : Fin K →₀ ℕ),
      ((toOutZ P).coeff mz).coeff my =
        P.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (my, mz)) := by
    intro mz my
    induction P using MvPolynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial m r =>
      have hmon : toOutZ (monomial m r) =
          monomial (Finsupp.sumFinsuppAddEquivProdFinsupp m).2
            (monomial (Finsupp.sumFinsuppAddEquivProdFinsupp m).1 r) := by
        simp only [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fintype.prod_sum_type, toOutZ, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
          map_mul, map_prod, map_pow, MvPolynomial.rename_C, MvPolynomial.rename_X,
          Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, MvPolynomial.sumAlgEquiv_C_inl,
          MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.sumAlgEquiv_X_inr]
        simp only [← map_pow, ← map_prod]
        exact (mul_assoc _ _ _).symm
      have hiff : ((Finsupp.sumFinsuppAddEquivProdFinsupp m).2 = mz ∧
          (Finsupp.sumFinsuppAddEquivProdFinsupp m).1 = my) ↔
          m = Finsupp.sumFinsuppAddEquivProdFinsupp.symm (my, mz) :=
        ⟨fun ⟨h2, h1⟩ => (AddEquiv.eq_symm_apply _).2 (Prod.ext h1 h2), fun h => by simp [h]⟩
      rw [hmon, coeff_monomial, coeff_monomial]
      split_ifs with h1 h2 h3
      · rw [coeff_monomial, ite_eq_left (hiff.2 h2.symm).2.symm]
      · rw [coeff_monomial, ite_eq_right fun h => h2 (hiff.1 ⟨h1.symm, h.symm⟩).symm]
      · exact absurd (hiff.2 h3.symm).1.symm h1
      · simp
  refine le_antisymm (Finset.sup_le fun m hm => ?_) (Finset.sup_le fun mz hmz => ?_)
  · let p := Finsupp.sumFinsuppAddEquivProdFinsupp m
    have hmz : p.2 ∈ (toOutZ P).support := mem_support_iff.2 fun h0 =>
      mem_support_iff.1 hm (by
        have h := hcoeff p.2 p.1
        rw [h0] at h
        simpa [p] using h.symm)
    exact (Finsupp.sum_fintype p.2 (fun _ v => v) (fun _ => rfl)).symm ▸
      MvPolynomial.le_totalDegree hmz
  · obtain ⟨my, hmy⟩ := support_nonempty.2 (mem_support_iff.1 hmz)
    let m := Finsupp.sumFinsuppAddEquivProdFinsupp.symm (my, mz)
    have hm : m ∈ P.support := mem_support_iff.2 (by rwa [← hcoeff mz my, ← mem_support_iff])
    have hsum : mz.sum (fun _ v => v) = ∑ j : Fin K, m (Sum.inr j) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simp [m]
    exact hsum ▸ Finset.le_sup (f := fun s : Fin K ⊕ Fin K →₀ ℕ => ∑ j : Fin K, s (Sum.inr j)) hm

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
  let toOutY := MvPolynomial.sumAlgEquiv E (Fin K) (Fin K)
  have hPout_ne : toOutY P ≠ 0 := fun h => hP (toOutY.injective (by rw [h, map_zero]))
  have hPout_deg : ∀ j : Fin K, (toOutY P).degreeOf j ≤ D_y := fun j => by
    rw [MvPolynomial.as_sum P, map_sum]
    refine (MvPolynomial.degreeOf_sum_le j _ _).trans (Finset.sup_le fun m hm => ?_)
    have hmon : toOutY (monomial m (P.coeff m)) =
        monomial (Finsupp.sumFinsuppAddEquivProdFinsupp m).1
          (monomial (Finsupp.sumFinsuppAddEquivProdFinsupp m).2 (P.coeff m)) := by
      simp only [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type,
        toOutY, map_mul, map_prod, map_pow, MvPolynomial.sumAlgEquiv_C_inl,
        MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.sumAlgEquiv_X_inr]
      simp only [← map_pow, ← map_prod]
      rw [mul_assoc, mul_comm (∏ x, X x ^ m (Sum.inl x))]
      rfl
    rw [hmon, MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun s hs => ?_
    rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hs)]
    exact (MvPolynomial.degreeOf_eq_sup (Sum.inl j) P ▸
      Finset.le_sup (f := fun t : Fin K ⊕ Fin K →₀ ℕ => t (Sum.inl j)) hm).trans (hDy j)
  obtain ⟨aC, haC, hQa⟩ := exists_box_eval_ne_zero hPout_ne hPout_deg
    (by rwa [Finset.card_image_of_injective A (C_injective (Fin K) E)])
  choose a ha_mem ha_eq using fun j => Finset.mem_image.1 (haC j)
  set Q : MvPolynomial (Fin K) E := MvPolynomial.eval aC (toOutY P)
  have hQ_map : Q = MvPolynomial.map (MvPolynomial.eval a) (toOutZ P) :=
    RingHom.congr_fun (MvPolynomial.ringHom_ext
      (f := (MvPolynomial.eval aC).comp toOutY.toRingHom)
      (g := (MvPolynomial.map (MvPolynomial.eval a)).comp toOutZ.toRingHom)
      (fun r => by simp [toOutY, toOutZ])
      (fun v => by cases v <;> simp [toOutY, toOutZ, ← ha_eq])) P
  have hQ_deg : Q.totalDegree ≤ D_z := by
    have htz : (toOutZ P).totalDegree ≤ D_z := zTotalDegree_eq_totalDegree_toOutZ P ▸ hDz
    rw [hQ_map]
    total_degree [htz]
  obtain ⟨e, he, hQeval⟩ := exists_simplex_z_eval_ne_zero hQa hQ_deg hb
  refine ⟨a, e, ha_mem, he, ?_⟩
  have hfin : MvPolynomial.eval (Sum.elim a (fun j => b (e j))) P =
      MvPolynomial.eval (fun j => b (e j)) Q :=
    RingHom.congr_fun (MvPolynomial.ringHom_ext
      (f := MvPolynomial.eval (Sum.elim a (fun j => b (e j))))
      (g := (MvPolynomial.eval (fun j => b (e j))).comp
        ((MvPolynomial.eval aC).comp toOutY.toRingHom))
      (fun r => by simp [toOutY])
      (fun v => by cases v <;> simp [toOutY, ← ha_eq])) P
  rwa [hfin]

/-- Degree bounds on `aeval (svGen α K) g` for `g.totalDegree ≤ D`. -/
private theorem svGen_degree_bounds {E : Type*} [Field E] {n K D : ℕ}
    (α : Fin n → E) {g : MvPolynomial (Fin n) E} (hg : g.totalDegree ≤ D) :
    (∀ j : Fin K, (MvPolynomial.aeval (svGen α K) g).degreeOf (Sum.inl j) ≤ D * (n - 1)) ∧
    zTotalDegree (MvPolynomial.aeval (svGen α K) g) ≤ D := by
  classical
  have hsv_y (i : Fin n) (j : Fin K) : (svGen α K i).degreeOf (Sum.inl j) ≤ n - 1 := by
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _ =>
      (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_)
    rw [MvPolynomial.degreeOf_X_of_ne (by simp), zero_add, Polynomial.aeval_def,
      Polynomial.eval₂_eq_sum_range]
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun r hr =>
      (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_)
    have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    have := natDegree_lagrangeBasis_le α i
    rw [algebraMap_eq, MvPolynomial.degreeOf_C, zero_add]
    refine (MvPolynomial.degreeOf_pow_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_X]
    split_ifs <;> omega
  constructor
  · intro j
    rw [MvPolynomial.as_sum g, map_sum]
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => ?_)
    rw [aeval_monomial, algebraMap_eq]
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, zero_add, Finsupp.prod]
    refine (MvPolynomial.degreeOf_prod_le _ _ _).trans <|
      (Finset.sum_le_sum fun i _ => (MvPolynomial.degreeOf_pow_le _ _ _).trans
        (Nat.mul_le_mul_left _ (hsv_y i j))).trans ?_
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right _ ((MvPolynomial.le_totalDegree hm).trans hg)
  · rw [zTotalDegree_eq_totalDegree_toOutZ]
    have hcomp : toOutZ (MvPolynomial.aeval (svGen α K) g) =
        MvPolynomial.aeval (fun i => toOutZ (svGen α K i)) g :=
      AlgHom.congr_fun (MvPolynomial.algHom_ext
        (f := toOutZ.toAlgHom.comp (MvPolynomial.aeval (svGen α K)))
        (g := MvPolynomial.aeval (fun i => toOutZ (svGen α K i)))
        fun _ => by simp) g
    have hz_sv : ∀ i : Fin n, (toOutZ (svGen α K i)).totalDegree ≤ 1 := fun i => by
      have hterm : toOutZ (svGen α K i) =
          ∑ k : Fin K, X k * C (Polynomial.aeval (X k) (lagrangeBasis α i)) := by
        simp only [svGen, map_sum, map_mul, toOutZ, AlgEquiv.trans_apply,
          MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, Equiv.sumComm_apply,
          Sum.swap_inr, MvPolynomial.sumAlgEquiv_X_inl]
        refine Finset.sum_congr rfl fun k _ => congrArg (X k * ·) ?_
        rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,
          MvPolynomial.rename_X, Sum.swap_inl, MvPolynomial.sumAlgEquiv_X_inr,
          ← algebraMap_eq, ← IsScalarTower.coe_toAlgHom' E, ← Polynomial.aeval_algHom_apply]
      rw [hterm]
      total_degree
    rw [hcomp]
    exact (Cslib.Tactic.TotalDegree.totalDegree_aeval_le_mul hz_sv g).trans (by simpa using hg)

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
    total_degree [hdeg f hf]
  obtain ⟨hDy, hDz⟩ := svGen_degree_bounds α hmap_deg
  obtain ⟨a, e, ha, he, heval⟩ := exists_simplex_eval_ne_zero (hhit f hf hf0) hDy hDz hA hb
  refine ⟨svGenEval α K a (fun j => b (e j)),
    Finset.mem_image.2 ⟨⟨a, e⟩, Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 ha, he⟩, rfl⟩, ?_⟩
  rwa [← eval_aeval_svGen]

end Cslib.Circuits.Arithmetic.SumROABPPit
