/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init  -- shake: keep
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.IsRealClosed.Basic

import CslibFrontier.Foundations.FieldTheory.NullstellensatzAndArtinSchreier.RealClosedQuadraticClosure
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.TypeStar

/-!
# Polynomial Factorization, IVT, and Rolle's Theorem over Real-Closed Fields

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
pure-algebraic classification of monic irreducible polynomials over a real-closed field `R` (linear
or definite quadratic) and the resulting polynomial Intermediate Value and Rolle theorems.

## Main results

* `Cslib.FieldTheory.NullstellensatzAndArtinSchreier.exists_isRoot_mul_of_monic_natDegree_one`:
  a product `p * g` whose left factor `p` is monic of degree `1` has a root `-p.coeff 0`.
* `Cslib.FieldTheory.NullstellensatzAndArtinSchreier.exists_monic_irreducible_odd_dvd`:
  every polynomial of odd degree over a field has a monic irreducible factor of odd degree.
* `Cslib.FieldTheory.NullstellensatzAndArtinSchreier.isRealClosed_polynomial_ivt_and_rolle`:
  purely algebraic polynomial Intermediate Value and Rolle theorems over every ordered
  `[IsRealClosed R]` field.

## References

* E. Artin and O. Schreier (1926/1927), *Algebraische Konstruktion reeller Körper* /
  *Eine Kennzeichnung der reell abgeschlossenen Körper*, *Abh. Math. Sem. Univ. Hamburg* 5;
  T. Y. Lam, *Introduction to Quadratic Forms over Fields*.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.FieldTheory.NullstellensatzAndArtinSchreier

universe u

/-- A product `p * g` whose left factor `p` is monic of degree `1` has a root `-p.coeff 0`. -/
theorem exists_isRoot_mul_of_monic_natDegree_one {K : Type*} [Field K]
    {p g : Polynomial K} (hpmonic : p.Monic) (hp1 : p.natDegree = 1) :
    ∃ x : K, (p * g).IsRoot x := by
  have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hp1)
  rw [show p.coeff 1 = 1 from hp1 ▸ hpmonic.leadingCoeff, map_one, one_mul] at hlin
  refine ⟨-p.coeff 0, ?_⟩
  rw [Polynomial.IsRoot.def, Polynomial.eval_mul, hlin]
  simp

private theorem exists_monic_irreducible_dvd_of_natDegree_pos {K : Type u} [Field K]
    {g : Polynomial K} (hgpos : 0 < g.natDegree) :
    ∃ q : Polynomial K, q.Monic ∧ Irreducible q ∧ q ∣ g ∧ 0 < q.natDegree := by
  classical
  obtain ⟨q₀, hq₀irr, hq₀dvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hgpos
  have hassoc := normalize_associated q₀
  have hqirr := hassoc.symm.irreducible hq₀irr
  exact ⟨normalize q₀, Polynomial.monic_normalize hq₀irr.ne_zero, hqirr,
    hassoc.dvd.trans hq₀dvd, hqirr.natDegree_pos⟩

/-- Any polynomial of odd degree over a field has a monic irreducible factor of odd degree. -/
theorem exists_monic_irreducible_odd_dvd {K : Type u} [Field K] (f : Polynomial K)
    (hodd : Odd f.natDegree) :
    ∃ p : Polynomial K, p.Monic ∧ Irreducible p ∧ p ∣ f ∧ Odd p.natDegree := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind m ihm =>
    obtain ⟨b, hb⟩ := hodd
    have hf0 : f ≠ 0 := fun h0 => by
      rw [h0, Polynomial.natDegree_zero] at hb
      omega
    obtain ⟨q, hqmonic, hqirr, hqdvd, hqpos⟩ :=
      exists_monic_irreducible_dvd_of_natDegree_pos (by omega : 0 < f.natDegree)
    by_cases hqodd : Odd q.natDegree
    · exact ⟨q, hqmonic, hqirr, hqdvd, hqodd⟩
    · obtain ⟨g₁, hg₁⟩ := hqdvd
      have hg₁0 : g₁ ≠ 0 := fun h0 => hf0 (by rw [hg₁, h0, mul_zero])
      have hdegsum : f.natDegree = q.natDegree + g₁.natDegree := by
        rw [hg₁, Polynomial.natDegree_mul hqmonic.ne_zero hg₁0]
      obtain ⟨a, ha⟩ := Nat.not_odd_iff_even.mp hqodd
      obtain ⟨p, hpm, hpi, hpd, hpo⟩ := ihm g₁.natDegree (by omega) g₁ ⟨b - a, by omega⟩ rfl
      exact ⟨p, hpm, hpi, dvd_trans hpd ⟨q, by rw [hg₁, mul_comm]⟩, hpo⟩

private theorem isRealClosed_monic_irred_eq_quad_of_im_ne_zero {R : Type u} [Field R]
    [IsRealClosed R] :
    letI : Fact (¬ IsSquare (-1 : R)) :=
      ⟨fun h => IsSemireal.not_isSumSq_neg_one R h.isSumSq⟩
    ∀ {q : Polynomial R} {z : QuadraticAlgebra R (-1) 0},
      q.Monic → Irreducible q → Polynomial.aeval z q = 0 → z.im ≠ 0 →
      q = (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2) := by
  let _ : Fact (¬ IsSquare (-1 : R)) := ⟨fun h => IsSemireal.not_isSumSq_neg_one R h.isSumSq⟩
  intro q z hqmonic hqirr hz him
  let p : Polynomial R := (Polynomial.X - Polynomial.C z.re) ^ 2 + Polynomial.C (z.im ^ 2)
  have hpmonic : p.Monic := by
    dsimp only [p]
    monicity!
  have hp_deg : p.natDegree = 2 := by
    dsimp only [p]
    compute_degree!
  have hp_eval : Polynomial.aeval z p = 0 := by
    refine QuadraticAlgebra.ext ?_ ?_ <;> simp [p, sq]
  have hint : IsIntegral R z := ⟨p, hpmonic, hp_eval⟩
  have hmin_deg_ge2 : 2 ≤ (minpoly R z).natDegree := by
    have hpos := minpoly.natDegree_pos hint
    by_contra hlt
    have hdeg1 : (minpoly R z).natDegree = 1 := by omega
    have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg1)
    rw [show (minpoly R z).coeff 1 = 1 from hdeg1 ▸ (minpoly.monic hint).leadingCoeff,
      map_one, one_mul] at hlin
    have h0 := minpoly.aeval R z
    rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    have hz_eq : z = algebraMap R (QuadraticAlgebra R (-1) 0) (-(minpoly R z).coeff 0) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left h0
    exact him (by simpa using congrArg QuadraticAlgebra.im hz_eq)
  have hmin_eq_p : minpoly R z = p := by
    obtain ⟨r, hr⟩ := minpoly.dvd R z hp_eval
    have hr_ne : r ≠ 0 := fun h0 => hpmonic.ne_zero (by rw [hr, h0, mul_zero])
    have hdeg_sum := congrArg Polynomial.natDegree hr
    rw [Polynomial.natDegree_mul (minpoly.ne_zero hint) hr_ne, hp_deg] at hdeg_sum
    have hrmonic := Polynomial.Monic.of_mul_monic_left (minpoly.monic hint) (hr ▸ hpmonic)
    rw [hr, Polynomial.eq_one_of_monic_natDegree_zero hrmonic (by omega), mul_one]
  exact Polynomial.eq_of_monic_of_associated hqmonic hpmonic
    (((hmin_eq_p ▸ minpoly.irreducible hint).associated_of_dvd hqirr
      (hmin_eq_p ▸ minpoly.dvd R z hz)).symm)

private theorem isRealClosed_monic_irreducible_classify {R : Type u} [Field R] [IsRealClosed R]
    {q : Polynomial R} (hqmonic : q.Monic) (hqirr : Irreducible q) :
    (∃ r : R, q = Polynomial.X - Polynomial.C r) ∨
      (∃ u v : R, v ≠ 0 ∧ q = (Polynomial.X - Polynomial.C u) ^ 2 + Polynomial.C (v ^ 2)) := by
  let _ : Fact (¬ IsSquare (-1 : R)) := ⟨fun h => IsSemireal.not_isSumSq_neg_one R h.isSumSq⟩
  have _ : IsAlgClosed (QuadraticAlgebra R (-1) 0) := isAlgClosed_quadraticAlgebra_neg_one R
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero (k := QuadraticAlgebra R (-1) 0) q
    (Polynomial.natDegree_pos_iff_degree_pos.mp hqirr.natDegree_pos).ne'
  by_cases him : z.im = 0
  · have hroot : q.eval z.re = 0 := (algebraMap R (QuadraticAlgebra R (-1) 0)).injective (by
      rw [map_zero, ← hz, show z = algebraMap R _ z.re from QuadraticAlgebra.ext rfl him]
      exact (Polynomial.eval₂_at_apply _ z.re).symm)
    exact Or.inl ⟨z.re, (Polynomial.eq_of_monic_of_associated (Polynomial.monic_X_sub_C z.re)
      hqmonic ((Polynomial.irreducible_X_sub_C z.re).associated_of_dvd hqirr
        (Polynomial.dvd_iff_isRoot.mpr hroot))).symm⟩
  · exact Or.inr ⟨z.re, z.im, him,
      isRealClosed_monic_irred_eq_quad_of_im_ne_zero hqmonic hqirr hz him⟩

private theorem isRealClosed_eval_mul_pos_of_no_root {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] (g : Polynomial R) (a b : R) (hab : a ≤ b)
    (hg0 : g ≠ 0) (hnoroot : ∀ c : R, a ≤ c → c ≤ b → g.eval c ≠ 0) :
    0 < g.eval a * g.eval b := by
  induction hd : g.natDegree using Nat.strong_induction_on generalizing g with
  | ind d ih =>
    by_cases hd0 : d = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero (hd.trans hd0)]
      simp only [Polynomial.eval_C]
      exact mul_self_pos.mpr fun h0 =>
        hg0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero (hd.trans hd0), h0, map_zero])
    · obtain ⟨q, hqmonic, hqirr, ⟨g₁, hg₁⟩, hqpos⟩ :=
        exists_monic_irreducible_dvd_of_natDegree_pos (by omega : 0 < g.natDegree)
      have hg₁0 : g₁ ≠ 0 := fun h0 => hg0 (by rw [hg₁, h0, mul_zero])
      have hg₁deg : g₁.natDegree < d := by
        have hsum := congrArg Polynomial.natDegree hg₁
        rw [hd, Polynomial.natDegree_mul hqmonic.ne_zero hg₁0] at hsum
        omega
      have hq_pos : 0 < q.eval a * q.eval b := by
        rcases isRealClosed_monic_irreducible_classify hqmonic hqirr with
          ⟨r, hqr⟩ | ⟨u, v, hv, hquv⟩
        · have hr_out : ¬ (a ≤ r ∧ r ≤ b) := fun ⟨har, hrb⟩ =>
            hnoroot r har hrb (by simp [hg₁, hqr])
          rw [hqr]
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          rcases not_and_or.mp hr_out with hlt | hgt
          · exact mul_pos (by linarith) (by linarith)
          · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
        · rw [hquv]
          simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C]
          have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
          exact mul_pos (by linarith [sq_nonneg (a - u)]) (by linarith [sq_nonneg (b - u)])
      have hg₁_pos := ih g₁.natDegree hg₁deg g₁ hg₁0
        (fun c hac hcb h0 => hnoroot c hac hcb (by rw [hg₁, Polynomial.eval_mul, h0, mul_zero])) rfl
      rw [hg₁, Polynomial.eval_mul, Polynomial.eval_mul]
      nlinarith

private theorem isRealClosed_ivt {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] (g : Polynomial R) {a b : R}
    (hab : a ≤ b) (ha : g.eval a ≤ 0) (hb : 0 ≤ g.eval b) :
    ∃ c : R, a ≤ c ∧ c ≤ b ∧ g.eval c = 0 := by
  by_cases hg0 : g = 0
  · exact ⟨a, le_rfl, hab, by simp [hg0]⟩
  · by_contra hno
    push Not at hno
    linarith [isRealClosed_eval_mul_pos_of_no_root g a b hab hg0 hno,
      mul_nonpos_of_nonpos_of_nonneg ha hb]

private theorem isRealClosed_rolle_adjacent {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] {f₁ : Polynomial R} {a b' : R}
    (hf₁0 : f₁ ≠ 0) (hab' : a < b') (hf₁_a : f₁.eval a = 0) (hf₁_b' : f₁.eval b' = 0)
    (hno_mid : ∀ r : R, a < r → r < b' → f₁.eval r ≠ 0) :
    ∃ c : R, a < c ∧ c < b' ∧ (Polynomial.derivative f₁).eval c = 0 := by
  let j := f₁.rootMultiplicity a
  have hj_pos : 1 ≤ j := (Polynomial.rootMultiplicity_pos hf₁0).mpr hf₁_a
  obtain ⟨q₁, hq₁, hq₁_ndvd⟩ := f₁.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hf₁0 a
  have hq₁0 : q₁ ≠ 0 := fun h0 => hf₁0 (by rw [hq₁, h0, mul_zero])
  have hq₁_a : q₁.eval a ≠ 0 := fun h => hq₁_ndvd (Polynomial.dvd_iff_isRoot.mpr h)
  have hq₁_b' : q₁.eval b' = 0 := by
    rw [hq₁, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hf₁_b'
    exact (mul_eq_zero.mp hf₁_b').resolve_left (pow_ne_zero j (sub_ne_zero.mpr hab'.ne'))
  let k := q₁.rootMultiplicity b'
  have hk_pos : 1 ≤ k := (Polynomial.rootMultiplicity_pos hq₁0).mpr hq₁_b'
  obtain ⟨g, hg, hg_ndvd⟩ := q₁.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq₁0 b'
  have hg0 : g ≠ 0 := fun h0 => hq₁0 (by rw [hg, h0, mul_zero])
  have hf₁_fac : f₁ = (Polynomial.X - Polynomial.C a) ^ j *
      (Polynomial.X - Polynomial.C b') ^ k * g := by rw [hq₁, hg, mul_assoc]
  have hg_pos : 0 < g.eval a * g.eval b' := by
    refine isRealClosed_eval_mul_pos_of_no_root g a b' hab'.le hg0 fun c hac hcb' h0 => ?_
    rcases eq_or_lt_of_le hac with rfl | hlt1
    · exact hq₁_a (by rw [hg, Polynomial.eval_mul, h0, mul_zero])
    · rcases eq_or_lt_of_le hcb' with rfl | hlt2
      · exact hg_ndvd (Polynomial.dvd_iff_isRoot.mpr h0)
      · exact hno_mid c hlt1 hlt2 (by rw [hf₁_fac, Polynomial.eval_mul, h0, mul_zero])
  let h : Polynomial R :=
    Polynomial.C (j : R) * (Polynomial.X - Polynomial.C b') * g +
    Polynomial.C (k : R) * (Polynomial.X - Polynomial.C a) * g +
    (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b') * Polynomial.derivative g
  have hderiv_eq : Polynomial.derivative f₁ =
      (Polynomial.X - Polynomial.C a) ^ (j - 1) *
        (Polynomial.X - Polynomial.C b') ^ (k - 1) * h := by
    have hj1 : j = (j - 1) + 1 := by omega
    have hk1 : k = (k - 1) + 1 := by omega
    rw [hf₁_fac]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
    conv_lhs => rw [hj1, hk1, pow_succ, pow_succ]
    dsimp only [h]
    rw [← hj1, ← hk1]
    ring
  have hprod_neg : h.eval a * h.eval b' < 0 := by
    have hre : h.eval a * h.eval b' =
        -((j : R) * (k : R) * (b' - a) ^ 2 * (g.eval a * g.eval b')) := by
      simp only [h, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      ring
    linarith [mul_pos (mul_pos (mul_pos (Nat.cast_pos (α := R).mpr (by omega : 0 < j))
      (Nat.cast_pos (α := R).mpr (by omega : 0 < k)))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hab'.ne'))) hg_pos]
  obtain ⟨c, hac, hcb', hc0⟩ : ∃ c : R, a ≤ c ∧ c ≤ b' ∧ h.eval c = 0 := by
    by_contra hno
    push Not at hno
    have hh0 : h ≠ 0 := fun h0 => hprod_neg.ne (by simp [h0])
    linarith [isRealClosed_eval_mul_pos_of_no_root h a b' hab'.le hh0 hno]
  exact ⟨c, lt_of_le_of_ne hac (fun hca => (mul_ne_zero_iff.mp hprod_neg.ne).1 (hca.symm ▸ hc0)),
    lt_of_le_of_ne hcb' (fun hcb => (mul_ne_zero_iff.mp hprod_neg.ne).2 (hcb ▸ hc0)), by
      rw [hderiv_eq, Polynomial.eval_mul, hc0, mul_zero]⟩

/-- **Polynomial Intermediate Value Theorem and Rolle's Theorem** over every ordered
`[IsRealClosed R]` field (`0 Real`, zero topology/analysis). -/
theorem isRealClosed_polynomial_ivt_and_rolle {R : Type u} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] (f : Polynomial R) :
    (∀ a b : R, a ≤ b → f.eval a ≤ 0 → 0 ≤ f.eval b →
      ∃ c : R, a ≤ c ∧ c ≤ b ∧ f.eval c = 0) ∧
      ∀ a b : R, a < b → f.eval a = f.eval b →
        ∃ c : R, a < c ∧ c < b ∧ (Polynomial.derivative f).eval c = 0 := by
  refine ⟨fun a b hab ha hb => isRealClosed_ivt f hab ha hb, fun a b hab hfab => ?_⟩
  let f₁ : Polynomial R := f - Polynomial.C (f.eval a)
  have hf₁_deriv : Polynomial.derivative f₁ = Polynomial.derivative f := by simp [f₁]
  by_cases hf₁0 : f₁ = 0
  · exact ⟨(a + b) / 2, by linarith, by linarith, by
      rw [← hf₁_deriv, hf₁0, map_zero, Polynomial.eval_zero]⟩
  · let S : Finset R := f₁.roots.toFinset.filter fun r => a < r ∧ r ≤ b
    have hbS : b ∈ S :=
      Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf₁0).mpr (by simp [f₁, hfab])),
          hab, le_rfl⟩
    let b' := S.min' ⟨b, hbS⟩
    have hb'spec := Finset.mem_filter.mp (Finset.min'_mem S ⟨b, hbS⟩)
    have hno_mid : ∀ r : R, a < r → r < b' → f₁.eval r ≠ 0 := fun r har hrb' h0 => by
      have hrS : r ∈ S := by
        simp [S, Polynomial.mem_roots hf₁0, h0, har, le_trans hrb'.le hb'spec.2.2]
      linarith [Finset.min'_le S r hrS]
    obtain ⟨c, hac, hcb', hc⟩ := isRealClosed_rolle_adjacent hf₁0 hb'spec.2.1 (by simp [f₁])
      ((Polynomial.mem_roots hf₁0).mp (Multiset.mem_toFinset.mp hb'spec.1)) hno_mid
    exact ⟨c, hac, lt_of_lt_of_le hcb' hb'spec.2.2, hf₁_deriv ▸ hc⟩

end Cslib.FieldTheory.NullstellensatzAndArtinSchreier
