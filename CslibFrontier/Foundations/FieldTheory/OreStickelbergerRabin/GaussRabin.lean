/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.FiniteField.MonicPolynomials
public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Divisors

import CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.NormalBasis
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gauss–Dedekind Möbius Irreducible Count and Rabin's Irreducibility Test

Pure-algebra (`assert_not_exists Real`, `assert_not_exists Complex`) formalization of C. F. Gauss's
(1801) and R. Dedekind's (1857) exact factorization of `X ^ (|F| ^ n) - X` and Möbius inversion
formula for the number of monic irreducible polynomials of degree `n` over a finite field `F`
(reusing Mathlib's `ArithmeticFunction.moebius`), together with M. O. Rabin's (1980) deterministic
irreducibility criterion [Rabin1980b], [LidlNiederreiter1997].

## Main definitions

* `Cslib.FieldTheory.OreStickelberger.monicIrredOfDeg`: finite set of all monic irreducible
  polynomials of degree `d` over a finite field `F`.

## Main results

* `Cslib.FieldTheory.OreStickelberger.mem_monicIrredOfDeg_iff`: membership characterization for
  `monicIrredOfDeg F d`.
* `Cslib.FieldTheory.OreStickelberger.X_pow_card_pow_sub_X_eq_prod`: Gauss–Dedekind exact
  factorization `X ^ (|F| ^ n) - X = ∏ d ∈ n.divisors, ∏ f ∈ monicIrredOfDeg F d, f`.
* `Cslib.FieldTheory.OreStickelberger.mul_card_monicIrredOfDeg_eq_sum_moebius`: Gauss–Dedekind
  Möbius inversion formula `n * I_q(n) = ∑ d ∣ n, μ(n / d) * q ^ d` and positivity `1 ≤ I_q(n)`.
* `Cslib.FieldTheory.OreStickelberger.rabin_irreducible_iff`: Rabin's irreducibility criterion
  checking only maximal proper divisors `deg f / p` for prime factors `p ∣ deg f`.

## Implementation notes

`monicIrredOfDeg F d` is constructed explicitly by filtering degree-`< d` coefficient tuples for
non-divisibility by all monic polynomials of degree `1 ≤ k < d`, then mapping along
`Cslib.NumberTheory.monicOfTupleEmb F d` from `FiniteField.MonicPolynomials`. The factorization of
`X ^ (q ^ n) - X` uses the derivative `-1` to establish squarefreeness and
`eq_of_monic_dvd_squarefree_of_irred_dvd` to identify monic divisors sharing the same irreducible
factors; comparing degrees yields the divisor-sum identity inverted by Mathlib's
`ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq`.

## References

* [M. O. Rabin, *Probabilistic Algorithms in Finite Fields*][Rabin1980b].
* [R. Lidl, H. Niederreiter, *Finite Fields*][LidlNiederreiter1997].
* C. F. Gauss, *Disquisitiones Arithmeticae*, 1801.
* R. Dedekind, *Abriss einer Theorie der höheren Congruenzen in Bezug auf einen reellen
  Primzahl-Modulus*, J. Reine Angew. Math. 54, 1857.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.FieldTheory.OreStickelberger

open scoped BigOperators

universe u

/-! ### 1. Monic irreducible polynomial sets and coprimality -/

/-- Finite set of all monic irreducible polynomials of degree `d` over a finite field `F`. -/
@[expose] noncomputable def monicIrredOfDeg (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) : Finset (Polynomial F) :=
  if d = 0 then ∅
  else
    (Finset.univ.filter fun c : Fin d → F =>
      let f : Polynomial F := Cslib.NumberTheory.monicOfTuple d c
      ∀ k : Fin d, 1 ≤ k.val → ∀ a : Fin k.val → F,
        let g : Polynomial F := Cslib.NumberTheory.monicOfTuple k.val a
        ∃ j : Fin k.val, (f %ₘ g).coeff j.val ≠ 0).map
      (Cslib.NumberTheory.monicOfTupleEmb F d)

/-- Two distinct monic irreducible polynomials over a field are coprime. -/
theorem isCoprime_of_monic_irreducible_ne {F : Type u} [Field F] {f₁ f₂ : Polynomial F}
    (hm₁ : f₁.Monic) (hi₁ : Irreducible f₁) (hm₂ : f₂.Monic) (hi₂ : Irreducible f₂)
    (hne : f₁ ≠ f₂) : IsCoprime f₁ f₂ := by
  refine hi₁.coprime_iff_not_dvd.mpr fun ⟨u, hu⟩ => hne ?_
  rcases hi₂.isUnit_or_isUnit hu with h1u | huu
  · exact absurd h1u hi₁.not_isUnit
  · exact Polynomial.eq_of_monic_of_associated hm₁ hm₂ ⟨huu.unit, hu.symm⟩

/-- A monic divisor `P` of a monic squarefree polynomial `G` that captures every monic irreducible
factor of `G` must equal `G`. -/
theorem eq_of_monic_dvd_squarefree_of_irred_dvd {F : Type u} [Field F]
    {G P : Polynomial F} (hG_mon : G.Monic) (hP_mon : P.Monic) (hG_sq : Squarefree G)
    (hP_dvd : P ∣ G)
    (hirred : ∀ r : Polynomial F, r.Monic → Irreducible r → r ∣ G → r ∣ P) :
    G = P := by
  obtain ⟨Q, hGQ⟩ := hP_dvd
  have hQ_monic : Q.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hGQ
    rw [hG_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hP_mon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hQ_one : Q = 1 := by
    by_contra hne1
    have hQ_nu : ¬ IsUnit Q := fun hu =>
      hne1 (Polynomial.eq_one_of_monic_natDegree_zero hQ_monic
        ((isUnit_poly_iff_natDegree_zero Q).mp hu).left)
    obtain ⟨r, hr_mon, hr_irred, hr_dvd_Q⟩ :=
      Polynomial.exists_monic_irreducible_factor Q hQ_nu
    have hr_dvd_G : r ∣ G := dvd_trans hr_dvd_Q ⟨P, by rw [hGQ, mul_comm]⟩
    have hr_dvd_P : r ∣ P := hirred r hr_mon hr_irred hr_dvd_G
    have hrr : r * r ∣ G := by
      rw [hGQ]
      exact mul_dvd_mul hr_dvd_P hr_dvd_Q
    exact hr_irred.not_isUnit (hG_sq r hrr)
  rw [hGQ, hQ_one, mul_one]

/-! ### 2. Gauss–Dedekind factorization, Möbius inversion, and Rabin's criterion -/

section GaussRabin

variable (F : Type u) [Field F] [Fintype F]

/-- Membership in `monicIrredOfDeg F d` characterizes monic irreducible polynomials of degree
`d`. -/
theorem mem_monicIrredOfDeg_iff [DecidableEq F] (d : ℕ) (f : Polynomial F) :
    f ∈ monicIrredOfDeg F d ↔ f.Monic ∧ f.natDegree = d ∧ Irreducible f := by
  unfold monicIrredOfDeg
  by_cases hd : d = 0
  · subst hd
    simp only [↓reduceIte, Finset.notMem_empty, false_iff, not_and]
    intro hf hdeg hirr
    have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hdeg
    exact hirr.not_isUnit (hf1 ▸ isUnit_one)
  · rw [ite_eq_right hd, Finset.mem_map]
    constructor
    · -- Forward direction: no nontrivial proper monic divisor implies irreducibility.
      rintro ⟨c, hc, rfl⟩
      have hmon : (Cslib.NumberTheory.monicOfTupleEmb F d c).Monic :=
        Cslib.NumberTheory.monicOfTuple_monic d c
      have hdeg : (Cslib.NumberTheory.monicOfTupleEmb F d c).natDegree = d :=
        Cslib.NumberTheory.monicOfTuple_natDegree d c
      refine ⟨hmon, hdeg, ?_⟩
      have hcond := (Finset.mem_filter.mp hc).right
      refine ⟨fun hu => hd (hdeg ▸ ((isUnit_poly_iff_natDegree_zero _).mp hu).left), ?_⟩
      intro p q hpq
      have hp0 : p ≠ 0 := fun h0 => hmon.ne_zero (by rw [hpq, h0, zero_mul])
      have hq0 : q ≠ 0 := fun h0 => hmon.ne_zero (by rw [hpq, h0, mul_zero])
      have hsum := Polynomial.natDegree_mul hp0 hq0
      rw [← hpq, hdeg] at hsum
      by_cases hpdeg : p.natDegree = 0
      · left
        exact (isUnit_poly_iff_natDegree_zero p).mpr ⟨hpdeg, fun h0 =>
          hp0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hpdeg, h0, map_zero])⟩
      · by_cases hqdeg : q.natDegree = 0
        · right
          exact (isUnit_poly_iff_natDegree_zero q).mpr ⟨hqdeg, fun h0 =>
            hq0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg, h0, map_zero])⟩
        · exfalso
          have hplt : p.natDegree < d := by omega
          let g := Polynomial.C p.leadingCoeff⁻¹ * p
          have hg_mon : g.Monic := by
            dsimp only [g]
            rw [mul_comm]
            exact Polynomial.monic_mul_leadingCoeff_inv hp0
          have hg_deg : g.natDegree = p.natDegree :=
            Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0))
          have hg_eq : g = Cslib.NumberTheory.monicOfTuple p.natDegree (fun j => g.coeff j.val) :=
            Cslib.NumberTheory.eq_monicOfTuple_of_monic_deg hg_mon hg_deg
          obtain ⟨j, hj⟩ := hcond ⟨p.natDegree, hplt⟩ (Nat.pos_of_ne_zero hpdeg)
            (fun j => g.coeff j.val)
          have hdvd : g ∣ Cslib.NumberTheory.monicOfTupleEmb F d c := by
            refine ⟨Polynomial.C p.leadingCoeff * q, ?_⟩
            dsimp only [g]
            rw [hpq]
            have hinv : Polynomial.C p.leadingCoeff⁻¹ * Polynomial.C p.leadingCoeff = 1 := by
              rw [← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp0), map_one]
            calc p * q = 1 * (p * q) := (one_mul _).symm
              _ = (Polynomial.C p.leadingCoeff⁻¹ * Polynomial.C p.leadingCoeff) * (p * q) := by
                  rw [hinv]
              _ = Polynomial.C p.leadingCoeff⁻¹ * p * (Polynomial.C p.leadingCoeff * q) := by ring
          have hrem0 : Cslib.NumberTheory.monicOfTupleEmb F d c %ₘ g = 0 :=
            (Polynomial.modByMonic_eq_zero_iff_dvd hg_mon).mpr hdvd
          change (Cslib.NumberTheory.monicOfTupleEmb F d c %ₘ
            Cslib.NumberTheory.monicOfTuple p.natDegree
              (fun j => g.coeff j.val)).coeff j.val ≠ 0 at hj
          rw [← hg_eq, hrem0, Polynomial.coeff_zero] at hj
          exact hj rfl
    · -- Converse: any monic irreducible of degree `d` leaves nonzero remainder modulo smaller
      -- monic polynomials.
      rintro ⟨hf, hdeg, hirr⟩
      refine ⟨fun i => f.coeff i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (Cslib.NumberTheory.eq_monicOfTuple_of_monic_deg hf hdeg).symm⟩
      dsimp only
      intro k hk a
      let g : Polynomial F := Cslib.NumberTheory.monicOfTuple k.val a
      have hg_mon : g.Monic := Cslib.NumberTheory.monicOfTuple_monic k.val a
      have hg_deg : g.natDegree = k.val := Cslib.NumberTheory.monicOfTuple_natDegree k.val a
      have hrem_ne : f %ₘ g ≠ 0 := by
        intro hrem0
        have hdvd : g ∣ f := (Polynomial.modByMonic_eq_zero_iff_dvd hg_mon).mp hrem0
        obtain ⟨q, hq⟩ := hdvd
        rcases hirr.isUnit_or_isUnit hq with hgu | hqu
        · have := ((isUnit_poly_iff_natDegree_zero g).mp hgu).left
          omega
        · have hq0 : q ≠ 0 := hqu.ne_zero
          have hqdeg := ((isUnit_poly_iff_natDegree_zero q).mp hqu).left
          have hm := Polynomial.natDegree_mul hg_mon.ne_zero hq0
          rw [← hq, hdeg, hg_deg, hqdeg, add_zero] at hm
          exact (ne_of_lt k.isLt) hm.symm
      have hrem_deg : (f %ₘ g).natDegree < k.val := by
        rw [← hg_deg]
        exact Polynomial.natDegree_modByMonic_lt f hg_mon fun h1 => by
          have := congrArg Polynomial.natDegree h1
          rw [hg_deg, Polynomial.natDegree_one] at this
          omega
      have hfeq : Cslib.NumberTheory.monicOfTuple d (fun i => f.coeff i.val) = f :=
        (Cslib.NumberTheory.eq_monicOfTuple_of_monic_deg hf hdeg).symm
      refine ⟨⟨(f %ₘ g).natDegree, hrem_deg⟩, ?_⟩
      change (Cslib.NumberTheory.monicOfTuple d (fun i => f.coeff i.val) %ₘ g).coeff
        (f %ₘ g).natDegree ≠ 0
      rw [hfeq]
      exact Polynomial.leadingCoeff_ne_zero.mpr hrem_ne

/-- Gauss–Dedekind exact factorization: `X ^ (q ^ n) - X` equals the product of all monic
irreducible polynomials over `F` whose degree divides `n`. -/
theorem X_pow_card_pow_sub_X_eq_prod [DecidableEq F] {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.X : Polynomial F) ^ (Fintype.card F ^ n) - Polynomial.X =
      ∏ d ∈ n.divisors, ∏ f ∈ monicIrredOfDeg F d, f := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  set G : Polynomial F := (Polynomial.X : Polynomial F) ^ (q ^ n) - Polynomial.X
  have hqn_gt : 1 < q ^ n := lt_of_lt_of_le (by omega : 1 < q) (Nat.le_self_pow (by omega) q)
  have hG_monic : G.Monic := by
    refine (Polynomial.monic_X_pow (q ^ n)).sub_of_left ?_
    rw [Polynomial.degree_X, Polynomial.degree_X_pow]
    exact_mod_cast hqn_gt
  -- Step 1: `G' = -1` in characteristic `p`, so `G` is squarefree.
  have hG_sqfree : Squarefree G := by
    obtain ⟨p, m, _, hchar, hcard⟩ := finiteField_card_eq_prime_pow F
    have : CharP F p := hchar
    have hderiv : G.derivative = -1 := by
      dsimp only [G]
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
      have hdvd_p : p ∣ q ^ n := by
        dsimp only [q]
        rw [hcard, ← pow_mul]
        exact dvd_pow_self p (Nat.mul_ne_zero m.ne_zero (by omega))
      have hcast0 : ((q ^ n : ℕ) : F) = 0 := (CharP.cast_eq_zero_iff F p _).mpr hdvd_p
      rw [hcast0, map_zero, zero_mul, zero_sub]
    intro r ⟨k, hk⟩
    have hr_dvd_deriv : r ∣ G.derivative := by
      have hd := congrArg Polynomial.derivative hk
      rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at hd
      refine ⟨(r.derivative + r.derivative) * k + r * k.derivative, ?_⟩
      rw [hd]
      ring
    rw [hderiv] at hr_dvd_deriv
    exact isUnit_of_dvd_one (dvd_neg.mp hr_dvd_deriv)
  -- Step 2: form the monic product `P` of all monic irreducibles of degree dividing `n` and show
  -- `P ∣ G` by pairwise coprimality.
  set P : Polynomial F := ∏ d ∈ n.divisors, ∏ f ∈ monicIrredOfDeg F d, f
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun d _ =>
      Polynomial.monic_prod_of_monic _ _ fun f hf => ((mem_monicIrredOfDeg_iff F d f).mp hf).left
  have hP_dvd_G : P ∣ G := by
    let S : Finset (Polynomial F) := n.divisors.biUnion (monicIrredOfDeg F)
    have hdisj : (n.divisors : Set ℕ).PairwiseDisjoint (monicIrredOfDeg F) := by
      intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro f hf₁ hf₂
      have h1 := ((mem_monicIrredOfDeg_iff F d₁ f).mp hf₁).right.left
      have h2 := ((mem_monicIrredOfDeg_iff F d₂ f).mp hf₂).right.left
      exact hne (h1.symm.trans h2)
    have hP_eq : P = ∏ f ∈ S, f := (Finset.prod_biUnion hdisj).symm
    rw [hP_eq]
    refine Finset.prod_dvd_of_coprime ?_ fun f hf => ?_
    · intro f₁ hf₁ f₂ hf₂ hne
      obtain ⟨d₁, _, hmem₁⟩ := Finset.mem_biUnion.mp hf₁
      obtain ⟨d₂, _, hmem₂⟩ := Finset.mem_biUnion.mp hf₂
      obtain ⟨hm₁, _, hi₁⟩ := (mem_monicIrredOfDeg_iff F d₁ f₁).mp hmem₁
      obtain ⟨hm₂, _, hi₂⟩ := (mem_monicIrredOfDeg_iff F d₂ f₂).mp hmem₂
      exact isCoprime_of_monic_irreducible_ne hm₁ hi₁ hm₂ hi₂ hne
    · obtain ⟨d, hd, hmem⟩ := Finset.mem_biUnion.mp hf
      obtain ⟨_, hdeg, hirr⟩ := (mem_monicIrredOfDeg_iff F d f).mp hmem
      have h := hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp
        (hdeg.symm ▸ (Nat.mem_divisors.mp hd).left)
      rwa [Nat.card_eq_fintype_card] at h
  -- Step 3: every monic irreducible factor of `G` has degree dividing `n`, hence divides `P`.
  exact eq_of_monic_dvd_squarefree_of_irred_dvd hG_monic hP_monic hG_sqfree hP_dvd_G
    fun r hr_mon hr_irred hr_dvd_G => by
      have hdeg_dvd : r.natDegree ∣ n :=
        hr_irred.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr
          (by rwa [Nat.card_eq_fintype_card])
      have hr_mem : r ∈ monicIrredOfDeg F r.natDegree :=
        (mem_monicIrredOfDeg_iff F r.natDegree r).mpr ⟨hr_mon, rfl, hr_irred⟩
      have hd_mem : r.natDegree ∈ n.divisors := Nat.mem_divisors.mpr ⟨hdeg_dvd, by omega⟩
      exact dvd_trans (Finset.dvd_prod_of_mem (f := id) hr_mem)
        (Finset.dvd_prod_of_mem (f := fun d => ∏ f ∈ monicIrredOfDeg F d, f) hd_mem)

/-- Gauss–Dedekind Möbius formula for the number of monic irreducible polynomials of degree `n`
over a finite field `F` (using Mathlib's `ArithmeticFunction.moebius`), together with positivity
`1 ≤ (monicIrredOfDeg F n).card`. -/
theorem mul_card_monicIrredOfDeg_eq_sum_moebius [DecidableEq F] {n : ℕ} (hn : 1 ≤ n) :
    (n : ℤ) * ((monicIrredOfDeg F n).card : ℤ) =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) * (Fintype.card F : ℤ) ^ d ∧
    1 ≤ (monicIrredOfDeg F n).card := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  -- Step 1: degree comparison of `X_pow_card_pow_sub_X_eq_prod` gives
  -- `q ^ m = ∑ k ∣ m, k * I_q(k)`.
  have hdeg_sum : ∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ m.divisors, (k : ℤ) * ((monicIrredOfDeg F k).card : ℤ) = (q : ℤ) ^ m := by
    intro m hm
    have hfac := X_pow_card_pow_sub_X_eq_prod F hm
    have hqm_gt : 1 < q ^ m := lt_of_lt_of_le (by omega : 1 < q) (Nat.le_self_pow (by omega) q)
    have hlhs_deg : ((Polynomial.X : Polynomial F) ^ (q ^ m) - Polynomial.X).natDegree = q ^ m := by
      compute_degree!
      · simp [show q ≠ 1 by lia, show m ≠ 0 by lia]
      · omega
    have hrhs_deg : (∏ d ∈ m.divisors, ∏ f ∈ monicIrredOfDeg F d, f).natDegree =
        ∑ d ∈ m.divisors, d * (monicIrredOfDeg F d).card := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun d _ =>
        Polynomial.monic_prod_of_monic _ _ fun f hf =>
          ((mem_monicIrredOfDeg_iff F d f).mp hf).left)]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun f hf =>
        ((mem_monicIrredOfDeg_iff F d f).mp hf).left)]
      have hcongr : ∑ f ∈ monicIrredOfDeg F d, f.natDegree = ∑ _ ∈ monicIrredOfDeg F d, d :=
        Finset.sum_congr rfl fun f hf => ((mem_monicIrredOfDeg_iff F d f).mp hf).right.left
      rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
    have hnat : ∑ d ∈ m.divisors, d * (monicIrredOfDeg F d).card = q ^ m := by
      rw [← hrhs_deg, ← hfac, hlhs_deg]
    exact_mod_cast hnat
  -- Step 2: apply Möbius inversion to `hdeg_sum`.
  have hmoeb : (n : ℤ) * ((monicIrredOfDeg F n).card : ℤ) =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) * (q : ℤ) ^ d := by
    have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
      (f := fun k => (k : ℤ) * ((monicIrredOfDeg F k).card : ℤ))
      (g := fun k => (q : ℤ) ^ k)).mp hdeg_sum n hn
    simpa only [Int.cast_id,
      Nat.sum_divisorsAntidiagonal' (f := fun a b => ArithmeticFunction.moebius a * (q : ℤ) ^ b)]
      using hinv.symm
  -- Step 3: lower-bound the Möbius sum by `q ^ n - ∑_{k < n} q ^ k > 0`.
  have hpos : 1 ≤ (monicIrredOfDeg F n).card := by
    have hmu_bound : ∀ m : ℕ, -1 ≤ ArithmeticFunction.moebius m := fun m => by
      rcases ArithmeticFunction.moebius_eq_or m with h | h | h <;> omega
    have hsplit : ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) * (q : ℤ) ^ d =
        (q : ℤ) ^ n +
          ∑ d ∈ n.divisors.erase n, ArithmeticFunction.moebius (n / d) * (q : ℤ) ^ d := by
      rw [← Finset.add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩),
        Nat.div_self (by omega), ArithmeticFunction.moebius_apply_one, one_mul]
    have hrest_ge : -(∑ k ∈ Finset.range n, (q : ℤ) ^ k) ≤
        ∑ d ∈ n.divisors.erase n, ArithmeticFunction.moebius (n / d) * (q : ℤ) ^ d := by
      have h1 : -(∑ d ∈ n.divisors.erase n, (q : ℤ) ^ d) ≤
          ∑ d ∈ n.divisors.erase n, ArithmeticFunction.moebius (n / d) * (q : ℤ) ^ d := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun d _ => ?_
        have hqpow : (0 : ℤ) ≤ (q : ℤ) ^ d := by positivity
        have hm := hmu_bound (n / d)
        nlinarith
      have h2 : ∑ d ∈ n.divisors.erase n, (q : ℤ) ^ d ≤ ∑ k ∈ Finset.range n, (q : ℤ) ^ k := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun k _ _ => by positivity)
        have hne := (Finset.mem_erase.mp hd).left
        have hle :=
          Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).right).left
        exact Finset.mem_range.mpr (lt_of_le_of_ne hle hne)
      linarith
    have hgeom : (∑ k ∈ Finset.range n, (q : ℤ) ^ k) < (q : ℤ) ^ n := by
      have hmul : ((q : ℤ) - 1) * ∑ k ∈ Finset.range n, (q : ℤ) ^ k = (q : ℤ) ^ n - 1 := by
        have := mul_geom_sum (q : ℤ) n
        linarith
      have hq1 : (1 : ℤ) ≤ (q : ℤ) - 1 := by omega
      have hnn : (0 : ℤ) ≤ ∑ k ∈ Finset.range n, (q : ℤ) ^ k :=
        Finset.sum_nonneg fun k _ => by positivity
      nlinarith
    have hpos_int : (0 : ℤ) < (n : ℤ) * ((monicIrredOfDeg F n).card : ℤ) := by
      rw [hmoeb, hsplit]
      linarith
    by_contra h0
    have hz : (monicIrredOfDeg F n).card = 0 := by omega
    rw [hz, Nat.cast_zero, mul_zero] at hpos_int
    exact lt_irrefl 0 hpos_int
  exact ⟨hmoeb, hpos⟩

/-- M. O. Rabin's (1980) deterministic irreducibility criterion over finite fields [Rabin1980b]:
a polynomial `f ∈ F[X]` is irreducible if and only if `1 ≤ f.natDegree`,
`f ∣ X ^ (|F| ^ deg f) - X`, and `IsCoprime f (X ^ (|F| ^ (deg f / p)) - X)` for every prime
divisor `p` of `f.natDegree`. -/
theorem rabin_irreducible_iff {f : Polynomial F} :
    Irreducible f ↔
      1 ≤ f.natDegree ∧
      f ∣ ((Polynomial.X : Polynomial F) ^ (Fintype.card F ^ f.natDegree) - Polynomial.X) ∧
      ∀ p ∈ f.natDegree.primeFactors,
        IsCoprime f
          ((Polynomial.X : Polynomial F) ^ (Fintype.card F ^ (f.natDegree / p)) -
            Polynomial.X) := by
  set n := f.natDegree
  constructor
  · intro hirr
    have hiff := Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime.mp hirr
    rw [Nat.card_eq_fintype_card] at hiff
    refine ⟨hiff.left, hiff.right.left, fun p hp => ?_⟩
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    exact hiff.right.right (n / p) (Nat.div_dvd_of_dvd hp_dvd)
      (Nat.div_lt_self hiff.left hp_pr.one_lt).ne
  · rintro ⟨hn, hdvd, hcop_primes⟩
    rw [Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime,
      Nat.card_eq_fintype_card]
    refine ⟨hn, hdvd, fun m hm hne => ?_⟩
    -- Every proper divisor `m ∣ n` divides `n / p` for some prime divisor `p` of `n / m`.
    have hq_ne1 : n / m ≠ 1 := fun h1 => by
      have hmul := Nat.mul_div_cancel' hm
      rw [h1, mul_one] at hmul
      exact hne hmul
    obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hq_ne1
    have hp_dvd_n : p ∣ n := dvd_trans hp_dvd (Nat.div_dvd_of_dvd hm)
    have hp_n : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd_n, by omega⟩
    have hm_dvd_np : m ∣ n / p := by
      obtain ⟨a, ha⟩ := hp_dvd
      have hn_eq : n = p * (m * a) := by
        calc n = m * (n / m) := (Nat.mul_div_cancel' hm).symm
          _ = m * (p * a) := by rw [ha]
          _ = p * (m * a) := by ring
      refine ⟨a, ?_⟩
      rw [hn_eq, Nat.mul_div_cancel_left _ hp_pr.pos]
    have hdvd_sub :
        ((Polynomial.X : Polynomial F) ^ (Fintype.card F ^ m) - Polynomial.X) ∣
          ((Polynomial.X : Polynomial F) ^ (Fintype.card F ^ (n / p)) - Polynomial.X) :=
      dvd_pow_pow_sub_self_of_dvd hm_dvd_np
    obtain ⟨u, v, huv⟩ := hcop_primes p hp_n
    obtain ⟨w, hw⟩ := hdvd_sub
    refine ⟨u, v * w, ?_⟩
    rw [← huv, hw]
    ring

end GaussRabin

end Cslib.FieldTheory.OreStickelberger
