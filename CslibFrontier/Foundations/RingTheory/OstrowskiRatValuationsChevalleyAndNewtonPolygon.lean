/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Rational Valuation Subrings, Dumas's Newton Polygon, and Schur's Exponential Irreducibility

Zero-`Real` and zero-`Complex` development of rational valuation-subring and discrete-valuation
classifications alongside Dumas's Newton polygon irreducibility theorem and Schur's prime-power
truncated exponential irreducibility theorem:

1. **Rational product formula, Chevalley–Krull valuation subrings, and discrete valuations on `ℚ`:**
   - the `ℚˣ` product formula `|q| * ∏ p ∈ S, (p : ℚ) ^ (-padicValRat p q) = 1`,
   - complete classification of `ValuationSubring ℚ` into `⊤` and the prime localizations
     `ratPLocalValuationSubring p hp`, together with the intersection `⋂_p ℤ_{(p)} = ℤ`,
   - complete classification of nontrivial `AddValuation ℚ (WithTop ℤ)` as positive integer
     multiples of `padicValRat p`.
2. **Dumas's (1906) Newton polygon irreducibility theorem and applications:**
   - weighted tropical `p`-adic valuation `tropicalNewtonVal` and extremal achieving indices
     `tropicalNewtonMinIdx` / `tropicalNewtonMaxIdx` with exact additivity under polynomial
     multiplication,
   - Dumas's single-segment coprime-slope irreducibility theorem over `ℤ[X]` and `ℚ[X]`, Sophie
     Germain's sharpness counterexample `X ^ 4 + 4`, and direct recovery of Eisenstein's criterion,
   - Königsberger–Dumas binomial irreducibility for `X ^ n + C (c * p ^ r)` with `Nat.Coprime n r`,
   - Schur's (1930) irreducibility of prime-power truncated exponential polynomials
     `∑_{j=0}^{p^m} X ^ j / j!` over `ℚ` and `scaledTruncExpPoly (p ^ m)` over `ℤ` and `ℚ`.

## Main definitions

* `Cslib.RingTheory.ValuationsAndNewtonPolygon.ratPLocalValuationSubring`: prime localization
  valuation subring `ℤ_{(p)} = {q : ℚ | ¬ p ∣ q.den}` of `ℚ`.
* `Cslib.RingTheory.ValuationsAndNewtonPolygon.tropicalNewtonVal`: weighted tropical `p`-adic
  valuation `min_{i ∈ g.support} (n * v_p(g_i) + r * i)` on `ℤ[X]`.
* `Cslib.RingTheory.ValuationsAndNewtonPolygon.tropicalNewtonMinIdx`: smallest degree achieving
  `tropicalNewtonVal p n r g`.
* `Cslib.RingTheory.ValuationsAndNewtonPolygon.tropicalNewtonMaxIdx`: largest degree achieving
  `tropicalNewtonVal p n r g`.
* `Cslib.RingTheory.ValuationsAndNewtonPolygon.scaledTruncExpPoly`: scaled truncated exponential
  polynomial `E_n(X) = ∑_{j=0}^n (n! / j!) X ^ j ∈ ℤ[X]`.

## Main results

* `Cslib.RingTheory.ValuationsAndNewtonPolygon.rat_product_formula`: rational product formula on
  `ℚˣ`.
* `Cslib.RingTheory.ValuationsAndNewtonPolygon.mem_ratPLocalValuationSubring_iff`: membership,
  `padicValRat` characterization, properness, and prime injectivity of `ratPLocalValuationSubring`.
* `Cslib.RingTheory.ValuationsAndNewtonPolygon.ostrowski_rat_valuationSubring_classification`:
  every `ValuationSubring ℚ` is either `⊤` or `ratPLocalValuationSubring p hp` for a unique prime
  `p`.
* `Cslib.RingTheory.ValuationsAndNewtonPolygon.rat_mem_forall_pLocalValuationSubring_iff_int`:
  intersection `⋂_p ℤ_{(p)} = ℤ`.
* `Cslib.RingTheory.ValuationsAndNewtonPolygon.ostrowski_rat_discrete_valuation_iff`: complete
  classification of nontrivial `AddValuation ℚ (WithTop ℤ)`.
* `Cslib.RingTheory.ValuationsAndNewtonPolygon.tropicalNewton_spec`: characterization of
  `tropicalNewtonVal`, `tropicalNewtonMinIdx`, and `tropicalNewtonMaxIdx`.
* `Cslib.RingTheory.ValuationsAndNewtonPolygon.dumas_tropicalNewton_mul`: additivity of
  `tropicalNewtonVal` and extremal achieving indices under multiplication in `ℤ[X]`.
* `Cslib.RingTheory.ValuationsAndNewtonPolygon.dumas_newton_polygon_irreducible_int` and
  `Cslib.RingTheory.ValuationsAndNewtonPolygon.dumas_newton_polygon_irreducible_rat`: Dumas's
  single-segment coprime-slope Newton polygon irreducibility theorem over `ℤ` and `ℚ`.
* `Cslib.RingTheory.ValuationsAndNewtonPolygon.sophie_germain_dumas_coprime_sharp`: sharpness of
  `Nat.Coprime n r` in Dumas's theorem (`X ^ 4 + 4`).
* `Cslib.RingTheory.ValuationsAndNewtonPolygon.eisenstein_irreducible_of_dumas`: Eisenstein's
  irreducibility criterion derived from Dumas's theorem.
* `Cslib.RingTheory.ValuationsAndNewtonPolygon.binomial_prime_pow_irreducible`: Königsberger–Dumas
  binomial irreducibility over `ℤ` and `ℚ`.
* `Cslib.RingTheory.ValuationsAndNewtonPolygon.schur_primePow_truncExp_irreducible`: Schur's
  prime-power truncated exponential irreducibility over `ℤ` and `ℚ`.

## Implementation notes

For Ostrowski's classification of `AbsoluteValue ℚ ℝ` and irreducibility of cyclotomic polynomials
`Polynomial.cyclotomic`, use Mathlib's `Mathlib.NumberTheory.Ostrowski` and
`Mathlib.RingTheory.Polynomial.Cyclotomic.Roots` directly. Here every public and private import is
`Real`- and `Complex`-free, building directly on Mathlib's `padicValRat`, `multiplicity`,
`Nat.factorization`, `ValuationSubring`, `AddValuation`, and
`Nat.Prime.sub_one_mul_multiplicity_factorial`.

## References

* A. M. Ostrowski, *Über einige Lösungen der Funktionalgleichung `φ(x)·φ(y) = φ(xy)`*,
  Acta Math. 41 (1916/1918).
* W. Krull, *Allgemeine Bewertungstheorie*, J. Reine Angew. Math. 167 (1932).
* C. Chevalley, *Introduction to the Theory of Algebraic Functions of One Variable*, AMS (1951).
* G. Dumas, *Sur quelques cas d'irréductibilité des polynômes à coefficients rationnels*,
  J. Math. Pures Appl. (6) 2 (1906).
* G. Eisenstein, *Über die Irreductibilität und einige andere Eigenschaften der Gleichung, von
  welcher die Theilung der ganzen Lemniscate abhängt*, J. Reine Angew. Math. 39 (1850).
* A.-M. Legendre, *Essai sur la théorie des nombres* (1808).
* I. Schur, *Einige Sätze über Primzahlen mit Anwendungen auf Irreduzibilitätsfragen, II*,
  Sitzungsber. Preuss. Akad. Wiss. (1930).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RingTheory.ValuationsAndNewtonPolygon

open scoped BigOperators Polynomial

/-! ### 0. Private prime-factorization helper over `ℕ` and `ℚ` -/

private theorem nat_eq_prod_prime_pow {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ)
    (hSprime : ∀ p ∈ S, p.Prime) (hS : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ S) :
    (n : ℚ) = ∏ p ∈ S, (p : ℚ) ^ (multiplicity p n : ℤ) := by
  have hsub : n.factorization.support ⊆ S := fun p hp => by
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    exact hS p hp.1 hp.2.1
  have hprod : ∏ p ∈ S, p ^ n.factorization p = n := by
    rw [← Finsupp.prod_of_support_subset n.factorization hsub (· ^ ·) (fun p _ => pow_zero p)]
    exact Nat.prod_factorization_pow_eq_self hn
  calc (n : ℚ) = ((∏ p ∈ S, p ^ n.factorization p : ℕ) : ℚ) := by rw [hprod]
    _ = ∏ p ∈ S, (p : ℚ) ^ (multiplicity p n : ℤ) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.cast_pow, Nat.factorization_def n (hSprime p hp), ← zpow_natCast]

/-! ### 1. Rational Product Formula, Valuation Subrings, and Discrete Valuations -/

/-- **Product Formula on `ℚˣ` (`0 Real`).** For every nonzero `q : ℚ` and finite set of primes `S`
containing all prime divisors of `q.num.natAbs` and `q.den`,
`|q| * ∏ p ∈ S, (p : ℚ) ^ (-padicValRat p q) = 1`. -/
theorem rat_product_formula {q : ℚ} (hq : q ≠ 0) (S : Finset ℕ)
    (hSprime : ∀ p ∈ S, p.Prime)
    (hnum : ∀ p : ℕ, p.Prime → p ∣ q.num.natAbs → p ∈ S)
    (hden : ∀ p : ℕ, p.Prime → p ∣ q.den → p ∈ S) :
    |q| * (∏ p ∈ S, (p : ℚ) ^ (-padicValRat p q)) = 1 := by
  have hnum0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have hprod_num := nat_eq_prod_prime_pow hnum0 S hSprime hnum
  have hprod_den := nat_eq_prod_prime_pow q.den_nz S hSprime hden
  have habs_q : |q| = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [abs_div, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
      abs_of_pos (Nat.cast_pos.mpr q.pos)]
  have hprod_q : |q| = ∏ p ∈ S, (p : ℚ) ^ padicValRat p q := by
    rw [habs_q, hprod_num, hprod_den, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hSprime p hp).ne_zero
    rw [← zpow_sub₀ hp0, padicValRat_def, padicValInt]
  rw [hprod_q, ← Finset.prod_mul_distrib]
  refine (Finset.prod_congr rfl fun p hp => ?_).trans Finset.prod_const_one
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hSprime p hp).ne_zero
  rw [← zpow_add₀ hp0, add_neg_cancel, zpow_zero]

/-- Prime localization valuation subring `ℤ_{(p)} = {q : ℚ | ¬ p ∣ q.den}` of `ℚ`. -/
def ratPLocalValuationSubring (p : ℕ) (hp : p.Prime) : ValuationSubring ℚ where
  carrier := {q : ℚ | ¬ p ∣ q.den}
  mul_mem' := fun {a b} ha hb h => by
    rcases hp.dvd_mul.mp (h.trans (Rat.mul_den_dvd a b)) with h1 | h2
    · exact ha h1
    · exact hb h2
  one_mem' := hp.not_dvd_one
  add_mem' := fun {a b} ha hb h => by
    rcases hp.dvd_mul.mp (h.trans (Rat.add_den_dvd a b)) with h1 | h2
    · exact ha h1
    · exact hb h2
  zero_mem' := hp.not_dvd_one
  neg_mem' := fun {a} ha h => ha (by simpa only [Rat.neg_den] using h)
  mem_or_inv_mem' := fun q => by
    by_cases h : p ∣ q.den
    · right
      have hq0 : q ≠ 0 := by
        rintro rfl
        exact hp.not_dvd_one h
      change ¬ p ∣ q⁻¹.den
      rw [Rat.den_inv_of_ne_zero hq0]
      intro hnum
      exact hp.not_dvd_one (q.reduced ▸ Nat.dvd_gcd hnum h)
    · exact Or.inl h

/-- Exact membership, `padicValRat` characterization, properness, and prime injectivity of
`ratPLocalValuationSubring p hp`. -/
theorem mem_ratPLocalValuationSubring_iff {p : ℕ} (hp : p.Prime) (q : ℚ) :
    (q ∈ ratPLocalValuationSubring p hp ↔ ¬ p ∣ q.den) ∧
      (q ∈ ratPLocalValuationSubring p hp ↔ q = 0 ∨ 0 ≤ padicValRat p q) ∧
      ratPLocalValuationSubring p hp ≠ ⊤ ∧
      (∀ (p' : ℕ) (hp' : p'.Prime),
        ratPLocalValuationSubring p hp = ratPLocalValuationSubring p' hp' → p = p') := by
  have : Fact p.Prime := ⟨hp⟩
  have hmem : q ∈ ratPLocalValuationSubring p hp ↔ ¬ p ∣ q.den := Iff.rfl
  have hval : (¬ p ∣ q.den) ↔ q = 0 ∨ 0 ≤ padicValRat p q := by
    by_cases hq0 : q = 0
    · subst hq0; exact ⟨fun _ => Or.inl rfl, fun _ => hp.not_dvd_one⟩
    · simp only [hq0, false_or, padicValRat_def, padicValInt, sub_nonneg, Nat.cast_le]
      constructor
      · intro hnd
        rw [multiplicity_eq_zero_of_not_dvd hnd]
        exact Nat.zero_le _
      · intro hle hdvd
        have hpos : 1 ≤ multiplicity p q.den := one_le_multiplicity_of_dvd q.den_nz hdvd
        have hnum_ne : multiplicity p q.num.natAbs ≠ 0 := by omega
        have hdvd_num : p ∣ q.num.natAbs := Nat.multiplicity_dvd_of_ne_zero hnum_ne
        exact hp.not_dvd_one (q.reduced ▸ Nat.dvd_gcd hdvd_num hdvd)
  have hinv_den : ∀ {r : ℕ}, r.Prime → ((r : ℚ)⁻¹).den = r := fun {r} hr => by
    have hq0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne_zero
    rw [Rat.den_inv_of_ne_zero hq0]
    simp
  have hne_top : ratPLocalValuationSubring p hp ≠ ⊤ := by
    intro heq
    have hmem_inv : (p : ℚ)⁻¹ ∈ ratPLocalValuationSubring p hp := by
      rw [heq]; exact ValuationSubring.mem_top _
    change ¬ p ∣ ((p : ℚ)⁻¹).den at hmem_inv
    rw [hinv_den hp] at hmem_inv
    exact hmem_inv dvd_rfl
  refine ⟨hmem, hmem.trans hval, hne_top, fun p' hp' heq => ?_⟩
  have hnot_in : (p' : ℚ)⁻¹ ∉ ratPLocalValuationSubring p hp := by
    rw [heq]
    intro hmem'
    change ¬ p' ∣ ((p' : ℚ)⁻¹).den at hmem'
    rw [hinv_den hp'] at hmem'
    exact hmem' dvd_rfl
  change ¬ ¬ p ∣ ((p' : ℚ)⁻¹).den at hnot_in
  rw [not_not, hinv_den hp'] at hnot_in
  exact (hp'.eq_one_or_self_of_dvd p hnot_in).resolve_left hp.ne_one

private theorem inv_prime_mem_ratPLocal_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (q : ℚ)⁻¹ ∈ ratPLocalValuationSubring p hp ↔ q ≠ p := by
  rw [(mem_ratPLocalValuationSubring_iff hp _).left]
  have hden : ((q : ℚ)⁻¹).den = q := by
    rw [Rat.den_inv_of_ne_zero (Nat.cast_ne_zero.mpr hq.ne_zero)]; simp
  rw [hden]
  exact ⟨fun hnd heq => hnd (heq ▸ dvd_rfl), fun hne hdvd =>
    hne ((hq.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one).symm⟩

/-- **A. M. Ostrowski's (1916) Classification of Valuation Subrings of `ℚ`.** Every
valuation subring `V : ValuationSubring ℚ` is either `⊤` or `ratPLocalValuationSubring p hp` for
a unique prime `p`. -/
theorem ostrowski_rat_valuationSubring_classification (V : ValuationSubring ℚ) :
    V = ⊤ ∨ ∃! p : ℕ, ∃ hp : p.Prime, V = ratPLocalValuationSubring p hp := by
  have hadd_step : ∀ {u w : ℤ}, u + w ≠ 0 → (w : ℚ) ≠ 0 → (u : ℚ) / (w : ℚ) ∈ V →
      ((u + w : ℤ) : ℚ)⁻¹ ∈ V → (w : ℚ)⁻¹ ∈ V := fun {u w} huw hw0 hdiv hinv => by
    have h1 : (w : ℚ)⁻¹ = (1 + (u : ℚ) / (w : ℚ)) * ((u + w : ℤ) : ℚ)⁻¹ := by
      have huw0 : (u : ℚ) + (w : ℚ) ≠ 0 := by exact_mod_cast huw
      push_cast
      field_simp [hw0, huw0]
      ring
    exact h1 ▸ V.mul_mem _ _ (V.add_mem _ _ V.one_mem hdiv) hinv
  let I : Ideal ℤ :=
    { carrier := {n : ℤ | n = 0 ∨ (n : ℚ)⁻¹ ∉ V}
      add_mem' := fun {a b} ha hb => by
        by_cases hab : a + b = 0
        · exact Or.inl hab
        · refine Or.inr fun hinv => ?_
          rcases ha with rfl | ha'
          · rw [zero_add] at hinv
            exact hb.resolve_left (by omega) hinv
          · rcases hb with rfl | hb'
            · rw [add_zero] at hinv
              exact ha' hinv
            · have ha0 : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h => ha' (by simp [h])
              have hb0 : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h => hb' (by simp [h])
              rcases V.mem_or_inv_mem ((a : ℚ) / (b : ℚ)) with hdiv | hdiv
              · exact hb' (hadd_step hab hb0 hdiv hinv)
              · rw [inv_div] at hdiv
                exact ha' (hadd_step (add_comm a b ▸ hab) ha0 hdiv (add_comm a b ▸ hinv))
      zero_mem' := Or.inl rfl
      smul_mem' := fun c {a} ha => by
        by_cases hca : c * a = 0
        · exact Or.inl hca
        · refine Or.inr fun hinv => ha.elim (fun h => hca (h ▸ mul_zero c)) fun ha' => ha' ?_
          have h1 : (a : ℚ)⁻¹ = (c : ℚ) * ((c * a : ℤ) : ℚ)⁻¹ := by
            have hc0 : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (left_ne_zero_of_mul hca)
            have ha0 : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (right_ne_zero_of_mul hca)
            push_cast
            field_simp [hc0, ha0]
          exact h1 ▸ V.mul_mem _ _ (intCast_mem V c) hinv }
  obtain ⟨d, hd⟩ := IsPrincipalIdealRing.principal I
  set m : ℕ := d.natAbs
  have hm_span : I = Ideal.span {(m : ℤ)} := by
    rw [hd]
    rcases Int.natAbs_eq d with h | h
    · rw [← h]
    · rw [show d = -(m : ℤ) by omega]
      exact Ideal.span_singleton_neg (m : ℤ)
  have hmem_of_den_notI : ∀ q : ℚ, (q.den : ℤ) ∉ I → q ∈ V := fun q hden_notI => by
    have hinvV : (q.den : ℚ)⁻¹ ∈ V := by_contra fun hnot =>
      hden_notI (Or.inr (by simpa only [Int.cast_natCast] using hnot))
    have hq_eq : q = (q.num : ℚ) * (q.den : ℚ)⁻¹ := by rw [← div_eq_mul_inv, Rat.num_div_den]
    exact hq_eq ▸ V.mul_mem _ _ (intCast_mem V q.num) hinvV
  by_cases hm0 : m = 0
  · left
    ext q
    refine iff_of_true (hmem_of_den_notI q ?_) (ValuationSubring.mem_top q)
    rw [hm_span, hm0, Nat.cast_zero, Ideal.span_singleton_zero, Ideal.mem_bot]
    exact Int.natCast_ne_zero.mpr q.den_nz
  · right
    have hI_prime : I.IsPrime := ⟨fun htop => (htop ▸ Submodule.mem_top : (1 : ℤ) ∈ I).elim
        one_ne_zero fun hinv => hinv (by simpa only [Int.cast_one, inv_one] using V.one_mem),
      fun {a b} hab => by
        by_contra hnot
        push Not at hnot
        have ha_inv : (a : ℚ)⁻¹ ∈ V := by_contra fun h => hnot.left (Or.inr h)
        have hb_inv : (b : ℚ)⁻¹ ∈ V := by_contra fun h => hnot.right (Or.inr h)
        exact hab.elim
          (mul_ne_zero (fun h => hnot.left (Or.inl h)) (fun h => hnot.right (Or.inl h)))
          fun hab_inv => hab_inv <|
            (by rw [Int.cast_mul, mul_inv] : ((a * b : ℤ) : ℚ)⁻¹ = (a : ℚ)⁻¹ * (b : ℚ)⁻¹) ▸
              V.mul_mem _ _ ha_inv hb_inv⟩
    have hm_prime : m.Prime := Nat.prime_iff_prime_int.mpr <|
      (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hm0)).mp (hm_span ▸ hI_prime)
    have hV_eq : V = ratPLocalValuationSubring m hm_prime := by
      ext q
      rw [(mem_ratPLocalValuationSubring_iff hm_prime q).left]
      refine ⟨fun hqV hdvd => ?_, fun hnd => hmem_of_den_notI q fun hmem =>
        hnd (Int.ofNat_dvd.mp (Ideal.mem_span_singleton.mp (hm_span ▸ hmem)))⟩
      have hdenI : (q.den : ℤ) ∈ I :=
        hm_span ▸ Ideal.mem_span_singleton.mpr (Int.ofNat_dvd.mpr hdvd)
      have hbez : (1 : ℤ) = q.num * Int.gcdA q.num q.den + (q.den : ℤ) * Int.gcdB q.num q.den := by
        simpa only [show Int.gcd q.num q.den = 1 from q.reduced, Nat.cast_one] using
          Int.gcd_eq_gcd_ab q.num q.den
      have hden_inv : (q.den : ℚ)⁻¹ =
          (Int.gcdA q.num q.den : ℚ) * q + (Int.gcdB q.num q.den : ℚ) := by
        have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        have hbezq : (1 : ℚ) = (q.num : ℚ) * (Int.gcdA q.num q.den : ℚ) +
            (q.den : ℚ) * (Int.gcdB q.num q.den : ℚ) := by exact_mod_cast hbez
        calc (q.den : ℚ)⁻¹ = ((q.num : ℚ) * (Int.gcdA q.num q.den : ℚ) +
              (q.den : ℚ) * (Int.gcdB q.num q.den : ℚ)) / (q.den : ℚ) := by
              rw [← hbezq, one_div]
          _ = (Int.gcdA q.num q.den : ℚ) * q + (Int.gcdB q.num q.den : ℚ) := by
              rw [add_div, mul_div_right_comm, Rat.num_div_den, mul_comm (q : ℚ),
                mul_div_cancel_left₀ _ hd0]
      have hinvV : (q.den : ℚ)⁻¹ ∈ V :=
        hden_inv ▸ V.add_mem _ _ (V.mul_mem _ _ (intCast_mem V _) hqV) (intCast_mem V _)
      exact hdenI.elim (fun h0 => q.den_nz (Int.natCast_eq_zero.mp h0))
        fun hnotV => hnotV (by simpa only [Int.cast_natCast] using hinvV)
    exact ⟨m, ⟨hm_prime, hV_eq⟩, fun p' ⟨hp', hV'⟩ =>
      ((mem_ratPLocalValuationSubring_iff hm_prime 0).right.right.right p' hp'
        (hV_eq.symm.trans hV')).symm⟩

/-- Ostrowski–Krull corollary for `ℚ`: `⋂_{p prime} ℤ_{(p)} = ℤ` (matching Mathlib's Krull
intersection `iInf_valuationSubring_superset`). -/
theorem rat_mem_forall_pLocalValuationSubring_iff_int (q : ℚ) :
    (∀ (p : ℕ) (hp : p.Prime), q ∈ ratPLocalValuationSubring p hp) ↔ ∃ z : ℤ, q = (z : ℚ) := by
  constructor
  · intro hall
    have hden1 : q.den = 1 := by
      by_contra hne
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
      exact ((mem_ratPLocalValuationSubring_iff hp q).left.mp (hall p hp)) hdvd
    refine ⟨q.num, ?_⟩
    have hq := Rat.num_div_den q
    rw [hden1, Nat.cast_one, div_one] at hq
    exact hq.symm
  · rintro ⟨z, rfl⟩ p hp
    rw [(mem_ratPLocalValuationSubring_iff hp (z : ℚ)).left, Rat.den_intCast]
    exact hp.not_dvd_one

/-- **A. M. Ostrowski's (1916) Classification of Discrete Valuations of `ℚ` (`iff` + `∃!`).**
An additive valuation `v : AddValuation ℚ (WithTop ℤ)` is nontrivial (`∃ x ≠ 0, v x ≠ 0`) iff it is
a positive integer multiple of `padicValRat p` for a unique prime `p` and unique `k ≥ 1`. -/
theorem ostrowski_rat_discrete_valuation_iff (v : AddValuation ℚ (WithTop ℤ)) :
    (∃ x : ℚ, x ≠ 0 ∧ v x ≠ 0) ↔
      ∃! pk : ℕ × ℕ,
        pk.fst.Prime ∧ 1 ≤ pk.snd ∧
          ∀ x : ℚ,
            v x = if x = 0 then ⊤ else (((pk.snd : ℤ) * padicValRat pk.fst x : ℤ) : WithTop ℤ) := by
  constructor
  · rintro ⟨x₀, hx₀, hvx₀⟩
    have hv_ne_top : ∀ {x : ℚ}, x ≠ 0 → ∃ a : ℤ, v x = (a : WithTop ℤ) := fun {x} hx =>
      WithTop.ne_top_iff_exists.mp (v.ne_top_iff.mpr hx) |>.imp fun _ h => h.symm
    let V : ValuationSubring ℚ := (AddValuation.toValuation v).valuationSubring
    have hmemV : ∀ {x : ℚ}, x ∈ V ↔ (0 : WithTop ℤ) ≤ v x := Iff.rfl
    have hv_zero_of_mem : ∀ {x : ℚ}, x ≠ 0 → x ∈ V → x⁻¹ ∈ V → v x = (0 : ℤ) :=
      fun {x} hx hxV hxinvV => by
        obtain ⟨a, ha⟩ := hv_ne_top hx
        have h1 : (0 : ℤ) ≤ a := WithTop.coe_le_coe.mp (ha ▸ hmemV.mp hxV)
        have hinv : v x⁻¹ = ((-a : ℤ) : WithTop ℤ) := by rw [v.map_inv, ha]; rfl
        have h2 : (0 : ℤ) ≤ -a := WithTop.coe_le_coe.mp (hinv ▸ hmemV.mp hxinvV)
        rw [ha, show a = 0 by omega]
    have hV_ne_top : V ≠ ⊤ := fun htop =>
      hvx₀ (hv_zero_of_mem hx₀ (htop ▸ ValuationSubring.mem_top x₀)
        (htop ▸ ValuationSubring.mem_top x₀⁻¹))
    rcases ostrowski_rat_valuationSubring_classification V with htop | ⟨p, ⟨hp, hVp⟩, _⟩
    · exact absurd htop hV_ne_top
    · have : Fact p.Prime := ⟨hp⟩
      obtain ⟨k_int, hk_eq⟩ := hv_ne_top (Nat.cast_ne_zero.mpr hp.ne_zero)
      have hk_pos : 0 < k_int := by
        have hnot_le : ¬ ((0 : WithTop ℤ) ≤ v (p : ℚ)⁻¹) := fun hm =>
          ((inv_prime_mem_ratPLocal_iff hp hp).mp (hVp ▸ hmemV.mpr hm)) rfl
        have hpinv : v (p : ℚ)⁻¹ = ((-k_int : ℤ) : WithTop ℤ) := by rw [v.map_inv, hk_eq]; rfl
        rw [hpinv] at hnot_le
        have : ¬ ((0 : ℤ) ≤ -k_int) := fun h => hnot_le (WithTop.coe_le_coe.mpr h)
        omega
      set k : ℕ := k_int.toNat
      have hk1 : 1 ≤ k := by omega
      have hk_cast : (k : ℤ) = k_int := Int.toNat_of_nonneg (by omega)
      have hv_prime : ∀ q : ℕ, q.Prime → q ≠ p → v (q : ℚ) = (0 : ℤ) := fun q hq hqp =>
        hv_zero_of_mem (Nat.cast_ne_zero.mpr hq.ne_zero)
          (by
            rw [hVp, (mem_ratPLocalValuationSubring_iff hp _).left, Rat.den_natCast]
            exact hp.not_dvd_one)
          (by rw [hVp, inv_prime_mem_ratPLocal_iff hp hq]; exact hqp)
      have hv_nat : ∀ n : ℕ, n ≠ 0 →
          v (n : ℚ) = (((k : ℤ) * (multiplicity p n : ℤ) : ℤ) : WithTop ℤ) := by
        intro n
        induction n using induction_on_primes with
        | zero => exact fun h => (h rfl).elim
        | one =>
          intro _
          rw [Nat.cast_one, v.map_one, multiplicity_eq_zero_of_not_dvd hp.not_dvd_one,
            Nat.cast_zero, mul_zero, WithTop.coe_zero]
        | prime_mul q a hq ih =>
          intro hqa0
          have ha0 : a ≠ 0 := right_ne_zero_of_mul hqa0
          have hmul : multiplicity p (q * a) = multiplicity p q + multiplicity p a :=
            multiplicity_mul (Nat.prime_iff.mp hp)
              (Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.pos_of_ne_zero hqa0⟩)
          rw [Nat.cast_mul, v.map_mul, ih ha0, hmul, Nat.cast_add, mul_add, WithTop.coe_add]
          by_cases hqp : q = p
          · subst hqp
            rw [hk_eq, ← hk_cast, Nat.Prime.multiplicity_self, Nat.cast_one, mul_one]
          · have : Fact q.Prime := ⟨hq⟩
            rw [hv_prime q hq hqp, multiplicity_primes (Ne.symm hqp), Nat.cast_zero, mul_zero]
      have hv_int_natAbs : ∀ z : ℤ, v (z : ℚ) = v (z.natAbs : ℚ) := fun z => by
        rcases Int.natAbs_eq z with h | h
        · conv_lhs => rw [h]
          rw [Int.cast_natCast]
        · conv_lhs => rw [h]
          rw [Int.cast_neg, Int.cast_natCast, v.map_neg]
      have hv_all : ∀ x : ℚ,
          v x = if x = 0 then ⊤ else (((k : ℤ) * padicValRat p x : ℤ) : WithTop ℤ) := fun x => by
        by_cases hx0 : x = 0
        · rw [ite_eq_left hx0, hx0, v.map_zero]
        · conv_lhs => rw [← Rat.num_div_den x]
          rw [ite_eq_right hx0, v.map_div, hv_int_natAbs,
            hv_nat x.num.natAbs (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx0)),
            hv_nat x.den x.den_nz, padicValRat_def, padicValInt]
          change ((((k : ℤ) * (multiplicity p x.num.natAbs : ℤ)) -
            ((k : ℤ) * (multiplicity p x.den : ℤ)) : ℤ) : WithTop ℤ) = _
          congr 1
          ring
      refine ⟨(p, k), ⟨hp, hk1, hv_all⟩, fun ⟨p', k'⟩ ⟨hp', hk'1, hv'⟩ => ?_⟩
      have hpp' : p' = p := by
        by_contra hne
        have hp'0 : (p' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp'.ne_zero
        have h1 := (hv' (p' : ℚ)).symm.trans (hv_all (p' : ℚ))
        rw [ite_eq_right hp'0, ite_eq_right hp'0] at h1
        have heq := WithTop.coe_inj.mp h1
        have : Fact p'.Prime := ⟨hp'⟩
        rw [padicValRat.of_nat, Nat.Prime.multiplicity_self, Nat.cast_one, mul_one,
          padicValRat.of_nat, multiplicity_primes (Ne.symm hne), Nat.cast_zero, mul_zero] at heq
        omega
      subst p'
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have h1 := (hv' (p : ℚ)).symm.trans (hv_all (p : ℚ))
      rw [ite_eq_right hp0, ite_eq_right hp0] at h1
      have heq := WithTop.coe_inj.mp h1
      rw [padicValRat.of_nat, Nat.Prime.multiplicity_self, Nat.cast_one, mul_one, mul_one] at heq
      exact Prod.ext rfl (Int.ofNat.inj heq)
  · rintro ⟨⟨p, k⟩, ⟨hp, hk, hv⟩, _⟩
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨(p : ℚ), Nat.cast_ne_zero.mpr hp.ne_zero, fun h0 => ?_⟩
    rw [hv (p : ℚ), ite_eq_right (Nat.cast_ne_zero.mpr hp.ne_zero), padicValRat.of_nat,
      Nat.Prime.multiplicity_self, Nat.cast_one, mul_one] at h0
    have : (k : ℤ) = 0 := WithTop.coe_inj.mp h0
    omega

/-! ### 2. G. Dumas's (1906) Newton Polygon Theorem, Binomials, and Schur (1930) -/

/-- G. Dumas's weighted tropical `p`-adic valuation `min_{i ∈ g.support} (n * v_p(g_i) + r * i)`
(`⊤` at `g = 0`), using Mathlib's `multiplicity p (g.coeff i).natAbs`. -/
noncomputable def tropicalNewtonVal (p n r : ℕ) (g : Polynomial ℤ) : WithTop ℕ :=
  g.support.inf (fun i => ((n * multiplicity p (g.coeff i).natAbs + r * i : ℕ) : WithTop ℕ))

/-- Smallest degree `i ∈ g.support` achieving `tropicalNewtonVal p n r g`. -/
noncomputable def tropicalNewtonMinIdx (p n r : ℕ) (g : Polynomial ℤ) : ℕ :=
  (g.support.filter (fun i =>
    ((n * multiplicity p (g.coeff i).natAbs + r * i : ℕ) : WithTop ℕ) =
      tropicalNewtonVal p n r g)).fold min g.natDegree id

/-- Largest degree `i ∈ g.support` achieving `tropicalNewtonVal p n r g`. -/
noncomputable def tropicalNewtonMaxIdx (p n r : ℕ) (g : Polynomial ℤ) : ℕ :=
  (g.support.filter (fun i =>
    ((n * multiplicity p (g.coeff i).natAbs + r * i : ℕ) : WithTop ℕ) =
      tropicalNewtonVal p n r g)).sup id

/-- Complete characterization of `tropicalNewtonVal`, `tropicalNewtonMinIdx`, and
`tropicalNewtonMaxIdx`: `tropicalNewtonVal = ⊤` iff `g = 0`, and for `g ≠ 0` the infimum is a
finite natural number achieved at `i_min` and `i_max` with every achieving index in
`[i_min, i_max]`. -/
theorem tropicalNewton_spec (p n r : ℕ) (g : Polynomial ℤ) :
    (tropicalNewtonVal p n r g = ⊤ ↔ g = 0) ∧
      (g ≠ 0 →
        let i₀ := tropicalNewtonMinIdx p n r g
        let i₁ := tropicalNewtonMaxIdx p n r g
        ∃ w : ℕ, tropicalNewtonVal p n r g = (w : WithTop ℕ) ∧
          (∀ i : ℕ, g.coeff i ≠ 0 → w ≤ n * multiplicity p (g.coeff i).natAbs + r * i) ∧
          g.coeff i₀ ≠ 0 ∧ n * multiplicity p (g.coeff i₀).natAbs + r * i₀ = w ∧
          g.coeff i₁ ≠ 0 ∧ n * multiplicity p (g.coeff i₁).natAbs + r * i₁ = w ∧
          i₀ ≤ i₁ ∧ i₁ ≤ g.natDegree ∧
          (∀ i : ℕ, g.coeff i ≠ 0 → n * multiplicity p (g.coeff i).natAbs + r * i = w →
            i₀ ≤ i ∧ i ≤ i₁)) := by
  let f : ℕ → ℕ := fun i => n * multiplicity p (g.coeff i).natAbs + r * i
  have htop : tropicalNewtonVal p n r g = ⊤ ↔ g = 0 := by
    constructor
    · intro h
      by_contra hne
      have hne_s : g.support.Nonempty := Polynomial.support_nonempty.mpr hne
      obtain ⟨i, hi⟩ := hne_s
      have hle : tropicalNewtonVal p n r g ≤ (f i : WithTop ℕ) :=
        Finset.inf_le (f := fun j => (f j : WithTop ℕ)) hi
      rw [h] at hle
      exact WithTop.top_ne_coe (top_unique hle).symm
    · rintro rfl; simp [tropicalNewtonVal]
  refine ⟨htop, fun hg => ?_⟩
  have hne_s : g.support.Nonempty := Polynomial.support_nonempty.mpr hg
  obtain ⟨k₀, hk₀s, hk₀min⟩ := Finset.exists_min_image g.support f hne_s
  have hw_eq : tropicalNewtonVal p n r g = (f k₀ : WithTop ℕ) := by
    refine le_antisymm (Finset.inf_le (f := fun j => (f j : WithTop ℕ)) hk₀s) ?_
    exact Finset.le_inf fun j hj => WithTop.coe_le_coe.mpr (hk₀min j hj)
  let S := g.support.filter (fun i => (f i : WithTop ℕ) = tropicalNewtonVal p n r g)
  have hS_ne : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨hk₀s, hw_eq.symm⟩⟩
  obtain ⟨a, haS, hamin⟩ := Finset.exists_min_image S id hS_ne
  obtain ⟨b, hbS, hbmax⟩ := Finset.exists_max_image S id hS_ne
  have ha_le_deg : a ≤ g.natDegree :=
    Polynomial.le_natDegree_of_mem_supp a (Finset.mem_filter.mp haS).left
  have hb_le_deg : b ≤ g.natDegree :=
    Polynomial.le_natDegree_of_mem_supp b (Finset.mem_filter.mp hbS).left
  have hmin_eq : tropicalNewtonMinIdx p n r g = a := le_antisymm
    ((Finset.fold_min_le _).mpr (Or.inr ⟨a, haS, le_rfl⟩))
    ((Finset.le_fold_min _).mpr ⟨ha_le_deg, fun i hi => hamin i hi⟩)
  have hmax_eq : tropicalNewtonMaxIdx p n r g = b := le_antisymm
    (Finset.sup_le fun i hi => hbmax i hi)
    (Finset.le_sup (f := id) hbS)
  refine ⟨f k₀, hw_eq, fun i hi => hk₀min i (Polynomial.mem_support_iff.mpr hi),
    ?_, ?_, ?_, ?_, ?_, ?_, fun i hi hfi => ?_⟩
  · rw [hmin_eq]; exact Polynomial.mem_support_iff.mp (Finset.mem_filter.mp haS).left
  · rw [hmin_eq]; exact WithTop.coe_inj.mp ((Finset.mem_filter.mp haS).right.trans hw_eq)
  · rw [hmax_eq]; exact Polynomial.mem_support_iff.mp (Finset.mem_filter.mp hbS).left
  · rw [hmax_eq]; exact WithTop.coe_inj.mp ((Finset.mem_filter.mp hbS).right.trans hw_eq)
  · rw [hmin_eq, hmax_eq]; exact hamin b hbS
  · rw [hmax_eq]; exact hb_le_deg
  · have hiS : i ∈ S :=
      Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hi, by
        rw [hw_eq]; exact congrArg WithTop.some hfi⟩
    rw [hmin_eq, hmax_eq]
    exact ⟨hamin i hiS, hbmax i hiS⟩

private theorem multiplicity_int_mul {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    multiplicity p (a * b).natAbs = multiplicity p a.natAbs + multiplicity p b.natAbs := by
  rw [Int.natAbs_mul]
  exact multiplicity_mul (Nat.prime_iff.mp hp)
    (Nat.finiteMultiplicity_iff.mpr
      ⟨hp.ne_one, Nat.mul_pos (Int.natAbs_pos.mpr ha) (Int.natAbs_pos.mpr hb)⟩)

private theorem pow_dvd_natAbs_iff_le_multiplicity {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0)
    (k : ℕ) : ((p ^ k : ℕ) : ℤ) ∣ a ↔ k ≤ multiplicity p a.natAbs := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Int.ofNat_dvd_left, multiplicity_dvd_iff_le (Int.natAbs_ne_zero.mpr ha)]

private theorem multiplicity_int_sum_ge {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι)
    (f : ι → ℤ) (m : ℕ) (hsum : ∑ x ∈ s, f x ≠ 0)
    (hle : ∀ x ∈ s, f x ≠ 0 → m ≤ multiplicity p (f x).natAbs) :
    m ≤ multiplicity p (∑ x ∈ s, f x).natAbs := by
  rw [← pow_dvd_natAbs_iff_le_multiplicity hp hsum]
  refine Finset.dvd_sum fun x hx => ?_
  by_cases hfx : f x = 0
  · rw [hfx]; exact dvd_zero _
  · exact (pow_dvd_natAbs_iff_le_multiplicity hp hfx m).mpr (hle x hx hfx)

private theorem multiplicity_int_sum_eq_unique_min {p : ℕ} (hp : p.Prime) {ι : Type*}
    (s : Finset ι) (f : ι → ℤ) {x₀ : ι} (hx₀ : x₀ ∈ s) (hfx₀ : f x₀ ≠ 0)
    (hstrict : ∀ x ∈ s, x ≠ x₀ → f x ≠ 0 →
      multiplicity p (f x₀).natAbs < multiplicity p (f x).natAbs) :
    ∑ x ∈ s, f x ≠ 0 ∧ multiplicity p (∑ x ∈ s, f x).natAbs = multiplicity p (f x₀).natAbs := by
  classical
  set m := multiplicity p (f x₀).natAbs
  have hrest_dvd : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ∑ x ∈ s.erase x₀, f x := by
    refine Finset.dvd_sum fun x hx => ?_
    by_cases hfx : f x = 0
    · rw [hfx]; exact dvd_zero _
    · exact (pow_dvd_natAbs_iff_le_multiplicity hp hfx (m + 1)).mpr
        (hstrict x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx) hfx)
  have hx₀_ndvd : ¬ ((p ^ (m + 1) : ℕ) : ℤ) ∣ f x₀ := by
    rw [pow_dvd_natAbs_iff_le_multiplicity hp hfx₀]
    omega
  have hsplit : ∑ x ∈ s, f x = f x₀ + ∑ x ∈ s.erase x₀, f x := (Finset.add_sum_erase s f hx₀).symm
  have hsum_ndvd : ¬ ((p ^ (m + 1) : ℕ) : ℤ) ∣ ∑ x ∈ s, f x := by
    rw [hsplit]
    intro hdvd
    exact hx₀_ndvd ((dvd_add_left hrest_dvd).mp hdvd)
  have hsum_ne : ∑ x ∈ s, f x ≠ 0 := by
    intro h0; exact hsum_ndvd (h0 ▸ dvd_zero _)
  have hge : m ≤ multiplicity p (∑ x ∈ s, f x).natAbs :=
    multiplicity_int_sum_ge hp s f m hsum_ne fun x hx hfx => by
      by_cases hxx : x = x₀
      · subst hxx; exact le_rfl
      · exact (hstrict x hx hxx hfx).le
  have hlt : multiplicity p (∑ x ∈ s, f x).natAbs < m + 1 := by
    by_contra hnot
    exact hsum_ndvd ((pow_dvd_natAbs_iff_le_multiplicity hp hsum_ne (m + 1)).mpr (by omega))
  exact ⟨hsum_ne, by omega⟩

/-- **G. Dumas's (1906) Tropical Newton Valuation & Minkowski Segment-Length Additivity.** For any
prime `p`, weights `n ≥ 1` and `r`, and nonzero `g, h ∈ ℤ[X]`, `tropicalNewtonVal` is additive and
both extremal achieving indices `tropicalNewtonMinIdx` and `tropicalNewtonMaxIdx` add strictly. -/
theorem dumas_tropicalNewton_mul {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (r : ℕ)
    {g h : Polynomial ℤ} (hg : g ≠ 0) (hh : h ≠ 0) :
    tropicalNewtonVal p n r (g * h) = tropicalNewtonVal p n r g + tropicalNewtonVal p n r h ∧
      tropicalNewtonMinIdx p n r (g * h) =
        tropicalNewtonMinIdx p n r g + tropicalNewtonMinIdx p n r h ∧
      tropicalNewtonMaxIdx p n r (g * h) =
        tropicalNewtonMaxIdx p n r g + tropicalNewtonMaxIdx p n r h := by
  obtain ⟨wg, hwg_eq, hwg_le, hg0_ne, hg0_val, hg1_ne, hg1_val, _, _, hg_ext⟩ :=
    (tropicalNewton_spec p n r g).right hg
  obtain ⟨wh, hwh_eq, hwh_le, hh0_ne, hh0_val, hh1_ne, hh1_val, _, _, hh_ext⟩ :=
    (tropicalNewton_spec p n r h).right hh
  set i₀ := tropicalNewtonMinIdx p n r g
  set i₁ := tropicalNewtonMaxIdx p n r g
  set j₀ := tropicalNewtonMinIdx p n r h
  set j₁ := tropicalNewtonMaxIdx p n r h
  obtain ⟨wgh, hwgh_eq, hwgh_le, hgh0_ne, hgh0_val, hgh1_ne, hgh1_val, _, _, hgh_ext⟩ :=
    (tropicalNewton_spec p n r (g * h)).right (mul_ne_zero hg hh)
  have hprod_val : ∀ {a b : ℕ}, g.coeff a ≠ 0 → h.coeff b ≠ 0 →
      n * multiplicity p (g.coeff a * h.coeff b).natAbs + r * (a + b) =
        (n * multiplicity p (g.coeff a).natAbs + r * a) +
        (n * multiplicity p (h.coeff b).natAbs + r * b) := fun ha hb => by
    rw [multiplicity_int_mul hp ha hb]
    ring
  -- Lower bound on every nonzero coefficient of `g * h` (and strict outside `[i₀ + j₀, i₁ + j₁]`).
  have hcoeff_ge : ∀ k : ℕ, (g * h).coeff k ≠ 0 →
      wg + wh ≤ n * multiplicity p ((g * h).coeff k).natAbs + r * k ∧
      ((k < i₀ + j₀ ∨ i₁ + j₁ < k) →
        wg + wh < n * multiplicity p ((g * h).coeff k).natAbs + r * k) := fun k hk => by
    rw [Polynomial.coeff_mul] at hk ⊢
    have hterm_ge : ∀ ab ∈ Finset.antidiagonal k, g.coeff ab.fst * h.coeff ab.snd ≠ 0 →
        wg + wh ≤ n * multiplicity p (g.coeff ab.fst * h.coeff ab.snd).natAbs + r * k ∧
        ((k < i₀ + j₀ ∨ i₁ + j₁ < k) →
          wg + wh < n * multiplicity p (g.coeff ab.fst * h.coeff ab.snd).natAbs + r * k) := by
      intro ab hab hne
      have ha_ne : g.coeff ab.fst ≠ 0 := left_ne_zero_of_mul hne
      have hb_ne : h.coeff ab.snd ≠ 0 := right_ne_zero_of_mul hne
      have hsum_ab : ab.fst + ab.snd = k := Finset.mem_antidiagonal.mp hab
      have hga := hwg_le ab.fst ha_ne
      have hhb := hwh_le ab.snd hb_ne
      have hcomb := hsum_ab ▸ hprod_val ha_ne hb_ne
      refine ⟨by omega, fun hout => by_contra fun hnot => ?_⟩
      have ha_rng := hg_ext ab.fst ha_ne (by omega)
      have hb_rng := hh_ext ab.snd hb_ne (by omega)
      omega
    have hceil_bound : ∀ target : ℕ,
        (∀ ab ∈ Finset.antidiagonal k, g.coeff ab.fst * h.coeff ab.snd ≠ 0 →
          target ≤ n * multiplicity p (g.coeff ab.fst * h.coeff ab.snd).natAbs + r * k) →
        target ≤ n * multiplicity p
          (∑ ab ∈ Finset.antidiagonal k, g.coeff ab.fst * h.coeff ab.snd).natAbs + r * k := by
      intro target htarget
      rcases le_or_gt target (r * k) with hle | hgt
      · omega
      · set q := (target - r * k + n - 1) / n
        have hdiv : n * q + (target - r * k + n - 1) % n = target - r * k + n - 1 :=
          Nat.div_add_mod (target - r * k + n - 1) n
        have hmod := Nat.mod_lt (target - r * k + n - 1) (by omega : 0 < n)
        have hq_le : q ≤ multiplicity p
            (∑ ab ∈ Finset.antidiagonal k, g.coeff ab.fst * h.coeff ab.snd).natAbs :=
          multiplicity_int_sum_ge hp _ _ q hk fun ab hab hne => by
            have hbound := htarget ab hab hne
            by_contra hlt
            have := Nat.mul_le_mul_left n
              (by omega : multiplicity p (g.coeff ab.fst * h.coeff ab.snd).natAbs + 1 ≤ q)
            rw [mul_add, mul_one] at this
            omega
        have := Nat.mul_le_mul_left n hq_le
        omega
    exact ⟨hceil_bound (wg + wh) (fun ab hab hne => (hterm_ge ab hab hne).left),
      fun hout => hceil_bound (wg + wh + 1) (fun ab hab hne => (hterm_ge ab hab hne).right hout)⟩
  -- Attainment at an extremal pair `(a₀, b₀)` with `g_a₀ * h_b₀ ≠ 0`.
  have hat_ext : ∀ (a₀ b₀ : ℕ), g.coeff a₀ ≠ 0 → h.coeff b₀ ≠ 0 →
      n * multiplicity p (g.coeff a₀).natAbs + r * a₀ = wg →
      n * multiplicity p (h.coeff b₀).natAbs + r * b₀ = wh →
      (∀ ab : ℕ × ℕ, ab.fst + ab.snd = a₀ + b₀ → ab ≠ (a₀, b₀) →
        g.coeff ab.fst ≠ 0 → h.coeff ab.snd ≠ 0 →
        n * multiplicity p (g.coeff ab.fst).natAbs + r * ab.fst = wg →
        n * multiplicity p (h.coeff ab.snd).natAbs + r * ab.snd = wh → False) →
      (g * h).coeff (a₀ + b₀) ≠ 0 ∧
        n * multiplicity p ((g * h).coeff (a₀ + b₀)).natAbs + r * (a₀ + b₀) = wg + wh := by
    intro a₀ b₀ ha₀ hb₀ hval_a hval_b huniq_pair
    rw [Polynomial.coeff_mul]
    have huniq := multiplicity_int_sum_eq_unique_min hp (Finset.antidiagonal (a₀ + b₀))
      (fun ab => g.coeff ab.fst * h.coeff ab.snd) (x₀ := (a₀, b₀))
      (Finset.mem_antidiagonal.mpr rfl) (mul_ne_zero ha₀ hb₀) fun ab hab hne hprod => by
        have ha' : g.coeff ab.fst ≠ 0 := left_ne_zero_of_mul hprod
        have hb' : h.coeff ab.snd ≠ 0 := right_ne_zero_of_mul hprod
        have hga := hwg_le ab.fst ha'
        have hhb := hwh_le ab.snd hb'
        have hlhs := hprod_val ha₀ hb₀
        have hrhs := (Finset.mem_antidiagonal.mp hab) ▸ hprod_val ha' hb'
        have hst : wg + wh < (n * multiplicity p (g.coeff ab.fst).natAbs + r * ab.fst) +
            (n * multiplicity p (h.coeff ab.snd).natAbs + r * ab.snd) := by_contra fun hnot =>
          huniq_pair ab (Finset.mem_antidiagonal.mp hab) hne ha' hb' (by omega) (by omega)
        dsimp only
        exact Nat.lt_of_mul_lt_mul_left (a := n) (by omega)
    exact ⟨huniq.left, by
      rw [huniq.right, multiplicity_int_mul hp ha₀ hb₀]
      linarith⟩
  have hmin_att := hat_ext i₀ j₀ hg0_ne hh0_ne hg0_val hh0_val
    fun ab hsum hne ha' hb' heq_a heq_b => by
      have ha := (hg_ext ab.fst ha' heq_a).left
      have hb := (hh_ext ab.snd hb' heq_b).left
      exact hne (Prod.ext (by omega) (by omega))
  have hmax_att := hat_ext i₁ j₁ hg1_ne hh1_ne hg1_val hh1_val
    fun ab hsum hne ha' hb' heq_a heq_b => by
      have ha := (hg_ext ab.fst ha' heq_a).right
      have hb := (hh_ext ab.snd hb' heq_b).right
      exact hne (Prod.ext (by omega) (by omega))
  have hwgh_val : wgh = wg + wh := le_antisymm
    (hmin_att.right ▸ hwgh_le (i₀ + j₀) hmin_att.left)
    (hgh0_val ▸ (hcoeff_ge _ hgh0_ne).left)
  have hgh_min_rng := hgh_ext (i₀ + j₀) hmin_att.left (hmin_att.right.trans hwgh_val.symm)
  have hgh_max_rng := hgh_ext (i₁ + j₁) hmax_att.left (hmax_att.right.trans hwgh_val.symm)
  have hmin_ge : i₀ + j₀ ≤ tropicalNewtonMinIdx p n r (g * h) := by_contra fun hlt => by
    have := (hcoeff_ge _ hgh0_ne).right (Or.inl (by omega))
    omega
  have hmax_le : tropicalNewtonMaxIdx p n r (g * h) ≤ i₁ + j₁ := by_contra fun hgt => by
    have := (hcoeff_ge _ hgh1_ne).right (Or.inr (by omega))
    omega
  refine ⟨?_, le_antisymm hgh_min_rng.left hmin_ge, le_antisymm hmax_le hgh_max_rng.right⟩
  rw [hwgh_eq, hwg_eq, hwh_eq, hwgh_val]
  rfl

/-- **G. Dumas's (1906) Single-Segment Coprime-Slope Newton Polygon Theorem over `ℤ`.** If
`f ∈ ℤ[X]` is primitive of degree `n ≥ 1`, `p ∤ f.leadingCoeff`, `r = v_p(f(0)) ≥ 1`,
`Nat.Coprime n r`, and every nonzero `f.coeff i` (`i < n`) lies on or above the Newton segment
`(0, r) — (n, 0)`, then `f` is irreducible in `ℤ[X]`. -/
theorem dumas_newton_polygon_irreducible_int {p : ℕ} (hp : p.Prime) {f : Polynomial ℤ}
    (hprim : f.IsPrimitive) (hdeg : 1 ≤ f.natDegree) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff)
    (hc0 : f.coeff 0 ≠ 0) (hr : 1 ≤ multiplicity p (f.coeff 0).natAbs)
    (hline : ∀ i : ℕ, i < f.natDegree → f.coeff i ≠ 0 →
      multiplicity p (f.coeff 0).natAbs * (f.natDegree - i) ≤
        f.natDegree * multiplicity p (f.coeff i).natAbs)
    (hcop : Nat.Coprime f.natDegree (multiplicity p (f.coeff 0).natAbs)) :
    Irreducible f := by
  set n := f.natDegree
  set r := multiplicity p (f.coeff 0).natAbs
  have hf_ne : f ≠ 0 := by
    intro h0; subst h0; simp at hc0
  have hlc_val : multiplicity p (f.coeff n).natAbs = 0 := by
    refine multiplicity_eq_zero_of_not_dvd fun hdvd => hlc ?_
    exact Int.ofNat_dvd_left.mpr hdvd
  have hlc_ne : f.coeff n ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have hf_spec : tropicalNewtonVal p n r f = ((n * r : ℕ) : WithTop ℕ) ∧
      tropicalNewtonMinIdx p n r f = 0 ∧ tropicalNewtonMaxIdx p n r f = n := by
    obtain ⟨w, hweq, hwle, hf0_ne, hf0_val, hf1_ne, hf1_val, _, hle_n, hfext⟩ :=
      (tropicalNewton_spec p n r f).right hf_ne
    have hval0 : n * multiplicity p (f.coeff 0).natAbs + r * 0 = n * r := by simp [r]
    have hvaln : n * multiplicity p (f.coeff n).natAbs + r * n = n * r := by
      rw [hlc_val, mul_zero, zero_add, mul_comm]
    have hall_ge : ∀ i : ℕ, f.coeff i ≠ 0 →
        n * r ≤ n * multiplicity p (f.coeff i).natAbs + r * i := by
      intro i hi
      have hi_le : i ≤ n := Polynomial.le_natDegree_of_ne_zero hi
      rcases hi_le.eq_or_lt with rfl | hlt
      · omega
      · have h1 := hline i hlt hi
        have hsub : r * (n - i) + r * i = n * r := by
          rw [← mul_add, Nat.sub_add_cancel hlt.le, mul_comm]
        omega
    have hw_eq : w = n * r := le_antisymm (hval0 ▸ hwle 0 hc0) (hf0_val ▸ hall_ge _ hf0_ne)
    have h0_ext := hfext 0 hc0 (hval0.trans hw_eq.symm)
    have hn_ext := hfext n hlc_ne (hvaln.trans hw_eq.symm)
    exact ⟨hweq.trans (congrArg WithTop.some hw_eq), Nat.eq_zero_of_le_zero h0_ext.left,
      le_antisymm hle_n hn_ext.right⟩
  refine ⟨fun hu => ?_, fun g h hgh => ?_⟩
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have hg_ne : g ≠ 0 := left_ne_zero_of_mul (hgh ▸ hf_ne)
    have hh_ne : h ≠ 0 := right_ne_zero_of_mul (hgh ▸ hf_ne)
    obtain ⟨_, hmin_add, hmax_add⟩ := dumas_tropicalNewton_mul hp hdeg r hg_ne hh_ne
    rw [← hgh, hf_spec.right.left] at hmin_add
    rw [← hgh, hf_spec.right.right] at hmax_add
    have hg_min0 : tropicalNewtonMinIdx p n r g = 0 := by omega
    set d := tropicalNewtonMaxIdx p n r g
    obtain ⟨wg, _, _, hg0_ne, hg0_val, hgd_ne, hgd_val, _, hd_le_g, _⟩ :=
      (tropicalNewton_spec p n r g).right hg_ne
    obtain ⟨_, _, _, _, _, _, _, _, hh_max_le, _⟩ := (tropicalNewton_spec p n r h).right hh_ne
    rw [hg_min0, mul_zero, add_zero] at hg0_val
    have hrd_eq : r * d =
        n * (multiplicity p (g.coeff 0).natAbs - multiplicity p (g.coeff d).natAbs) := by
      have hval_eq : n * multiplicity p (g.coeff d).natAbs + r * d =
          n * multiplicity p (g.coeff 0).natAbs := by
        dsimp only [d]
        exact hgd_val.trans hg0_val.symm
      have hge : multiplicity p (g.coeff d).natAbs ≤ multiplicity p (g.coeff 0).natAbs := by
        by_contra hlt
        have : n * multiplicity p (g.coeff 0).natAbs < n * multiplicity p (g.coeff d).natAbs :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        omega
      rw [Nat.mul_sub_left_distrib]
      omega
    have hn_dvd_d : n ∣ d := hcop.dvd_of_dvd_mul_left ⟨_, hrd_eq⟩
    have hd_le_n : d ≤ n := by omega
    have hdeg_add : f.natDegree = g.natDegree + h.natDegree := by
      rw [hgh]; exact Polynomial.natDegree_mul hg_ne hh_ne
    have hunit_of_deg0 : ∀ {u : Polynomial ℤ}, u ∣ f → u.natDegree = 0 → IsUnit u := by
      intro u hu_dvd hu_deg0
      have hu_eq : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu_deg0
      exact hu_eq ▸ Polynomial.isUnit_C.mpr (hprim (u.coeff 0) (hu_eq ▸ hu_dvd))
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · have hh_deg : h.natDegree = n := by omega
      exact Or.inl (hunit_of_deg0 ⟨h, hgh⟩ (by omega))
    · have hd_eq_n : d = n := le_antisymm hd_le_n (Nat.le_of_dvd hdpos hn_dvd_d)
      have hg_deg : g.natDegree = n := by omega
      exact Or.inr (hunit_of_deg0 ⟨g, mul_comm g h ▸ hgh⟩ (by omega))

/-- **G. Dumas's (1906) Single-Segment Coprime-Slope Newton Polygon Theorem over `ℚ`.** Drops
primitivity by passing to `f.primPart` and Gauss's lemma. -/
theorem dumas_newton_polygon_irreducible_rat {p : ℕ} (hp : p.Prime) {f : Polynomial ℤ}
    (hdeg : 1 ≤ f.natDegree) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff) (hc0 : f.coeff 0 ≠ 0)
    (hr : 1 ≤ multiplicity p (f.coeff 0).natAbs)
    (hline : ∀ i : ℕ, i < f.natDegree → f.coeff i ≠ 0 →
      multiplicity p (f.coeff 0).natAbs * (f.natDegree - i) ≤
        f.natDegree * multiplicity p (f.coeff i).natAbs)
    (hcop : Nat.Coprime f.natDegree (multiplicity p (f.coeff 0).natAbs)) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have hf_ne : f ≠ 0 := by intro h0; subst h0; simp at hc0
  have hfac : f = Polynomial.C f.content * f.primPart := f.eq_C_content_mul_primPart
  have hcont_ne : f.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hf_ne
  have hcont_ndvd : ¬ (p : ℤ) ∣ f.content := fun hdvd =>
    hlc (hdvd.trans (Polynomial.content_dvd_coeff f.natDegree))
  have hcont_v0 : multiplicity p f.content.natAbs = 0 :=
    multiplicity_eq_zero_of_not_dvd (fun h => hcont_ndvd (Int.ofNat_dvd_left.mpr h))
  have hcoeff_eq : ∀ i : ℕ, f.coeff i = f.content * f.primPart.coeff i := fun i => by
    conv_lhs => rw [hfac]
    rw [Polynomial.coeff_C_mul]
  have hval_eq : ∀ i : ℕ, f.primPart.coeff i ≠ 0 →
      multiplicity p (f.primPart.coeff i).natAbs =
        multiplicity p (f.coeff i).natAbs := fun i hi => by
    rw [hcoeff_eq i, multiplicity_int_mul hp hcont_ne hi, hcont_v0, zero_add]
  have hdeg_eq : f.primPart.natDegree = f.natDegree := f.natDegree_primPart
  have hc0_p : f.primPart.coeff 0 ≠ 0 := fun h => hc0 (by rw [hcoeff_eq 0, h, mul_zero])
  have hlc_p : ¬ (p : ℤ) ∣ f.primPart.leadingCoeff := fun h => by
    apply hlc
    change (p : ℤ) ∣ f.coeff f.natDegree
    rw [hcoeff_eq f.natDegree]
    exact dvd_mul_of_dvd_right (hdeg_eq ▸ h) f.content
  have hirr_int : Irreducible f.primPart :=
    dumas_newton_polygon_irreducible_int hp f.isPrimitive_primPart (hdeg_eq.symm ▸ hdeg) hlc_p
      hc0_p (by rwa [hval_eq 0 hc0_p])
      (fun i hi hci => by
        rw [hdeg_eq, hval_eq 0 hc0_p, hval_eq i hci]
        exact hline i (hdeg_eq ▸ hi) (by rw [hcoeff_eq i]; exact mul_ne_zero hcont_ne hci))
      (by rwa [hdeg_eq, hval_eq 0 hc0_p])
  have hirr_rat : Irreducible (f.primPart.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast f.isPrimitive_primPart).mp
      hirr_int
  have hmap_eq : f.map (Int.castRingHom ℚ) =
      Polynomial.C (f.content : ℚ) * f.primPart.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [hfac]
    rw [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom]
  have hu : IsUnit (Polynomial.C (f.content : ℚ)) :=
    Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (Int.cast_ne_zero.mpr hcont_ne))
  rw [hmap_eq]
  exact Associated.irreducible ⟨hu.unit, mul_comm _ _⟩ hirr_rat

/-- **Sophie Germain Sharpness of `Nat.Coprime n r` in Dumas's Theorem.** `X ^ 4 + 4` satisfies
every hypothesis of Dumas's theorem at `p = 2` (`n = 4, r = 2`) except `Nat.Coprime 4 2`, yet
factors as `(X ^ 2 - 2 * X + 2) * (X ^ 2 + 2 * X + 2)` and is reducible over both `ℤ` and `ℚ`. -/
theorem sophie_germain_dumas_coprime_sharp :
    let f : Polynomial ℤ := Polynomial.X ^ 4 + 4
    f = (Polynomial.X ^ 2 - 2 * Polynomial.X + 2) * (Polynomial.X ^ 2 + 2 * Polynomial.X + 2) ∧
      ¬ Irreducible f ∧ ¬ Irreducible (f.map (Int.castRingHom ℚ)) := by
  let f : Polynomial ℤ := Polynomial.X ^ 4 + 4
  let g₁ : Polynomial ℤ := Polynomial.X ^ 2 - 2 * Polynomial.X + 2
  let g₂ : Polynomial ℤ := Polynomial.X ^ 2 + 2 * Polynomial.X + 2
  have hfac : f = g₁ * g₂ := by dsimp only [f, g₁, g₂]; ring
  have hg₁_deg : g₁.natDegree = 2 := by dsimp only [g₁]; compute_degree!
  have hg₂_deg : g₂.natDegree = 2 := by dsimp only [g₂]; compute_degree!
  refine ⟨hfac, fun hirr => ?_, fun hirr => ?_⟩
  · rcases hirr.isUnit_or_isUnit hfac with h1 | h2
    · have := Polynomial.natDegree_eq_zero_of_isUnit h1; omega
    · have := Polynomial.natDegree_eq_zero_of_isUnit h2; omega
  · have hfac_q : f.map (Int.castRingHom ℚ) =
        g₁.map (Int.castRingHom ℚ) * g₂.map (Int.castRingHom ℚ) := by
      rw [hfac, Polynomial.map_mul]
    have hg₁_q : (g₁.map (Int.castRingHom ℚ)).natDegree = 2 := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hg₁_deg]
    have hg₂_q : (g₂.map (Int.castRingHom ℚ)).natDegree = 2 := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hg₂_deg]
    rcases hirr.isUnit_or_isUnit hfac_q with h1 | h2
    · have := Polynomial.natDegree_eq_zero_of_isUnit h1; omega
    · have := Polynomial.natDegree_eq_zero_of_isUnit h2; omega

/-- **G. Eisenstein's (1850) Criterion Derived from Dumas's Newton Polygon Theorem.** -/
theorem eisenstein_irreducible_of_dumas {p : ℕ} (hp : p.Prime) {f : Polynomial ℤ}
    (hdeg : 1 ≤ f.natDegree) (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff)
    (hmid : ∀ i : ℕ, i < f.natDegree → (p : ℤ) ∣ f.coeff i)
    (hc0 : ¬ ((p ^ 2 : ℕ) : ℤ) ∣ f.coeff 0) :
    Irreducible (f.map (Int.castRingHom ℚ)) ∧ (f.IsPrimitive → Irreducible f) := by
  have : Fact p.Prime := ⟨hp⟩
  have hc0_ne : f.coeff 0 ≠ 0 := fun h0 => hc0 (h0 ▸ dvd_zero _)
  have hc0_dvd : (p : ℤ) ∣ f.coeff 0 := hmid 0 hdeg
  have hv0_ge1 : 1 ≤ multiplicity p (f.coeff 0).natAbs :=
    one_le_multiplicity_of_dvd (Int.natAbs_ne_zero.mpr hc0_ne) (Int.ofNat_dvd_left.mp hc0_dvd)
  have hv0_lt2 : multiplicity p (f.coeff 0).natAbs < 2 := by
    by_contra hge
    have h2 : 2 ≤ multiplicity p (f.coeff 0).natAbs := by omega
    exact hc0 ((pow_dvd_natAbs_iff_le_multiplicity hp hc0_ne 2).mpr h2)
  have hv0 : multiplicity p (f.coeff 0).natAbs = 1 := by omega
  have hline : ∀ i : ℕ, i < f.natDegree → f.coeff i ≠ 0 →
      multiplicity p (f.coeff 0).natAbs * (f.natDegree - i) ≤
        f.natDegree * multiplicity p (f.coeff i).natAbs := by
    intro i hi hci
    rw [hv0, one_mul]
    have hv_ge1 : 1 ≤ multiplicity p (f.coeff i).natAbs :=
      one_le_multiplicity_of_dvd (Int.natAbs_ne_zero.mpr hci) (Int.ofNat_dvd_left.mp (hmid i hi))
    have h1 : f.natDegree ≤ f.natDegree * multiplicity p (f.coeff i).natAbs :=
      Nat.le_mul_of_pos_right _ hv_ge1
    omega
  have hcop : Nat.Coprime f.natDegree (multiplicity p (f.coeff 0).natAbs) := by
    rw [hv0]; exact Nat.coprime_one_right _
  exact ⟨dumas_newton_polygon_irreducible_rat hp hdeg hlc hc0_ne (by omega) hline hcop,
    fun hprim => dumas_newton_polygon_irreducible_int hp hprim hdeg hlc hc0_ne (by omega) hline
      hcop⟩

/-- **Königsberger–Dumas Binomial Irreducibility.** `X ^ n + C (c * p ^ r)` is irreducible in
`ℤ[X]` and `ℚ[X]` whenever `p` is prime, `1 ≤ n`, `1 ≤ r`, `¬ (p : ℤ) ∣ c`, and
`Nat.Coprime n r`. -/
theorem binomial_prime_pow_irreducible {p n r : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hr : 1 ≤ r)
    {c : ℤ} (hc : ¬ (p : ℤ) ∣ c) (hcop : Nat.Coprime n r) :
    let f : Polynomial ℤ := Polynomial.X ^ n + Polynomial.C (c * ((p ^ r : ℕ) : ℤ))
    Irreducible f ∧ Irreducible (f.map (Int.castRingHom ℚ)) := by
  let f : Polynomial ℤ := Polynomial.X ^ n + Polynomial.C (c * ((p ^ r : ℕ) : ℤ))
  have hmon : f.Monic := Polynomial.monic_X_pow_add_C _ (by omega : n ≠ 0)
  have hdeg : f.natDegree = n := Polynomial.natDegree_X_pow_add_C
  have hc_ne : c ≠ 0 := fun h => hc (h ▸ dvd_zero _)
  have hc0_eq : f.coeff 0 = c * ((p ^ r : ℕ) : ℤ) := by
    dsimp only [f]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right (by omega), zero_add,
      Polynomial.coeff_C_zero]
  have hc0_ne : f.coeff 0 ≠ 0 := by
    rw [hc0_eq]
    exact mul_ne_zero hc_ne (Int.natCast_ne_zero.mpr (pow_ne_zero r hp.ne_zero))
  have hv0 : multiplicity p (f.coeff 0).natAbs = r := by
    rw [hc0_eq, multiplicity_int_mul hp hc_ne (Int.natCast_ne_zero.mpr (pow_ne_zero r hp.ne_zero)),
      multiplicity_eq_zero_of_not_dvd (fun h => hc (Int.ofNat_dvd_left.mpr h)), zero_add,
      Int.natAbs_natCast, multiplicity_pow_self hp.ne_zero hp.prime.not_isUnit r]
  have hlc : ¬ (p : ℤ) ∣ f.leadingCoeff := by
    rw [hmon.leadingCoeff]; exact fun h => hp.not_dvd_one (Int.ofNat_dvd.mp h)
  have hline : ∀ i : ℕ, i < f.natDegree → f.coeff i ≠ 0 →
      multiplicity p (f.coeff 0).natAbs * (f.natDegree - i) ≤
        f.natDegree * multiplicity p (f.coeff i).natAbs := by
    intro i hi hci
    cases i with
    | zero => rw [Nat.sub_zero, mul_comm]
    | succ i' =>
      exfalso
      apply hci
      dsimp only [f]
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right (by omega),
        Polynomial.coeff_C_succ, add_zero]
  have hirr_int : Irreducible f :=
    dumas_newton_polygon_irreducible_int hp hmon.isPrimitive (hdeg.symm ▸ hn) hlc hc0_ne
      (hv0.symm ▸ hr) hline (by rw [hdeg, hv0]; exact hcop)
  exact ⟨hirr_int,
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive).mp hirr_int⟩

/-- Scaled degree-`n` truncated exponential polynomial
`E_n(X) = ∑_{j=0}^n (n! / j!) X ^ j ∈ ℤ[X]`. -/
@[expose] noncomputable def scaledTruncExpPoly (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C ((n.factorial / j.factorial : ℕ) : ℤ) * Polynomial.X ^ j

/-- **I. Schur's (1930) Prime-Power Truncated Exponential Irreducibility Theorem (`0 Real`).**
For every prime `p` and every `m : ℕ` (including `m = 0`), both the monic integer polynomial
`scaledTruncExpPoly (p ^ m)` (in `ℤ[X]` and `ℚ[X]`) and the truncated exponential series
`∑_{j=0}^{p^m} (j!)⁻¹ X ^ j` (in `ℚ[X]`) are irreducible. -/
theorem schur_primePow_truncExp_irreducible {p : ℕ} (hp : p.Prime) (m : ℕ) :
    Irreducible (scaledTruncExpPoly (p ^ m)) ∧
      Irreducible ((scaledTruncExpPoly (p ^ m)).map (Int.castRingHom ℚ)) ∧
      Irreducible (∑ j ∈ Finset.range (p ^ m + 1),
        Polynomial.C ((j.factorial : ℚ)⁻¹) * Polynomial.X ^ j) := by
  set n := p ^ m
  have hcoeff : ∀ i : ℕ, (scaledTruncExpPoly n).coeff i =
      if i ≤ n then ((n.factorial / i.factorial : ℕ) : ℤ) else 0 := fun i => by
    change (Polynomial.lcoeff ℤ i) (scaledTruncExpPoly n) = _
    rw [scaledTruncExpPoly, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    by_cases hi : i ≤ n
    · rw [ite_eq_left hi, Finset.sum_eq_single i]
      · simp
      · intro b _ hbi
        rw [ite_eq_right hbi.symm]
      · exact fun hnot => absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right hi, Finset.sum_eq_zero]
      exact fun b hb => ite_eq_right (by have := Finset.mem_range.mp hb; omega)
  have hdeg : (scaledTruncExpPoly n).natDegree = n := le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      rw [hcoeff i, ite_eq_right (by omega)])
    (Polynomial.le_natDegree_of_ne_zero (by
      rw [hcoeff n, ite_eq_left le_rfl, Nat.div_self (Nat.factorial_pos n)]
      exact one_ne_zero))
  have hmon : (scaledTruncExpPoly n).Monic := by
    change (scaledTruncExpPoly n).coeff (scaledTruncExpPoly n).natDegree = 1
    rw [hdeg, hcoeff n, ite_eq_left le_rfl, Nat.div_self (Nat.factorial_pos n), Nat.cast_one]
  have hirr_int : Irreducible (scaledTruncExpPoly n) := by
    cases m with
    | zero =>
      exact hmon.irreducible_of_degree_eq_one
        (by rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]; dsimp only [n]; simp)
    | succ m' =>
      have : Fact p.Prime := ⟨hp⟩
      have hleg_n : (p - 1) * multiplicity p n.factorial = n - 1 := by
        have h1 := hp.sub_one_mul_multiplicity_factorial (n := n)
        have hsum_dig : (Nat.digits p n).sum = 1 := by
          rw [show n = p ^ (m' + 1) * 1 from (mul_one _).symm,
            Nat.digits_base_pow_mul hp.one_lt zero_lt_one]
          simp [Nat.digits_of_lt p 1 one_ne_zero hp.one_lt]
        rwa [hsum_dig] at h1
      set r := multiplicity p n.factorial
      have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
      have hn_ge2 : 2 ≤ n := hp.two_le.trans <|
        (pow_one p).symm.trans_le (Nat.pow_le_pow_right hp.pos (by omega))
      have hr_pos : 1 ≤ r := by_contra fun h0 => by
        rw [show r = 0 by omega, mul_zero] at hleg_n
        omega
      have hcop_pr : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr fun hdvd =>
        hp.not_dvd_one <| (Nat.dvd_add_right (dvd_mul_of_dvd_right hdvd (p - 1))).mp
          ((by omega : (p - 1) * r + 1 = n).symm ▸ dvd_pow_self p (Nat.succ_ne_zero m'))
      have hc0_eq : (scaledTruncExpPoly n).coeff 0 = (n.factorial : ℤ) := by
        rw [hcoeff 0, ite_eq_left (Nat.zero_le n), Nat.factorial_zero, Nat.div_one]
      have hc0_ne : (scaledTruncExpPoly n).coeff 0 ≠ 0 :=
        hc0_eq ▸ Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hv0 : multiplicity p ((scaledTruncExpPoly n).coeff 0).natAbs = r := by
        rw [hc0_eq, Int.natAbs_natCast]
      have hlc : ¬ (p : ℤ) ∣ (scaledTruncExpPoly n).leadingCoeff := by
        rw [hmon.leadingCoeff]
        exact fun h => hp.not_dvd_one (Int.ofNat_dvd.mp h)
      refine dumas_newton_polygon_irreducible_int hp hmon.isPrimitive (by omega) hlc hc0_ne
        (hv0.symm ▸ hr_pos) (fun j hj _ => ?_) (by rw [hdeg, hv0]; exact hcop_pr.pow_left (m' + 1))
      rw [hdeg] at hj ⊢
      rw [hv0, show ((scaledTruncExpPoly n).coeff j).natAbs = n.factorial / j.factorial by
        rw [hcoeff j, ite_eq_left hj.le, Int.natAbs_natCast]]
      have hmul_div :
          multiplicity p (n.factorial / j.factorial) + multiplicity p j.factorial = r := by
        have h1 := multiplicity_mul (p := p) (a := n.factorial / j.factorial) (b := j.factorial)
          (Nat.prime_iff.mp hp) (Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one,
            Nat.mul_pos (Nat.div_pos (Nat.factorial_le hj.le) (Nat.factorial_pos j))
              (Nat.factorial_pos j)⟩)
        rw [Nat.div_mul_cancel (Nat.factorial_dvd_factorial hj.le)] at h1
        exact h1.symm
      cases j with
      | zero =>
        simp only [Nat.sub_zero, Nat.factorial_zero, Nat.div_one]
        rw [mul_comm]
      | succ j' =>
        have hlt_leg : (p - 1) * multiplicity p (j' + 1).factorial < j' + 1 :=
          sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (Nat.succ_ne_zero j')
        have hmul_ineq : (p - 1) * (n * multiplicity p (j' + 1).factorial) ≤
            (p - 1) * (r * (j' + 1)) := by
          have h1 : n * ((p - 1) * multiplicity p (j' + 1).factorial) ≤ n * j' :=
            Nat.mul_le_mul_left n (by omega)
          have h2 : (p - 1) * (r * (j' + 1)) = (n - 1) * (j' + 1) := by rw [← mul_assoc, hleg_n]
          have h3 : n * j' ≤ (n - 1) * (j' + 1) := by
            have h5 : (n - 1) * (j' + 1) + (j' + 1) = n * (j' + 1) := by
              rw [← add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ n)]
            nlinarith
          linarith
        have hle_j := Nat.le_of_mul_le_mul_left hmul_ineq hp1
        have hsplit : r * (n - (j' + 1)) + r * (j' + 1) = n * r := by
          rw [← mul_add, Nat.sub_add_cancel hj.le, mul_comm]
        have hsplit2 : n * multiplicity p (n.factorial / (j' + 1).factorial) +
            n * multiplicity p (j' + 1).factorial = n * r := by
          rw [← mul_add, hmul_div]
        omega
  have hirr_rat : Irreducible ((scaledTruncExpPoly n).map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmon.isPrimitive).mp hirr_int
  have hscale : (∑ j ∈ Finset.range (n + 1),
      Polynomial.C ((j.factorial : ℚ)⁻¹) * Polynomial.X ^ j) =
      Polynomial.C ((n.factorial : ℚ)⁻¹) * (scaledTruncExpPoly n).map (Int.castRingHom ℚ) := by
    rw [scaledTruncExpPoly, Polynomial.map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Int.coe_castRingHom, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hq : ((n.factorial / j.factorial : ℕ) : ℚ) * (j.factorial : ℚ) = (n.factorial : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial hjn)
    rw [Int.cast_natCast, (eq_div_iff hj0).mpr hq]
    field_simp [hn0, hj0]
  have hu : IsUnit (Polynomial.C ((n.factorial : ℚ)⁻¹)) :=
    Polynomial.isUnit_C.mpr
      (IsUnit.mk0 _ (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))))
  exact ⟨hirr_int, hirr_rat,
    hscale.symm ▸ Associated.irreducible ⟨hu.unit, mul_comm _ _⟩ hirr_rat⟩

end Cslib.RingTheory.ValuationsAndNewtonPolygon
