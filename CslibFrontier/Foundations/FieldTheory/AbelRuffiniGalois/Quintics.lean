/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.FieldTheory.AbelRuffiniGalois.RadicalSolvability
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import CslibFrontier.Foundations.FieldTheory.AbelRuffiniGalois.DedekindFrobenius
import CslibFrontier.Foundations.FieldTheory.AbelRuffiniGalois.KummerAndArtinSchreier
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Zero-`Real` Abel–Ruffini on Quintics and Solvable `F₂₀` Contrast

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`,
zero complex conjugation) proofs of two contrasting rational quintics:

1. **Unsolvable Selmer–Artin quintic `X ^ 5 - X - 1`:** computes `discr = 2869 = 19 * 151` via
   resultant reduction, applies `dedekind_mod_prime_cycleType` at `p = 3` (irreducible quintic,
   yielding a `5`-cycle) and `p = 2` (product of irreducible quadratic and cubic, yielding a
   `(2, 3)`-cycle whose cube is a transposition), concludes `Gal ≃* S_5` (`finrank = 120`), and
   deduces `¬ IsSolvableByRadicals ℚ quinticPoly`.
2. **Solvable non-abelian quintic `X ^ 5 - 2`:** proves irreducibility via Eisenstein at `2`,
   identifies `Gal ≃* FrobeniusGroup20` (`AGL(1, 𝔽_5) = (ZMod 5)ˣ ⋉ ZMod 5`, order `20`), and
   deduces solvability by radicals via `galois_solvableByRadicals_iff`.

## Main definitions

* `Cslib.FieldTheory.AbelRuffiniAndGalois.quinticIntPoly`: `X ^ 5 - X - 1 ∈ ℤ[X]`.
* `Cslib.FieldTheory.AbelRuffiniAndGalois.quinticPoly`: `X ^ 5 - X - 1 ∈ ℚ[X]`.
* `Cslib.FieldTheory.AbelRuffiniAndGalois.QuinticGaloisUnsolvability`: bundled `Prop`-valued
  characterization of the Selmer–Artin quintic `X ^ 5 - X - 1`.
* `Cslib.FieldTheory.AbelRuffiniAndGalois.FrobeniusGroup20`: explicit semidirect product
  `(ZMod 5)ˣ ⋉ ZMod 5` of order `20`.
* `Cslib.FieldTheory.AbelRuffiniAndGalois.solvableQuinticPoly`: `X ^ 5 - 2 ∈ ℚ[X]`.
* `Cslib.FieldTheory.AbelRuffiniAndGalois.SolvableQuinticF20`: bundled `Prop`-valued
  characterization of the solvable non-abelian quintic `X ^ 5 - 2`.

## Main results

* `Cslib.FieldTheory.AbelRuffiniAndGalois.abel_ruffini_quinticPoly_unsolvable`: purely algebraic
  unsolvability of `X ^ 5 - X - 1` (`Gal ≃* S_5`, `finrank = 120`, `¬ IsSolvableByRadicals`).
* `Cslib.FieldTheory.AbelRuffiniAndGalois.solvableQuinticPoly_solvable_and_f20`: solvable
  non-abelian contrast `X ^ 5 - 2` (`Gal ≃* FrobeniusGroup20`, `finrank = 20`).

## Implementation notes

* The `Prop`-valued structures `QuinticGaloisUnsolvability` and `SolvableQuinticF20` replace the
  original 14-conjunct and 8-conjunct `∧`-chains with named, documented fields.
* Permutation-group generation (`isSwap_cube_of_cycleType_two_three`) and the `FrobeniusGroup20`
  Galois isomorphism construction (`galEquiv_frobeniusGroup20_of_root_and_zeta`) are factored as
  standalone lemmas so both headline proofs stay concise and readable.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.FieldTheory.AbelRuffiniAndGalois

open scoped BigOperators

/-! ### 1. The Selmer–Artin Quintic `X ^ 5 - X - 1` -/

/-- Integer Selmer–Artin quintic `X ^ 5 - X - 1 ∈ ℤ[X]`. -/
@[expose] noncomputable def quinticIntPoly : Polynomial ℤ :=
  Polynomial.X ^ 5 - Polynomial.X - 1

/-- Rational Selmer–Artin quintic `X ^ 5 - X - 1 ∈ ℚ[X]`. -/
@[expose] noncomputable def quinticPoly : Polynomial ℚ :=
  Polynomial.X ^ 5 - Polynomial.X - 1

/-- Complete algebraic characterization of the Selmer–Artin quintic `X ^ 5 - X - 1`: discriminant
`2869 = 19 * 151`, `mod 2` and `mod 3` factorizations, irreducibility over `ℚ`, full symmetric
Galois group `S_5` of order `120`, and unsolvability by radicals. -/
structure QuinticGaloisUnsolvability : Prop where
  /-- Coercing `quinticIntPoly` to `ℚ[X]` yields `quinticPoly`. -/
  map_rat : quinticIntPoly.map (Int.castRingHom ℚ) = quinticPoly
  /-- Discriminant of `X ^ 5 - X - 1` over `ℤ`. -/
  discr_eq : quinticIntPoly.discr = 2869
  /-- Prime factorization of `2869`. -/
  discr_factor : 2869 = 19 * 151
  /-- `X ^ 5 - X - 1` is unramified at `2`. -/
  not_dvd_discr_two : ¬ ((2 : ℤ) ∣ quinticIntPoly.discr)
  /-- `X ^ 5 - X - 1` is unramified at `3`. -/
  not_dvd_discr_three : ¬ ((3 : ℤ) ∣ quinticIntPoly.discr)
  /-- Factorization of `X ^ 5 - X - 1` modulo `2`. -/
  map_mod2_eq : quinticIntPoly.map (Int.castRingHom (ZMod 2)) =
    (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1)
  /-- Irreducibility of the quadratic factor modulo `2`. -/
  irred_mod2_quad : Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2))
  /-- Irreducibility of the cubic factor modulo `2`. -/
  irred_mod2_cubic : Irreducible (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2))
  /-- Irreducibility of `X ^ 5 - X - 1` modulo `3`. -/
  irred_mod3 : Irreducible (quinticIntPoly.map (Int.castRingHom (ZMod 3)))
  /-- Irreducibility of `X ^ 5 - X - 1` over `ℚ`. -/
  irred_rat : Irreducible quinticPoly
  /-- The Galois group over `ℚ` is isomorphic to `S_5`. -/
  galEquiv : Nonempty ((quinticPoly.SplittingField ≃ₐ[ℚ] quinticPoly.SplittingField) ≃*
    Equiv.Perm (Fin 5))
  /-- The splitting field has degree `120` over `ℚ`. -/
  finrank_eq : Module.finrank ℚ quinticPoly.SplittingField = 120
  /-- The Galois group is not solvable. -/
  not_isSolvable_gal :
    ¬ Group.IsSolvable (quinticPoly.SplittingField ≃ₐ[ℚ] quinticPoly.SplittingField)
  /-- `X ^ 5 - X - 1` is not solvable by radicals over `ℚ`. -/
  not_isSolvableByRadicals : ¬ IsSolvableByRadicals ℚ quinticPoly

private theorem exists_monic_factor_pair_of_not_irreducible {K : Type*} [Field K] {f : Polynomial K}
    (hmon : f.Monic) (hdeg : 2 ≤ f.natDegree) (hnot : ¬ Irreducible f) :
    ∃ g h : Polynomial K, g.Monic ∧ h.Monic ∧ f = g * h ∧
      1 ≤ g.natDegree ∧ g.natDegree < f.natDegree ∧ g.natDegree + h.natDegree = f.natDegree := by
  obtain ⟨g, hg_mon, ⟨h, hh⟩, hg1, hg_lt⟩ := exists_monic_dvd_of_not_irreducible hdeg hnot
  have hh_ne : h ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hh
    exact hmon.ne_zero hh
  have hsum : g.natDegree + h.natDegree = f.natDegree := by
    rw [hh, Polynomial.natDegree_mul hg_mon.ne_zero hh_ne]
  have hh_mon : h.Monic := by
    have hlc := congrArg Polynomial.leadingCoeff hh
    rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, hg_mon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  exact ⟨g, h, hg_mon, hh_mon, hh, hg1, hg_lt, hsum⟩

section QuinticConcreteHelpers

private theorem quinticIntPoly_monic : quinticIntPoly.Monic := by
  unfold quinticIntPoly
  monicity!

private theorem quinticIntPoly_natDegree : quinticIntPoly.natDegree = 5 := by
  unfold quinticIntPoly
  compute_degree!

private theorem quinticIntPoly_discr : quinticIntPoly.discr = 2869 := by
  have hf_pos : 0 < quinticIntPoly.degree := by
    rw [Polynomial.degree_eq_natDegree quinticIntPoly_monic.ne_zero, quinticIntPoly_natDegree]
    decide
  let g : Polynomial ℤ := 5 * Polynomial.X ^ 4 - 1
  let r1 : Polynomial ℤ := -4 * Polynomial.X - 5
  have hderiv : quinticIntPoly.derivative = g := by simp [quinticIntPoly, g]
  -- Express `discr` as `resultant (X^5 - X - 1) (5 X^4 - 1) 5 4`.
  have hres0 : Polynomial.resultant quinticIntPoly g 5 4 = quinticIntPoly.discr := by
    have h := Polynomial.resultant_deriv hf_pos
    rw [quinticIntPoly_natDegree, hderiv, quinticIntPoly_monic.leadingCoeff] at h
    have hsign : (-1 : ℤ) ^ (5 * (5 - 1) / 2) = 1 := by decide
    change Polynomial.resultant quinticIntPoly g 5 (5 - 1) = quinticIntPoly.discr
    rw [h, hsign, one_mul, one_mul]
  have hg_deg : g.natDegree ≤ 4 := by
    dsimp only [g]
    compute_degree!
  have hr1_deg : r1.natDegree ≤ 1 := by
    dsimp only [r1]
    compute_degree!
  -- First Euclidean reduction: `5 * f = r1 + g * X`.
  have hstep1 : 625 * Polynomial.resultant quinticIntPoly g 5 4 =
      625 * Polynomial.resultant r1 g 1 4 := by
    have hC5 : Polynomial.C (5 : ℤ) * quinticIntPoly = r1 + g * Polynomial.X := by
      dsimp only [quinticIntPoly, r1, g]
      rw [Polynomial.C_ofNat]
      ring
    have h1 := Polynomial.resultant_C_mul_left (f := quinticIntPoly) (g := g) (m := 5) (n := 4)
      (5 : ℤ)
    rw [hC5, Polynomial.resultant_add_mul_left r1 g Polynomial.X 5 4
      (by rw [Polynomial.natDegree_X]) hg_deg] at h1
    have h3 := Polynomial.resultant_add_left_deg r1 g 1 4 4 hr1_deg
    have hgc4 : g.coeff 4 = 5 := by simp [g, Polynomial.coeff_one]
    have h54 : (5 : ℤ) ^ 4 = 625 := by decide
    have hneg16 : (-1 : ℤ) ^ (4 * 4) = 1 := by decide
    have h5eq : (5 : ℕ) = 1 + 4 := rfl
    rw [h5eq, h3, hgc4, h54, hneg16, one_mul] at h1
    exact h1.symm
  -- Second Euclidean reduction: `256 * g = 2869 + r1 * q2`.
  let q2 : Polynomial ℤ :=
    -320 * Polynomial.X ^ 3 + 400 * Polynomial.X ^ 2 - 500 * Polynomial.X + 625
  have hq2_deg : q2.natDegree ≤ 3 := by
    dsimp only [q2]
    compute_degree!
  have hstep2 : 256 * Polynomial.resultant r1 g 1 4 = 256 * 2869 := by
    have hC256 : Polynomial.C (256 : ℤ) * g = Polynomial.C 2869 + r1 * q2 := by
      dsimp only [g, r1, q2]
      rw [Polynomial.C_ofNat, Polynomial.C_ofNat]
      ring
    have h1 := Polynomial.resultant_C_mul_right (f := r1) (g := g) (m := 1) (n := 4) (256 : ℤ)
    rw [hC256, Polynomial.resultant_add_mul_right r1 (Polynomial.C 2869) q2 1 4
      (by omega) hr1_deg] at h1
    have h3 := Polynomial.resultant_add_right_deg r1 (Polynomial.C 2869) 1 0 4
      (by rw [Polynomial.natDegree_C])
    have hr1c1 : r1.coeff 1 = -4 := by simp [r1]
    have hpow4 : (-4 : ℤ) ^ 4 = 256 := by decide
    have h4eq : (4 : ℕ) = 0 + 4 := rfl
    rw [h4eq, h3, hr1c1, Polynomial.resultant_C_zero_right, pow_one, hpow4] at h1
    exact h1.symm
  omega

private theorem irreducible_mod2_quad :
    Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) := by
  have hno : ∀ x : ZMod 2, x ^ 2 + x + 1 ≠ 0 := by decide
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by
    compute_degree!
  by_contra hnot
  obtain ⟨g, -, hg_dvd, hg1, hg_lt⟩ := exists_monic_dvd_of_not_irreducible (by omega) hnot
  obtain ⟨r, hr⟩ := Polynomial.exists_root_of_natDegree_eq_one (by omega : g.natDegree = 1)
  exact hno r (by simpa [Polynomial.IsRoot] using hr.dvd hg_dvd)

private theorem irreducible_mod2_cubic :
    Irreducible (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)) := by
  have hno : ∀ x : ZMod 2, x ^ 3 + x ^ 2 + 1 ≠ 0 := by decide
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hmon : (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)).Monic := by monicity!
  have hdeg : (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)).natDegree = 3 := by
    compute_degree!
  by_contra hnot
  obtain ⟨g, h, -, -, hh, hg1, hg_lt, hsum⟩ :=
    exists_monic_factor_pair_of_not_irreducible hmon (by omega) hnot
  have hex_lin : ∃ u : Polynomial (ZMod 2), u.natDegree = 1 ∧
      u ∣ (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)) := by
    by_cases hg_eq1 : g.natDegree = 1
    · exact ⟨g, hg_eq1, ⟨h, hh⟩⟩
    · exact ⟨h, by omega, ⟨g, by rw [hh, mul_comm]⟩⟩
  obtain ⟨u, hu1, hu_dvd⟩ := hex_lin
  obtain ⟨r, hr⟩ := Polynomial.exists_root_of_natDegree_eq_one hu1
  exact hno r (by simpa [Polynomial.IsRoot] using hr.dvd hu_dvd)

private theorem irreducible_mod3_quintic :
    Irreducible (quinticIntPoly.map (Int.castRingHom (ZMod 3))) := by
  have hno3 : ∀ x : ZMod 3, x ^ 5 - x - 1 ≠ 0 := by decide
  have h3zero : (3 : ZMod 3) = 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  set f3 : Polynomial (ZMod 3) := quinticIntPoly.map (Int.castRingHom (ZMod 3))
  have hf3_eq : f3 = Polynomial.X ^ 5 - Polynomial.X - 1 := by simp [f3, quinticIntPoly]
  have hf3_mon : f3.Monic := quinticIntPoly_monic.map _
  have hf3_deg : f3.natDegree = 5 := by
    rw [quinticIntPoly_monic.natDegree_map, quinticIntPoly_natDegree]
  have hno_root : ∀ x : ZMod 3, f3.eval x ≠ 0 := fun x hx => by
    rw [hf3_eq] at hx
    exact hno3 x (by simpa [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] using hx)
  -- Any reducible factor of degree `≤ 2` has degree `2` and is irreducible (no roots in `𝔽_3`).
  by_contra hnot
  obtain ⟨g, h, hg_mon, hh_mon, hh, hg1, hg_lt, hsum⟩ :=
    exists_monic_factor_pair_of_not_irreducible hf3_mon (by omega) hnot
  have hex_le2 : ∃ u : Polynomial (ZMod 3),
      u.Monic ∧ 1 ≤ u.natDegree ∧ u.natDegree ≤ 2 ∧ u ∣ f3 := by
    by_cases hle2 : g.natDegree ≤ 2
    · exact ⟨g, hg_mon, hg1, hle2, ⟨h, hh⟩⟩
    · exact ⟨h, hh_mon, by omega, by omega, ⟨g, by rw [hh, mul_comm]⟩⟩
  obtain ⟨u, hu_mon, hu1, hu2, hu_dvd⟩ := hex_le2
  have hu_ne1 : u.natDegree ≠ 1 := fun hd1 => by
    obtain ⟨r, hr⟩ := Polynomial.exists_root_of_natDegree_eq_one hd1
    exact hno_root r (hr.dvd hu_dvd)
  have hu_deg2 : u.natDegree = 2 := by omega
  have hu_irr : Irreducible u := by
    by_contra hu_not
    obtain ⟨v, -, hv_dvd, hv1, hv_lt⟩ := exists_monic_dvd_of_not_irreducible (by omega) hu_not
    obtain ⟨r, hr⟩ := Polynomial.exists_root_of_natDegree_eq_one (by omega : v.natDegree = 1)
    exact hno_root r (hr.dvd (hv_dvd.trans hu_dvd))
  -- A root `x` of `u` lies in `𝔽_9 = AdjoinRoot u`, where `x^8 = 1` contradicts `x^5 = x + 1`.
  have : Fact (Irreducible u) := ⟨hu_irr⟩
  let F9 := AdjoinRoot u
  let x : F9 := AdjoinRoot.root u
  have hx_f3 : x ^ 5 = x + 1 := by
    have hr : Polynomial.aeval x f3 = 0 := by
      obtain ⟨c, hc⟩ := hu_dvd
      rw [hc, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    rw [hf3_eq] at hr
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one] at hr
    linear_combination hr
  have hx_ne0 : x ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by decide), zero_add] at hx_f3
    exact zero_ne_one hx_f3
  let pb : PowerBasis (ZMod 3) F9 := AdjoinRoot.powerBasis hu_mon.ne_zero
  have hfin9 : Module.finrank (ZMod 3) F9 = 2 := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hu_deg2]
  have : FiniteDimensional (ZMod 3) F9 := pb.finite
  have : Finite F9 := Module.finite_of_finite (ZMod 3)
  have : Fintype F9 := Fintype.ofFinite F9
  have hcard9 : Fintype.card F9 = 9 := by
    have h := Module.card_eq_pow_finrank (K := ZMod 3) (V := F9)
    rwa [ZMod.card, hfin9] at h
  have hx8 : x ^ 8 = 1 := by
    have h1 := FiniteField.pow_card_sub_one_eq_one x hx_ne0
    rwa [hcard9] at h1
  have hx2 : x ^ 2 = (x + 1) ^ 2 := by
    calc
      x ^ 2 = x ^ 8 * x ^ 2 := by rw [hx8, one_mul]
      _ = (x ^ 5) ^ 2 := by ring
      _ = (x + 1) ^ 2 := by rw [hx_f3]
  have h2x1 : (2 : F9) * x + 1 = 0 := by linear_combination -hx2
  have hx_eq1 : x = 1 := by
    have h3 : (3 : F9) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg (algebraMap (ZMod 3) F9) h3zero
    linear_combination -h2x1 + x * h3
  rw [hx_eq1, one_pow] at hx_f3
  exact one_ne_zero (by linear_combination -hx_f3 : (1 : F9) = 0)

private theorem irreducible_quinticPoly : Irreducible quinticPoly := by
  have hmapQ : quinticIntPoly.map (Int.castRingHom ℚ) = quinticPoly := by
    simp [quinticIntPoly, quinticPoly]
  rw [← hmapQ]
  change Irreducible (quinticIntPoly.map (algebraMap ℤ ℚ))
  rw [← Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
    quinticIntPoly_monic.isPrimitive]
  have hirr3 := irreducible_mod3_quintic
  have hnu : ¬ IsUnit quinticIntPoly := fun hu => by
    have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [quinticIntPoly_natDegree] at hd0
    omega
  refine ⟨hnu, fun a b hab => ?_⟩
  have hmap3 := congrArg (Polynomial.map (Int.castRingHom (ZMod 3))) hab
  rw [Polynomial.map_mul] at hmap3
  have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
    have h1 := congrArg Polynomial.leadingCoeff hab
    rw [quinticIntPoly_monic.leadingCoeff, Polynomial.leadingCoeff_mul] at h1
    exact h1.symm
  have hlc' : b.leadingCoeff * a.leadingCoeff = 1 := mul_comm a.leadingCoeff b.leadingCoeff ▸ hlc
  have ha_u : IsUnit a.leadingCoeff := ⟨⟨a.leadingCoeff, b.leadingCoeff, hlc, hlc'⟩, rfl⟩
  have hb_u : IsUnit b.leadingCoeff := ⟨⟨b.leadingCoeff, a.leadingCoeff, hlc', hlc⟩, rfl⟩
  have hda : (a.map (Int.castRingHom (ZMod 3))).natDegree = a.natDegree :=
    Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff _ ha_u
  have hdb : (b.map (Int.castRingHom (ZMod 3))).natDegree = b.natDegree :=
    Polynomial.natDegree_map_eq_of_isUnit_leadingCoeff _ hb_u
  rcases hirr3.isUnit_or_isUnit hmap3 with hu | hu
  · left
    have hd0 : a.natDegree = 0 := by
      rw [← hda]
      exact Polynomial.natDegree_eq_zero_of_isUnit hu
    have ha0 : a.coeff 0 = a.leadingCoeff := by rw [Polynomial.leadingCoeff, hd0]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, ha0]
    exact ha_u.map Polynomial.C
  · right
    have hd0 : b.natDegree = 0 := by
      rw [← hdb]
      exact Polynomial.natDegree_eq_zero_of_isUnit hu
    have hb0 : b.coeff 0 = b.leadingCoeff := by rw [Polynomial.leadingCoeff, hd0]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, hb0]
    exact hb_u.map Polynomial.C

/-- Any permutation of cycle type `{2, 3}` has a transposition as its cube. -/
private theorem isSwap_cube_of_cycleType_two_three {α : Type*} [Fintype α] [DecidableEq α]
    {π : Equiv.Perm α} (hct : π.cycleType = {2, 3}) : (π ^ 3).IsSwap := by
  have hcard_fac : π.cycleFactorsFinset.card = 2 := by
    rw [Equiv.Perm.cycleType_def] at hct
    have hc := congrArg Multiset.card hct
    rwa [Multiset.card_map, Finset.card_val] at hc
  obtain ⟨c₁, c₂, hne12, hfac_eq⟩ := Finset.card_eq_two.mp hcard_fac
  have hc1_mem : c₁ ∈ π.cycleFactorsFinset := hfac_eq ▸ Finset.mem_insert_self _ _
  have hc2_mem : c₂ ∈ π.cycleFactorsFinset :=
    hfac_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hc1_cyc : c₁.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc1_mem).left
  have hc2_cyc : c₂.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc2_mem).left
  have hdisj12 : Equiv.Perm.Disjoint c₁ c₂ :=
    Equiv.Perm.cycleFactorsFinset_pairwise_disjoint π hc1_mem hc2_mem hne12
  have hprod12 : c₁ * c₂ = π := by
    have h := Equiv.Perm.cycleFactorsFinset_noncommProd π
    revert h
    generalize_proofs hp
    revert hp
    rw [hfac_eq]
    intro hp h
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_singleton.mpr hne12),
      Finset.noncommProd_singleton] at h
    exact h
  have hct12 : ({c₁.supportFinset.card, c₂.supportFinset.card} : Multiset ℕ) = {2, 3} := by
    rw [← hct, ← hprod12, hdisj12.cycleType_mul, hc1_cyc.cycleType, hc2_cyc.cycleType]
    rfl
  have hcases : (c₁.supportFinset.card = 2 ∧ c₂.supportFinset.card = 3) ∨
      (c₁.supportFinset.card = 3 ∧ c₂.supportFinset.card = 2) := by
    have h2mem : (2 : ℕ) ∈ ({c₁.supportFinset.card, c₂.supportFinset.card} : Multiset ℕ) := by
      rw [hct12]
      exact Multiset.mem_cons_self 2 {3}
    have hsum := congrArg Multiset.sum hct12
    change c₁.supportFinset.card + c₂.supportFinset.card = 2 + 3 at hsum
    change (2 : ℕ) ∈ c₁.supportFinset.card ::ₘ ({c₂.supportFinset.card} : Multiset ℕ) at h2mem
    rw [Multiset.mem_cons, Multiset.mem_singleton] at h2mem
    rcases h2mem with h | h
    · exact Or.inl ⟨h.symm, by omega⟩
    · exact Or.inr ⟨by omega, h.symm⟩
  rw [← hprod12, hdisj12.commute.mul_pow]
  have hcube_swap : ∀ a b : Equiv.Perm α,
      a.IsCycle → b.IsCycle → a.supportFinset.card = 2 → b.supportFinset.card = 3 →
      (a ^ 3 * b ^ 3).IsSwap := by
    intro a b ha hb ha2 hb3
    have hb_3 : b ^ 3 = 1 := by rw [← hb3, ← hb.orderOf, pow_orderOf_eq_one]
    have ha_2 : a ^ 2 = 1 := by rw [← ha2, ← ha.orderOf, pow_orderOf_eq_one]
    have ha_3 : a ^ 3 = a := by
      calc
        a ^ 3 = a ^ 2 * a := by group
        _ = a := by rw [ha_2, one_mul]
    rw [hb_3, ha_3, mul_one]
    exact Equiv.Perm.isSwap_iff_cycleType.mpr (by rw [ha.cycleType, ha2])
  rcases hcases with ⟨h2, h3⟩ | ⟨h3, h2⟩
  · exact hcube_swap c₁ c₂ hc1_cyc hc2_cyc h2 h3
  · rw [(hdisj12.commute.pow_pow 3 3).eq]
    exact hcube_swap c₂ c₁ hc2_cyc hc1_cyc h2 h3

end QuinticConcreteHelpers

/-- **Purely Algebraic Zero-`Real` / Zero-`Complex` Abel–Ruffini Theorem on `X ^ 5 - X - 1`:**
computes `discr = 2869 = 19 * 151`, applies Dedekind's `mod 3` and `mod 2` Frobenius lifts to
obtain a `5`-cycle and a `(2, 3)`-cycle (whose cube is a transposition), proves
`Gal(X ^ 5 - X - 1 / ℚ) ≃* Equiv.Perm (Fin 5)` (`finrank = 120`), and deduces
`¬ IsSolvableByRadicals ℚ quinticPoly` with zero `Real`, zero `Complex`, and zero conjugation. -/
theorem abel_ruffini_quinticPoly_unsolvable : QuinticGaloisUnsolvability := by
  have hmapQ : quinticIntPoly.map (Int.castRingHom ℚ) = quinticPoly := by
    simp [quinticIntPoly, quinticPoly]
  have hdiscr : quinticIntPoly.discr = 2869 := quinticIntPoly_discr
  have h2869 : 2869 = 19 * 151 := by decide
  have hnd2 : ¬ ((2 : ℤ) ∣ quinticIntPoly.discr) := by
    rw [hdiscr]
    decide
  have hnd3 : ¬ ((3 : ℤ) ∣ quinticIntPoly.discr) := by
    rw [hdiscr]
    decide
  have hfac2 : quinticIntPoly.map (Int.castRingHom (ZMod 2)) =
      (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) := by
    simp only [quinticIntPoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one]
    have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
      have h2z : (2 : ZMod 2) = 0 := by decide
      simpa only [map_ofNat, map_zero] using congrArg Polynomial.C h2z
    linear_combination
      -(Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) * h2
  have hirr2a := irreducible_mod2_quad
  have hirr2b := irreducible_mod2_cubic
  have hirr3 := irreducible_mod3_quintic
  have hirrQ := irreducible_quinticPoly
  have hdeg5 : quinticIntPoly.natDegree = 5 := quinticIntPoly_natDegree
  -- Apply Dedekind's `mod 3` and `mod 2` theorems to produce a `5`-cycle and a `(2, 3)`-cycle.
  have hded3 := dedekind_mod_prime_cycleType quinticIntPoly quinticIntPoly_monic
    (by decide : Nat.Prime 3) hnd3 (r := 1)
    (fun _ => quinticIntPoly.map (Int.castRingHom (ZMod 3)))
    (fun _ => quinticIntPoly_monic.map _) (fun _ => hirr3) (by simp)
  have hded2 := dedekind_mod_prime_cycleType quinticIntPoly quinticIntPoly_monic
    (by decide : Nat.Prime 2) hnd2 (r := 2)
    (fun i => if i.val = 0 then Polynomial.X ^ 2 + Polynomial.X + 1
      else Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1)
    (fun i => by
      fin_cases i
      · simp only [↓reduceIte]
        monicity!
      · simp only [one_ne_zero, ↓reduceIte]
        monicity!)
    (fun i => by fin_cases i <;> simp [hirr2a, hirr2b])
    (by
      rw [hfac2, Fin.prod_univ_two]
      simp)
  obtain ⟨α, hα⟩ := hded3.exists_roots
  obtain ⟨σ₅, π₅, hσ₅_act, hπ₅_ct⟩ := hded3.exists_frob α hα
  obtain ⟨σ₂₃, π₂₃, hσ₂₃_act, hπ₂₃_ct⟩ := hded2.exists_frob α hα
  -- Embed `Gal(L0 / ℚ)` into `Equiv.Perm (Fin quinticIntPoly.natDegree)` via the root action.
  let L0 := RatSplittingField quinticIntPoly
  have hmapL : quinticIntPoly.map (algebraMap ℤ L0) =
      (quinticIntPoly.map (Int.castRingHom ℚ)).map (algebraMap ℚ L0) := by
    rw [Polynomial.map_map]
    exact congrArg (fun φ => quinticIntPoly.map φ) (RingHom.ext_int _ _)
  have hfacL := monic_eq_prod_X_sub_C_of_roots
    ((quinticIntPoly_monic.map (Int.castRingHom ℚ)).map (algebraMap ℚ L0))
    (by rw [Polynomial.natDegree_map, quinticIntPoly_monic.natDegree_map]) α hα.injective
    fun t => by
      have h := hα.isRoot t
      rw [Polynomial.aeval_def, ← Polynomial.eval_map] at h
      exact (congrArg (Polynomial.eval (α t)) hmapL).symm.trans h
  obtain ⟨ρ, hρ_spec⟩ := exists_galRootPermHom α hα.injective hfacL
  have hρ_inj : Function.Injective ρ := by
    intro σ τ hst
    have hroot_eq : ∀ x ∈ (quinticIntPoly.map (Int.castRingHom ℚ)).rootSet L0, σ x = τ x := by
      intro x hx
      have hx' := (Polynomial.mem_rootSet_of_ne (quinticIntPoly_monic.map _).ne_zero).mp hx
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hfacL] at hx'
      obtain ⟨k, _, hk⟩ := exists_eq_of_eval_prod_X_sub_C_eq_zero hx'
      rw [hk, hρ_spec σ k, hρ_spec τ k, congrArg (fun π : Equiv.Perm _ => π k) hst]
    exact AlgEquiv.ext (AlgHom.congr_fun (AlgHom.ext_of_adjoin_eq_top
      (Polynomial.SplittingField.adjoin_rootSet (K := ℚ)
        (f := quinticIntPoly.map (Int.castRingHom ℚ)))
      (φ₁ := σ.toAlgHom) (φ₂ := τ.toAlgHom) hroot_eq))
  have hρ_σ5 : ρ σ₅ = π₅ :=
    Equiv.Perm.ext fun k => hα.injective ((hρ_spec σ₅ k).symm.trans (hσ₅_act k))
  have hρ_σ23 : ρ σ₂₃ = π₂₃ :=
    Equiv.Perm.ext fun k => hα.injective ((hρ_spec σ₂₃ k).symm.trans (hσ₂₃_act k))
  -- A `5`-cycle and the transposition `π₂₃ ^ 3` generate all of `S_5`.
  have hπ5_ct' : π₅.cycleType = {5} := by
    rw [hπ₅_ct, cycleTypeOfDegrees]
    have hd : (quinticIntPoly.map (Int.castRingHom (ZMod 3))).natDegree = 5 := by
      rw [quinticIntPoly_monic.natDegree_map, hdeg5]
    have hfr : List.finRange 1 = [0] := by decide
    rw [hfr]
    simp [hd]
  have hπ5_cyc : π₅.IsCycle := Equiv.Perm.card_cycleType_eq_one.mp <| by
    rw [hπ5_ct']
    rfl
  have hπ5_supp : π₅.supportFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [← Equiv.Perm.sum_cycleType, hπ5_ct', Fintype.card_fin, hdeg5]
    rfl
  have hπ23_ct' : π₂₃.cycleType = {2, 3} := by
    rw [hπ₂₃_ct, cycleTypeOfDegrees]
    have hd2 : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by
      compute_degree!
    have hd3 : (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)).natDegree = 3 := by
      compute_degree!
    have hfr : List.finRange 2 = [0, 1] := by decide
    rw [hfr]
    simp only [List.map_cons, List.map_nil, Fin.val_zero, Fin.val_one, ↓reduceIte]
    simp only [one_ne_zero, ↓reduceIte, hd2, hd3]
    rfl
  have hρ_surj : Function.Surjective ρ := by
    have hprime5 : (Fintype.card (Fin quinticIntPoly.natDegree)).Prime := by
      rw [Fintype.card_fin, hdeg5]
      decide
    have htop : Subgroup.closure ({π₅, π₂₃ ^ 3} : Set (Equiv.Perm (Fin quinticIntPoly.natDegree))) =
        ⊤ :=
      Equiv.Perm.closure_prime_cycle_swap
        hprime5 hπ5_cyc hπ5_supp
        (isSwap_cube_of_cycleType_two_three hπ23_ct')
    have hle : Subgroup.closure ({π₅, π₂₃ ^ 3} : Set _) ≤ ρ.range := by
      rw [Subgroup.closure_le]
      intro π hπ
      rcases hπ with rfl | h2
      · exact ⟨σ₅, hρ_σ5⟩
      · rw [Set.mem_singleton_iff.mp h2]
        exact ⟨σ₂₃ ^ 3, by rw [map_pow, hρ_σ23]⟩
    intro π
    exact hle (htop ▸ Subgroup.mem_top π)
  -- Transport `Gal(L0 / ℚ) ≃* S_5` to `quinticPoly.SplittingField` and deduce unsolvability.
  let ePerm : Equiv.Perm (Fin quinticIntPoly.natDegree) ≃* Equiv.Perm (Fin 5) :=
    { Equiv.permCongr (finCongr hdeg5) with
      map_mul' := fun σ τ => Equiv.permCongr_mul (finCongr hdeg5) σ τ }
  let eGal0 : (L0 ≃ₐ[ℚ] L0) ≃* Equiv.Perm (Fin 5) :=
    (MulEquiv.ofBijective ρ ⟨hρ_inj, hρ_surj⟩).trans ePerm
  have : quinticPoly.IsSplittingField ℚ L0 := by
    rw [← hmapQ]
    exact (inferInstance : (quinticIntPoly.map (Int.castRingHom ℚ)).IsSplittingField ℚ L0)
  let eSplit : L0 ≃ₐ[ℚ] quinticPoly.SplittingField :=
    Polynomial.IsSplittingField.algEquiv L0 quinticPoly
  let eGal : (quinticPoly.SplittingField ≃ₐ[ℚ] quinticPoly.SplittingField) ≃* Equiv.Perm (Fin 5) :=
    (AlgEquiv.autCongr eSplit.symm).trans eGal0
  have hfin120 : Module.finrank ℚ quinticPoly.SplittingField = 120 := by
    have : IsGalois ℚ quinticPoly.SplittingField :=
      IsGalois.of_separable_splitting_field hirrQ.separable
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr eGal.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]
    decide
  have hnot_solv : ¬ Group.IsSolvable
      (quinticPoly.SplittingField ≃ₐ[ℚ] quinticPoly.SplittingField) := fun hS =>
    Equiv.Perm.not_isSolvable_fin_5
      (Group.isSolvable_of_surjective (f := eGal.toMonoidHom) eGal.surjective)
  have hnot_rad : ¬ IsSolvableByRadicals ℚ quinticPoly := fun h =>
    hnot_solv ((galois_solvableByRadicals_iff quinticPoly).mp h)
  exact
    { map_rat := hmapQ
      discr_eq := hdiscr
      discr_factor := h2869
      not_dvd_discr_two := hnd2
      not_dvd_discr_three := hnd3
      map_mod2_eq := hfac2
      irred_mod2_quad := hirr2a
      irred_mod2_cubic := hirr2b
      irred_mod3 := hirr3
      irred_rat := hirrQ
      galEquiv := ⟨eGal⟩
      finrank_eq := hfin120
      not_isSolvable_gal := hnot_solv
      not_isSolvableByRadicals := hnot_rad }

/-! ### 2. Solvable Non-Abelian Quintic Contrast `X ^ 5 - 2` and `FrobeniusGroup20` -/

/-- The non-abelian order-`20` Frobenius group `AGL(1, 𝔽_5) = (ZMod 5)ˣ ⋉ ZMod 5`. -/
@[ext]
structure FrobeniusGroup20 where
  /-- Multiplicative scaling component in `(ZMod 5)ˣ`. -/
  scale : (ZMod 5)ˣ
  /-- Additive translation component in `ZMod 5`. -/
  shift : ZMod 5
  deriving DecidableEq

/-- Explicit computable `Fintype` instance on `FrobeniusGroup20` (cardinality `20`). -/
instance instFintypeFrobeniusGroup20 : Fintype FrobeniusGroup20 :=
  let u1 : (ZMod 5)ˣ := 1
  let u2 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  let u3 : (ZMod 5)ˣ := ⟨3, 2, by decide, by decide⟩
  let u4 : (ZMod 5)ˣ := ⟨4, 4, by decide, by decide⟩
  let unitFinset : Finset (ZMod 5)ˣ := {u1, u2, u3, u4}
  { elems := (unitFinset ×ˢ (Finset.univ : Finset (ZMod 5))).image fun p => ⟨p.fst, p.snd⟩
    complete := fun g => by
      refine Finset.mem_image.mpr ⟨(g.scale, g.shift),
        Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
      have hne0 : (0 : ZMod 5) ≠ 1 := by decide
      have hv : g.scale.val ≠ 0 := fun h0 => hne0 <| by
        have h := g.scale.val_inv
        rwa [h0, zero_mul] at h
      have hval_all : ∀ x : ZMod 5, x ≠ 0 → x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
      simp only [unitFinset, Finset.mem_insert, Finset.mem_singleton]
      rcases hval_all g.scale.val hv with h | h | h | h
      · exact Or.inl (Units.ext h)
      · exact Or.inr (Or.inl (Units.ext h))
      · exact Or.inr (Or.inr (Or.inl (Units.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Units.ext h))) }

/-- Semidirect-product group structure on `FrobeniusGroup20`. -/
instance instGroupFrobeniusGroup20 : Group FrobeniusGroup20 where
  mul g h := ⟨g.scale * h.scale, g.shift + g.scale.val * h.shift⟩
  one := ⟨1, 0⟩
  inv g := ⟨g.scale⁻¹, -(g.scale⁻¹).val * g.shift⟩
  mul_assoc a b c := by
    apply FrobeniusGroup20.ext
    · exact Units.ext (mul_assoc a.scale.val b.scale.val c.scale.val)
    · change (a.shift + a.scale.val * b.shift) + (a.scale.val * b.scale.val) * c.shift =
        a.shift + a.scale.val * (b.shift + b.scale.val * c.shift)
      rw [mul_add, mul_assoc, add_assoc]
  one_mul a := by
    apply FrobeniusGroup20.ext
    · exact Units.ext (one_mul a.scale.val)
    · change (0 : ZMod 5) + (1 : ZMod 5) * a.shift = a.shift
      rw [zero_add, one_mul]
  mul_one a := by
    apply FrobeniusGroup20.ext
    · exact Units.ext (mul_one a.scale.val)
    · change a.shift + a.scale.val * (0 : ZMod 5) = a.shift
      rw [mul_zero, add_zero]
  inv_mul_cancel a := by
    apply FrobeniusGroup20.ext
    · exact Units.ext (Units.inv_mul a.scale)
    · change -(a.scale⁻¹).val * a.shift + (a.scale⁻¹).val * a.shift = 0
      rw [neg_mul, neg_add_cancel]

/-- `FrobeniusGroup20` is solvable as an extension of the abelian quotient `(ZMod 5)ˣ` by its
abelian translation kernel `ZMod 5`. -/
instance instIsSolvableFrobeniusGroup20 : Group.IsSolvable FrobeniusGroup20 := by
  let proj : FrobeniusGroup20 →* (ZMod 5)ˣ :=
    { toFun := FrobeniusGroup20.scale
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hker_comm : ∀ a b : proj.ker, a * b = b * a := fun a b => by
    apply Subtype.ext
    apply FrobeniusGroup20.ext
    · change a.val.scale * b.val.scale = b.val.scale * a.val.scale
      rw [mul_comm]
    · have ha : a.val.scale = 1 := a.property
      have hb : b.val.scale = 1 := b.property
      change a.val.shift + a.val.scale.val * b.val.shift =
        b.val.shift + b.val.scale.val * a.val.shift
      rw [ha, hb, Units.val_one, one_mul, one_mul, add_comm]
  have : Group.IsSolvable proj.ker := Group.isSolvable_of_comm hker_comm
  have : Group.IsSolvable (ZMod 5)ˣ := Group.isSolvable_of_comm mul_comm
  exact Group.isSolvable_of_ker_le_range proj.ker.subtype proj (le_of_eq (by simp))

/-- Solvable non-abelian quintic `X ^ 5 - 2 ∈ ℚ[X]`. -/
@[expose] noncomputable def solvableQuinticPoly : Polynomial ℚ :=
  Polynomial.X ^ 5 - 2

/-- Complete algebraic characterization of the solvable non-abelian quintic `X ^ 5 - 2`:
irreducible of degree `5`, splitting field of degree `20`, non-abelian solvable Galois group
isomorphic to `FrobeniusGroup20`, and solvable by radicals over `ℚ`. -/
structure SolvableQuinticF20 : Prop where
  /-- Degree of `X ^ 5 - 2`. -/
  natDegree_eq : solvableQuinticPoly.natDegree = 5
  /-- Irreducibility of `X ^ 5 - 2` over `ℚ`. -/
  irred : Irreducible solvableQuinticPoly
  /-- Cardinality of `FrobeniusGroup20`. -/
  card_f20 : Fintype.card FrobeniusGroup20 = 20
  /-- The Galois group over `ℚ` is isomorphic to `FrobeniusGroup20`. -/
  galEquiv : Nonempty
    ((solvableQuinticPoly.SplittingField ≃ₐ[ℚ] solvableQuinticPoly.SplittingField) ≃*
      FrobeniusGroup20)
  /-- The splitting field has degree `20` over `ℚ`. -/
  finrank_eq : Module.finrank ℚ solvableQuinticPoly.SplittingField = 20
  /-- The Galois group is non-abelian. -/
  nonabelian : ∃ σ τ :
    solvableQuinticPoly.SplittingField ≃ₐ[ℚ] solvableQuinticPoly.SplittingField,
    σ * τ ≠ τ * σ
  /-- The Galois group is solvable. -/
  isSolvable_gal : Group.IsSolvable
    (solvableQuinticPoly.SplittingField ≃ₐ[ℚ] solvableQuinticPoly.SplittingField)
  /-- `X ^ 5 - 2` is solvable by radicals over `ℚ`. -/
  isSolvableByRadicals : IsSolvableByRadicals ℚ solvableQuinticPoly

section SolvableQuinticHelpers

private theorem irreducible_X_pow_five_sub_two : Irreducible solvableQuinticPoly := by
  let fZ : Polynomial ℤ := Polynomial.X ^ 5 - 2
  have hmapQ : fZ.map (Int.castRingHom ℚ) = solvableQuinticPoly := by
    simp [fZ, solvableQuinticPoly]
  have hfZ_mon : fZ.Monic := by
    dsimp only [fZ]
    monicity!
  have hfZ_deg : fZ.natDegree = 5 := by
    dsimp only [fZ]
    compute_degree!
  rw [← hmapQ]
  change Irreducible (fZ.map (algebraMap ℤ ℚ))
  rw [← Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
    hfZ_mon.isPrimitive]
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hP_prime : P.IsPrime := (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two
  have heis : fZ.IsEisensteinAt P := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hfZ_mon.leadingCoeff, Ideal.mem_span_singleton]
      decide
    · intro k hk
      rw [hfZ_deg] at hk
      dsimp only [fZ]
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Ideal.mem_span_singleton]
      interval_cases k <;> simp
    · dsimp only [fZ]
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_ofNat_zero]
      have hP2 : P ^ 2 = Ideal.span {(4 : ℤ)} := by
        dsimp only [P]
        rw [sq, Ideal.span_singleton_mul_span_singleton]
        norm_num
      rw [hP2, Ideal.mem_span_singleton]
      decide
  exact heis.irreducible hP_prime hfZ_mon.isPrimitive (by omega)

private theorem irreducible_cyclo5_rat :
    Irreducible (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 :
      Polynomial ℚ) := by
  let gZ : Polynomial ℤ := Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1
  let hZ : Polynomial ℤ := gZ.comp (Polynomial.X + 1)
  have hhZ_eq : hZ = Polynomial.X ^ 4 + 5 * Polynomial.X ^ 3 + 10 * Polynomial.X ^ 2 +
      10 * Polynomial.X + 5 := by
    dsimp only [hZ, gZ]
    simp only [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp]
    ring
  have hhZ_mon : hZ.Monic := by
    rw [hhZ_eq]
    monicity!
  have hhZ_deg : hZ.natDegree = 4 := by
    rw [hhZ_eq]
    compute_degree!
  let P : Ideal ℤ := Ideal.span {(5 : ℤ)}
  have hP_prime : P.IsPrime := (Ideal.span_singleton_prime (by decide)).mpr
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5))
  have hhZ_eis : hZ.IsEisensteinAt P := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hhZ_mon.leadingCoeff, Ideal.mem_span_singleton]
      decide
    · intro k hk
      rw [hhZ_deg] at hk
      rw [hhZ_eq, Ideal.mem_span_singleton]
      interval_cases k <;>
        simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_ofNat_mul]
    · rw [hhZ_eq]
      have hP2 : P ^ 2 = Ideal.span {(25 : ℤ)} := by
        dsimp only [P]
        rw [sq, Ideal.span_singleton_mul_span_singleton]
        norm_num
      rw [hP2, Ideal.mem_span_singleton]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_ofNat_mul]
  have hhZ_irr : Irreducible hZ := hhZ_eis.irreducible hP_prime hhZ_mon.isPrimitive (by omega)
  have hgZ_irr : Irreducible gZ := by
    refine ⟨fun hu => hhZ_irr.not_isUnit (hu.map (Polynomial.compRingHom (Polynomial.X + 1))),
      fun a b hab => ?_⟩
    have hcomp := congrArg (fun q : Polynomial ℤ => q.comp (Polynomial.X + 1)) hab
    rw [Polynomial.mul_comp] at hcomp
    have hunit_back : ∀ {u : Polynomial ℤ}, IsUnit (u.comp (Polynomial.X + 1)) → IsUnit u := by
      intro u hu
      have h1 : IsUnit ((u.comp (Polynomial.X + 1)).comp (Polynomial.X - 1)) :=
        hu.map (Polynomial.compRingHom (Polynomial.X - 1))
      have hba : (u.comp (Polynomial.X + 1)).comp (Polynomial.X - 1) = u := by
        rw [Polynomial.comp_assoc]
        simp
      rwa [hba] at h1
    exact (hhZ_irr.isUnit_or_isUnit hcomp).imp hunit_back hunit_back
  have hgZ_mon : gZ.Monic := by
    dsimp only [gZ]
    monicity!
  have hmapQ : gZ.map (Int.castRingHom ℚ) =
      Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 := by
    simp [gZ]
  rw [← hmapQ]
  exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
    hgZ_mon.isPrimitive).mp hgZ_irr

/-- Given a root `α` of `X ^ 5 - 2` and a primitive `5`-th root of unity `ζ` generating `L / ℚ`
with `20 ∣ [L : ℚ]`, construct an explicit isomorphism `Gal(L / ℚ) ≃* FrobeniusGroup20` and prove
`[L : ℚ] = 20`. -/
private theorem galEquiv_frobeniusGroup20_of_root_and_zeta {L : Type*} [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L] {α ζ : L}
    (hα5 : α ^ 5 = 2) (hα_ne : α ≠ 0) (hζ_prim : IsPrimitiveRoot ζ 5)
    (hgen_L : Algebra.adjoin ℚ ({α, ζ} : Set L) = ⊤) (h20_dvd : 20 ∣ Module.finrank ℚ L) :
    Nonempty ((L ≃ₐ[ℚ] L) ≃* FrobeniusGroup20) ∧ Module.finrank ℚ L = 20 := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have hζ5 : ζ ^ 5 = 1 := hζ_prim.pow_eq_one
  have hζ_ne1 : ζ ≠ 1 := hζ_prim.ne_one (by decide)
  have hcard20 : Fintype.card FrobeniusGroup20 = 20 := by decide
  -- Express the action of `σ ∈ Gal(L / ℚ)` on `ζ` and `α` via `(scale, shift) ∈ AGL(1, 𝔽_5)`.
  have hζ_act : ∀ σ : L ≃ₐ[ℚ] L, ∃ a : (ZMod 5)ˣ, σ ζ = ζ ^ a.val.val := fun σ => by
    obtain ⟨k, hk_lt, hk⟩ := hζ_prim.eq_pow_of_pow_eq_one (ξ := σ ζ)
      (by rw [← map_pow, hζ5, map_one])
    have hk_ne0 : k ≠ 0 := fun h0 => hζ_ne1 (σ.injective (by rw [← hk, h0, pow_zero, map_one]))
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hkz_ne : (k : ZMod 5) ≠ 0 := fun h0 => by
      have hle := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k 5).mp h0)
      omega
    exact ⟨Units.mk0 (k : ZMod 5) hkz_ne, by
      simp only [Units.val_mk0, ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt, hk]⟩
  have hα_act : ∀ σ : L ≃ₐ[ℚ] L, ∃ b : ZMod 5, σ α = ζ ^ b.val * α := fun σ => by
    obtain ⟨k, hk_lt, hk⟩ := hζ_prim.eq_pow_of_pow_eq_one (ξ := σ α / α)
      (by rw [div_pow, ← map_pow, hα5, map_ofNat, div_self (by norm_num)])
    exact ⟨(k : ZMod 5), by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt, hk, div_mul_cancel₀ _ hα_ne]⟩
  have hζ_pow_mod : ∀ m : ℕ, ζ ^ m = ζ ^ (m % 5) := fun m => by
    conv_lhs => rw [← Nat.div_add_mod m 5, pow_add, pow_mul, hζ5, one_pow, one_mul]
  have hζ_pow_inj : ∀ a b : ZMod 5, ζ ^ a.val = ζ ^ b.val → a = b := fun a b heq =>
    ZMod.val_injective 5 (hζ_prim.injOn_pow
      (Finset.mem_coe.mpr (Finset.mem_range.mpr a.val_lt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr b.val_lt)) heq)
  let ψ : (L ≃ₐ[ℚ] L) →* FrobeniusGroup20 :=
    { toFun := fun σ => ⟨(hζ_act σ).choose, (hα_act σ).choose⟩
      map_one' := by
        apply FrobeniusGroup20.ext
        · apply Units.ext
          apply hζ_pow_inj
          have h1 : ζ = ζ ^ (hζ_act 1).choose.val.val :=
            (AlgEquiv.one_apply ζ).symm.trans (hζ_act 1).choose_spec
          change ζ ^ (hζ_act 1).choose.val.val = ζ ^ (1 : ZMod 5).val
          have hval1 : (1 : ZMod 5).val = 1 := rfl
          rw [← h1, hval1, pow_one]
        · apply hζ_pow_inj
          have h1 : α = ζ ^ (hα_act 1).choose.val * α :=
            (AlgEquiv.one_apply α).symm.trans (hα_act 1).choose_spec
          have h2 : ζ ^ (hα_act 1).choose.val = 1 :=
            mul_right_cancel₀ hα_ne (by simpa only [one_mul] using h1.symm)
          change ζ ^ (hα_act 1).choose.val = ζ ^ (0 : ZMod 5).val
          rw [h2, ZMod.val_zero, pow_zero]
      map_mul' := fun σ τ => by
        have h1 : σ (τ ζ) = ζ ^ (hζ_act (σ * τ)).choose.val.val :=
          (AlgEquiv.mul_apply σ τ ζ).symm.trans (hζ_act (σ * τ)).choose_spec
        have h2 := (hζ_act σ).choose_spec
        have h3 := (hζ_act τ).choose_spec
        have h4 : σ (τ α) = ζ ^ (hα_act (σ * τ)).choose.val * α :=
          (AlgEquiv.mul_apply σ τ α).symm.trans (hα_act (σ * τ)).choose_spec
        have h5 := (hα_act σ).choose_spec
        have h6 := (hα_act τ).choose_spec
        apply FrobeniusGroup20.ext
        · apply Units.ext
          apply hζ_pow_inj
          rw [h3, map_pow, h2, ← pow_mul] at h1
          change ζ ^ (hζ_act (σ * τ)).choose.val.val =
            ζ ^ ((hζ_act σ).choose.val * (hζ_act τ).choose.val).val
          rw [← h1, hζ_pow_mod, ZMod.val_mul]
        · apply hζ_pow_inj
          rw [h6, map_mul, map_pow, h2, h5, ← pow_mul] at h4
          have h4' : ζ ^ (hα_act (σ * τ)).choose.val =
              ζ ^ ((hα_act σ).choose.val + (hζ_act σ).choose.val.val * (hα_act τ).choose.val) := by
            apply mul_right_cancel₀ hα_ne
            rw [← h4, pow_add]
            ring
          change ζ ^ (hα_act (σ * τ)).choose.val =
            ζ ^ ((hα_act σ).choose + (hζ_act σ).choose.val * (hα_act τ).choose).val
          rw [h4', hζ_pow_mod, ZMod.val_add, ZMod.val_mul, Nat.add_mod_mod] }
  -- Injectivity of `ψ` forces `[L : ℚ] ≤ 20`; combined with `20 ∣ [L : ℚ]`, `ψ` is bijective.
  have hψ_inj : Function.Injective ψ := by
    intro σ τ hst
    have hζ_eq : σ ζ = τ ζ := by
      have hsc : (hζ_act σ).choose = (hζ_act τ).choose := congrArg FrobeniusGroup20.scale hst
      rw [(hζ_act σ).choose_spec, (hζ_act τ).choose_spec, hsc]
    have hα_eq : σ α = τ α := by
      have hsh : (hα_act σ).choose = (hα_act τ).choose := congrArg FrobeniusGroup20.shift hst
      rw [(hα_act σ).choose_spec, (hα_act τ).choose_spec, hsh]
    exact AlgEquiv.ext (AlgHom.congr_fun (AlgHom.ext_of_adjoin_eq_top hgen_L
      (φ₁ := σ.toAlgHom) (φ₂ := τ.toAlgHom) fun y hy => by
        rcases hy with rfl | hy2
        · exact hα_eq
        · exact Set.mem_singleton_iff.mp hy2 ▸ hζ_eq))
  have hfin_le20 : Module.finrank ℚ L ≤ 20 := by
    rw [← IsGalois.card_aut_eq_finrank]
    have : Fintype (L ≃ₐ[ℚ] L) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, ← hcard20]
    exact Fintype.card_le_of_injective ψ hψ_inj
  have hfin20 : Module.finrank ℚ L = 20 :=
    le_antisymm hfin_le20 (Nat.le_of_dvd Module.finrank_pos h20_dvd)
  have hcard_eq : Nat.card (L ≃ₐ[ℚ] L) = Nat.card FrobeniusGroup20 := by
    rw [IsGalois.card_aut_eq_finrank, hfin20, Nat.card_eq_fintype_card, hcard20]
  exact ⟨⟨MulEquiv.ofBijective ψ (hψ_inj.bijective_of_nat_card_le hcard_eq.ge)⟩, hfin20⟩

end SolvableQuinticHelpers

/-- **Solvable Non-Abelian Quintic Contrast (`X ^ 5 - 2`):** irreducible of degree `5`, splitting
field of degree `20`, Galois group isomorphic to the non-abelian solvable group `FrobeniusGroup20`
(`card = 20`), and solvable by radicals over `ℚ`. -/
theorem solvableQuinticPoly_solvable_and_f20 : SolvableQuinticF20 := by
  have hdeg5 : solvableQuinticPoly.natDegree = 5 := by
    unfold solvableQuinticPoly
    compute_degree!
  have hirr5 : Irreducible solvableQuinticPoly := irreducible_X_pow_five_sub_two
  have hcard20 : Fintype.card FrobeniusGroup20 = 20 := by decide
  let L := solvableQuinticPoly.SplittingField
  have : IsGalois ℚ L := IsGalois.of_separable_splitting_field hirr5.separable
  have hsplit : (solvableQuinticPoly.map (algebraMap ℚ L)).Splits :=
    Polynomial.SplittingField.splits _
  have hroots_card : (solvableQuinticPoly.map (algebraMap ℚ L)).roots.card = 5 := by
    rw [Polynomial.splits_iff_card_roots.mp hsplit, Polynomial.natDegree_map, hdeg5]
  have hmap_ne : solvableQuinticPoly.map (algebraMap ℚ L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr hirr5.ne_zero
  -- Pick two distinct roots `α, β` of `X^5 - 2` in `L` and set `ζ = β / α` (primitive 5th root).
  have : DecidableEq L := Classical.decEq L
  have hfs_card : (solvableQuinticPoly.map (algebraMap ℚ L)).roots.toFinset.card = 5 := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hirr5.separable.map), hroots_card]
  obtain ⟨α, hα_mem, β, hβ_mem, hαβ_ne⟩ :
      ∃ α ∈ (solvableQuinticPoly.map (algebraMap ℚ L)).roots.toFinset,
      ∃ β ∈ (solvableQuinticPoly.map (algebraMap ℚ L)).roots.toFinset, α ≠ β :=
    Finset.one_lt_card.mp (by omega)
  have hroot5 : ∀ x ∈ (solvableQuinticPoly.map (algebraMap ℚ L)).roots.toFinset, x ^ 5 = 2 :=
    fun x hx => by
      have hr := (Polynomial.mem_roots hmap_ne).mp (Multiset.mem_toFinset.mp hx)
      dsimp only [solvableQuinticPoly] at hr
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat,
        Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_ofNat, sub_eq_zero] at hr
      exact hr
  have hα5 : α ^ 5 = 2 := hroot5 α hα_mem
  have hβ5 : β ^ 5 = 2 := hroot5 β hβ_mem
  have hα_ne : α ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by decide)] at hα5
    exact (by norm_num : (0 : L) ≠ 2) hα5
  set ζ : L := β / α
  have hζ5 : ζ ^ 5 = 1 := by
    dsimp only [ζ]
    rw [div_pow, hβ5, hα5, div_self (by norm_num)]
  have hζ_ne1 : ζ ≠ 1 := fun h1 => hαβ_ne ((div_eq_one_iff_eq hα_ne).mp h1).symm
  have hζ_prim : IsPrimitiveRoot ζ 5 :=
    IsPrimitiveRoot.mk_of_lt ζ (by decide) hζ5 fun k hk1 hk5 hk => by
      have hcop : Nat.Coprime k 5 :=
        ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr fun hd => by
          have hle := Nat.le_of_dvd hk1 hd
          omega).symm
      have hord1 : orderOf ζ = 1 := Nat.dvd_one.mp <|
        hcop ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hk) (orderOf_dvd_of_pow_eq_one hζ5)
      exact hζ_ne1 (orderOf_eq_one_iff.mp hord1)
  have hζ_cyclo : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hζ5 :
      (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = 0)).resolve_left (sub_ne_zero.mpr hζ_ne1)
  -- Show `20 ∣ [L : ℚ]` (via `5` from `α` and `4` from `ζ`) and `L = ℚ(α, ζ)`.
  have h5_dvd : 5 ∣ Module.finrank ℚ L := by
    have hmon5 : solvableQuinticPoly.Monic := by
      unfold solvableQuinticPoly
      monicity!
    rw [← hdeg5, congrArg Polynomial.natDegree (minpoly.eq_of_irreducible_of_monic (A := ℚ)
      (x := α) hirr5 (by simp [solvableQuinticPoly, hα5, map_ofNat]) hmon5)]
    exact minpoly.degree_dvd (IsIntegral.of_finite ℚ α)
  have h4_dvd : 4 ∣ Module.finrank ℚ L := by
    let Φ5 : Polynomial ℚ :=
      Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1
    have hΦ5_deg : Φ5.natDegree = 4 := by
      dsimp only [Φ5]
      compute_degree!
    have hΦ5_mon : Φ5.Monic := by
      dsimp only [Φ5]
      monicity!
    rw [← hΦ5_deg, minpoly.eq_of_irreducible_of_monic (A := ℚ) (x := ζ) (p := Φ5)
      irreducible_cyclo5_rat (by simp [Φ5, hζ_cyclo]) hΦ5_mon]
    exact minpoly.degree_dvd (IsIntegral.of_finite ℚ ζ)
  have hcop45 : Nat.Coprime 4 5 := by decide
  have h20_dvd : 20 ∣ Module.finrank ℚ L := hcop45.mul_dvd_of_dvd_of_dvd h4_dvd h5_dvd
  have hgen_L : Algebra.adjoin ℚ ({α, ζ} : Set L) = ⊤ := by
    rw [eq_top_iff, ← Polynomial.SplittingField.adjoin_rootSet (K := ℚ) (f := solvableQuinticPoly)]
    apply Algebra.adjoin_le
    intro r hr
    have hmap_C : solvableQuinticPoly.map (algebraMap ℚ L) =
        Polynomial.X ^ 5 - Polynomial.C (2 : L) := by
      simp [solvableQuinticPoly, Polynomial.C_ofNat]
    have hprod_L : solvableQuinticPoly.map (algebraMap ℚ L) =
        ∏ k ∈ Finset.range 5, (Polynomial.X - Polynomial.C (ζ ^ k * α)) := by
      rw [hmap_C]
      exact X_pow_sub_C_eq_prod hζ_prim (by decide) hα5
    have hrt : (solvableQuinticPoly.map (algebraMap ℚ L)).eval r = 0 := by
      have h1 := (Polynomial.mem_rootSet_of_ne hirr5.ne_zero).mp hr
      rwa [Polynomial.aeval_def, ← Polynomial.eval_map] at h1
    obtain ⟨k, _, hk⟩ := exists_eq_of_eval_prod_X_sub_C_eq_zero (hprod_L ▸ hrt)
    rw [hk]
    exact mul_mem (pow_mem (Algebra.subset_adjoin (Or.inr rfl)) k)
      (Algebra.subset_adjoin (Or.inl rfl))
  -- Identify `Gal(L / ℚ) ≃* FrobeniusGroup20` and read off non-abelianness and solvability.
  obtain ⟨⟨eF20⟩, hfin20⟩ :=
    galEquiv_frobeniusGroup20_of_root_and_zeta hα5 hα_ne hζ_prim hgen_L h20_dvd
  have hnoncomm : ∃ σ τ : L ≃ₐ[ℚ] L, σ * τ ≠ τ * σ := by
    let g₁ : FrobeniusGroup20 := ⟨⟨2, 3, by decide, by decide⟩, 0⟩
    let g₂ : FrobeniusGroup20 := ⟨1, 1⟩
    refine ⟨eF20.symm g₁, eF20.symm g₂, fun heq => ?_⟩
    have h1 := congrArg eF20 heq
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at h1
    exact absurd h1 (by decide)
  have hsolvGal : Group.IsSolvable (L ≃ₐ[ℚ] L) :=
    Group.isSolvable_of_isSolvable_injective (f := eF20.toMonoidHom) eF20.injective
  have hrad : IsSolvableByRadicals ℚ solvableQuinticPoly :=
    (galois_solvableByRadicals_iff solvableQuinticPoly).mpr hsolvGal
  exact
    { natDegree_eq := hdeg5
      irred := hirr5
      card_f20 := hcard20
      galEquiv := ⟨eF20⟩
      finrank_eq := hfin20
      nonabelian := hnoncomm
      isSolvable_gal := hsolvGal
      isSolvableByRadicals := hrad }

end Cslib.FieldTheory.AbelRuffiniAndGalois
