/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MacWilliams
public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.SelfDual
public import Mathlib.Algebra.Field.Rat
import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.GleasonEngine
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.DoublyEven
import CslibFrontier.Foundations.LinearAlgebra.Matrix.DotProductSpan
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gleason's Theorems for Type I, II, and III Codes and Extremal Witnesses

This module defines the six canonical Gleason invariant-ring generators, proves A. M. Gleason's
theorems (1970/1971) for Type I binary self-dual, Type II doubly-even binary self-dual, and
Type III ternary self-dual linear codes over both `ℤ` and `ℚ`, and constructs explicit extremal
witness codes (`extHamming8` and `tetracode4`) realizing `gleasonPsi8` and `gleasonPsi4`, without
importing `Real`.

## Main definitions

* `Cslib.Code.MacWilliamsGleason.gleasonPsi2`, `Cslib.Code.MacWilliamsGleason.gleasonPhi8`:
  canonical degree-`2` and degree-`8` Type I invariant generators in `ℤ[X, Y]`.
* `Cslib.Code.MacWilliamsGleason.gleasonPsi8`, `Cslib.Code.MacWilliamsGleason.gleasonPhi24`:
  canonical degree-`8` and degree-`24` Type II invariant generators in `ℤ[X, Y]`.
* `Cslib.Code.MacWilliamsGleason.gleasonPsi4`, `Cslib.Code.MacWilliamsGleason.gleasonPhi12`:
  canonical degree-`4` and degree-`12` Type III invariant generators in `ℤ[X, Y]`.
* `Cslib.Code.MacWilliamsGleason.extHamming8`: extended binary Hamming `[8, 4, 4]_2` Type II code.
* `Cslib.Code.MacWilliamsGleason.tetracode4`: ternary `[4, 2, 3]_3` self-dual tetracode.

## Main results

* `Cslib.Code.MacWilliamsGleason.gleason_typeI`: Gleason's theorem for Type I binary self-dual
  codes (`2 ∣ n`, even weights, unique representation in `ℤ[ψ_2, φ_8]` and `ℚ[ψ_2, φ_8]`).
* `Cslib.Code.MacWilliamsGleason.gleason_typeII`: Gleason's theorem for Type II doubly-even binary
  self-dual codes (`8 ∣ n`, unique representation in `ℤ[ψ_8, φ_{24}]` and `ℚ[ψ_8, φ_{24}]`).
* `Cslib.Code.MacWilliamsGleason.gleason_typeIII`: Gleason's theorem for Type III ternary self-dual
  codes (`4 ∣ n`, weights divisible by `3`, unique representation in `ℤ[ψ_4, φ_{12}]` and
  `ℚ[ψ_4, φ_{12}]`).

## Extremal realizations

* `Cslib.Code.MacWilliamsGleason.isTypeII_and_weightEnum_extHamming8`: `extHamming8` is Type II
  with homogeneous weight enumerator `gleasonPsi8`.
* `Cslib.Code.MacWilliamsGleason.isSelfDual_and_weightEnum_tetracode4`: `tetracode4` is self-dual
  with homogeneous weight enumerator `gleasonPsi4`.

## Implementation notes

Each family instantiates the unified engine (`gleason_exists_unified`,
`gleason_aeval_rat_injective`, `gleason_existsUnique_from_exists`) from `GleasonEngine` by
verifying the MacWilliams eigenpolynomial identities of its pair `(ψ, φ)`. For small lengths
(`m < 3`), the low-degree uniqueness clause immediately identifies `homWeightEnum extHamming8`
with `gleasonPsi8` and `homWeightEnum tetracode4` with `gleasonPsi4`.

## References

* A. M. Gleason, *Weight polynomials of self-dual codes and the MacWilliams identities*, Actes
  Congr. Intern. Math. Nice (1970/1971).
* [F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977].
-/

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

assert_not_exists Real

public section

namespace Cslib.Code.MacWilliamsGleason

open Finset

/-- Gleason degree-`2` Type I generator `ψ_2(X, Y) = X^2 + Y^2`. -/
@[expose] noncomputable def gleasonPsi2 : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2

/-- Gleason degree-`8` Type I generator `φ_8(X, Y) = X^2 Y^2 (X^2 - Y^2)^2`. -/
@[expose] noncomputable def gleasonPhi8 : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 *
    (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2) ^ 2

/-- Gleason degree-`8` Type II generator `ψ_8(X, Y) = X^8 + 14 X^4 Y^4 + Y^8`. -/
@[expose] noncomputable def gleasonPsi8 : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ 8 + MvPolynomial.C 14 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 4 +
    MvPolynomial.X 1 ^ 8

/-- Gleason degree-`24` Type II generator `φ_{24}(X, Y) = X^4 Y^4 (X^4 - Y^4)^4`. -/
@[expose] noncomputable def gleasonPhi24 : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 4 *
    (MvPolynomial.X 0 ^ 4 - MvPolynomial.X 1 ^ 4) ^ 4

/-- Gleason degree-`4` Type III generator `ψ_4(X, Y) = X^4 + 8 X Y^3`. -/
@[expose] noncomputable def gleasonPsi4 : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ 4 + MvPolynomial.C 8 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3

/-- Gleason degree-`12` Type III generator `φ_{12}(X, Y) = Y^3 (X^3 - Y^3)^3`. -/
@[expose] noncomputable def gleasonPhi12 : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 1 ^ 3 * (MvPolynomial.X 0 ^ 3 - MvPolynomial.X 1 ^ 3) ^ 3

/-- Extended binary Hamming `[8, 4, 4]_2` code realizing `gleasonPsi8`. -/
@[expose] def extHamming8 : Submodule (ZMod 2) (Fin 8 → ZMod 2) :=
  Submodule.span (ZMod 2)
    (Set.range fun r : Fin 4 => fun c : Fin 8 =>
      if c.val < 4 then (if c.val = r.val then 1 else 0)
      else (if c.val - 4 = r.val then 0 else 1))

/-- Ternary `[4, 2, 3]_3` tetracode realizing `gleasonPsi4`. -/
@[expose] def tetracode4 : Submodule (ZMod 3) (Fin 4 → ZMod 3) :=
  Submodule.span (ZMod 3) ({![1, 0, 1, 1], ![0, 1, 1, 2]} : Set (Fin 4 → ZMod 3))

/-! ### Concrete generator lemmas and Gleason Type I, II, III -/

private theorem deg_one_sub_X_pow {s : ℕ} (i : ℕ) (hi : i > s) :
    (1 - Polynomial.X ^ s : Polynomial ℤ).coeff i = 0 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  split_ifs <;> omega

private theorem coeff_phi_gen_gt {d_φ s : ℕ} (hd : s + s * s ≤ d_φ) (w : ℕ) (hw : w > d_φ) :
    (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s : Polynomial ℤ).coeff w = 0 := by
  refine coeff_mul_gt (N₁ := s) (N₂ := s * s)
    (fun i hi => by
      rw [Polynomial.coeff_X_pow]
      split_ifs <;> omega)
    (coeff_pow_gt (deg_one_sub_X_pow (s := s)) s) w (by omega)

private theorem homog_one_sub_X_pow {s : ℕ} :
    homog s (1 - Polynomial.X ^ s) = MvPolynomial.X 0 ^ s - MvPolynomial.X 1 ^ s := by
  have h1 : (1 : Polynomial ℤ) = Polynomial.X ^ 0 := by simp
  rw [h1, homog_sub, homog_X_pow (Nat.zero_le s), homog_X_pow (le_refl s)]
  simp

private theorem homog_phi_gen {d_φ s : ℕ} (hd : s + s * s ≤ d_φ) :
    homog d_φ (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s) =
      MvPolynomial.X 0 ^ (d_φ - (s + s * s)) * MvPolynomial.X 1 ^ s *
        (MvPolynomial.X 0 ^ s - MvPolynomial.X 1 ^ s) ^ s := by
  have hsplit : d_φ = (d_φ - s * s) + s * s := by omega
  have hxs : ∀ i > d_φ - s * s, (Polynomial.X ^ s : Polynomial ℤ).coeff i = 0 := by
    intro i hi
    rw [Polynomial.coeff_X_pow]
    split_ifs <;> omega
  conv_lhs => rw [hsplit]
  rw [homog_mul hxs (coeff_pow_gt deg_one_sub_X_pow s),
    homog_X_pow (by omega), homog_pow deg_one_sub_X_pow s, homog_one_sub_X_pow]
  have hsub : d_φ - s * s - s = d_φ - (s + s * s) := by omega
  rw [hsub]

private noncomputable def psi2P : Polynomial ℤ := 1 + Polynomial.X ^ 2

private theorem psi2P_deg : ∀ w > 2, psi2P.coeff w = 0 := by
  intro w hw
  change (1 + Polynomial.X ^ 2 : Polynomial ℤ).coeff w = 0
  rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  split_ifs <;> omega

private theorem psi2P_hom : homog 2 psi2P = gleasonPsi2 := by
  have h1 : psi2P = Polynomial.X ^ 0 + Polynomial.X ^ 2 := by
    unfold psi2P
    simp
  rw [h1, homog_add, homog_X_pow (by decide), homog_X_pow (by decide)]
  unfold gleasonPsi2
  simp

private theorem macwPoly_psi2 : Polynomial.C (2 : ℤ) * psi2P = macwPoly 2 2 psi2P := by
  refine macwPoly_of_bivariate 2 2 2 psi2P_deg ?_
  rw [psi2P_hom]
  unfold gleasonPsi2 macwSubst
  simp
  ring

private theorem macwPoly_phi8 :
    Polynomial.C ((2 ^ 4 : ℕ) : ℤ) * (Polynomial.X ^ 2 * (1 - Polynomial.X ^ 2) ^ 2) =
      macwPoly 2 (2 * 4) (Polynomial.X ^ 2 * (1 - Polynomial.X ^ 2) ^ 2) := by
  refine macwPoly_of_bivariate 2 ((2 ^ 4 : ℕ) : ℤ) 8 (coeff_phi_gen_gt (by decide)) ?_
  have hhom : homog (2 * 4) (Polynomial.X ^ 2 * (1 - Polynomial.X ^ 2) ^ 2) = gleasonPhi8 :=
    homog_phi_gen (by decide)
  rw [hhom]
  unfold gleasonPhi8 macwSubst
  simp
  ring

/-- Gleason's theorem for Type I binary self-dual codes (Gleason 1970/1971): `2 ∣ n`, every
codeword has even weight, and `homWeightEnum C` has a unique polynomial expression in
`(gleasonPsi2, gleasonPhi8)` over both `ℤ` and `ℚ`. -/
theorem gleason_typeI {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) [DecidablePred (· ∈ C)]
    (hC : IsSelfDualCode C) :
    2 ∣ n ∧ (∀ c ∈ C, Even (vecHammingWeight c)) ∧
    (∃! P : MvPolynomial (Fin 2) ℤ,
      homWeightEnum C = MvPolynomial.aeval ![gleasonPsi2, gleasonPhi8] P) ∧
    (∃! Q : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.map (Int.castRingHom ℚ) (homWeightEnum C) =
        MvPolynomial.aeval
          ![MvPolynomial.map (Int.castRingHom ℚ) gleasonPsi2,
            MvPolynomial.map (Int.castRingHom ℚ) gleasonPhi8] Q) := by
  set m := Module.finrank (ZMod 2) C
  have hn : 2 * m = n := finrank_selfDual_two_mul C hC
  have heven : ∀ c ∈ C, Even (vecHammingWeight c) :=
    fun c hc => even_weight_of_selfDual_zmod2 C hC hc
  refine ⟨⟨m, hn.symm⟩, heven, ?_⟩
  have hphi8_hom :
      homog (2 * 4) (Polynomial.X ^ 2 * (1 - Polynomial.X ^ 2) ^ 2) = gleasonPhi8 :=
    homog_phi_gen (by decide)
  have hpoly := (selfDual_macwPoly C hC).left
  have hcard2 : (Fintype.card (ZMod 2) : ℤ) = 2 := by decide
  rw [hcard2, ZMod.card 2] at hpoly
  have hex_raw := (gleason_exists_unified 2 2 4 2 2 (by decide) (by decide)
    psi2P psi2P_deg
    (fun w hw => by
      by_cases hw2 : w = 0 ∨ w = 2
      · rcases hw2 with rfl | rfl <;> decide
      · change (1 + Polynomial.X ^ 2 : Polynomial ℤ).coeff w ≠ 0 at hw
        rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow] at hw
        split_ifs at hw <;> omega)
    (by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [psi2P])
    macwPoly_psi2 (by decide) macwPoly_phi8
    (Or.inr ⟨rfl, even_two, dvd_refl 2, by decide⟩)
    m (weightPoly C)
    (fun w hw => coeff_weightPoly_gt C w (by omega))
    (fun w hw => dvd_of_coeff_weightPoly_ne_zero C
      (fun c hc => even_iff_two_dvd.mp (heven c hc)) hw)
    (hn.symm ▸ hpoly)).left
  rw [psi2P_hom, hphi8_hom, hn, ← homWeightEnum_eq_homog] at hex_raw
  refine gleason_existsUnique_from_exists hex_raw
    (gleason_aeval_rat_injective 2 8 2 (by decide) (by decide) gleasonPsi2 gleasonPhi8
      (1 + Polynomial.X ^ 2) ((1 - Polynomial.X ^ 2) ^ 2)
      (by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simp)
      (by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simp)
      ?_ ?_)
  · unfold gleasonPsi2
    simp
    ring
  · unfold gleasonPhi8
    simp
    ring

private noncomputable def psi8P : Polynomial ℤ :=
  1 + Polynomial.C 14 * Polynomial.X ^ 4 + Polynomial.X ^ 8

private theorem psi8P_deg : ∀ w > 8, psi8P.coeff w = 0 := by
  intro w hw
  change (1 + Polynomial.C 14 * Polynomial.X ^ 4 +
      Polynomial.X ^ 8 : Polynomial ℤ).coeff w = 0
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
  split_ifs <;> omega

private theorem psi8P_hom : homog 8 psi8P = gleasonPsi8 := by
  have h1 :
      psi8P = Polynomial.X ^ 0 + Polynomial.C 14 * Polynomial.X ^ 4 + Polynomial.X ^ 8 := by
    unfold psi8P
    simp
  rw [h1, homog_add, homog_add, homog_C_mul, homog_X_pow (by decide), homog_X_pow (by decide),
    homog_X_pow (by decide)]
  unfold gleasonPsi8
  simp
  ring

private theorem macwPoly_psi8 : Polynomial.C (16 : ℤ) * psi8P = macwPoly 2 8 psi8P := by
  refine macwPoly_of_bivariate 2 16 8 psi8P_deg ?_
  rw [psi8P_hom]
  unfold gleasonPsi8 macwSubst
  simp
  ring

private theorem macwPoly_phi24 :
    Polynomial.C ((16 ^ 3 : ℕ) : ℤ) * (Polynomial.X ^ 4 * (1 - Polynomial.X ^ 4) ^ 4) =
      macwPoly 2 (8 * 3) (Polynomial.X ^ 4 * (1 - Polynomial.X ^ 4) ^ 4) := by
  refine macwPoly_of_bivariate 2 ((16 ^ 3 : ℕ) : ℤ) 24 (coeff_phi_gen_gt (by decide)) ?_
  have hhom : homog (8 * 3) (Polynomial.X ^ 4 * (1 - Polynomial.X ^ 4) ^ 4) = gleasonPhi24 :=
    homog_phi_gen (by decide)
  rw [hhom]
  set X := (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)
  set Y := (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)
  have hsubst :
      macwSubst 2 gleasonPhi24 =
        (X + Y) ^ 4 * (X - Y) ^ 4 * ((X + Y) ^ 4 - (X - Y) ^ 4) ^ 4 := by
    simp [gleasonPhi24, macwSubst, X, Y]
  have hc4096 : (MvPolynomial.C ((16 ^ 3 : ℕ) : ℤ) : MvPolynomial (Fin 2) ℤ) = 8 ^ 4 := by
    norm_num
  have hf1 : (X + Y) ^ 4 - (X - Y) ^ 4 = 8 * X * Y * (X ^ 2 + Y ^ 2) := by ring
  have hf2 : (X + Y) * (X - Y) * (X ^ 2 + Y ^ 2) = X ^ 4 - Y ^ 4 := by ring
  rw [hsubst, hc4096, hf1]
  change 8 ^ 4 * (X ^ 4 * Y ^ 4 * (X ^ 4 - Y ^ 4) ^ 4) = _
  calc 8 ^ 4 * (X ^ 4 * Y ^ 4 * (X ^ 4 - Y ^ 4) ^ 4)
      = (8 * X * Y) ^ 4 * ((X + Y) * (X - Y) * (X ^ 2 + Y ^ 2)) ^ 4 := by
        have h8XY : (8 * X * Y) ^ 4 = 8 ^ 4 * (X ^ 4 * Y ^ 4) := by ring
        rw [hf2, h8XY]
        simp only [mul_assoc]
    _ = (X + Y) ^ 4 * (X - Y) ^ 4 * (8 * X * Y * (X ^ 2 + Y ^ 2)) ^ 4 := by
        rw [← mul_pow (X + Y) (X - Y), ← mul_pow, ← mul_pow]
        congr 1
        ring

private theorem typeII_gleason_step (m : ℕ) (C : Submodule (ZMod 2) (Fin (8 * m) → ZMod 2))
    [DecidablePred (· ∈ C)] (hC : IsTypeIICode C) :
    (∃ P : MvPolynomial (Fin 2) ℤ,
      homWeightEnum C = MvPolynomial.aeval ![gleasonPsi8, gleasonPhi24] P) ∧
    (m < 3 → weightPoly C = Polynomial.C ((weightPoly C).coeff 0) * psi8P ^ m) := by
  have hfin : Module.finrank (ZMod 2) C = 4 * m := by
    have := finrank_selfDual_two_mul C hC.left
    omega
  have hphi24_hom : homog (8 * 3) (Polynomial.X ^ 4 * (1 - Polynomial.X ^ 4) ^ 4) =
      gleasonPhi24 := homog_phi_gen (by decide)
  have hpoly := (selfDual_macwPoly C hC.left).left
  have hcard2 : (Fintype.card (ZMod 2) : ℤ) = 2 := by decide
  rw [hcard2, ZMod.card 2, hfin] at hpoly
  have hpow16 : (2 ^ (4 * m) : ℕ) = 16 ^ m := by
    rw [pow_mul]
    norm_num
  rw [hpow16] at hpoly
  have ⟨hex_raw, hsmall⟩ := gleason_exists_unified 2 8 3 4 16 (by decide) (by decide)
    psi8P psi8P_deg
    (fun w hw => by
      by_cases hw4 : w = 0 ∨ w = 4 ∨ w = 8
      · rcases hw4 with rfl | rfl | rfl <;> decide
      · change (1 + Polynomial.C 14 * Polynomial.X ^ 4 + Polynomial.X ^ 8 :
            Polynomial ℤ).coeff w ≠ 0 at hw
        rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_one,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow] at hw
        split_ifs at hw <;> omega)
    (by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [psi8P])
    macwPoly_psi8 (by decide) macwPoly_phi24
    (Or.inr ⟨rfl, ⟨2, rfl⟩, ⟨2, rfl⟩, by decide⟩)
    m (weightPoly C)
    (coeff_weightPoly_gt C)
    (fun _ hw => dvd_of_coeff_weightPoly_ne_zero C hC.right hw)
    hpoly
  rw [psi8P_hom, hphi24_hom, ← homWeightEnum_eq_homog] at hex_raw
  exact ⟨hex_raw, hsmall⟩

/-- Gleason's theorem for Type II doubly-even binary self-dual codes (Gleason 1970/1971):
`8 ∣ n`, and `homWeightEnum C` has a unique polynomial expression in
`(gleasonPsi8, gleasonPhi24)` over both `ℤ` and `ℚ`. -/
theorem gleason_typeII {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) [DecidablePred (· ∈ C)]
    (hC : IsTypeIICode C) :
    8 ∣ n ∧
    (∃! P : MvPolynomial (Fin 2) ℤ,
      homWeightEnum C = MvPolynomial.aeval ![gleasonPsi8, gleasonPhi24] P) ∧
    (∃! Q : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.map (Int.castRingHom ℚ) (homWeightEnum C) =
        MvPolynomial.aeval
          ![MvPolynomial.map (Int.castRingHom ℚ) gleasonPsi8,
            MvPolynomial.map (Int.castRingHom ℚ) gleasonPhi24] Q) := by
  have h8 : 8 ∣ n := eight_dvd_of_typeII C hC
  refine ⟨h8, ?_⟩
  rcases h8 with ⟨m, rfl⟩
  have hex_raw := (typeII_gleason_step m C hC).left
  refine gleason_existsUnique_from_exists hex_raw
    (gleason_aeval_rat_injective 8 24 4 (by decide) (by decide) gleasonPsi8 gleasonPhi24
      (1 + Polynomial.C 14 * Polynomial.X ^ 4 + Polynomial.X ^ 8)
      ((1 - Polynomial.X ^ 4) ^ 4)
      (by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simp)
      (by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simp)
      ?_ ?_)
  · unfold gleasonPsi8
    simp [Polynomial.C_ofNat]
    ring
  · unfold gleasonPhi24
    simp
    ring

private noncomputable def psi4P : Polynomial ℤ :=
  1 + Polynomial.C 8 * Polynomial.X ^ 3

private theorem psi4P_deg : ∀ w > 4, psi4P.coeff w = 0 := by
  intro w hw
  change (1 + Polynomial.C 8 * Polynomial.X ^ 3 : Polynomial ℤ).coeff w = 0
  rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs <;> omega

private theorem psi4P_hom : homog 4 psi4P = gleasonPsi4 := by
  have h1 : psi4P = Polynomial.X ^ 0 + Polynomial.C 8 * Polynomial.X ^ 3 := by
    unfold psi4P
    simp
  rw [h1, homog_add, homog_C_mul, homog_X_pow (by decide), homog_X_pow (by decide)]
  unfold gleasonPsi4
  simp
  ring

private theorem macwPoly_psi4 : Polynomial.C (9 : ℤ) * psi4P = macwPoly 3 4 psi4P := by
  refine macwPoly_of_bivariate 3 9 4 psi4P_deg ?_
  rw [psi4P_hom]
  unfold gleasonPsi4 macwSubst
  simp
  ring

private theorem phi12_hom :
    homog (4 * 3) (Polynomial.X ^ 3 * (1 - Polynomial.X ^ 3) ^ 3) = gleasonPhi12 := by
  rw [homog_phi_gen (by decide)]
  unfold gleasonPhi12
  simp

private theorem macwPoly_phi12 :
    Polynomial.C ((9 ^ 3 : ℕ) : ℤ) * (Polynomial.X ^ 3 * (1 - Polynomial.X ^ 3) ^ 3) =
      macwPoly 3 (4 * 3) (Polynomial.X ^ 3 * (1 - Polynomial.X ^ 3) ^ 3) := by
  refine macwPoly_of_bivariate 3 ((9 ^ 3 : ℕ) : ℤ) 12 (coeff_phi_gen_gt (by decide)) ?_
  rw [phi12_hom]
  set X := (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)
  set Y := (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)
  have hsubst :
      macwSubst 3 gleasonPhi12 = (X - Y) ^ 3 * ((X + 2 * Y) ^ 3 - (X - Y) ^ 3) ^ 3 := by
    simp [gleasonPhi12, macwSubst, X, Y]
  have hc729 : (MvPolynomial.C ((9 ^ 3 : ℕ) : ℤ) : MvPolynomial (Fin 2) ℤ) = 9 ^ 3 := by norm_num
  have hf1 : (X + 2 * Y) ^ 3 - (X - Y) ^ 3 = 9 * Y * (X ^ 2 + X * Y + Y ^ 2) := by ring
  have hf2 : (X - Y) * (X ^ 2 + X * Y + Y ^ 2) = X ^ 3 - Y ^ 3 := by ring
  rw [hsubst, hc729, hf1]
  change 9 ^ 3 * (Y ^ 3 * (X ^ 3 - Y ^ 3) ^ 3) = _
  calc 9 ^ 3 * (Y ^ 3 * (X ^ 3 - Y ^ 3) ^ 3)
      = (9 * Y) ^ 3 * ((X - Y) * (X ^ 2 + X * Y + Y ^ 2)) ^ 3 := by
        rw [hf2, mul_pow, ← mul_assoc]
    _ = (X - Y) ^ 3 * (9 * Y * (X ^ 2 + X * Y + Y ^ 2)) ^ 3 := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        ring

private theorem typeIII_gleason_step (m : ℕ) (C : Submodule (ZMod 3) (Fin (4 * m) → ZMod 3))
    [DecidablePred (· ∈ C)] (hC : IsSelfDualCode C) :
    (∃ P : MvPolynomial (Fin 2) ℤ,
      homWeightEnum C = MvPolynomial.aeval ![gleasonPsi4, gleasonPhi12] P) ∧
    (m < 3 → weightPoly C = Polynomial.C ((weightPoly C).coeff 0) * psi4P ^ m) := by
  have hdiv3 : ∀ c ∈ C, 3 ∣ vecHammingWeight c :=
    fun c hc => three_dvd_weight_of_selfDual_zmod3 C hC hc
  have h2k : 2 * Module.finrank (ZMod 3) C = 4 * m := finrank_selfDual_two_mul C hC
  have hfin : Module.finrank (ZMod 3) C = 2 * m := by omega
  have hpoly := (selfDual_macwPoly C hC).left
  have hcard3 : (Fintype.card (ZMod 3) : ℤ) = 3 := by decide
  rw [hcard3, ZMod.card 3, hfin] at hpoly
  have hpow9 : (3 ^ (2 * m) : ℕ) = 9 ^ m := by
    rw [pow_mul]
    norm_num
  rw [hpow9] at hpoly
  have ⟨hex_raw, hsmall⟩ := gleason_exists_unified 3 4 3 3 9 (by decide) (by decide)
    psi4P psi4P_deg
    (fun w hw => by
      by_cases hw3 : w = 0 ∨ w = 3
      · rcases hw3 with rfl | rfl <;> decide
      · change (1 + Polynomial.C 8 * Polynomial.X ^ 3 : Polynomial ℤ).coeff w ≠ 0 at hw
        rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow] at hw
        split_ifs at hw <;> omega)
    (by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [psi4P])
    macwPoly_psi4 (by decide) macwPoly_phi12
    (Or.inl rfl)
    m (weightPoly C)
    (coeff_weightPoly_gt C)
    (fun _ hw => dvd_of_coeff_weightPoly_ne_zero C hdiv3 hw)
    hpoly
  rw [psi4P_hom, phi12_hom, ← homWeightEnum_eq_homog] at hex_raw
  exact ⟨hex_raw, hsmall⟩

/-- Gleason's theorem for Type III ternary self-dual codes (Gleason 1970/1971): `4 ∣ n`, every
codeword weight is divisible by `3`, and `homWeightEnum C` has a unique polynomial expression in
`(gleasonPsi4, gleasonPhi12)` over both `ℤ` and `ℚ`. -/
theorem gleason_typeIII {n : ℕ} (C : Submodule (ZMod 3) (Fin n → ZMod 3)) [DecidablePred (· ∈ C)]
    (hC : IsSelfDualCode C) :
    4 ∣ n ∧ (∀ c ∈ C, 3 ∣ vecHammingWeight c) ∧
    (∃! P : MvPolynomial (Fin 2) ℤ,
      homWeightEnum C = MvPolynomial.aeval ![gleasonPsi4, gleasonPhi12] P) ∧
    (∃! Q : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.map (Int.castRingHom ℚ) (homWeightEnum C) =
        MvPolynomial.aeval
          ![MvPolynomial.map (Int.castRingHom ℚ) gleasonPsi4,
            MvPolynomial.map (Int.castRingHom ℚ) gleasonPhi12] Q) := by
  have h4 : 4 ∣ n := four_dvd_of_typeIII C hC
  have hdiv3 : ∀ c ∈ C, 3 ∣ vecHammingWeight c :=
    fun c hc => three_dvd_weight_of_selfDual_zmod3 C hC hc
  refine ⟨h4, hdiv3, ?_⟩
  rcases h4 with ⟨m, rfl⟩
  have hex_raw := (typeIII_gleason_step m C hC).left
  refine gleason_existsUnique_from_exists hex_raw
    (gleason_aeval_rat_injective 4 12 3 (by decide) (by decide) gleasonPsi4 gleasonPhi12
      (1 + Polynomial.C 8 * Polynomial.X ^ 3) ((1 - Polynomial.X ^ 3) ^ 3)
      (by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simp)
      (by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simp)
      ?_ ?_)
  · unfold gleasonPsi4
    simp [Polynomial.C_ofNat]
    ring
  · unfold gleasonPhi12
    simp
    ring

/-! ### Extremal witnesses: `extHamming8` and `tetracode4` -/

section WitnessHelpers

variable {F : Type*} {n k : ℕ}

private theorem span_le_orthoDualCode [CommRing F]
    (S : Set (Fin n → F)) (hS : ∀ u ∈ S, ∀ v ∈ S, dotProduct u v = 0) :
    Submodule.span F S ≤ orthoDualCode (Submodule.span F S) :=
  fun _ hy _ hc => ForMathlib.dotProduct_eq_zero_of_mem_span hS hc hy

private theorem finrank_ge_of_surjective [Field F]
    (C : Submodule F (Fin n → F)) (f : C →ₗ[F] (Fin k → F))
    (hf : Function.Surjective f) :
    k ≤ Module.finrank F C := by
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hf
  have hle := LinearMap.finrank_range_le f
  rw [hrange, finrank_top, Module.finrank_fin_fun] at hle
  exact hle

private theorem isSelfDual_of_le_and_finrank_ge [Field F]
    (hn : 2 * k = n) (C : Submodule F (Fin n → F))
    (hle : C ≤ orthoDualCode C) (hk : k ≤ Module.finrank F C) :
    IsSelfDualCode C := by
  have hmono : Module.finrank F C ≤ Module.finrank F (orthoDualCode C) :=
    Submodule.finrank_mono hle
  have hsum := (finrank_add_finrank_orthoDualCode_and_bidual C).left
  have heq : Module.finrank F C = Module.finrank F (orthoDualCode C) := by omega
  exact (Submodule.eq_of_le_of_finrank_eq hle heq).symm

private theorem homWeightEnum_eq_of_weightPoly_eq_psi [CommRing F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    {ψ : Polynomial ℤ} {G : MvPolynomial (Fin 2) ℤ}
    (hwp : weightPoly C = Polynomial.C ((weightPoly C).coeff 0) * ψ ^ 1)
    (hhom : homog n ψ = G) :
    homWeightEnum C = G := by
  rw [coeff_weightPoly_le C (Nat.zero_le n), weightCount_zero, Nat.cast_one, map_one,
    one_mul, pow_one] at hwp
  rw [homWeightEnum_eq_homog, hwp, hhom]

end WitnessHelpers

private def extHamming8Gen (r : Fin 4) : Fin 8 → ZMod 2 :=
  fun c =>
    if c.val < 4 then (if c.val = r.val then 1 else 0)
    else (if c.val - 4 = r.val then 0 else 1)

/-- `extHamming8` is a Type II code with homogeneous weight enumerator `gleasonPsi8`. -/
theorem isTypeII_and_weightEnum_extHamming8 [DecidablePred (· ∈ extHamming8)] :
    IsTypeIICode extHamming8 ∧ homWeightEnum extHamming8 = gleasonPsi8 := by
  have horth_gen : ∀ r₁ r₂ : Fin 4, dotProduct (extHamming8Gen r₁) (extHamming8Gen r₂) = 0 := by
    decide
  have hwt4_gen : ∀ r : Fin 4, 4 ∣ vecHammingWeight (extHamming8Gen r) := by decide
  have horth : ∀ u ∈ Set.range extHamming8Gen, ∀ v ∈ Set.range extHamming8Gen,
      dotProduct u v = 0 :=
    Set.forall_mem_range.2 fun r₁ => Set.forall_mem_range.2 (horth_gen r₁)
  have hle : extHamming8 ≤ orthoDualCode extHamming8 := span_le_orthoDualCode _ horth
  have hwt4 : ∀ c ∈ extHamming8, 4 ∣ vecHammingWeight c := fun c hc =>
    TietavainenGolay.four_dvd_codeWordWeight_of_mem_span horth
      (Set.forall_mem_range.2 hwt4_gen) hc
  let proj4 : extHamming8 →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := fun x i => x.val ⟨i.val, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective proj4 := by
    intro v
    let x : Fin 8 → ZMod 2 := ∑ r : Fin 4, v r • extHamming8Gen r
    have hx : x ∈ extHamming8 :=
      Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    refine ⟨⟨x, hx⟩, ?_⟩
    ext i
    change (∑ r : Fin 4, v r • extHamming8Gen r) ⟨i.val, by omega⟩ = v i
    rw [Finset.sum_apply, sum_eq_single i]
    · simp [extHamming8Gen, i.isLt]
    · intro r _ hri
      have hne : i.val ≠ r.val := fun h => hri (Fin.ext h.symm)
      simp [extHamming8Gen, i.isLt, hne]
    · intro hnot
      exact absurd (mem_univ i) hnot
  have hself : IsSelfDualCode extHamming8 :=
    isSelfDual_of_le_and_finrank_ge (by decide) extHamming8 hle
      (finrank_ge_of_surjective extHamming8 proj4 hsurj)
  have hII : IsTypeIICode extHamming8 := ⟨hself, hwt4⟩
  exact ⟨hII, homWeightEnum_eq_of_weightPoly_eq_psi extHamming8
    ((typeII_gleason_step 1 extHamming8 hII).right (by decide)) psi8P_hom⟩

/-- `tetracode4` is a self-dual ternary code with homogeneous weight enumerator `gleasonPsi4`. -/
theorem isSelfDual_and_weightEnum_tetracode4 [DecidablePred (· ∈ tetracode4)] :
    IsSelfDualCode tetracode4 ∧ homWeightEnum tetracode4 = gleasonPsi4 := by
  have hle : tetracode4 ≤ orthoDualCode tetracode4 := by
    refine span_le_orthoDualCode _ ?_
    rintro u (rfl | rfl) v (rfl | rfl) <;> decide
  let proj2 : tetracode4 →ₗ[ZMod 3] (Fin 2 → ZMod 3) :=
    { toFun := fun x i => x.val ⟨i.val, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective proj2 := by
    intro v
    let g₀ : Fin 4 → ZMod 3 := ![1, 0, 1, 1]
    let g₁ : Fin 4 → ZMod 3 := ![0, 1, 1, 2]
    let x : Fin 4 → ZMod 3 := v 0 • g₀ + v 1 • g₁
    have hx : x ∈ tetracode4 :=
      Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
    refine ⟨⟨x, hx⟩, ?_⟩
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · change (v 0 • g₀ + v 1 • g₁) 0 = v 0
      simp [g₀, g₁]
    · change (v 0 • g₀ + v 1 • g₁) 1 = v 1
      simp [g₀, g₁]
  have hself : IsSelfDualCode tetracode4 :=
    isSelfDual_of_le_and_finrank_ge (by decide) tetracode4 hle
      (finrank_ge_of_surjective tetracode4 proj2 hsurj)
  exact ⟨hself, homWeightEnum_eq_of_weightPoly_eq_psi tetracode4
    ((typeIII_gleason_step 1 tetracode4 hself).right (by decide)) psi4P_hom⟩

end Cslib.Code.MacWilliamsGleason
