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

private noncomputable def quadPsi (s : ℕ) (a b : ℤ) : Polynomial ℤ :=
  1 + Polynomial.C a * Polynomial.X ^ s + Polynomial.C b * Polynomial.X ^ (2 * s)

private theorem quadPsi_deg {d₀ s : ℕ} {a b : ℤ} (hs : s ≤ d₀) (hb : b = 0 ∨ 2 * s ≤ d₀)
    (w : ℕ) (hw : w > d₀) : (quadPsi s a b).coeff w = 0 := by
  rcases hb with rfl | h2s
  · simp [quadPsi, Polynomial.coeff_one, Polynomial.coeff_X_pow, show w ≠ 0 by omega,
      show w ≠ s by omega]
  · simp [quadPsi, Polynomial.coeff_one, Polynomial.coeff_X_pow, show w ≠ 0 by omega,
      show w ≠ s by omega, show w ≠ 2 * s by omega]

private theorem quadPsi_supp {s : ℕ} {a b : ℤ} (w : ℕ) (hw : (quadPsi s a b).coeff w ≠ 0) :
    s ∣ w := by
  simp only [quadPsi, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow] at hw
  split_ifs at hw <;> first | exact ⟨0, by omega⟩ | exact ⟨1, by omega⟩ | exact ⟨2, by omega⟩

private theorem quadPsi_coeff_zero {s : ℕ} (hs : 1 ≤ s) (a b : ℤ) :
    (quadPsi s a b).coeff 0 = 1 := by
  simp [quadPsi, Polynomial.coeff_X_pow, show (0 : ℕ) ≠ s by omega,
    show (0 : ℕ) ≠ 2 * s by omega]

private theorem homog_quadPsi {d₀ s : ℕ} {a b : ℤ} (hs : s ≤ d₀) (hb : b = 0 ∨ 2 * s ≤ d₀) :
    homog d₀ (quadPsi s a b) =
      MvPolynomial.X 0 ^ d₀ +
        MvPolynomial.C a * MvPolynomial.X 0 ^ (d₀ - s) * MvPolynomial.X 1 ^ s +
        MvPolynomial.C b * MvPolynomial.X 0 ^ (d₀ - 2 * s) * MvPolynomial.X 1 ^ (2 * s) := by
  rw [quadPsi, homog_add, homog_add, homog_C_mul, homog_C_mul,
    show (1 : Polynomial ℤ) = Polynomial.X ^ 0 by simp, homog_X_pow (Nat.zero_le _),
    homog_X_pow hs]
  rcases hb with rfl | h2s
  · simp [homog, mul_assoc]
  · rw [homog_X_pow h2s]
    simp [mul_assoc]

private theorem deg_one_sub_X_pow {s : ℕ} (i : ℕ) (hi : i > s) :
    (1 - Polynomial.X ^ s : Polynomial ℤ).coeff i = 0 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow]
  split_ifs <;> omega

private theorem coeff_phi_gen_gt {d_φ s : ℕ} (hd : s + s * s ≤ d_φ) (w : ℕ) (hw : w > d_φ) :
    (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s : Polynomial ℤ).coeff w = 0 :=
  coeff_mul_gt (N₁ := s) (N₂ := s * s)
    (fun i hi => by
      rw [Polynomial.coeff_X_pow]
      split_ifs <;> omega)
    (coeff_pow_gt (deg_one_sub_X_pow (s := s)) s) w (by omega)

private theorem homog_phi_gen {d_φ s : ℕ} (hd : s + s * s ≤ d_φ) :
    homog d_φ (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s) =
      MvPolynomial.X 0 ^ (d_φ - (s + s * s)) * MvPolynomial.X 1 ^ s *
        (MvPolynomial.X 0 ^ s - MvPolynomial.X 1 ^ s) ^ s := by
  have h1m : homog s (1 - Polynomial.X ^ s) = MvPolynomial.X 0 ^ s - MvPolynomial.X 1 ^ s := by
    rw [show (1 : Polynomial ℤ) = Polynomial.X ^ 0 by simp, homog_sub, homog_X_pow (Nat.zero_le s),
      homog_X_pow (le_refl s)]
    simp
  have hxs : ∀ i > d_φ - s * s, (Polynomial.X ^ s : Polynomial ℤ).coeff i = 0 := fun i hi => by
    rw [Polynomial.coeff_X_pow]
    split_ifs <;> omega
  conv_lhs => rw [show d_φ = (d_φ - s * s) + s * s by omega]
  rw [homog_mul hxs (coeff_pow_gt deg_one_sub_X_pow s), homog_X_pow (by omega),
    homog_pow deg_one_sub_X_pow s, h1m, show d_φ - s * s - s = d_φ - (s + s * s) by omega]

private theorem evST_homog {N : ℕ} {p : Polynomial ℤ} (hp : ∀ w > N, p.coeff w = 0) :
    MvPolynomial.aeval (R := ℚ)
        (![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X] :
          Fin 2 → Polynomial (Polynomial ℚ))
        (MvPolynomial.map (Int.castRingHom ℚ) (homog N p)) =
      Polynomial.C (p.map (Int.castRingHom ℚ)) * Polynomial.X ^ N := by
  have hsum : (∑ w ∈ range (N + 1), Polynomial.C (p.coeff w : ℚ) * Polynomial.X ^ w) =
      p.map (Int.castRingHom ℚ) := by
    ext k
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range, Nat.lt_succ_iff, Polynomial.coeff_map,
      eq_intCast]
    split_ifs with hk
    · rfl
    · simp [hp k (by omega)]
  rw [← hsum, map_sum, sum_mul, homog, map_sum, map_sum]
  refine sum_congr rfl fun w hw => ?_
  have hw' : w ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hw)
  conv_rhs => rw [← Nat.sub_add_cancel hw']
  simp [mul_pow, pow_add]
  ring

private theorem gleason_selfDual_all {q d₀ r_step s eig m : ℕ} [Fact (Nat.Prime q)]
    (hd₀ : 1 ≤ d₀) (hd₀_even : 2 ∣ d₀) (hs : 1 ≤ s) (heig : 1 ≤ eig) (hs_le : s ≤ d₀)
    (heig_pow : q ^ (d₀ / 2) = eig) {a b : ℤ} (hb : b = 0 ∨ 2 * s ≤ d₀)
    {C : Submodule (ZMod q) (Fin (d₀ * m) → ZMod q)} [DecidablePred (· ∈ C)]
    (hC : IsSelfDualCode C) (hwt : ∀ c ∈ C, s ∣ vecHammingWeight c)
    {ψ_mv φ_mv : MvPolynomial (Fin 2) ℤ}
    (hψ_hom : homog d₀ (quadPsi s a b) = ψ_mv)
    (hψ_macw : MvPolynomial.C (eig : ℤ) * ψ_mv = macwSubst q ψ_mv)
    (hφ_deg : s + s * s ≤ d₀ * r_step)
    (hφ_hom : homog (d₀ * r_step) (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s) = φ_mv)
    (hφ_macw : MvPolynomial.C ((eig ^ r_step : ℕ) : ℤ) * φ_mv = macwSubst q φ_mv)
    (h_gap : d₀ * r_step = s + s * s ∨
      ((q : ℤ) = 2 ∧ Even s ∧ s ∣ d₀ ∧ d₀ * r_step ≤ s + s * s + s)) :
    (∃! P : MvPolynomial (Fin 2) ℤ, homWeightEnum C = MvPolynomial.aeval ![ψ_mv, φ_mv] P) ∧
    (∃! Q : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.map (Int.castRingHom ℚ) (homWeightEnum C) =
        MvPolynomial.aeval
          ![MvPolynomial.map (Int.castRingHom ℚ) ψ_mv,
            MvPolynomial.map (Int.castRingHom ℚ) φ_mv] Q) ∧
    (m < r_step → homWeightEnum C = ψ_mv ^ m) := by
  have hfin : Module.finrank (ZMod q) C = (d₀ / 2) * m := by
    have h2 := finrank_selfDual_two_mul C hC
    rcases hd₀_even with ⟨k, rfl⟩
    rw [Nat.mul_div_right k (by decide : 0 < 2)]
    exact Nat.mul_left_cancel (by decide : 0 < 2) (h2.trans (mul_assoc 2 k m))
  have hpoly := (selfDual_macwPoly C hC).1
  rw [ZMod.card q, hfin, pow_mul, heig_pow] at hpoly
  have hψ_deg : ∀ w > d₀, (quadPsi s a b).coeff w = 0 := quadPsi_deg hs_le hb
  have hφ_deg_gt := coeff_phi_gen_gt hφ_deg
  have ⟨hex_raw, hsmall⟩ := gleason_exists_unified q d₀ r_step s eig hs heig (quadPsi s a b)
    hψ_deg quadPsi_supp (quadPsi_coeff_zero hs a b)
    (macwPoly_of_bivariate q eig d₀ hψ_deg (hψ_hom.symm ▸ hψ_macw))
    hφ_deg (macwPoly_of_bivariate q ((eig ^ r_step : ℕ) : ℤ) (d₀ * r_step) hφ_deg_gt
      (hφ_hom.symm ▸ hφ_macw))
    h_gap m (weightPoly C) (coeff_weightPoly_gt C)
    (fun _ hw => dvd_of_coeff_weightPoly_ne_zero C hwt hw) hpoly
  rw [hψ_hom, hφ_hom, ← homWeightEnum_eq_homog] at hex_raw
  have hinj := gleason_aeval_rat_injective d₀ (d₀ * r_step) s hd₀ hs ψ_mv φ_mv
    ((quadPsi s a b).map (Int.castRingHom ℚ)) ((1 - Polynomial.X ^ s) ^ s)
    (by simp [Polynomial.coeff_map, quadPsi_coeff_zero hs])
    (by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [zero_pow (by omega : s ≠ 0)])
    (hψ_hom ▸ evST_homog hψ_deg)
    (by
      rw [← hφ_hom, evST_homog hφ_deg_gt]
      simp)
  have ⟨huZ, huQ⟩ := gleason_existsUnique_from_exists hex_raw hinj
  refine ⟨huZ, huQ, fun hlt => ?_⟩
  rw [homWeightEnum_eq_homog, hsmall hlt, coeff_weightPoly_le C (Nat.zero_le _),
    weightCount_zero, Nat.cast_one, map_one, one_mul, homog_pow hψ_deg m, hψ_hom]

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
  have h2 : 2 ∣ n := ⟨_, (finrank_selfDual_two_mul C hC).symm⟩
  have heven : ∀ c ∈ C, Even (vecHammingWeight c) := fun c hc =>
    even_weight_of_selfDual_zmod2 C hC hc
  refine ⟨h2, heven, ?_⟩
  rcases h2 with ⟨m, rfl⟩
  have hres := gleason_selfDual_all (q := 2) (d₀ := 2) (r_step := 4) (s := 2) (eig := 2)
    (a := 1) (b := 0) (ψ_mv := gleasonPsi2) (φ_mv := gleasonPhi8)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl rfl) hC (fun c hc => even_iff_two_dvd.mp (heven c hc))
    (by
      rw [homog_quadPsi (by decide) (Or.inl rfl)]
      simp [gleasonPsi2])
    (by
      simp [gleasonPsi2, macwSubst]
      ring)
    (by decide) (homog_phi_gen (by decide))
    (by
      simp [gleasonPhi8, macwSubst]
      ring)
    (Or.inr ⟨rfl, even_two, dvd_refl 2, by decide⟩)
  exact ⟨hres.1, hres.2.1⟩

private theorem typeII_gleason_all (m : ℕ) (C : Submodule (ZMod 2) (Fin (8 * m) → ZMod 2))
    [DecidablePred (· ∈ C)] (hC : IsTypeIICode C) :
    (∃! P : MvPolynomial (Fin 2) ℤ,
      homWeightEnum C = MvPolynomial.aeval ![gleasonPsi8, gleasonPhi24] P) ∧
    (∃! Q : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.map (Int.castRingHom ℚ) (homWeightEnum C) =
        MvPolynomial.aeval
          ![MvPolynomial.map (Int.castRingHom ℚ) gleasonPsi8,
            MvPolynomial.map (Int.castRingHom ℚ) gleasonPhi24] Q) ∧
    (m < 3 → homWeightEnum C = gleasonPsi8 ^ m) := by
  refine gleason_selfDual_all (q := 2) (d₀ := 8) (r_step := 3) (s := 4) (eig := 16)
    (a := 14) (b := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inr (by decide)) hC.1 hC.2
    (by
      rw [homog_quadPsi (by decide) (Or.inr (by decide))]
      simp [gleasonPsi8])
    (by
      simp [gleasonPsi8, macwSubst]
      ring)
    (by decide) (homog_phi_gen (by decide)) ?_
    (Or.inr ⟨rfl, ⟨2, rfl⟩, ⟨2, rfl⟩, by decide⟩)
  set X := (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)
  set Y := (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)
  have hsubst : macwSubst 2 gleasonPhi24 =
      (X + Y) ^ 4 * (X - Y) ^ 4 * ((X + Y) ^ 4 - (X - Y) ^ 4) ^ 4 := by
    simp [gleasonPhi24, macwSubst, X, Y]
  rw [Nat.cast_ofNat, hsubst, show (X + Y) ^ 4 - (X - Y) ^ 4 = 8 * X * Y * (X ^ 2 + Y ^ 2) by ring,
    show (MvPolynomial.C ((16 ^ 3 : ℕ) : ℤ) : MvPolynomial (Fin 2) ℤ) = 8 ^ 4 by norm_num]
  change 8 ^ 4 * (X ^ 4 * Y ^ 4 * (X ^ 4 - Y ^ 4) ^ 4) = _
  simp only [← mul_pow]
  congr 1
  ring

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
  have hres := typeII_gleason_all m C hC
  exact ⟨hres.1, hres.2.1⟩

private theorem typeIII_gleason_all (m : ℕ) (C : Submodule (ZMod 3) (Fin (4 * m) → ZMod 3))
    [DecidablePred (· ∈ C)] (hC : IsSelfDualCode C) :
    (∃! P : MvPolynomial (Fin 2) ℤ,
      homWeightEnum C = MvPolynomial.aeval ![gleasonPsi4, gleasonPhi12] P) ∧
    (∃! Q : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.map (Int.castRingHom ℚ) (homWeightEnum C) =
        MvPolynomial.aeval
          ![MvPolynomial.map (Int.castRingHom ℚ) gleasonPsi4,
            MvPolynomial.map (Int.castRingHom ℚ) gleasonPhi12] Q) ∧
    (m < 3 → homWeightEnum C = gleasonPsi4 ^ m) := by
  refine gleason_selfDual_all (q := 3) (d₀ := 4) (r_step := 3) (s := 3) (eig := 9)
    (a := 8) (b := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl rfl) hC (fun c hc => three_dvd_weight_of_selfDual_zmod3 C hC hc)
    (by
      rw [homog_quadPsi (by decide) (Or.inl rfl)]
      simp [gleasonPsi4])
    (by
      simp [gleasonPsi4, macwSubst]
      ring)
    (by decide)
    (by
      rw [homog_phi_gen (by decide)]
      simp [gleasonPhi12])
    ?_ (Or.inl rfl)
  set X := (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)
  set Y := (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)
  have hsubst : macwSubst 3 gleasonPhi12 =
      (X - Y) ^ 3 * ((X + 2 * Y) ^ 3 - (X - Y) ^ 3) ^ 3 := by
    simp [gleasonPhi12, macwSubst, X, Y]
  rw [Nat.cast_ofNat, hsubst,
    show (X + 2 * Y) ^ 3 - (X - Y) ^ 3 = 9 * Y * (X ^ 2 + X * Y + Y ^ 2) by ring,
    show (MvPolynomial.C ((9 ^ 3 : ℕ) : ℤ) : MvPolynomial (Fin 2) ℤ) = 9 ^ 3 by norm_num]
  change 9 ^ 3 * (Y ^ 3 * (X ^ 3 - Y ^ 3) ^ 3) = _
  simp only [← mul_pow]
  congr 1
  ring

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
  refine ⟨h4, fun c hc => three_dvd_weight_of_selfDual_zmod3 C hC hc, ?_⟩
  rcases h4 with ⟨m, rfl⟩
  have hres := typeIII_gleason_all m C hC
  exact ⟨hres.1, hres.2.1⟩

/-! ### Extremal witnesses: `extHamming8` and `tetracode4` -/

section WitnessHelpers

variable {F : Type*} {n k : ℕ}

private theorem isSelfDual_of_span_and_sys [Field F] (hn : 2 * k = n)
    (S : Set (Fin n → F)) (hS : ∀ u ∈ S, ∀ v ∈ S, dotProduct u v = 0)
    (hsys : ∀ v : Fin k → F, ∃ x ∈ Submodule.span F S, ∀ i : Fin k, x ⟨i.val, by omega⟩ = v i) :
    IsSelfDualCode (Submodule.span F S) := by
  have hle : Submodule.span F S ≤ orthoDualCode (Submodule.span F S) := fun _ hy _ hc =>
    ForMathlib.dotProduct_eq_zero_of_mem_span hS hc hy
  let proj : Submodule.span F S →ₗ[F] (Fin k → F) :=
    { toFun := fun x i => x.val ⟨i.val, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hk : k ≤ Module.finrank F (Submodule.span F S) := by
    have hle' := LinearMap.finrank_range_le proj
    rw [LinearMap.range_eq_top.mpr fun v =>
      let ⟨x, hx, hxv⟩ := hsys v
      ⟨⟨x, hx⟩, funext hxv⟩, finrank_top, Module.finrank_fin_fun] at hle'
    exact hle'
  have hmono := Submodule.finrank_mono hle
  have hsum := (finrank_add_finrank_orthoDualCode_and_bidual (Submodule.span F S)).1
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

end WitnessHelpers

private def extHamming8Gen (r : Fin 4) : Fin 8 → ZMod 2 :=
  fun c =>
    if c.val < 4 then (if c.val = r.val then 1 else 0)
    else (if c.val - 4 = r.val then 0 else 1)

/-- `extHamming8` is a Type II code with homogeneous weight enumerator `gleasonPsi8`. -/
theorem isTypeII_and_weightEnum_extHamming8 [DecidablePred (· ∈ extHamming8)] :
    IsTypeIICode extHamming8 ∧ homWeightEnum extHamming8 = gleasonPsi8 := by
  have horth : ∀ u ∈ Set.range extHamming8Gen, ∀ v ∈ Set.range extHamming8Gen,
      dotProduct u v = 0 :=
    Set.forall_mem_range.2 fun r₁ => Set.forall_mem_range.2
      ((by decide : ∀ a b : Fin 4, dotProduct (extHamming8Gen a) (extHamming8Gen b) = 0) r₁)
  have hwt4 : ∀ c ∈ extHamming8, 4 ∣ vecHammingWeight c := fun c hc =>
    TietavainenGolay.four_dvd_codeWordWeight_of_mem_span horth
      (Set.forall_mem_range.2 (by decide)) hc
  have hself : IsSelfDualCode extHamming8 :=
    isSelfDual_of_span_and_sys (by decide) _ horth fun v =>
      ⟨∑ r : Fin 4, v r • extHamming8Gen r,
        Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩),
        fun i => by simp [Finset.sum_apply, extHamming8Gen, i.isLt, Fin.val_inj]⟩
  have hII : IsTypeIICode extHamming8 := ⟨hself, hwt4⟩
  exact ⟨hII, by simpa using (typeII_gleason_all 1 extHamming8 hII).2.2 (by decide)⟩

/-- `tetracode4` is a self-dual ternary code with homogeneous weight enumerator `gleasonPsi4`. -/
theorem isSelfDual_and_weightEnum_tetracode4 [DecidablePred (· ∈ tetracode4)] :
    IsSelfDualCode tetracode4 ∧ homWeightEnum tetracode4 = gleasonPsi4 := by
  have hself : IsSelfDualCode tetracode4 :=
    isSelfDual_of_span_and_sys (by decide) _
      (by rintro u (rfl | rfl) v (rfl | rfl) <;> decide)
      fun v =>
        ⟨v 0 • ![1, 0, 1, 1] + v 1 • ![0, 1, 1, 2],
          Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))),
          Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
  exact ⟨hself, by simpa using (typeIII_gleason_all 1 tetracode4 hself).2.2 (by decide)⟩

end Cslib.Code.MacWilliamsGleason
