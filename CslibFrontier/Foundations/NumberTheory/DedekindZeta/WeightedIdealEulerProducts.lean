/-
Copyright (c) 2026 Axiom Math, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic

import CslibFrontier.Foundations.NumberTheory.DedekindZeta.IdealNormSeries
import CslibFrontier.Foundations.NumberTheory.DedekindZeta.PrimeIdealEulerProduct

/-!
# Euler Products for Dedekind Zeta and Weighted Ideal Dirichlet Series

Proves the Euler product for `NumberField.dedekindZeta K s` (E. Landau, *Neuer Beweis des
Primzahlsatzes und Beweis des Primidealsatzes*, Math. Ann. 56 (1903), 645–670, eq. (48), p. 665
[Landau1903]) and for Dirichlet series over integral ideals weighted by any bounded completely
multiplicative ideal function `w : Ideal (𝓞 K) → ℂ` (generalizing E. Hecke's character-weighted
L-series, *Über die L-Funktionen und den Dirichletschen Primzahlsatz für einen beliebigen
Zahlkörper*, Nachr. Ges. Wiss. Göttingen (1917), 299–318, § 4, eqs. (12)–(13), p. 311
[Hecke1917LFunctions]).

Adapted from `AxiomMath/DedekindZetaZeroFree`
(`https://github.com/AxiomMath/DedekindZetaZeroFree`, commit
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`, Apache 2.0,
`DedekindZetaZeroFree.LFunctions.Dedekind.WeightedIdeal{Summability, EulerProducts}`).

## Main results

* `Cslib.ForMathlib.NumberTheory.DedekindZeta.summable_norm_weightedIdealNormCpow`: absolute
  summability of `w I * (Ideal.absNorm I : ℂ) ^ (-s)` for `1 < s.re` and bounded weights `w`.
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.weightedIdealEulerProduct_hasProd`: Euler product
  for bounded completely multiplicative ideal weights (`[Hecke1917LFunctions]`, eqs. (12)–(13)).
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.dedekindZeta_idealEulerProduct_hasProd`: Euler
  product for `NumberField.dedekindZeta K s` (`[Landau1903]`, eq. (48), p. 665).
-/

public section

namespace Cslib.ForMathlib.NumberTheory.DedekindZeta

open Ideal IsDedekindDomain NumberField

/-- Absolute summability of the weighted ideal Dirichlet series
`∑' I : Ideal (𝓞 K), w I * (Ideal.absNorm I : ℂ) ^ (-s)` for `1 < s.re` when `‖w I‖ ≤ 1`
on nonzero ideals. -/
theorem summable_norm_weightedIdealNormCpow
    (K : Type*) [Field K] [NumberField K]
    (w : Ideal (𝓞 K) → ℂ)
    (hnorm : ∀ I, I ≠ ⊥ → ‖w I‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : Ideal (𝓞 K) ↦ ‖w I * (absNorm I : ℂ) ^ (-s)‖) := by
  have hs_ne : -s ≠ 0 := neg_ne_zero.mpr <| Complex.ne_zero_of_re_pos (zero_lt_one.trans hs)
  have hle : ∀ I : Ideal (𝓞 K),
      ‖w I * (absNorm I : ℂ) ^ (-s)‖ ≤ ‖(absNorm I : ℂ) ^ (-s)‖ := by
    intro I
    by_cases hI : I = ⊥
    · subst hI
      simp [Complex.zero_cpow hs_ne]
    · rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_right (hnorm I hI) (norm_nonneg _)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
    (summable_norm_idealAbsNorm_cpow K hs)

/-- **Weighted Ideal Euler Product**: for any number field `K`, any `s : ℂ` with `1 < s.re`, and
any weight `w : Ideal (𝓞 K) → ℂ` that is multiplicative and norm-bounded by `1` on nonzero ideals
with `w ⊤ = 1`, the Dirichlet series `∑' I : Ideal (𝓞 K), w I * (Ideal.absNorm I : ℂ) ^ (-s)`
equals the Euler product over height-one prime ideals
`∏' P, (1 - w P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹` (generalizing
`[Hecke1917LFunctions]`, § 4, eqs. (12)–(13), p. 311). -/
theorem weightedIdealEulerProduct_hasProd
    (K : Type*) [Field K] [NumberField K]
    (w : Ideal (𝓞 K) → ℂ)
    (hmul : ∀ I J, I ≠ ⊥ → J ≠ ⊥ → w (I * J) = w I * w J)
    (htop : w ⊤ = 1)
    (hnorm : ∀ I, I ≠ ⊥ → ‖w I‖ ≤ 1)
    (s : ℂ) (hs : 1 < s.re) :
    HasProd
      (fun P : HeightOneSpectrum (𝓞 K) ↦ (1 - w P.asIdeal * (absNorm P.asIdeal : ℂ) ^ (-s))⁻¹)
      (∑' I : Ideal (𝓞 K), w I * (absNorm I : ℂ) ^ (-s)) := by
  have hs_ne : -s ≠ 0 := neg_ne_zero.mpr <| Complex.ne_zero_of_re_pos (zero_lt_one.trans hs)
  let g : Ideal (𝓞 K) →*₀ ℂ :=
    { toFun := fun I ↦ if I = ⊥ then 0 else w I * (absNorm I : ℂ) ^ (-s)
      map_zero' := by simp
      map_one' := by simp [Ideal.one_eq_top, htop]
      map_mul' := fun I J ↦ by
        by_cases hI : I = ⊥
        · simp [hI]
        by_cases hJ : J = ⊥
        · simp [hJ]
        have hIJ : I * J ≠ ⊥ := mt Ideal.mul_eq_bot.mp (not_or.mpr ⟨hI, hJ⟩)
        simp only [hI, hJ, hIJ, ↓reduceIte, hmul I J hI hJ, map_mul, Nat.cast_mul,
          Complex.natCast_mul_cpow]
        ring }
  have hg_eq : ∀ I : Ideal (𝓞 K), g I = w I * (absNorm I : ℂ) ^ (-s) := by
    intro I
    by_cases hI : I = ⊥
    · simp [g, hI, Complex.zero_cpow hs_ne]
    · simp [g, hI]
  have hsum : Summable (fun I : Ideal (𝓞 K) ↦ ‖g I‖) := by
    simpa only [hg_eq] using summable_norm_weightedIdealNormCpow K w hnorm hs
  simpa only [hg_eq] using idealEulerProduct_hasProd g hsum

/-- **Euler Product for the Dedekind Zeta Function**: for any number field `K` and any `s : ℂ`
with `1 < s.re`, the product over height-one prime ideals
`(1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹` converges to `NumberField.dedekindZeta K s`
(`[Landau1903]`, eq. (48), p. 665). -/
theorem dedekindZeta_idealEulerProduct_hasProd
    (K : Type*) [Field K] [NumberField K] (s : ℂ) (hs : 1 < s.re) :
    HasProd
      (fun P : HeightOneSpectrum (𝓞 K) ↦ (1 - (absNorm P.asIdeal : ℂ) ^ (-s))⁻¹)
      (dedekindZeta K s) := by
  have h := weightedIdealEulerProduct_hasProd K (fun _ ↦ 1) (fun _ _ _ _ ↦ by ring) rfl
    (fun _ _ ↦ by simp) s hs
  simpa only [one_mul, (dedekindZeta_hasSum_ideals K hs).tsum_eq] using h

private example :
    HasProd (fun P : HeightOneSpectrum (𝓞 ℚ) ↦ (1 - (absNorm P.asIdeal : ℂ) ^ (-(2 : ℂ)))⁻¹)
      (dedekindZeta ℚ 2) :=
  dedekindZeta_idealEulerProduct_hasProd ℚ 2 (by norm_num)

private example :
    let w : Ideal (𝓞 ℚ) → ℂ := fun I ↦ if 2 ∣ absNorm I then 0 else 1
    HasProd (fun P : HeightOneSpectrum (𝓞 ℚ) ↦
        (1 - w P.asIdeal * (absNorm P.asIdeal : ℂ) ^ (-(2 : ℂ)))⁻¹)
      (∑' I : Ideal (𝓞 ℚ), w I * (absNorm I : ℂ) ^ (-(2 : ℂ))) := by
  intro w
  refine weightedIdealEulerProduct_hasProd ℚ w ?_ ?_ ?_ 2 (by norm_num)
  · intro I J _ _
    simp only [w, map_mul]
    by_cases h2 : 2 ∣ absNorm I * absNorm J
    · rcases Nat.prime_two.dvd_mul.mp h2 with h | h <;> simp [h, h2]
    · have hI : ¬ 2 ∣ absNorm I := fun h ↦ h2 (dvd_mul_of_dvd_left h _)
      have hJ : ¬ 2 ∣ absNorm J := fun h ↦ h2 (dvd_mul_of_dvd_right h _)
      simp [h2, hI, hJ]
  · simp [w]
  · intro I _
    dsimp [w]
    split_ifs <;> simp

end Cslib.ForMathlib.NumberTheory.DedekindZeta
