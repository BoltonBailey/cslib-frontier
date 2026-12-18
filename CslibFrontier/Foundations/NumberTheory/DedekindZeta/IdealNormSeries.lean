/-
Copyright (c) 2026 The FLT Project, Imperial College London, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.NumberTheory.NumberField.DedekindZeta

import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# Ideal Norm Dirichlet Series for Number Fields

Absolute convergence of the Dedekind zeta Dirichlet series `NumberField.dedekindZeta K s` for
`1 < s.re`, and its sum representation over integral ideals and nonzero integral ideals (E. Landau,
*Neuer Beweis des Primzahlsatzes und Beweis des Primidealsatzes*, Math. Ann. 56 (1903), 645–670,
eqs. (46)–(47), p. 665 [Landau1903]).

Adapted from `LeanPool/lean-pool`
(`https://github.com/LeanPool/lean-pool`, commit `68aa6ee63d20ad76bcc15f595adfc72949991f06`,
Apache 2.0, `LeanPool.Odlyzko.DedekindZeta.{Coefficients, Convergence, IdealSeries}` and
`FiniteFiberSeries`).

## Main results

* `Cslib.ForMathlib.NumberTheory.DedekindZeta.lSeriesSummable_dedekindZeta`: `LSeriesSummable`
  for `NumberField.dedekindZeta K s` on `1 < s.re`.
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.summable_norm_idealAbsNorm_cpow`: absolute
  summability of `fun I : Ideal (𝓞 K) ↦ (Ideal.absNorm I : ℂ) ^ (-s)` for `1 < s.re`.
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.dedekindZeta_hasSum_ideals`: `HasSum` over
  `Ideal (𝓞 K)` (`[Landau1903]`, eq. (46)).
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.dedekindZeta_hasSum_nonzeroIdeals`: `HasSum`
  over `{I : Ideal (𝓞 K) // I ≠ ⊥}` (`[Landau1903]`, eq. (46)).
-/

public section

namespace Cslib.ForMathlib.NumberTheory.DedekindZeta

open Filter Ideal NumberField Topology

private theorem tendsto_sum_idealNormCount_div (K : Type*) [Field K] [NumberField K] :
    Tendsto
      (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (Nat.card {I : Ideal (𝓞 K) // absNorm I = k} : ℝ)) / n)
      atTop (𝓝 (dedekindZeta_residue K)) := by
  rw [dedekindZeta_residue_def]
  refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp
    tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr 1
  norm_cast
  rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp,
    Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
    ← Finset.card_preimage_eq_sum_card_image_eq
      (fun k _ ↦ Ring.HasFiniteQuotients.finite_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

/-- The Dirichlet series defining `NumberField.dedekindZeta K s` converges absolutely for
`1 < s.re` (`[Landau1903]`, eq. (47), p. 665). -/
theorem lSeriesSummable_dedekindZeta (K : Type*) [Field K] [NumberField K] {s : ℂ}
    (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg ?_ (fun _ ↦ Nat.cast_nonneg _) zero_le_one hs
  exact Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
    (by simpa using tendsto_sum_idealNormCount_div K)

private lemma hasSum_fiber_idealAbsNorm_cpow (K : Type*) [Field K] [NumberField K] {s : ℂ}
    (hs : 1 < s.re) (n : ℕ) :
    HasSum (fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦ (absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s))
      (LSeries.term (fun m ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = m} : ℂ)) s n) := by
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
  have hf := hasSum_fintype
    (fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦ (absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s))
  convert hf using 1
  by_cases hn : n = 0
  · subst n
    have hs_ne : -s ≠ 0 := neg_ne_zero.mpr <| Complex.ne_zero_of_re_pos (zero_lt_one.trans hs)
    rw [LSeries.term_zero]
    symm
    refine Finset.sum_eq_zero fun I _ ↦ ?_
    simp only [I.property, Nat.cast_zero, Complex.zero_cpow hs_ne]
  · rw [LSeries.term_of_ne_zero hn]
    have hconst :
        (fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦ (absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)) =
        fun _ ↦ (n : ℂ) ^ (-s) := funext fun I ↦ by rw [I.property]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Finset.card_univ,
      Complex.cpow_neg, div_eq_mul_inv]

/-- The norms `‖(Ideal.absNorm I : ℂ) ^ (-s)‖` are summable over all integral ideals of `𝓞 K`
for `1 < s.re`. -/
theorem summable_norm_idealAbsNorm_cpow (K : Type*) [Field K] [NumberField K] {s : ℂ}
    (hs : 1 < s.re) :
    Summable (fun I : Ideal (𝓞 K) ↦ ‖(absNorm I : ℂ) ^ (-s)‖) := by
  let (n : ℕ) : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
  let e := Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ)
  rw [← e.summable_iff]
  refine (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
  refine (lSeriesSummable_dedekindZeta K hs).norm.congr fun n ↦ ?_
  rw [← (hasSum_fiber_idealAbsNorm_cpow K hs n).tsum_eq]
  simp only [e, Equiv.sigmaFiberEquiv_apply, tsum_fintype]
  have hconst : ∀ I : {I : Ideal (𝓞 K) // absNorm I = n},
      (absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s) = (n : ℂ) ^ (-s) := fun I ↦ by rw [I.property]
  simp_rw [hconst, Finset.sum_const, nsmul_eq_mul, norm_mul, Complex.norm_natCast]

/-- The Dedekind zeta function equals the sum of `(Ideal.absNorm I : ℂ) ^ (-s)` over all
integral ideals `I : Ideal (𝓞 K)` for `1 < s.re` (`[Landau1903]`, eq. (46), p. 665; the zero
ideal contributes `0`). -/
theorem dedekindZeta_hasSum_ideals (K : Type*) [Field K] [NumberField K] {s : ℂ}
    (hs : 1 < s.re) :
    HasSum (fun I : Ideal (𝓞 K) ↦ (absNorm I : ℂ) ^ (-s)) (dedekindZeta K s) := by
  let e := Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ)
  apply e.hasSum_iff.mp
  have hsum : Summable (fun x : Σ n, {I : Ideal (𝓞 K) // absNorm I = n} ↦
      (absNorm (x.snd : Ideal (𝓞 K)) : ℂ) ^ (-s)) :=
    (summable_norm_idealAbsNorm_cpow K hs).of_norm.comp_injective e.injective
  have hfiber (n : ℕ) :
      Summable (fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦
        (absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)) := by
    let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
      (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
    exact Summable.of_finite
  have heq : (∑' x : Σ n, {I : Ideal (𝓞 K) // absNorm I = n},
      (absNorm (x.snd : Ideal (𝓞 K)) : ℂ) ^ (-s)) = dedekindZeta K s := by
    calc
      _ = ∑' n, ∑' I : {I : Ideal (𝓞 K) // absNorm I = n},
          (absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s) := hsum.tsum_sigma' hfiber
      _ = ∑' n, LSeries.term (fun m ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = m} : ℂ)) s n :=
        tsum_congr fun n ↦ (hasSum_fiber_idealAbsNorm_cpow K hs n).tsum_eq
      _ = dedekindZeta K s := (lSeriesSummable_dedekindZeta K hs).LSeriesHasSum.tsum_eq
  exact heq ▸ hsum.hasSum

/-- The Dedekind zeta function equals the sum of `(Ideal.absNorm I : ℂ) ^ (-s)` over all
nonzero integral ideals `I : {I : Ideal (𝓞 K) // I ≠ ⊥}` for `1 < s.re` (`[Landau1903]`,
eq. (46), p. 665). -/
theorem dedekindZeta_hasSum_nonzeroIdeals (K : Type*) [Field K] [NumberField K] (s : ℂ)
    (hs : 1 < s.re) :
    HasSum
      (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ (absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s))
      (dedekindZeta K s) := by
  have hs_ne : -s ≠ 0 := neg_ne_zero.mpr <| Complex.ne_zero_of_re_pos (zero_lt_one.trans hs)
  have hsub : Function.support (fun I : Ideal (𝓞 K) ↦ (absNorm I : ℂ) ^ (-s)) ⊆
      {I : Ideal (𝓞 K) | I ≠ ⊥} := by
    intro I hI h0
    subst h0
    exact hI (by simp [Complex.zero_cpow hs_ne])
  exact (hasSum_subtype_iff_of_support_subset hsub).mpr (dedekindZeta_hasSum_ideals K hs)

private example :
    HasSum (fun I : {I : Ideal (𝓞 ℚ) // I ≠ ⊥} ↦ (absNorm (I : Ideal (𝓞 ℚ)) : ℂ) ^ (-(2 : ℂ)))
      (dedekindZeta ℚ 2) :=
  dedekindZeta_hasSum_nonzeroIdeals ℚ 2 (by norm_num)

end Cslib.ForMathlib.NumberTheory.DedekindZeta
