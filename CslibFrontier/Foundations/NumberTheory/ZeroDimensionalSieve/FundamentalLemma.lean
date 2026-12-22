/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.NumberTheory.ZeroDimensionalSieve.Buchstab
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Foundations.Data.Finset.PowersetCard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-!
# Fundamental Lemma for Zero-Dimensional Number-Field Sieves

Formalizes Zaman (2015) Section 2.2–2.3 ([Zaman2015], pp. 8–11), culminating in Theorem 2.1
(the Fundamental Lemma of Combinatorial Sieve Theory for zero-dimensional sieves, `κ = 0`,
equation `(2.14)`).

## Main definitions

* `Cslib.NumberTheory.ZeroDimensionalSieve.rosserY`: Rosser truncation thresholds
  `y_m(p₁, ..., pₘ) = D / (N p₁ ⋯ N pₘ)` in `(2.7)`.
* `Cslib.NumberTheory.ZeroDimensionalSieve.oddTailIndex`,
  `Cslib.NumberTheory.ZeroDimensionalSieve.evenTailIndex`: parity tail indices `n > τ - 1`.
* `Cslib.NumberTheory.ZeroDimensionalSieve.errOddBound`,
  `Cslib.NumberTheory.ZeroDimensionalSieve.errEvenBound`: hyperbolic-series remainder factors
  `E₁(C; τ)` and `E₀(C; τ)` in Theorem 2.1.

## Main results

* `Cslib.NumberTheory.ZeroDimensionalSieve.rosserWeight_true_eq_zero_of_absNorm_ge` and
  `Cslib.NumberTheory.ZeroDimensionalSieve.rosserWeight_false_eq_zero_of_absNorm_ge`: support
  vanishing `λ_d^± = 0` for `N d ≥ D` (`1 < D` for `+`, and `1 < D` with `N p < D` on `S`
  for `-`).
* `Cslib.NumberTheory.ZeroDimensionalSieve.IdealSieve.siftFactorTerm_eq_zero_of_le_tau_sub_one`:
  vanishing of `V_n(z)` for `n ≤ τ - 1`.
* `Cslib.NumberTheory.ZeroDimensionalSieve.IdealSieve` bounds:
  `siftFactorTerm_le_prodFactor_mul_log_pow_div_factorial`, `fundamentalLemma_upper_rem`,
  `fundamentalLemma_lower_rem`, `fundamentalLemma_upper`, and `fundamentalLemma_lower`
  (Theorem 2.1, `(2.14)`), with exponential decay `errOddBound_le_exp` / `errEvenBound_le_exp`.

## References

* [A. Zaman, *On the least prime ideal and Siegel zeros*, arXiv:1506.01635v1][Zaman2015]
-/

public section

namespace Cslib.NumberTheory.ZeroDimensionalSieve

open Ideal IsDedekindDomain NumberField UniqueFactorizationMonoid

section SupportBounds

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- Rosser truncation threshold `y_m(p₁, ..., pₘ) = D / (N p₁ ⋯ N pₘ)`
([Zaman2015], §2.3, p. 10). -/
noncomputable def rosserY (D : ℝ) (l : List (HeightOneSpectrum R)) : ℝ :=
  D / (l.map fun p ↦ (Ideal.absNorm p.asIdeal : ℝ)).prod

@[simp]
theorem rosserY_nil (D : ℝ) : rosserY (R := R) D [] = D := by
  simp [rosserY]

theorem rosserY_append (D : ℝ) (l₁ l₂ : List (HeightOneSpectrum R)) :
    rosserY D (l₁ ++ l₂) =
      rosserY D l₁ / (l₂.map fun p ↦ (Ideal.absNorm p.asIdeal : ℝ)).prod := by
  simp [rosserY, List.map_append, List.prod_append, div_div]

omit [IsDedekindDomain R] in
private lemma prod_finset_real_eq_decList (ord : LinearOrder (HeightOneSpectrum R))
    (T : Finset (HeightOneSpectrum R)) (f : HeightOneSpectrum R → ℝ) :
    ∏ p ∈ T, f p = ((decList ord T).map f).prod := by
  classical
  have hto : (decList ord T).toFinset = T := by
    ext p
    simp [List.mem_toFinset]
  conv_lhs => rw [← hto]
  exact List.prod_toFinset f (decList_nodup ord T)

private lemma absNorm_prod_finset_real (ord : LinearOrder (HeightOneSpectrum R))
    (T : Finset (HeightOneSpectrum R)) :
    (Ideal.absNorm (∏ p ∈ T, p.asIdeal) : ℝ) =
      ((decList ord T).map fun p ↦ (Ideal.absNorm p.asIdeal : ℝ)).prod := by
  have hnat : Ideal.absNorm (∏ p ∈ T, p.asIdeal) = ∏ p ∈ T, Ideal.absNorm p.asIdeal := by
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert p t hpt ih => simp [Finset.prod_insert hpt, ih]
  rw [hnat, Nat.cast_prod]
  exact prod_finset_real_eq_decList ord T (fun p ↦ (Ideal.absNorm p.asIdeal : ℝ))

section FiniteQuotients

variable [Ring.HasFiniteQuotients R]

private lemma list_absNorm_prod_pos (l : List (HeightOneSpectrum R)) :
    0 < (l.map fun p ↦ (Ideal.absNorm p.asIdeal : ℝ)).prod := by
  refine List.prod_pos fun x hx ↦ ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
  exact_mod_cast zero_lt_one.trans (_root_.NumberField.HeightOneSpectrum.one_lt_absNorm p)

private lemma validChain_last_prod_lt (ord : NormPrimeOrder R)
    {isUpper : Bool} {D : ℝ} {pfx l : List (HeightOneSpectrum R)}
    (hpair : l.Pairwise (fun a b ↦ ord.ord.lt b a))
    (hval : ValidChain isUpper (rosserY D) pfx l)
    (hlen : 2 ≤ l.length ∨ (l.length = 1 ∧ isUpper = true)) :
    (pfx.map fun q ↦ (Ideal.absNorm q.asIdeal : ℝ)).prod *
      (l.map fun q ↦ (Ideal.absNorm q.asIdeal : ℝ)).prod < D := by
  have hall := (validChain_iff_forall isUpper (rosserY D) pfx l).mp hval
  have hpfx_pos : 0 < (pfx.map fun q ↦ (Ideal.absNorm q.asIdeal : ℝ)).prod :=
    list_absNorm_prod_pos pfx
  by_cases hlast : (l.length - 1) % 2 = if isUpper then 0 else 1
  · have hi_lt : l.length - 1 < l.length := by omega
    have hi_ineq := hall (l.length - 1) hi_lt hlast
    rw [rosserY_append, List.take_of_length_le (by omega), rosserY, div_div] at hi_ineq
    have hprod_pos := list_absNorm_prod_pos l
    have hmul := (lt_div_iff₀ (mul_pos hpfx_pos hprod_pos)).mp hi_ineq
    have hprod_lt : (pfx.map fun q ↦ (Ideal.absNorm q.asIdeal : ℝ)).prod *
          (l.map fun q ↦ (Ideal.absNorm q.asIdeal : ℝ)).prod <
        (Ideal.absNorm l[l.length - 1].asIdeal : ℝ) *
          ((pfx.map fun q ↦ (Ideal.absNorm q.asIdeal : ℝ)).prod *
            (l.map fun q ↦ (Ideal.absNorm q.asIdeal : ℝ)).prod) :=
      lt_mul_of_one_lt_left (mul_pos hpfx_pos hprod_pos)
        (by exact_mod_cast _root_.NumberField.HeightOneSpectrum.one_lt_absNorm l[l.length - 1])
    exact hprod_lt.trans hmul
  · have hge2 : 2 ≤ l.length := by
      rcases hlen with h2 | ⟨h1, rfl⟩
      · exact h2
      · simp [h1] at hlast
    have hi_lt : l.length - 2 < l.length := by omega
    have hi_mod : (l.length - 2) % 2 = if isUpper then 0 else 1 := by
      cases isUpper <;> simp at hlast ⊢ <;> omega
    have hi_ineq := hall (l.length - 2) hi_lt hi_mod
    have htake : l.take (l.length - 2 + 1) = l.take (l.length - 1) := by
      congr 1
      omega
    rw [htake, rosserY_append, rosserY, div_div] at hi_ineq
    have hprod_pos := list_absNorm_prod_pos (l.take (l.length - 1))
    have hmul := (lt_div_iff₀ (mul_pos hpfx_pos hprod_pos)).mp hi_ineq
    have hsplit' : (l.map fun q ↦ (Ideal.absNorm q.asIdeal : ℝ)).prod =
        ((l.take (l.length - 1)).map fun q ↦ (Ideal.absNorm q.asIdeal : ℝ)).prod *
          (Ideal.absNorm l[l.length - 1].asIdeal : ℝ) := by
      have hlen_lt : l.length - 1 < l.length := by omega
      have htake_eq : l.take (l.length - 1) ++ [l[l.length - 1]] = l := by
        simp [show l.length - 1 + 1 = l.length by omega]
      conv_lhs => rw [← htake_eq]
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    have hord : ord.ord.lt l[l.length - 1] l[l.length - 2] :=
      hpair.rel_getElem_of_lt (by omega) (by omega) (by omega)
    have hle : (Ideal.absNorm l[l.length - 1].asIdeal : ℝ) ≤
        Ideal.absNorm l[l.length - 2].asIdeal := by
      exact_mod_cast ord.absNorm_le_of_lt hord
    calc
      (pfx.map fun q ↦ (Ideal.absNorm q.asIdeal : ℝ)).prod *
          (l.map fun q ↦ (Ideal.absNorm q.asIdeal : ℝ)).prod
        = ((pfx.map fun q ↦ (Ideal.absNorm q.asIdeal : ℝ)).prod *
            ((l.take (l.length - 1)).map fun q ↦ (Ideal.absNorm q.asIdeal : ℝ)).prod) *
            (Ideal.absNorm l[l.length - 1].asIdeal : ℝ) := by
          rw [hsplit']
          ring
      _ ≤ ((pfx.map fun q ↦ (Ideal.absNorm q.asIdeal : ℝ)).prod *
            ((l.take (l.length - 1)).map fun q ↦ (Ideal.absNorm q.asIdeal : ℝ)).prod) *
            (Ideal.absNorm l[l.length - 2].asIdeal : ℝ) := by
          gcongr
      _ = (Ideal.absNorm l[l.length - 2].asIdeal : ℝ) *
            ((pfx.map fun q ↦ (Ideal.absNorm q.asIdeal : ℝ)).prod *
              ((l.take (l.length - 1)).map fun q ↦ (Ideal.absNorm q.asIdeal : ℝ)).prod) := by
          ring
      _ < D := hmul

omit [Ring.HasFiniteQuotients R] in
private lemma rosserWeight_eq_zero_of_absNorm_lt (ord : NormPrimeOrder R)
    (isUpper : Bool) (S : Finset (HeightOneSpectrum R)) {D : ℝ} {d : Ideal R}
    (hd : D ≤ Ideal.absNorm d)
    (hlt : ∀ {T : Finset (HeightOneSpectrum R)}, T ⊆ S →
      ValidChain isUpper (rosserY D) [] (decList ord.ord T) →
      (Ideal.absNorm (∏ p ∈ T, p.asIdeal) : ℝ) < D) :
    rosserWeight ord.ord isUpper S (rosserY D) d = 0 := by
  classical
  rw [rosserWeight, ite_eq_right]
  rintro ⟨hmem, hval⟩
  exfalso
  obtain ⟨T, hT, rfl⟩ : ∃ T ⊆ S, d = ∏ p ∈ T, p.asIdeal := by
    have hdvd := (mem_idealDivisors (prod_prime_ne_bot S)).mp hmem
    obtain ⟨T, rfl⟩ := exists_finset_prime_eq_of_squarefree
      ((squarefree_prod_prime S).squarefree_of_dvd hdvd)
    refine ⟨T, fun p hp ↦ prime_dvd_prod_iff.mp ((Finset.dvd_prod_of_mem _ hp).trans hdvd), rfl⟩
  have hfilt : S.filter (fun p ↦ p.asIdeal ∣ ∏ q ∈ T, q.asIdeal) = T := by
    ext p
    simp only [Finset.mem_filter, prime_dvd_prod_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hT h, h⟩⟩
  rw [hfilt] at hval
  exact not_lt_of_ge hd (hlt hT hval)

/-- Upper Rosser–Buchstab weights vanish for ideals of norm `≥ D` whenever `1 < D`. -/
theorem rosserWeight_true_eq_zero_of_absNorm_ge (ord : NormPrimeOrder R)
    (S : Finset (HeightOneSpectrum R)) {D : ℝ} (hD : 1 < D) {d : Ideal R}
    (hd : D ≤ Ideal.absNorm d) :
    rosserWeight ord.ord true S (rosserY D) d = 0 := by
  refine rosserWeight_eq_zero_of_absNorm_lt ord true S hd fun {T} _ hval ↦ ?_
  rw [absNorm_prod_finset_real ord.ord T]
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simpa using hD
  · have hlen : 2 ≤ (decList ord.ord T).length ∨
        ((decList ord.ord T).length = 1 ∧ true = true) := by
      rw [length_decList]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hne.card_pos) with h1 | h2
      · exact Or.inr ⟨h1.symm, rfl⟩
      · exact Or.inl h2
    simpa using validChain_last_prod_lt ord (decList_pairwise_gt ord.ord T) hval hlen

/-- Lower Rosser–Buchstab weights supported on primes of norm `< D` vanish for ideals of norm
`≥ D` whenever `1 < D`. -/
theorem rosserWeight_false_eq_zero_of_absNorm_ge (ord : NormPrimeOrder R)
    {S : Finset (HeightOneSpectrum R)} {D : ℝ} (hD : 1 < D)
    (hS : ∀ p ∈ S, (Ideal.absNorm p.asIdeal : ℝ) < D) {d : Ideal R}
    (hd : D ≤ Ideal.absNorm d) :
    rosserWeight ord.ord false S (rosserY D) d = 0 := by
  refine rosserWeight_eq_zero_of_absNorm_lt ord false S hd fun {T} hTS hval ↦ ?_
  rcases le_or_gt T.card 1 with hcard | hcard
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · obtain rfl := Finset.card_eq_zero.mp h0
      simpa using hD
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
      simpa using hS p (hTS (Finset.mem_singleton_self p))
  · rw [absNorm_prod_finset_real ord.ord T]
    have hlen : 2 ≤ (decList ord.ord T).length ∨
        ((decList ord.ord T).length = 1 ∧ false = true) :=
      Or.inl (by rw [length_decList]; exact hcard)
    simpa using validChain_last_prod_lt ord (decList_pairwise_gt ord.ord T) hval hlen

end FiniteQuotients

end SupportBounds

namespace IdealSieve

section DensityAndBounds

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
variable (s : IdealSieve R)

/-- Zero-dimensional sieve density condition `(2.5)` (`κ = 0`, [Zaman2015], p. 8):
`V(w) / V(z) ≤ C` for all `2 ≤ w < z`. -/
def ZeroDimDensity (z C : ℝ) : Prop :=
  ∀ ⦃w : ℝ⦄, 2 ≤ w → w < z → s.prodFactor w / s.prodFactor z ≤ C

theorem prodFactor_eq_one_of_le_two {w : ℝ} (hw : w ≤ 2) : s.prodFactor w = 1 := by
  have hEmpty : s.primesFinset w = ∅ := by
    ext p
    simp only [s.mem_primesFinset, Finset.notMem_empty, iff_false, not_and, not_lt]
    intro _
    have h2 : (2 : ℝ) ≤ Ideal.absNorm p.asIdeal := by
      exact_mod_cast _root_.NumberField.HeightOneSpectrum.one_lt_absNorm p
    exact hw.trans h2
  simp [prodFactor, hEmpty]

theorem inv_prodFactor_le_of_zeroDim {z C : ℝ} (hC : 1 ≤ C)
    (hzero : s.ZeroDimDensity z C) :
    (s.prodFactor z)⁻¹ ≤ C := by
  rcases le_or_gt z 2 with hz2 | h2z
  · simpa [s.prodFactor_eq_one_of_le_two hz2] using hC
  · have h := hzero le_rfl h2z
    rwa [s.prodFactor_eq_one_of_le_two le_rfl, one_div] at h

theorem sum_density_primesFinset_le_log {z C : ℝ} (hC : 1 ≤ C)
    (hzero : s.ZeroDimDensity z C) :
    ∑ p ∈ s.primesFinset z, s.density p.asIdeal ≤ Real.log C := by
  have hinv := s.inv_prodFactor_le_of_zeroDim hC hzero
  have hpos : 0 < (s.prodFactor z)⁻¹ := inv_pos.mpr (s.prodFactor_pos z)
  have hterm : ∀ p ∈ s.primesFinset z,
      s.density p.asIdeal ≤ -Real.log (1 - s.density p.asIdeal) := fun p hp ↦ by
    have hlt : 0 < 1 - s.density p.asIdeal :=
      sub_pos.mpr (s.density_lt_one_prime p (s.mem_primesFinset.mp hp).left)
    have hlog := Real.log_le_sub_one_of_pos hlt
    linarith
  calc
    ∑ p ∈ s.primesFinset z, s.density p.asIdeal
      ≤ ∑ p ∈ s.primesFinset z, -Real.log (1 - s.density p.asIdeal) := Finset.sum_le_sum hterm
    _ = -∑ p ∈ s.primesFinset z, Real.log (1 - s.density p.asIdeal) := by
        rw [Finset.sum_neg_distrib]
    _ = -Real.log (s.prodFactor z) := by
        rw [prodFactor, Real.log_prod]
        intro p hp
        exact (sub_pos.mpr (s.density_lt_one_prime p (s.mem_primesFinset.mp hp).left)).ne'
    _ = Real.log (s.prodFactor z)⁻¹ := (Real.log_inv (s.prodFactor z)).symm
    _ ≤ Real.log C := Real.log_le_log hpos hinv

open Classical in
theorem remainderWeightSum_eq_sum_filter_absNorm_lt_upper (ord : NormPrimeOrder R)
    {z D : ℝ} (hD : 1 < D) :
    s.remainderWeightSum ord true z (rosserY D) =
      ∑ d ∈ (idealDivisors (s.prodPrimes z)).filter (fun d ↦ (Ideal.absNorm d : ℝ) < D),
        (rosserWeight ord.ord true (s.primesFinset z) (rosserY D) d : ℝ) * s.rem d := by
  symm
  refine Finset.sum_subset
    (Finset.filter_subset (fun d : Ideal R ↦ (Ideal.absNorm d : ℝ) < D) _) fun d hd hflt ↦ ?_
  have hge : D ≤ Ideal.absNorm d := by
    by_contra! hlt
    exact hflt (Finset.mem_filter.mpr ⟨hd, hlt⟩)
  simp [rosserWeight_true_eq_zero_of_absNorm_ge ord (s.primesFinset z) hD hge]

open Classical in
theorem remainderWeightSum_eq_sum_filter_absNorm_lt_lower (ord : NormPrimeOrder R)
    {z D : ℝ} (hD1 : 1 < D) (hD : z ≤ D) :
    s.remainderWeightSum ord false z (rosserY D) =
      ∑ d ∈ (idealDivisors (s.prodPrimes z)).filter (fun d ↦ (Ideal.absNorm d : ℝ) < D),
        (rosserWeight ord.ord false (s.primesFinset z) (rosserY D) d : ℝ) * s.rem d := by
  symm
  refine Finset.sum_subset
    (Finset.filter_subset (fun d : Ideal R ↦ (Ideal.absNorm d : ℝ) < D) _) fun d hd hflt ↦ ?_
  have hge : D ≤ Ideal.absNorm d := by
    by_contra! hlt
    exact hflt (Finset.mem_filter.mpr ⟨hd, hlt⟩)
  have hS : ∀ p ∈ s.primesFinset z, (Ideal.absNorm p.asIdeal : ℝ) < D :=
    fun p hp ↦ (s.mem_primesFinset.mp hp).right.trans_le hD
  simp [rosserWeight_false_eq_zero_of_absNorm_ge ord hD1 hS hge]

private lemma abs_sum_rosserWeight_mul_rem_le (ord : LinearOrder (HeightOneSpectrum R))
    (isUpper : Bool) (S : Finset (HeightOneSpectrum R)) (y : List (HeightOneSpectrum R) → ℝ)
    (Dset : Finset (Ideal R)) :
    |∑ d ∈ Dset, (rosserWeight ord isUpper S y d : ℝ) * s.rem d| ≤
      ∑ d ∈ Dset, |s.rem d| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [abs_mul]
  have h1 : |(rosserWeight ord isUpper S y d : ℝ)| ≤ 1 := by
    exact_mod_cast abs_rosserWeight_le_one ord isUpper S y d
  exact mul_le_of_le_one_left (abs_nonneg _) h1

theorem abs_remainderWeightSum_le (ord : NormPrimeOrder R)
    (isUpper : Bool) (z : ℝ) (y : List (HeightOneSpectrum R) → ℝ) :
    |s.remainderWeightSum ord isUpper z y| ≤
      ∑ d ∈ idealDivisors (s.prodPrimes z), |s.rem d| := by
  rw [remainderWeightSum]
  exact s.abs_sum_rosserWeight_mul_rem_le ord.ord isUpper (s.primesFinset z) y _

open Classical in
theorem abs_remainderWeightSum_true_le_filter (ord : NormPrimeOrder R)
    {z D : ℝ} (hD : 1 < D) :
    |s.remainderWeightSum ord true z (rosserY D)| ≤
      ∑ d ∈ (idealDivisors (s.prodPrimes z)).filter (fun d ↦ (Ideal.absNorm d : ℝ) < D),
        |s.rem d| := by
  rw [s.remainderWeightSum_eq_sum_filter_absNorm_lt_upper ord hD]
  exact s.abs_sum_rosserWeight_mul_rem_le ord.ord true (s.primesFinset z) (rosserY D) _

open Classical in
theorem abs_remainderWeightSum_false_le_filter (ord : NormPrimeOrder R)
    {z D : ℝ} (hD1 : 1 < D) (hD : z ≤ D) :
    |s.remainderWeightSum ord false z (rosserY D)| ≤
      ∑ d ∈ (idealDivisors (s.prodPrimes z)).filter (fun d ↦ (Ideal.absNorm d : ℝ) < D),
        |s.rem d| := by
  rw [s.remainderWeightSum_eq_sum_filter_absNorm_lt_lower ord hD1 hD]
  exact s.abs_sum_rosserWeight_mul_rem_le ord.ord false (s.primesFinset z) (rosserY D) _

/-- Vanishing of `V_n(z)` for `n ≤ τ - 1` where `τ = log D / log z` ([Zaman2015], p. 10). -/
theorem siftFactorTerm_eq_zero_of_le_tau_sub_one (ord : NormPrimeOrder R)
    (isUpper : Bool) {n : ℕ} {z D : ℝ} (hz : 2 ≤ z) (hD : 1 ≤ D)
    (hle : (n : ℝ) ≤ Real.log D / Real.log z - 1) :
    s.siftFactorTerm ord isUpper n z (rosserY D) = 0 := by
  classical
  rw [siftFactorTerm_eq_sum]
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  split_ifs with hTne hc
  · exfalso
    have hTS : T ⊆ s.primesFinset z := Finset.mem_powerset.mp hT
    obtain ⟨hne, hlast⟩ := validBoundaryChain_last_ge hc.right
    rw [List.nil_append, rosserY] at hlast
    have hlast_mem : (decList ord.ord T).getLast hne ∈ T :=
      (mem_decList ord.ord).mp (List.getLast_mem hne)
    have hlast_lt : (Ideal.absNorm ((decList ord.ord T).getLast hne).asIdeal : ℝ) < z :=
      (s.mem_primesFinset.mp (hTS hlast_mem)).right
    have hprod_lt : ((decList ord.ord T).map fun p ↦ (Ideal.absNorm p.asIdeal : ℝ)).prod <
        z ^ n := by
      rw [← prod_finset_real_eq_decList ord.ord T, ← hc.left, ← Finset.prod_const]
      refine Finset.prod_lt_prod_of_nonempty₀ (fun p _ ↦ ?_) (fun p hp ↦ ?_) hTne
      · exact_mod_cast zero_lt_one.trans (_root_.NumberField.HeightOneSpectrum.one_lt_absNorm p)
      · exact (s.mem_primesFinset.mp (hTS hp)).right
    have hprod_pos := list_absNorm_prod_pos (decList ord.ord T)
    have hD_le := (div_le_iff₀ hprod_pos).mp hlast
    have hz_pos : 0 < z := by linarith
    have hpow_lt : ((decList ord.ord T).map fun p ↦ (Ideal.absNorm p.asIdeal : ℝ)).prod *
        (Ideal.absNorm ((decList ord.ord T).getLast hne).asIdeal : ℝ) < z ^ (n + 1) := by
      rw [pow_succ]
      refine mul_lt_mul' hprod_lt.le hlast_lt ?_ (pow_pos hz_pos n)
      exact_mod_cast (zero_lt_one.trans (_root_.NumberField.HeightOneSpectrum.one_lt_absNorm _)).le
    have hDz : D < z ^ (n + 1) := hD_le.trans_lt (by simpa [mul_comm] using hpow_lt)
    have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
    have hlogD : Real.log D < Real.log (z ^ (n + 1)) :=
      Real.log_lt_log (by linarith) hDz
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlogD
    have hdiv : Real.log D / Real.log z < (n : ℝ) + 1 := (div_lt_iff₀ hlogz).mpr hlogD
    linarith
  · rfl
  · rfl

end DensityAndBounds

end IdealSieve

section SymmetricAndTailBounds

private lemma prodFactorBelow_min_le {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] (s : IdealSieve R) (ord : NormPrimeOrder R)
    {z C : ℝ} (hzero : s.ZeroDimDensity z C) {T : Finset (HeightOneSpectrum R)}
    (hTS : T ⊆ s.primesFinset z) (hTne : T.Nonempty) :
    let := ord.ord
    s.prodFactorBelow ord (T.min' hTne) ≤ s.prodFactor z * C := by
  let := ord.ord
  have hm := hTS (T.min'_mem hTne)
  have hm2 : (2 : ℝ) ≤ Ideal.absNorm (T.min' hTne).asIdeal := by
    exact_mod_cast _root_.NumberField.HeightOneSpectrum.one_lt_absNorm (T.min' hTne)
  have hm_lt : (Ideal.absNorm (T.min' hTne).asIdeal : ℝ) < z :=
    (s.mem_primesFinset.mp hm).right
  calc
    s.prodFactorBelow ord (T.min' hTne)
      ≤ s.prodFactor (Ideal.absNorm (T.min' hTne).asIdeal) :=
        s.prodFactorBelow_le_prodFactor_absNorm ord (T.min' hTne)
    _ = (s.prodFactor (Ideal.absNorm (T.min' hTne).asIdeal) / s.prodFactor z) *
          s.prodFactor z := (div_mul_cancel₀ _ (s.prodFactor_pos z).ne').symm
    _ ≤ C * s.prodFactor z := mul_le_mul_of_nonneg_right (hzero hm2 hm_lt) (s.prodFactor_pos z).le
    _ = s.prodFactor z * C := mul_comm _ _

theorem IdealSieve.siftFactorTerm_le_prodFactor_mul_log_pow_div_factorial
    {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    (s : IdealSieve R) (ord : NormPrimeOrder R) (isUpper : Bool) (n : ℕ)
    {z D C : ℝ} (hC : 1 ≤ C) (hzero : s.ZeroDimDensity z C) :
    s.siftFactorTerm ord isUpper n z (rosserY D) ≤
      s.prodFactor z * C * (Real.log C) ^ n / (n.factorial : ℝ) := by
  classical
  let := ord.ord
  rw [s.siftFactorTerm_eq_sum ord isUpper n z (rosserY D)]
  have hterm : ∀ T ∈ (s.primesFinset z).powerset,
      (if hT : T.Nonempty then
        if T.card = n ∧ ValidBoundaryChain isUpper (rosserY D) [] (decList ord.ord T) then
          s.density (∏ p ∈ T, p.asIdeal) * s.prodFactorBelow ord (T.min' hT)
        else 0
      else 0) ≤
      if T ∈ (s.primesFinset z).powersetCard n then
        s.prodFactor z * C * ∏ p ∈ T, s.density p.asIdeal
      else 0 := fun T hT ↦ by
    have hTS := Finset.mem_powerset.mp hT
    have hnn : 0 ≤ ∏ p ∈ T, s.density p.asIdeal :=
      Finset.prod_nonneg fun p hp ↦ s.density_nonneg_prime p (s.mem_primesFinset.mp (hTS hp)).left
    split_ifs with hTne hc hcard
    · rw [map_prod_prime_of_isCoprime T s.density s.density_top s.density_mul_of_isCoprime]
      calc
        (∏ p ∈ T, s.density p.asIdeal) * s.prodFactorBelow ord (T.min' hTne)
          ≤ (∏ p ∈ T, s.density p.asIdeal) * (s.prodFactor z * C) :=
            mul_le_mul_of_nonneg_left (prodFactorBelow_min_le s ord hzero hTS hTne) hnn
        _ = s.prodFactor z * C * ∏ p ∈ T, s.density p.asIdeal := mul_comm _ _
    · exact False.elim (hcard (Finset.mem_powersetCard.mpr ⟨hTS, hc.left⟩))
    · exact mul_nonneg (mul_nonneg (s.prodFactor_pos z).le (by positivity)) hnn
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (s.prodFactor_pos z).le (by positivity)) hnn
    · exact le_rfl
  have hsum_ite : ∑ T ∈ (s.primesFinset z).powerset,
        (if T ∈ (s.primesFinset z).powersetCard n then
          s.prodFactor z * C * ∏ p ∈ T, s.density p.asIdeal else 0) =
      ∑ T ∈ (s.primesFinset z).powersetCard n,
        s.prodFactor z * C * ∏ p ∈ T, s.density p.asIdeal := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext T; simp only [Finset.mem_filter, Finset.mem_powerset,
      Finset.mem_powersetCard]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.left, h⟩⟩) fun _ _ ↦ rfl
  have hsym : ∑ T ∈ (s.primesFinset z).powersetCard n, ∏ p ∈ T, s.density p.asIdeal ≤
      (Real.log C) ^ n / (n.factorial : ℝ) := by
    have hfac := Cslib.ForMathlib.Finset.factorial_mul_sum_powersetCard_prod_le
      (s.primesFinset z) (fun p ↦ s.density p.asIdeal)
      (fun p hp ↦ s.density_nonneg_prime p (s.mem_primesFinset.mp hp).left) n
    have hpow : (∑ p ∈ s.primesFinset z, s.density p.asIdeal) ^ n ≤ (Real.log C) ^ n :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun p hp ↦
        s.density_nonneg_prime p (s.mem_primesFinset.mp hp).left)
        (s.sum_density_primesFinset_le_log hC hzero) n
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n.factorial : ℝ)), mul_comm]
    exact hfac.trans hpow
  calc
    ∑ T ∈ (s.primesFinset z).powerset,
        (if hT : T.Nonempty then
          if T.card = n ∧ ValidBoundaryChain isUpper (rosserY D) [] (decList ord.ord T) then
            s.density (∏ p ∈ T, p.asIdeal) * s.prodFactorBelow ord (T.min' hT)
          else 0
        else 0)
      ≤ ∑ T ∈ (s.primesFinset z).powersetCard n,
          s.prodFactor z * C * ∏ p ∈ T, s.density p.asIdeal :=
        (Finset.sum_le_sum hterm).trans_eq hsum_ite
    _ = s.prodFactor z * C *
          ∑ T ∈ (s.primesFinset z).powersetCard n, ∏ p ∈ T, s.density p.asIdeal :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ s.prodFactor z * C * ((Real.log C) ^ n / (n.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hsym (mul_nonneg (s.prodFactor_pos z).le (by positivity))
    _ = s.prodFactor z * C * (Real.log C) ^ n / (n.factorial : ℝ) := by ring

/-- Index `k₀(τ)` such that odd integers `2k + 1 > τ - 1` are precisely `k ≥ k₀(τ)`. -/
noncomputable def oddTailIndex (τ : ℝ) : ℕ :=
  Nat.floor (max (τ / 2) 0)

/-- Index `k₀(τ) ≥ 1` such that positive even integers `2k > τ - 1` are precisely `k ≥ k₀(τ)`. -/
noncomputable def evenTailIndex (τ : ℝ) : ℕ :=
  Nat.floor (max ((τ - 1) / 2) 0) + 1

theorem oddTailIndex_le_iff {τ : ℝ} {k : ℕ} :
    oddTailIndex τ ≤ k ↔ τ - 1 < (2 * k + 1 : ℝ) := by
  rw [oddTailIndex, ← Nat.lt_succ_iff, Nat.floor_lt (le_max_right _ _), max_lt_iff]
  constructor
  · rintro ⟨h1, _⟩
    rw [Nat.cast_succ] at h1
    linarith
  · intro h
    refine ⟨?_, by positivity⟩
    rw [Nat.cast_succ]
    linarith

theorem evenTailIndex_le_iff {τ : ℝ} {k : ℕ} :
    evenTailIndex τ ≤ k ↔ 1 ≤ k ∧ τ - 1 < (2 * k : ℝ) := by
  rw [evenTailIndex]
  constructor
  · intro hk
    have hk1 : 1 ≤ k := Nat.succ_le_of_lt ((Nat.zero_lt_succ _).trans_le hk)
    have hlt : Nat.floor (max ((τ - 1) / 2) 0) < k := Nat.lt_of_succ_le hk
    rw [Nat.floor_lt (le_max_right _ _), max_lt_iff] at hlt
    exact ⟨hk1, by linarith⟩
  · rintro ⟨hk1, hlt⟩
    refine Nat.succ_le_of_lt ((Nat.floor_lt (le_max_right _ _)).mpr (max_lt_iff.mpr ⟨?_, ?_⟩))
    · linarith
    · exact_mod_cast hk1

/-- Hyperbolic-tail upper error factor `E₁(C; τ)` ([Zaman2015], Theorem 2.1, pp. 10–11):
`C * ∑_{k ≥ oddTailIndex τ} (log C)^(2k+1) / (2k+1)!`. -/
noncomputable def errOddBound (C τ : ℝ) : ℝ :=
  C * ∑' k : ℕ, (Real.log C) ^ (2 * (k + oddTailIndex τ) + 1) /
    ((2 * (k + oddTailIndex τ) + 1).factorial : ℝ)

/-- Hyperbolic-tail lower error factor `E₀(C; τ)` ([Zaman2015], Theorem 2.1, pp. 10–11):
`C * ∑_{k ≥ evenTailIndex τ} (log C)^(2k) / (2k)!`.

For `τ ≥ 1` (`D ≥ z`), `2 * evenTailIndex τ = n₀(τ)` (the least even integer `> τ - 1`), so this
equals Zaman's `E₀(C; τ)` identically. For `0 ≤ τ < 1` (`1 ≤ D < z`), Zaman's literal wording on
p. 11 gives `n₀(τ) = 0` and `E₀(C; τ) = (C² + 1) / 2`, whereas `evenTailIndex τ = 1` omits the
`n = 0` term (matching `(2.12)`'s sum over positive even `n ≥ 2`), yielding
`errEvenBound C τ = E₀(C; τ) - C` (a strict strengthening). -/
noncomputable def errEvenBound (C τ : ℝ) : ℝ :=
  C * ∑' k : ℕ, (Real.log C) ^ (2 * (k + evenTailIndex τ)) /
    ((2 * (k + evenTailIndex τ)).factorial : ℝ)

theorem summable_errOddTerm (C τ : ℝ) :
    Summable fun k : ℕ ↦
      (Real.log C) ^ (2 * (k + oddTailIndex τ) + 1) /
        ((2 * (k + oddTailIndex τ) + 1).factorial : ℝ) := by
  have hsinh : Summable fun k : ℕ ↦ (Real.log C) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) :=
    (Real.hasSum_sinh (Real.log C)).summable
  exact (summable_nat_add_iff (oddTailIndex τ)).mpr hsinh

theorem summable_errEvenTerm (C τ : ℝ) :
    Summable fun k : ℕ ↦
      (Real.log C) ^ (2 * (k + evenTailIndex τ)) / ((2 * (k + evenTailIndex τ)).factorial : ℝ) := by
  have hcosh : Summable fun k : ℕ ↦ (Real.log C) ^ (2 * k) / ((2 * k).factorial : ℝ) :=
    (Real.hasSum_cosh (Real.log C)).summable
  exact (summable_nat_add_iff (evenTailIndex τ)).mpr hcosh

theorem errOddBound_nonneg {C : ℝ} (hC : 1 ≤ C) (τ : ℝ) : 0 ≤ errOddBound C τ := by
  have hlog : 0 ≤ Real.log C := Real.log_nonneg hC
  exact mul_nonneg (by linarith) (tsum_nonneg fun _ ↦ by positivity)

theorem errEvenBound_nonneg {C : ℝ} (hC : 1 ≤ C) (τ : ℝ) : 0 ≤ errEvenBound C τ := by
  have hlog : 0 ≤ Real.log C := Real.log_nonneg hC
  exact mul_nonneg (by linarith) (tsum_nonneg fun _ ↦ by positivity)

theorem errOddBound_le_mul_sinh {C : ℝ} (hC : 1 ≤ C) (τ : ℝ) :
    errOddBound C τ ≤ C * Real.sinh (Real.log C) := by
  have hlog : 0 ≤ Real.log C := Real.log_nonneg hC
  have hsinh := (Real.hasSum_sinh (Real.log C)).summable
  have hsplit := hsinh.sum_add_tsum_nat_add (oddTailIndex τ)
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range (oddTailIndex τ),
      (Real.log C) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [errOddBound]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  linarith [Real.sinh_eq_tsum (Real.log C)]

theorem errEvenBound_le_mul_cosh_sub_one {C : ℝ} (hC : 1 ≤ C) (τ : ℝ) :
    errEvenBound C τ ≤ C * (Real.cosh (Real.log C) - 1) := by
  have hlog : 0 ≤ Real.log C := Real.log_nonneg hC
  have hcosh := (Real.hasSum_cosh (Real.log C)).summable
  have hsplit := hcosh.sum_add_tsum_nat_add (evenTailIndex τ)
  have h1 : 1 ≤ ∑ k ∈ Finset.range (evenTailIndex τ),
      (Real.log C) ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    have h0mem : 0 ∈ Finset.range (evenTailIndex τ) :=
      Finset.mem_range.mpr (Nat.succ_pos _)
    calc
      (1 : ℝ) = (Real.log C) ^ (2 * 0) / ((2 * 0).factorial : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.range (evenTailIndex τ),
          (Real.log C) ^ (2 * k) / ((2 * k).factorial : ℝ) :=
        Finset.single_le_sum (f := fun k ↦ (Real.log C) ^ (2 * k) / ((2 * k).factorial : ℝ))
          (fun _ _ ↦ by positivity) h0mem
  rw [errEvenBound]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  linarith [Real.cosh_eq_tsum (Real.log C)]

/-- Closed-form expression for `E₁(C; τ)` matching Zaman (2015) p. 11:
`(C² - 1) / 2 - C * ∑_{k < oddTailIndex τ} (log C)^(2k+1) / (2k+1)!`. -/
theorem errOddBound_eq_sub {C : ℝ} (hC : 0 < C) (τ : ℝ) :
    errOddBound C τ = (C ^ 2 - 1) / 2 -
      C * ∑ k ∈ Finset.range (oddTailIndex τ),
        (Real.log C) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
  have hsplit := (Real.hasSum_sinh (Real.log C)).summable.sum_add_tsum_nat_add (oddTailIndex τ)
  rw [← Real.sinh_eq_tsum] at hsplit
  have hsinh : C * Real.sinh (Real.log C) = (C ^ 2 - 1) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hC]
    field_simp
  rw [errOddBound, show (∑' k : ℕ, (Real.log C) ^ (2 * (k + oddTailIndex τ) + 1) /
      ((2 * (k + oddTailIndex τ) + 1).factorial : ℝ)) = Real.sinh (Real.log C) -
      ∑ k ∈ Finset.range (oddTailIndex τ),
        (Real.log C) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) by linarith,
    mul_sub, hsinh]

/-- Closed-form expression for `E₀(C; τ)` matching Zaman (2015) p. 11 (`τ ≥ 1`, and subtracting
the `k = 0` term `C` when `0 ≤ τ < 1`):
`(C² + 1) / 2 - C * ∑_{k < evenTailIndex τ} (log C)^(2k) / (2k)!`. -/
theorem errEvenBound_eq_sub {C : ℝ} (hC : 0 < C) (τ : ℝ) :
    errEvenBound C τ = (C ^ 2 + 1) / 2 -
      C * ∑ k ∈ Finset.range (evenTailIndex τ),
        (Real.log C) ^ (2 * k) / ((2 * k).factorial : ℝ) := by
  have hsplit := (Real.hasSum_cosh (Real.log C)).summable.sum_add_tsum_nat_add (evenTailIndex τ)
  rw [← Real.cosh_eq_tsum] at hsplit
  have hcosh : C * Real.cosh (Real.log C) = (C ^ 2 + 1) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hC]
    field_simp
  rw [errEvenBound, show (∑' k : ℕ, (Real.log C) ^ (2 * (k + evenTailIndex τ)) /
      ((2 * (k + evenTailIndex τ)).factorial : ℝ)) = Real.cosh (Real.log C) -
      ∑ k ∈ Finset.range (evenTailIndex τ),
        (Real.log C) ^ (2 * k) / ((2 * k).factorial : ℝ) by linarith,
    mul_sub, hcosh]

private lemma tsum_add_two_mul_pow_div_factorial_le {r : ℝ} (hr : 0 ≤ r) (m₀ : ℕ)
    (hsumm : Summable fun k : ℕ ↦ r ^ (m₀ + 2 * k) / ((m₀ + 2 * k).factorial : ℝ)) :
    ∑' k : ℕ, r ^ (m₀ + 2 * k) / ((m₀ + 2 * k).factorial : ℝ) ≤
      (r ^ m₀ / (m₀.factorial : ℝ)) * Real.cosh r := by
  have hterm : ∀ k : ℕ,
      r ^ (m₀ + 2 * k) / ((m₀ + 2 * k).factorial : ℝ) ≤
        (r ^ m₀ / (m₀.factorial : ℝ)) * (r ^ (2 * k) / ((2 * k).factorial : ℝ)) := fun k ↦ by
    have hfac : ((m₀.factorial * (2 * k).factorial : ℕ) : ℝ) ≤ ((m₀ + 2 * k).factorial : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add m₀ (2 * k))
    have hmul_pos : (0 : ℝ) < (m₀.factorial * (2 * k).factorial : ℕ) := by positivity
    rw [Nat.cast_mul] at hfac hmul_pos
    calc
      r ^ (m₀ + 2 * k) / ((m₀ + 2 * k).factorial : ℝ)
        = (r ^ m₀ * r ^ (2 * k)) / ((m₀ + 2 * k).factorial : ℝ) := by rw [pow_add]
      _ ≤ (r ^ m₀ * r ^ (2 * k)) / ((m₀.factorial : ℝ) * ((2 * k).factorial : ℝ)) := by gcongr
      _ = (r ^ m₀ / (m₀.factorial : ℝ)) * (r ^ (2 * k) / ((2 * k).factorial : ℝ)) := by ring
  have hcosh := (Real.hasSum_cosh r).summable.mul_left (r ^ m₀ / (m₀.factorial : ℝ))
  calc
    ∑' k : ℕ, r ^ (m₀ + 2 * k) / ((m₀ + 2 * k).factorial : ℝ)
      ≤ ∑' k : ℕ, (r ^ m₀ / (m₀.factorial : ℝ)) * (r ^ (2 * k) / ((2 * k).factorial : ℝ)) :=
        hsumm.tsum_le_tsum hterm hcosh
    _ = (r ^ m₀ / (m₀.factorial : ℝ)) * Real.cosh r := by
        rw [tsum_mul_left, ← Real.cosh_eq_tsum]

theorem errOddBound_le_mul_cosh_pow_div_factorial {C : ℝ} (hC : 1 ≤ C) (τ : ℝ) :
    errOddBound C τ ≤
      C * Real.cosh (Real.log C) *
        (Real.log C) ^ (2 * oddTailIndex τ + 1) / ((2 * oddTailIndex τ + 1).factorial : ℝ) := by
  have hlog : 0 ≤ Real.log C := Real.log_nonneg hC
  set m₀ := 2 * oddTailIndex τ + 1
  have htsum : ∑' k : ℕ, (Real.log C) ^ (2 * (k + oddTailIndex τ) + 1) /
        ((2 * (k + oddTailIndex τ) + 1).factorial : ℝ) ≤
      ((Real.log C) ^ m₀ / (m₀.factorial : ℝ)) * Real.cosh (Real.log C) := by
    have hcongr : (fun k : ℕ ↦ (Real.log C) ^ (2 * (k + oddTailIndex τ) + 1) /
          ((2 * (k + oddTailIndex τ) + 1).factorial : ℝ)) =
        fun k : ℕ ↦ (Real.log C) ^ (m₀ + 2 * k) / ((m₀ + 2 * k).factorial : ℝ) := by
      ext k
      have heq : 2 * (k + oddTailIndex τ) + 1 = m₀ + 2 * k := by omega
      rw [heq]
    rw [hcongr]
    exact tsum_add_two_mul_pow_div_factorial_le hlog m₀ (hcongr ▸ summable_errOddTerm C τ)
  calc
    errOddBound C τ
      ≤ C * (((Real.log C) ^ m₀ / (m₀.factorial : ℝ)) * Real.cosh (Real.log C)) :=
        mul_le_mul_of_nonneg_left htsum (by linarith)
    _ = C * Real.cosh (Real.log C) * (Real.log C) ^ m₀ / (m₀.factorial : ℝ) := by ring

theorem errEvenBound_le_mul_cosh_pow_div_factorial {C : ℝ} (hC : 1 ≤ C) (τ : ℝ) :
    errEvenBound C τ ≤
      C * Real.cosh (Real.log C) *
        (Real.log C) ^ (2 * evenTailIndex τ) / ((2 * evenTailIndex τ).factorial : ℝ) := by
  have hlog : 0 ≤ Real.log C := Real.log_nonneg hC
  set m₀ := 2 * evenTailIndex τ
  have htsum : ∑' k : ℕ, (Real.log C) ^ (2 * (k + evenTailIndex τ)) /
        ((2 * (k + evenTailIndex τ)).factorial : ℝ) ≤
      ((Real.log C) ^ m₀ / (m₀.factorial : ℝ)) * Real.cosh (Real.log C) := by
    have hcongr : (fun k : ℕ ↦ (Real.log C) ^ (2 * (k + evenTailIndex τ)) /
          ((2 * (k + evenTailIndex τ)).factorial : ℝ)) =
        fun k : ℕ ↦ (Real.log C) ^ (m₀ + 2 * k) / ((m₀ + 2 * k).factorial : ℝ) := by
      ext k
      have heq : 2 * (k + evenTailIndex τ) = m₀ + 2 * k := by omega
      rw [heq]
    rw [hcongr]
    exact tsum_add_two_mul_pow_div_factorial_le hlog m₀ (hcongr ▸ summable_errEvenTerm C τ)
  calc
    errEvenBound C τ
      ≤ C * (((Real.log C) ^ m₀ / (m₀.factorial : ℝ)) * Real.cosh (Real.log C)) :=
        mul_le_mul_of_nonneg_left htsum (by linarith)
    _ = C * Real.cosh (Real.log C) * (Real.log C) ^ m₀ / (m₀.factorial : ℝ) := by ring

private lemma pow_div_factorial_le_exp_neg {r : ℝ} (hr : 0 ≤ r) {m : ℕ} {τ : ℝ}
    (hm : τ - 1 < (m : ℝ)) :
    r ^ m / (m.factorial : ℝ) ≤ Real.exp (Real.exp 1 * r + 1) * Real.exp (-τ) := by
  have h1 : r ^ m / (m.factorial : ℝ) =
      Real.exp (-(m : ℝ)) * ((Real.exp 1 * r) ^ m / (m.factorial : ℝ)) := by
    have hexp_pow : (Real.exp 1) ^ m = Real.exp (m : ℝ) := by
      rw [← Real.exp_natCast_mul, mul_one]
    rw [Real.exp_neg, mul_pow, hexp_pow]
    have hpos : Real.exp (m : ℝ) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  have h2 : (Real.exp 1 * r) ^ m / (m.factorial : ℝ) ≤ Real.exp (Real.exp 1 * r) :=
    Real.pow_div_factorial_le_exp (Real.exp 1 * r) (mul_nonneg (Real.exp_pos 1).le hr) m
  have h3 : Real.exp (-(m : ℝ)) ≤ Real.exp (1 - τ) := Real.exp_le_exp.mpr (by linarith)
  calc
    r ^ m / (m.factorial : ℝ)
      = Real.exp (-(m : ℝ)) * ((Real.exp 1 * r) ^ m / (m.factorial : ℝ)) := h1
    _ ≤ Real.exp (1 - τ) * Real.exp (Real.exp 1 * r) :=
        mul_le_mul h3 h2 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (Real.exp 1 * r + 1) * Real.exp (-τ) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf

private lemma le_mul_cosh_exp_of_pow_div_factorial {C τ err : ℝ} {m : ℕ}
    (hC : 1 ≤ C) (hm : τ - 1 < (m : ℝ))
    (herr : err ≤ C * Real.cosh (Real.log C) * (Real.log C) ^ m / (m.factorial : ℝ)) :
    err ≤ C * Real.cosh (Real.log C) * Real.exp (Real.exp 1 * Real.log C + 1) * Real.exp (-τ) := by
  have hdec := pow_div_factorial_le_exp_neg (Real.log_nonneg hC) hm
  calc
    err ≤ C * Real.cosh (Real.log C) * ((Real.log C) ^ m / (m.factorial : ℝ)) := by
        simpa [mul_div_assoc'] using herr
    _ ≤ C * Real.cosh (Real.log C) *
          (Real.exp (Real.exp 1 * Real.log C + 1) * Real.exp (-τ)) :=
        mul_le_mul_of_nonneg_left hdec
          (mul_nonneg (by linarith) (Real.cosh_pos _).le)
    _ = C * Real.cosh (Real.log C) * Real.exp (Real.exp 1 * Real.log C + 1) * Real.exp (-τ) := by
        ring

/-- Original explicit exponential decay corollary of the `E₁(C; τ)` definition in Theorem 2.1
([Zaman2015], pp. 10–11; cf. the qualitative Remark on p. 11): `E₁(C; τ) ≪_C exp(-τ)`. -/
theorem errOddBound_le_exp {C : ℝ} (hC : 1 ≤ C) (τ : ℝ) :
    errOddBound C τ ≤
      C * Real.cosh (Real.log C) * Real.exp (Real.exp 1 * Real.log C + 1) * Real.exp (-τ) := by
  refine le_mul_cosh_exp_of_pow_div_factorial hC ?_
    (errOddBound_le_mul_cosh_pow_div_factorial hC τ)
  push_cast
  exact oddTailIndex_le_iff.mp le_rfl

/-- Original explicit exponential decay corollary of the `E₀(C; τ)` definition in Theorem 2.1
([Zaman2015], pp. 10–11; cf. the qualitative Remark on p. 11): `E₀(C; τ) ≪_C exp(-τ)`. -/
theorem errEvenBound_le_exp {C : ℝ} (hC : 1 ≤ C) (τ : ℝ) :
    errEvenBound C τ ≤
      C * Real.cosh (Real.log C) * Real.exp (Real.exp 1 * Real.log C + 1) * Real.exp (-τ) := by
  refine le_mul_cosh_exp_of_pow_div_factorial hC ?_
    (errEvenBound_le_mul_cosh_pow_div_factorial hC τ)
  push_cast
  exact (evenTailIndex_le_iff.mp le_rfl).right

end SymmetricAndTailBounds

namespace IdealSieve

section Theorem21

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
variable (s : IdealSieve R)

private lemma sum_siftFactorTerm_parity_le (ord : NormPrimeOrder R) (isUpper : Bool)
    (r k₀ : ℕ) {z D C : ℝ} (hz : 2 ≤ z) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (hzero : s.ZeroDimDensity z C)
    (hk₀ : ∀ k : ℕ, 1 ≤ 2 * k + r → Real.log D / Real.log z - 1 < (2 * k + r : ℝ) → k₀ ≤ k)
    (hsumm : Summable fun k : ℕ ↦
      (Real.log C) ^ (2 * (k + k₀) + r) / ((2 * (k + k₀) + r).factorial : ℝ)) :
    ∑ n ∈ (Finset.Icc 1 (s.primesFinset z).card).filter (· % 2 = r),
        s.siftFactorTerm ord isUpper n z (rosserY D) ≤
      s.prodFactor z * (C * ∑' k : ℕ,
        (Real.log C) ^ (2 * (k + k₀) + r) / ((2 * (k + k₀) + r).factorial : ℝ)) := by
  classical
  set τ := Real.log D / Real.log z
  set M := (s.primesFinset z).card
  let A := (Finset.Icc 1 M).filter (· % 2 = r)
  let B := A.filter fun n : ℕ ↦ τ - 1 < (n : ℝ)
  have hAB : ∑ n ∈ A, s.siftFactorTerm ord isUpper n z (rosserY D) =
      ∑ n ∈ B, s.siftFactorTerm ord isUpper n z (rosserY D) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnB ↦ ?_
    have hle : (n : ℝ) ≤ τ - 1 := by
      by_contra! hgt
      exact hnB (Finset.mem_filter.mpr ⟨hn, hgt⟩)
    exact s.siftFactorTerm_eq_zero_of_le_tau_sub_one ord isUpper hz hD hle
  have hB_le : ∑ n ∈ B, s.siftFactorTerm ord isUpper n z (rosserY D) ≤
      ∑ n ∈ B, s.prodFactor z * C * (Real.log C) ^ n / (n.factorial : ℝ) :=
    Finset.sum_le_sum fun n _ ↦
      s.siftFactorTerm_le_prodFactor_mul_log_pow_div_factorial ord isUpper n hC hzero
  have hk_of_mem : ∀ {n : ℕ}, n ∈ B → n % 2 = r ∧ k₀ ≤ n / 2 := fun {n} hnB ↦ by
    have hB := Finset.mem_filter.mp hnB
    have hm : n % 2 = r := (Finset.mem_filter.mp hB.left).right
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hB.left).left).left
    have hdiv : n = 2 * (n / 2) + r := by omega
    have hcast : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + (r : ℝ) := by
      conv_lhs => rw [hdiv]
      push_cast
      rfl
    refine ⟨hm, hk₀ (n / 2) (by omega) (hcast ▸ hB.right)⟩
  have hB_inj : ∑ n ∈ B, s.prodFactor z * C * (Real.log C) ^ n / (n.factorial : ℝ) ≤
      ∑ k ∈ Finset.range (M + 1),
        s.prodFactor z * C *
          ((Real.log C) ^ (2 * (k + k₀) + r) / ((2 * (k + k₀) + r).factorial : ℝ)) := by
    refine Finset.sum_le_sum_of_injOn (fun n ↦ n / 2 - k₀) ?_ ?_ ?_ ?_
    · intro n₁ hn₁ n₂ hn₂ heq
      dsimp only at heq
      obtain ⟨hm1, hk1⟩ := hk_of_mem hn₁
      obtain ⟨hm2, hk2⟩ := hk_of_mem hn₂
      omega
    · intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨n, hnB, rfl⟩ := hk
      have hnM : n ≤ M :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hnB).left).left).right
      rw [Finset.mem_range]
      omega
    · intro n hnB
      obtain ⟨hm, hk⟩ := hk_of_mem hnB
      have hrec : 2 * (n / 2 - k₀ + k₀) + r = n := by omega
      rw [hrec, mul_div_assoc']
    · intro k _ _
      have hlog : 0 ≤ Real.log C := Real.log_nonneg hC
      exact mul_nonneg (mul_nonneg (s.prodFactor_pos z).le (by linarith)) (by positivity)
  have htsum : ∑ k ∈ Finset.range (M + 1),
        s.prodFactor z * C *
          ((Real.log C) ^ (2 * (k + k₀) + r) / ((2 * (k + k₀) + r).factorial : ℝ)) ≤
      s.prodFactor z * (C * ∑' k : ℕ,
        (Real.log C) ^ (2 * (k + k₀) + r) / ((2 * (k + k₀) + r).factorial : ℝ)) := by
    rw [← Finset.mul_sum, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (s.prodFactor_pos z).le (by linarith))
    refine hsumm.sum_le_tsum _ fun k _ ↦ ?_
    have hlog : 0 ≤ Real.log C := Real.log_nonneg hC
    positivity
  exact (hAB.trans_le hB_le).trans (hB_inj.trans htsum)

theorem sum_siftFactorTerm_odd_le (ord : NormPrimeOrder R)
    {z D C : ℝ} (hz : 2 ≤ z) (hD : 1 ≤ D) (hC : 1 ≤ C) (hzero : s.ZeroDimDensity z C) :
    ∑ n ∈ (Finset.Icc 1 (s.primesFinset z).card).filter (· % 2 = 1),
        s.siftFactorTerm ord true n z (rosserY D) ≤
      s.prodFactor z * errOddBound C (Real.log D / Real.log z) := by
  exact s.sum_siftFactorTerm_parity_le ord true 1 (oddTailIndex (Real.log D / Real.log z))
    hz hD hC hzero (fun k _ hlt ↦ oddTailIndex_le_iff.mpr (by simpa using hlt))
    (summable_errOddTerm C (Real.log D / Real.log z))

theorem sum_siftFactorTerm_even_le (ord : NormPrimeOrder R)
    {z D C : ℝ} (hz : 2 ≤ z) (hD : 1 ≤ D) (hC : 1 ≤ C) (hzero : s.ZeroDimDensity z C) :
    ∑ n ∈ (Finset.Icc 1 (s.primesFinset z).card).filter (· % 2 = 0),
        s.siftFactorTerm ord false n z (rosserY D) ≤
      s.prodFactor z * errEvenBound C (Real.log D / Real.log z) := by
  simpa [errEvenBound] using
    s.sum_siftFactorTerm_parity_le ord false 0 (evenTailIndex (Real.log D / Real.log z))
      hz hD hC hzero (fun k hk1 hlt ↦ evenTailIndex_le_iff.mpr ⟨by omega, by simpa using hlt⟩)
      (by simpa using summable_errEvenTerm C (Real.log D / Real.log z))

theorem mainWeightSum_plus_le (ord : NormPrimeOrder R)
    {z D C : ℝ} (hz : 2 ≤ z) (hD : 1 ≤ D) (hC : 1 ≤ C) (hzero : s.ZeroDimDensity z C) :
    s.mainWeightSum ord true z (rosserY D) ≤
      s.prodFactor z * (1 + errOddBound C (Real.log D / Real.log z)) := by
  have h211 := s.prodFactor_eq_mainWeightSum_plus_sub ord z (rosserY D)
  have hodd := s.sum_siftFactorTerm_odd_le ord hz hD hC hzero
  linarith

theorem le_mainWeightSum_minus (ord : NormPrimeOrder R)
    {z D C : ℝ} (hz : 2 ≤ z) (hD : 1 ≤ D) (hC : 1 ≤ C) (hzero : s.ZeroDimDensity z C) :
    s.prodFactor z * (1 - errEvenBound C (Real.log D / Real.log z)) ≤
      s.mainWeightSum ord false z (rosserY D) := by
  have h212 := s.prodFactor_eq_mainWeightSum_minus_add ord z (rosserY D)
  have heven := s.sum_siftFactorTerm_even_le ord hz hD hC hzero
  linarith

/-- Theorem 2.1 upper bound (signed remainder `R⁺`, valid for all `D ≥ 1, z ≥ 2`;
[Zaman2015], pp. 10–11 eq. `(2.14)`). -/
theorem fundamentalLemma_upper_rem (ord : NormPrimeOrder R)
    {z D C : ℝ} (hz : 2 ≤ z) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (hX : 0 ≤ s.totalMass) (hzero : s.ZeroDimDensity z C) :
    s.siftedSum z ≤
      s.totalMass * s.prodFactor z * (1 + errOddBound C (Real.log D / Real.log z)) +
        s.remainderWeightSum ord true z (rosserY D) := by
  have h24 := s.siftedSum_le_weightedSiftSum_plus ord z (rosserY D)
  have hadd := s.weightedSiftSum_eq_main_add_rem ord true z (rosserY D)
  have hmain := mul_le_mul_of_nonneg_left (s.mainWeightSum_plus_le ord hz hD hC hzero) hX
  linarith

/-- Theorem 2.1 lower bound (signed remainder `R⁻`, valid for all `D ≥ 1, z ≥ 2`;
[Zaman2015], pp. 10–11 eq. `(2.14)`). -/
theorem fundamentalLemma_lower_rem (ord : NormPrimeOrder R)
    {z D C : ℝ} (hz : 2 ≤ z) (hD : 1 ≤ D) (hC : 1 ≤ C)
    (hX : 0 ≤ s.totalMass) (hzero : s.ZeroDimDensity z C) :
    s.totalMass * s.prodFactor z * (1 - errEvenBound C (Real.log D / Real.log z)) +
        s.remainderWeightSum ord false z (rosserY D) ≤
      s.siftedSum z := by
  have h24 := s.weightedSiftSum_minus_le_siftedSum ord z (rosserY D)
  have hadd := s.weightedSiftSum_eq_main_add_rem ord false z (rosserY D)
  have hmain := mul_le_mul_of_nonneg_left (s.le_mainWeightSum_minus ord hz hD hC hzero) hX
  linarith

open Classical in
/-- **Theorem 2.1** (Fundamental Lemma for Zero-Dimensional Number-Field Sieves, upper bound;
[Zaman2015], pp. 10–11 eq. `(2.14)`), bounding `|R⁺(D, z)|` via the triangle inequality and
`abs_rosserWeight_le_one`. -/
theorem fundamentalLemma_upper
    {z D C : ℝ} (hz : 2 ≤ z) (hD : 1 < D) (hC : 1 ≤ C)
    (hX : 0 ≤ s.totalMass) (hzero : s.ZeroDimDensity z C) :
    s.siftedSum z ≤
      s.totalMass * s.prodFactor z * (1 + errOddBound C (Real.log D / Real.log z)) +
        ∑ d ∈ (idealDivisors (s.prodPrimes z)).filter (fun d ↦ (Ideal.absNorm d : ℝ) < D),
          |s.rem d| := by
  let ord := canonicalNormPrimeOrder R
  have hup := s.fundamentalLemma_upper_rem ord hz hD.le hC hX hzero
  have hrem := (le_abs_self _).trans (s.abs_remainderWeightSum_true_le_filter ord (z := z) hD)
  linarith

open Classical in
/-- **Theorem 2.1** (Fundamental Lemma for Zero-Dimensional Number-Field Sieves, lower bound;
[Zaman2015], pp. 10–11 eq. `(2.14)`), bounding `|R⁻(D, z)|` via the triangle inequality and
`abs_rosserWeight_le_one`. -/
theorem fundamentalLemma_lower
    {z D C : ℝ} (hz : 2 ≤ z) (hD : z ≤ D) (hC : 1 ≤ C)
    (hX : 0 ≤ s.totalMass) (hzero : s.ZeroDimDensity z C) :
    s.totalMass * s.prodFactor z * (1 - errEvenBound C (Real.log D / Real.log z)) -
        ∑ d ∈ (idealDivisors (s.prodPrimes z)).filter (fun d ↦ (Ideal.absNorm d : ℝ) < D),
          |s.rem d| ≤
      s.siftedSum z := by
  let ord := canonicalNormPrimeOrder R
  have h1 : 1 < D := by linarith
  have hlo := s.fundamentalLemma_lower_rem ord hz h1.le hC hX hzero
  have hrem : -(∑ d ∈ (idealDivisors (s.prodPrimes z)).filter
        (fun d ↦ (Ideal.absNorm d : ℝ) < D), |s.rem d|) ≤
      s.remainderWeightSum ord false z (rosserY D) :=
    (neg_le_neg (s.abs_remainderWeightSum_false_le_filter ord h1 hD)).trans
      (neg_abs_le _)
  linarith

end Theorem21

end IdealSieve

section Examples

open Classical in
private lemma numberField_trivial_sieve_check (K : Type*) [Field K] [NumberField K] :
    let s : IdealSieve (𝓞 K) :=
      { weights := fun n ↦ if n.val = ⊤ then 1 else 0
        weights_nonneg := fun n ↦ by split_ifs <;> norm_num
        weights_summable := by
          refine summable_of_ne_finset_zero (s := {⟨⊤, top_ne_bot⟩}) fun n hn ↦ ?_
          have hne : n.val ≠ ⊤ := fun h ↦ hn (Finset.mem_singleton.mpr (Subtype.ext h))
          simp [hne]
        primes := Set.univ
        totalMass := 1
        density := fun d ↦ (Ideal.absNorm d : ℝ)⁻¹
        density_top := by simp
        density_mul_of_isCoprime := fun {I J} _ ↦ by simp [mul_comm]
        density_nonneg_prime := fun _ _ ↦ by positivity
        density_lt_one_prime := fun p _ ↦ by
          have h1 : (1 : ℝ) < Ideal.absNorm p.asIdeal := by
            exact_mod_cast _root_.NumberField.HeightOneSpectrum.one_lt_absNorm p
          exact inv_lt_one_of_one_lt₀ h1 }
    let C := (s.prodFactor 4)⁻¹
    1 ≤ C ∧
      s.siftedSum 4 ≤
        s.totalMass * s.prodFactor 4 * (1 + errOddBound C (Real.log 16 / Real.log 4)) +
          ∑ d ∈ (idealDivisors (s.prodPrimes 4)).filter (fun d ↦ (Ideal.absNorm d : ℝ) < 16),
            |s.rem d| ∧
      s.totalMass * s.prodFactor 4 * (1 - errEvenBound C (Real.log 16 / Real.log 4)) -
          ∑ d ∈ (idealDivisors (s.prodPrimes 4)).filter (fun d ↦ (Ideal.absNorm d : ℝ) < 16),
            |s.rem d| ≤
        s.siftedSum 4 := by
  intro s C
  have hpos : 0 < s.prodFactor 4 := s.prodFactor_pos 4
  have hle1 : s.prodFactor 4 ≤ 1 := s.prodFactor_le_one 4
  have hC : 1 ≤ C := (one_le_inv₀ hpos).mpr hle1
  have hzero : s.ZeroDimDensity 4 C := by
    intro w _ _
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hpos.le) (s.prodFactor_le_one w)
  refine ⟨hC, s.fundamentalLemma_upper (by norm_num) (by norm_num) hC zero_le_one hzero,
    s.fundamentalLemma_lower (by norm_num) (by norm_num) hC zero_le_one hzero⟩

open Classical in
private example :
    let p2 : HeightOneSpectrum ℤ := HeightOneSpectrum.ofPrime
      (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp Nat.prime_two))
    let p3 : HeightOneSpectrum ℤ := HeightOneSpectrum.ofPrime
      (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp Nat.prime_three))
    let p5 : HeightOneSpectrum ℤ := HeightOneSpectrum.ofPrime
      (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp Nat.prime_five))
    let s : IdealSieve ℤ :=
      { weights := fun n ↦
          if n.val = ⊤ ∨ n.val = p2.asIdeal ∨ n.val = p3.asIdeal ∨ n.val = p5.asIdeal
            then 1 else 0
        weights_nonneg := fun n ↦ by split_ifs <;> norm_num
        weights_summable := by
          refine summable_of_ne_finset_zero
            (s := {⟨⊤, top_ne_bot⟩, ⟨p2.asIdeal, p2.ne_bot⟩,
              ⟨p3.asIdeal, p3.ne_bot⟩, ⟨p5.asIdeal, p5.ne_bot⟩}) fun n hn ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, not_or] at hn
          rcases hn with ⟨h0, h2, h3, h5⟩
          simp [h0, h2, h3, h5]
        primes := {p2, p3}
        totalMass := 4
        density := fun d ↦ (Ideal.absNorm d : ℝ)⁻¹
        density_top := by simp
        density_mul_of_isCoprime := fun {I J} _ ↦ by simp [mul_comm]
        density_nonneg_prime := fun _ _ ↦ by positivity
        density_lt_one_prime := fun p _ ↦ inv_lt_one_of_one_lt₀
          (by exact_mod_cast _root_.NumberField.HeightOneSpectrum.one_lt_absNorm p) }
    s.siftedSum 4 ≤
      s.totalMass * s.prodFactor 4 * (1 + errOddBound 3 (Real.log 16 / Real.log 4)) +
        ∑ d ∈ (idealDivisors (s.prodPrimes 4)).filter (fun d ↦ (Ideal.absNorm d : ℝ) < 16),
          |s.rem d| := by
  intro p2 p3 p5 s
  have hzero : s.ZeroDimDensity 4 3 := by
    intro w _ _
    have h13 : (1 / 3 : ℝ) ≤ s.prodFactor 4 := by
      have hsub : s.primesFinset 4 ⊆ {p2, p3} := by
        intro p hp
        simpa [s] using (s.mem_primesFinset.mp hp).left
      have hge : ∏ p ∈ ({p2, p3} : Finset (HeightOneSpectrum ℤ)), (1 - s.density p.asIdeal) ≤
          s.prodFactor 4 := by
        rw [IdealSieve.prodFactor]
        refine Finset.prod_le_prod_of_subset_of_le_one₀ hsub (fun p _ ↦ ?_) (fun p _ _ ↦ ?_)
        · exact sub_nonneg.mpr (inv_lt_one_of_one_lt₀
            (by exact_mod_cast _root_.NumberField.HeightOneSpectrum.one_lt_absNorm p)).le
        · exact sub_le_self _ (by positivity)
      have hp23 : p2 ≠ p3 := by
        intro heq
        have hn : Ideal.absNorm p2.asIdeal = Ideal.absNorm p3.asIdeal :=
          congrArg (fun p : HeightOneSpectrum ℤ ↦ Ideal.absNorm p.asIdeal) heq
        simp [p2, p3, Ideal.absNorm_span_singleton] at hn
      have hprod : ∏ p ∈ ({p2, p3} : Finset (HeightOneSpectrum ℤ)), (1 - s.density p.asIdeal) =
          1 / 3 := by
        rw [Finset.prod_pair hp23]
        have hn2 : Ideal.absNorm p2.asIdeal = 2 := by simp [p2, Ideal.absNorm_span_singleton]
        have hn3 : Ideal.absNorm p3.asIdeal = 3 := by simp [p3, Ideal.absNorm_span_singleton]
        simp [s, hn2, hn3]
        norm_num
      linarith
    calc
      s.prodFactor w / s.prodFactor 4 ≤ 1 / s.prodFactor 4 :=
        div_le_div_of_nonneg_right (s.prodFactor_le_one w) (s.prodFactor_pos 4).le
      _ ≤ 1 / (1 / 3) := one_div_le_one_div_of_le (by positivity) h13
      _ = 3 := by norm_num
  exact s.fundamentalLemma_upper (by norm_num) (by norm_num) (by norm_num) (by norm_num) hzero

private example := numberField_trivial_sieve_check ℚ
private example := numberField_trivial_sieve_check (CyclotomicField 4 ℚ)

end Examples

end Cslib.NumberTheory.ZeroDimensionalSieve
