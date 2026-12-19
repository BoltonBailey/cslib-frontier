/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PropertyTesting.Distribution.Basic
import CslibFrontier.Probability.IID.Fintype
import CslibFrontier.Probability.IID.Occurrence
import CslibFrontier.Probability.MethodOfTypes
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Poissonization and fixed-sample coupling for closeness testing

Internal Poissonization infrastructure in `Cslib.DistributionTesting.ClosenessLowerBound.Internal`:

* `poissonPMF` defines the discrete Poisson distribution on `ℕ`, with factorial-moment identities
  and a Chebyshev lower-tail bound (`Pr[N < k] ≤ 4 / r` for `k ≤ r / 2`).
* `poissonHist` defines independent coordinatewise Poisson counts with rates `k * w a` and proves
  the exact Poissonization identity against `N ~ Poisson(k * ∑ w)` i.i.d. draws from
  `normWeightPMF w`, reusing `Cslib.Probability.PMF.typeClass` and
  `Cslib.Probability.PMF.typeClass_card_mul_prod_factorial`.
* `poissonClosenessRule` unwraps the first `k'` samples from each histogram via uniform sampling
  from the type class `typeClass`, coupling any fixed-sample closeness tester `T` to Poissonized
  histograms up to the Chebyshev lower-tail error (`abs_poissonClosenessRule_sub_le`).
* `pairHistEquiv` and `poissonHist_pair_map_equiv` factor paired Poissonized histograms on
  `Fin m × Bool` into an independent `piFin` product of 4-tuple count laws built from
  `poissonPair`.

## Main definitions

* `Cslib.DistributionTesting.ClosenessLowerBound.Internal.poissonPMF`: discrete Poisson
  distribution on `ℕ`.
* `Cslib.DistributionTesting.ClosenessLowerBound.Internal.normWeightPMF`: normalized finite
  distribution from nonnegative weights with positive total sum.
* `Cslib.DistributionTesting.ClosenessLowerBound.Internal.poissonHist`: independent coordinatewise
  Poisson histogram.
* `Cslib.DistributionTesting.ClosenessLowerBound.Internal.poissonClosenessRule`: histogram-level
  decision rule induced by a fixed-sample closeness tester.
* `Cslib.DistributionTesting.ClosenessLowerBound.Internal.pairHistEquiv`: equivalence regrouping
  two histograms on `Fin m × Bool` into per-pair count 4-tuples.
* `Cslib.DistributionTesting.ClosenessLowerBound.Internal.poissonPair`: independent pair of
  discrete Poisson distributions.

## Main results

* `Cslib.DistributionTesting.ClosenessLowerBound.Internal.abs_poissonClosenessRule_sub_le`:
  Poissonized coupling bound for two-sample closeness testers.
* `Cslib.DistributionTesting.ClosenessLowerBound.Internal.poissonHist_pair_map_equiv`: product
  factorization of paired Poisson histograms on `Fin m × Bool`.
-/

public section

namespace Cslib.DistributionTesting.ClosenessLowerBound.Internal

open Cslib.Probability.PMF Finset
open scoped BigOperators Cslib.Probability.PMF ENNReal

/-- Discrete Poisson distribution with nonnegative real rate `r` on `ℕ`. -/
noncomputable def poissonPMF (r : ℝ) (hr : 0 ≤ r) : PMF ℕ :=
  ⟨fun n => ENNReal.ofReal (Real.exp (-r) * r ^ n / (n.factorial : ℝ)), by
    have hsum : HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / (n.factorial : ℝ)) 1 := by
      convert (NormedSpace.expSeries_div_hasSum_exp r).mul_left (Real.exp (-r)) using 1
      · funext n
        rw [mul_div_assoc]
      · simp [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    have htsum : ∑' n : ℕ, ENNReal.ofReal (Real.exp (-r) * r ^ n / (n.factorial : ℝ)) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum.summable, hsum.tsum_eq,
        ENNReal.ofReal_one]
    exact htsum ▸ CompleteLattice.summable.hasSum⟩

/-- Real-valued probability mass of `poissonPMF r hr` at `n`. -/
theorem poissonPMF_apply_toReal (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    (poissonPMF r hr n).toReal = Real.exp (-r) * r ^ n / (n.factorial : ℝ) :=
  ENNReal.toReal_ofReal (by positivity)

/-- The rate-`0` Poisson distribution is the point mass at `0`. -/
theorem poissonPMF_zero : poissonPMF 0 le_rfl = PMF.pure 0 := by
  ext n
  ennreal_to_real
  rw [poissonPMF_apply_toReal, PMF.pure_apply]
  cases n <;> simp

/-- Every nonnegative integer has strictly positive mass under `poissonPMF` with positive rate. -/
theorem poissonPMF_apply_pos {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 < (poissonPMF r hr.le n).toReal := by
  rw [poissonPMF_apply_toReal]
  positivity

private theorem hasSum_poissonPMF_mul_descFactorial (r : ℝ) (hr : 0 ≤ r) (d : ℕ) :
    HasSum (fun n : ℕ => (poissonPMF r hr n).toReal * (n.descFactorial d : ℝ)) (r ^ d) := by
  rw [← hasSum_nat_add_iff' d]
  have hzero :
      ∑ n ∈ Finset.range d, (poissonPMF r hr n).toReal * (n.descFactorial d : ℝ) = 0 :=
    Finset.sum_eq_zero fun n hn => by
      simp [Nat.descFactorial_eq_zero_iff_lt.2 (Finset.mem_range.1 hn)]
  rw [hzero, sub_zero]
  have h1 : HasSum (fun n : ℕ => (poissonPMF r hr n).toReal * r ^ d) (r ^ d) := by
    simpa [tsum_toReal] using (summable_toReal (poissonPMF r hr)).hasSum.mul_right (r ^ d)
  convert h1 using 1
  funext n
  rw [poissonPMF_apply_toReal, poissonPMF_apply_toReal]
  have hfac : (n.factorial : ℝ) * ((n + d).descFactorial d : ℝ) = ((n + d).factorial : ℝ) := by
    exact_mod_cast (by simpa using Nat.factorial_mul_descFactorial (Nat.le_add_left d n) :
      n.factorial * (n + d).descFactorial d = (n + d).factorial)
  have hne1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hne2 : ((n + d).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hfac, pow_add]
  field_simp [hne1, hne2]

private theorem hasSum_poissonPMF_sq_sub (r : ℝ) (hr : 0 ≤ r) :
    HasSum (fun n : ℕ => (poissonPMF r hr n).toReal * ((n : ℝ) - r) ^ 2) r := by
  have h0 : HasSum (fun n : ℕ => (poissonPMF r hr n).toReal * r ^ 2) (r ^ 2) := by
    simpa [tsum_toReal] using (summable_toReal (poissonPMF r hr)).hasSum.mul_right (r ^ 2)
  have h1 : HasSum (fun n : ℕ => (poissonPMF r hr n).toReal * (n : ℝ) * (1 - 2 * r))
      (r * (1 - 2 * r)) := by
    simpa [Nat.descFactorial_one, pow_one] using
      (hasSum_poissonPMF_mul_descFactorial r hr 1).mul_right (1 - 2 * r)
  have h2 := hasSum_poissonPMF_mul_descFactorial r hr 2
  convert (h2.add h1).add h0 using 1
  · funext n
    have hdf2 : ((n.descFactorial 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      cases n with
      | zero => simp
      | succ m =>
        simp [Nat.descFactorial_succ]
        ring
    rw [hdf2]
    ring
  · ring

/-- Chebyshev lower-tail bound for `poissonPMF`: if `0 < r` and `k ≤ r / 2`, then
`Pr[N < k] ≤ 4 / r`. -/
private theorem sum_range_poissonPMF_le_four_div {r : ℝ} (hr : 0 < r) {k : ℕ}
    (hk : (k : ℝ) ≤ r / 2) :
    ∑ n ∈ Finset.range k, (poissonPMF r hr.le n).toReal ≤ 4 / r := by
  have hvar := hasSum_poissonPMF_sq_sub r hr.le
  have hle_var : ∑ n ∈ Finset.range k, (poissonPMF r hr.le n).toReal * ((n : ℝ) - r) ^ 2 ≤ r :=
    (hvar.summable.sum_le_tsum (Finset.range k) fun _ _ => by positivity).trans_eq hvar.tsum_eq
  have hlow : (r / 2) ^ 2 * ∑ n ∈ Finset.range k, (poissonPMF r hr.le n).toReal ≤
      ∑ n ∈ Finset.range k, (poissonPMF r hr.le n).toReal * ((n : ℝ) - r) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnlt : (n : ℝ) < r / 2 := by
      have := Finset.mem_range.1 hn
      cast_linarith
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) ENNReal.toReal_nonneg
  rw [le_div_iff₀ hr]
  nlinarith

/-- Normalized finite probability distribution from nonnegative weights with positive total sum. -/
noncomputable def normWeightPMF {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hS : 0 < ∑ a, w a) : PMF α :=
  PMF.ofFintype (fun a => ENNReal.ofReal (w a / ∑ b, w b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => div_nonneg (hw a) hS.le, ← Finset.sum_div,
      div_self hS.ne', ENNReal.ofReal_one])

/-- Real-valued probability mass of `normWeightPMF w hw hS` at `a`. -/
theorem normWeightPMF_apply_toReal {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hS : 0 < ∑ a, w a) (a : α) :
    (normWeightPMF w hw hS a).toReal = w a / ∑ b, w b :=
  ENNReal.toReal_ofReal (div_nonneg (hw a) hS.le)

/-- Independent coordinatewise Poisson histogram `c : α → ℕ` with rates `k * w a`. -/
noncomputable def poissonHist {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (k : ℝ) (hk : 0 ≤ k) : PMF (α → ℕ) :=
  piFintype fun a => poissonPMF (k * w a) (mul_nonneg hk (hw a))

private theorem card_filter_eq_occurrenceCount {α : Type*} [DecidableEq α] {N : ℕ}
    (x : Fin N → α) (a : α) :
    (Finset.univ.filter fun i : Fin N => x i = a).card = occurrenceCount x a := by
  have hR : ((Finset.univ.filter fun i : Fin N => x i = a).card : ℝ) = occurrenceCount x a := by
    rw [occurrenceCount_eq_sum, Finset.sum_boole]
  exact_mod_cast hR

private theorem mem_typeClass_iff_occurrenceCount {α : Type*} [Fintype α] [DecidableEq α]
    {N : ℕ} {c : α → ℕ} {x : Fin N → α} :
    x ∈ typeClass N c ↔ occurrenceCount x = c := by
  simp [mem_typeClass_iff, card_filter_eq_occurrenceCount, funext_iff]

private theorem iid_apply_eq_prod_pow {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) {N : ℕ} (x : Fin N → α) :
    iid p N x = ∏ a : α, (p a) ^ occurrenceCount x a := by
  rw [iid_apply, ← Finset.prod_fiberwise_of_maps_to (g := x) (s := Finset.univ) (t := Finset.univ)
    fun _ _ => Finset.mem_univ _]
  refine Finset.prod_congr rfl fun a _ => ?_
  calc ∏ i ∈ Finset.univ.filter (fun i : Fin N => x i = a), p (x i)
      = ∏ _i ∈ Finset.univ.filter (fun i : Fin N => x i = a), p a :=
        Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
    _ = (p a) ^ occurrenceCount x a := by
        rw [Finset.prod_const, card_filter_eq_occurrenceCount]

private theorem poissonHist_apply_toReal_eq {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (k : ℝ) (hk : 0 ≤ k) (c : α → ℕ) :
    (poissonHist w hw k hk c).toReal =
      Real.exp (-(k * ∑ a, w a)) * k ^ (∑ a, c a) * ∏ a, (w a ^ c a / ((c a).factorial : ℝ)) := by
  rw [poissonHist, piFintype_apply, ENNReal.toReal_prod]
  have hpt (a : α) :
      (poissonPMF (k * w a) (mul_nonneg hk (hw a)) (c a)).toReal =
        (Real.exp (-(k * w a)) * k ^ c a) * (w a ^ c a / ((c a).factorial : ℝ)) := by
    rw [poissonPMF_apply_toReal, mul_pow]
    ring
  simp_rw [hpt, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib,
    ← Finset.mul_sum, Finset.prod_pow_eq_pow_sum]

/-- Exact Poissonization identity: independent coordinatewise `Poisson(k * w a)` counts have the
exact law of the empirical histogram of `N ~ Poisson(k * ∑ w)` i.i.d. draws from
`normWeightPMF w`. -/
private theorem poissonHist_eq_bind_iid {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hS : 0 < ∑ a, w a) (k : ℝ) (hk : 0 ≤ k) :
    poissonHist w hw k hk =
      (poissonPMF (k * ∑ a, w a) (mul_nonneg hk hS.le)).bind fun N =>
        (iid (normWeightPMF w hw hS) N).map (fun x => occurrenceCount x) := by
  ext c
  ennreal_to_real
  set S : ℝ := ∑ a, w a with hS_def
  set N₀ : ℕ := ∑ a, c a with hN₀_def
  rw [bind_apply_eq_of_unique _ (a₀ := N₀) fun N _ hN =>
      map_apply_eq_zero_of_forall_ne _ fun x _ hcx => hN (by rw [← sum_occurrenceCount x, hcx]),
    ENNReal.toReal_mul, poissonPMF_apply_toReal, map_apply_toReal]
  have hterm (x : Fin N₀ → α) :
      (if c = occurrenceCount x then (iid (normWeightPMF w hw hS) N₀ x).toReal else 0) =
        if x ∈ typeClass N₀ c then (∏ a, w a ^ c a) / S ^ N₀ else 0 := by
    have hmem : c = occurrenceCount x ↔ x ∈ typeClass N₀ c := by
      rw [mem_typeClass_iff_occurrenceCount, eq_comm]
    split_ifs with h1 h2 h2
    · rw [iid_apply_eq_prod_pow, ENNReal.toReal_prod, ← h1]
      simp_rw [ENNReal.toReal_pow, normWeightPMF_apply_toReal, div_pow,
        Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
      rfl
    · exact absurd (hmem.1 h1) h2
    · exact absurd (hmem.2 h2) h1
    · rfl
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hmultR : ((typeClass N₀ c).card : ℝ) * ∏ a, ((c a).factorial : ℝ) = (N₀.factorial : ℝ) := by
    exact_mod_cast typeClass_card_mul_prod_factorial N₀ c rfl
  have hfac_ne : (N₀.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N₀)
  have hprod_ne : (∏ a : α, ((c a).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (c a))
  rw [poissonHist_apply_toReal_eq, eq_div_of_mul_eq hprod_ne hmultR, Finset.prod_div_distrib,
    mul_pow, ← hS_def, ← hN₀_def]
  field_simp [hS.ne', hfac_ne, hprod_ne]

/-- Order-unwrapping kernel: if a histogram `c : α → ℕ` has total count `N = ∑ a, c a ≥ k'`, draw
a uniformly random `N`-tuple in `typeClass N c` and return its first `k'` samples; otherwise
return `none`. -/
private noncomputable def samplePrefix {α : Type*} [Fintype α] [DecidableEq α]
    (k' : ℕ) (c : α → ℕ) : PMF (Option (Fin k' → α)) :=
  if h : k' ≤ ∑ a, c a then
    (uniformOfFinset (typeClass (∑ a, c a) c) (typeClass_nonempty _ c rfl)).map
      fun x => some (x ∘ Fin.castLE h)
  else
    PMF.pure none

private theorem samplePrefix_eq_of_sum {α : Type*} [Fintype α] [DecidableEq α]
    {N k' : ℕ} (h : k' ≤ N) (c : α → ℕ) (hsum : ∑ a, c a = N) :
    samplePrefix k' c =
      (uniformOfFinset (typeClass N c) (typeClass_nonempty N c hsum)).map
        fun x => some (x ∘ Fin.castLE h) := by
  subst hsum
  simp [samplePrefix, h]

private theorem iid_bind_uniformOfFinset_typeClass {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) (N : ℕ) :
    (iid p N).bind (fun x =>
      uniformOfFinset (typeClass N (occurrenceCount x))
        (typeClass_nonempty N _ (sum_occurrenceCount x))) = iid p N := by
  ext z
  rw [PMF.bind_apply, tsum_fintype]
  have hmem (x : Fin N → α) :
      z ∈ typeClass N (occurrenceCount x) ↔ x ∈ typeClass N (occurrenceCount z) := by
    rw [mem_typeClass_iff_occurrenceCount, mem_typeClass_iff_occurrenceCount, eq_comm]
  have hterm (x : Fin N → α) :
      iid p N x * uniformOfFinset (typeClass N (occurrenceCount x))
          (typeClass_nonempty N _ (sum_occurrenceCount x)) z =
        if x ∈ typeClass N (occurrenceCount z) then
          iid p N z * ((typeClass N (occurrenceCount z)).card : ℝ≥0∞)⁻¹
        else 0 := by
    rw [uniformOfFinset_apply]
    by_cases hx : x ∈ typeClass N (occurrenceCount z)
    · have hz : z ∈ typeClass N (occurrenceCount x) := (hmem x).2 hx
      have hocc : occurrenceCount x = occurrenceCount z := mem_typeClass_iff_occurrenceCount.1 hx
      rw [ite_eq_left hz, ite_eq_left hx, iid_apply_eq_prod_pow, iid_apply_eq_prod_pow, hocc]
    · have hz : z ∉ typeClass N (occurrenceCount x) := mt (hmem x).1 hx
      rw [ite_eq_right hz, ite_eq_right hx, mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_left_comm]
  have hcard : ((typeClass N (occurrenceCount z)).card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (typeClass_nonempty N _ (sum_occurrenceCount z)).card_pos.ne'
  rw [ENNReal.mul_inv_cancel hcard (ENNReal.natCast_ne_top _), mul_one]

/-- Unwrapping the empirical histogram of `N ≥ k'` i.i.d. samples recovers `k'` exact i.i.d.
samples. -/
private theorem iid_map_occurrenceCount_bind_samplePrefix_of_le {α : Type*} [Fintype α]
    [DecidableEq α] (p : PMF α) {N k' : ℕ} (h : k' ≤ N) :
    ((iid p N).map (fun x => occurrenceCount x)).bind (samplePrefix k') =
      (iid p k').map Option.some := by
  rw [PMF.bind_map]
  have hpt (x : Fin N → α) : samplePrefix k' (occurrenceCount x) =
      (uniformOfFinset (typeClass N (occurrenceCount x))
        (typeClass_nonempty N _ (sum_occurrenceCount x))).map fun z => some (z ∘ Fin.castLE h) :=
    samplePrefix_eq_of_sum h (occurrenceCount x) (sum_occurrenceCount x)
  change (iid p N).bind (fun x => samplePrefix k' (occurrenceCount x)) = _
  simp_rw [hpt]
  have htake : (iid p N).map (fun z : Fin N → α => z ∘ Fin.castLE h) = iid p k' := by
    rw [iid_eq_pi, iid_eq_pi]
    exact pi_map_comp_injective (fun _ : Fin N => p) (Fin.castLE_injective h)
  rw [← PMF.map_bind, iid_bind_uniformOfFinset_typeClass,
    show (fun z : Fin N → α => some (z ∘ Fin.castLE h)) = Option.some ∘ (· ∘ Fin.castLE h) from rfl,
    ← PMF.map_comp, htake]

private theorem iid_map_occurrenceCount_bind_samplePrefix_of_lt {α : Type*} [Fintype α]
    [DecidableEq α] (p : PMF α) {N k' : ℕ} (h : N < k') :
    ((iid p N).map (fun x => occurrenceCount x)).bind (samplePrefix k') = PMF.pure none := by
  rw [PMF.bind_map]
  have hpt (x : Fin N → α) : samplePrefix k' (occurrenceCount x) = PMF.pure none := by
    have hnot : ¬ k' ≤ ∑ a, occurrenceCount x a := by
      rw [sum_occurrenceCount]
      omega
    simp [samplePrefix, hnot]
  change (iid p N).bind (fun x => samplePrefix k' (occurrenceCount x)) = PMF.pure none
  simp_rw [hpt]
  exact PMF.bind_const _ _

/-- Histogram-level randomized decision rule induced by a fixed-sample `k'`-closeness tester `T`.
It unwraps `k'` prefix samples from each histogram when both have total count `≥ k'` and runs `T`,
returning `false` otherwise. -/
noncomputable def poissonClosenessRule {α : Type*} [Fintype α] [DecidableEq α] {k' : ℕ}
    (T : (Fin k' → α) → (Fin k' → α) → PMF Bool) (c₁ c₂ : α → ℕ) : PMF Bool :=
  (samplePrefix k' c₁).bind fun ox =>
    (samplePrefix k' c₂).bind fun oy =>
      match ox, oy with
      | some x, some y => T x y
      | _, _ => PMF.pure false

private theorem tsum_ite_le_poissonPMF (r : ℝ) (hr : 0 ≤ r) (k' : ℕ) :
    ∑' N : ℕ, (if k' ≤ N then (poissonPMF r hr N).toReal else 0) =
      1 - ∑ n ∈ Finset.range k', (poissonPMF r hr n).toReal := by
  have hs := summable_toReal (poissonPMF r hr)
  have hsplit := hs.sum_add_tsum_nat_add k'
  rw [tsum_toReal] at hsplit
  have hite_sum : Summable fun N : ℕ => if k' ≤ N then (poissonPMF r hr N).toReal else 0 :=
    hs.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
  have hshift := hite_sum.sum_add_tsum_nat_add k'
  have hz : ∑ n ∈ Finset.range k', (if k' ≤ n then (poissonPMF r hr n).toReal else 0) = 0 :=
    Finset.sum_eq_zero fun n hn => by simp [Nat.not_le.2 (Finset.mem_range.1 hn)]
  simp only [hz, zero_add, Nat.le_add_left, ↓reduceIte] at hshift
  linarith

private theorem poissonHist_bind_samplePrefix_some {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hS : 0 < ∑ a, w a) (k : ℝ) (hk : 0 ≤ k) (k' : ℕ)
    (x : Fin k' → α) :
    (((poissonHist w hw k hk).bind (samplePrefix k')) (some x)).toReal =
      (1 - ∑ n ∈ Finset.range k',
        (poissonPMF (k * ∑ a, w a) (mul_nonneg hk hS.le) n).toReal) *
        (iid (normWeightPMF w hw hS) k' x).toReal := by
  set r : ℝ := k * ∑ a, w a
  have hr : 0 ≤ r := mul_nonneg hk hS.le
  set p := normWeightPMF w hw hS
  have hPeq : (poissonHist w hw k hk).bind (samplePrefix k') =
      (poissonPMF r hr).bind fun N =>
        if k' ≤ N then (iid p k').map Option.some else PMF.pure none := by
    rw [poissonHist_eq_bind_iid w hw hS k hk, PMF.bind_bind]
    congr 1 with N : 1
    split_ifs with h
    · exact iid_map_occurrenceCount_bind_samplePrefix_of_le p h
    · exact iid_map_occurrenceCount_bind_samplePrefix_of_lt p (Nat.lt_of_not_ge h)
  rw [hPeq, bind_apply_toReal_tsum]
  have hpt : (fun N : ℕ => (poissonPMF r hr N).toReal *
      ((if k' ≤ N then (iid p k').map Option.some else PMF.pure none) (some x)).toReal) =
      fun N => (if k' ≤ N then (poissonPMF r hr N).toReal else 0) * (iid p k' x).toReal := by
    funext N
    split_ifs with hN <;> simp [PMF.map_apply]
  rw [hpt, tsum_mul_right, tsum_ite_le_poissonPMF]

private theorem poissonClosenessRule_bind_eq_mul_acceptProb₂ {α : Type*} [Fintype α] [DecidableEq α]
    {k' : ℕ} (T : (Fin k' → α) → (Fin k' → α) → PMF Bool)
    (w₁ w₂ : α → ℝ) (hw₁ : ∀ a, 0 ≤ w₁ a) (hw₂ : ∀ a, 0 ≤ w₂ a)
    (hS₁ : 0 < ∑ a, w₁ a) (hS₂ : 0 < ∑ a, w₂ a) {k : ℝ} (hk : 0 ≤ k) :
    (((poissonHist w₁ hw₁ k hk).bind fun c₁ =>
        (poissonHist w₂ hw₂ k hk).bind fun c₂ => poissonClosenessRule T c₁ c₂) true).toReal =
      (1 - ∑ n ∈ Finset.range k',
          (poissonPMF (k * ∑ a, w₁ a) (mul_nonneg hk hS₁.le) n).toReal) *
      (1 - ∑ n ∈ Finset.range k',
          (poissonPMF (k * ∑ a, w₂ a) (mul_nonneg hk hS₂.le) n).toReal) *
        acceptProb₂ T (normWeightPMF w₁ hw₁ hS₁) (normWeightPMF w₂ hw₂ hS₂) := by
  set P₁ := (poissonHist w₁ hw₁ k hk).bind (samplePrefix k')
  set P₂ := (poissonHist w₂ hw₂ k hk).bind (samplePrefix k')
  have hbind : ((poissonHist w₁ hw₁ k hk).bind fun c₁ =>
      (poissonHist w₂ hw₂ k hk).bind fun c₂ => poissonClosenessRule T c₁ c₂) =
      P₁.bind fun ox => P₂.bind fun oy => match ox, oy with
        | some x, some y => T x y
        | _, _ => PMF.pure false := by
    dsimp only [poissonClosenessRule, P₁, P₂]
    pmf_swap
  rw [hbind, bind_apply_toReal, Fintype.sum_option]
  have hnone : (P₂.bind (fun oy => match (none : Option (Fin k' → α)), oy with
        | some x, some y => T x y | _, _ => PMF.pure false) true).toReal = 0 := by
    rw [bind_apply_toReal]
    exact Finset.sum_eq_zero fun oy _ => by cases oy <;> simp
  have hsome (x : Fin k' → α) :
      (P₂.bind (fun oy => match some x, oy with
        | some x, some y => T x y | _, _ => PMF.pure false) true).toReal =
      ∑ y : Fin k' → α, (P₂ (some y)).toReal * (T x y true).toReal := by
    rw [bind_apply_toReal, Fintype.sum_option]
    simp
  rw [hnone, mul_zero, zero_add]
  simp_rw [hsome, acceptProb₂_eq_sum]
  dsimp only [P₁, P₂]
  simp_rw [poissonHist_bind_samplePrefix_some w₁ hw₁ hS₁ k hk k',
    poissonHist_bind_samplePrefix_some w₂ hw₂ hS₂ k hk k', Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Poissonized coupling bound for closeness testers: running `poissonClosenessRule T` on
independent `poissonHist` histograms of `(w₁, w₂)` at rate `k` agrees with `acceptProb₂ T` on the
normalized distributions `(normWeightPMF w₁, normWeightPMF w₂)` up to the Chebyshev lower-tail
failure probability `4 / (k * ∑ w₁) + 4 / (k * ∑ w₂)`. -/
theorem abs_poissonClosenessRule_sub_le {α : Type*} [Fintype α] [DecidableEq α]
    {k' : ℕ} (T : (Fin k' → α) → (Fin k' → α) → PMF Bool)
    (w₁ w₂ : α → ℝ) (hw₁ : ∀ a, 0 ≤ w₁ a) (hw₂ : ∀ a, 0 ≤ w₂ a)
    (hS₁ : 0 < ∑ a, w₁ a) (hS₂ : 0 < ∑ a, w₂ a) {k : ℝ} (hk : 0 < k)
    (hk₁ : (k' : ℝ) ≤ k * (∑ a, w₁ a) / 2) (hk₂ : (k' : ℝ) ≤ k * (∑ a, w₂ a) / 2) :
    |(((poissonHist w₁ hw₁ k hk.le).bind fun c₁ =>
        (poissonHist w₂ hw₂ k hk.le).bind fun c₂ =>
          poissonClosenessRule T c₁ c₂) true).toReal -
      acceptProb₂ T (normWeightPMF w₁ hw₁ hS₁) (normWeightPMF w₂ hw₂ hS₂)| ≤
      4 / (k * ∑ a, w₁ a) + 4 / (k * ∑ a, w₂ a) := by
  rw [poissonClosenessRule_bind_eq_mul_acceptProb₂ T w₁ w₂ hw₁ hw₂ hS₁ hS₂ hk.le]
  set q₁ := ∑ n ∈ Finset.range k',
    (poissonPMF (k * ∑ a, w₁ a) (mul_nonneg hk.le hS₁.le) n).toReal
  set q₂ := ∑ n ∈ Finset.range k',
    (poissonPMF (k * ∑ a, w₂ a) (mul_nonneg hk.le hS₂.le) n).toReal
  have hq (r : ℝ) (hr : 0 < r) (hkr : (k' : ℝ) ≤ r / 2) :
      0 ≤ ∑ n ∈ Finset.range k', (poissonPMF r hr.le n).toReal ∧
      ∑ n ∈ Finset.range k', (poissonPMF r hr.le n).toReal ≤ 1 ∧
      ∑ n ∈ Finset.range k', (poissonPMF r hr.le n).toReal ≤ 4 / r :=
    ⟨Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg,
      (summable_toReal (poissonPMF r hr.le)).sum_le_tsum (Finset.range k')
        (fun _ _ => ENNReal.toReal_nonneg) |>.trans_eq (tsum_toReal _),
      sum_range_poissonPMF_le_four_div hr hkr⟩
  have ⟨hq₁0, hq₁1, hq₁t⟩ : 0 ≤ q₁ ∧ q₁ ≤ 1 ∧ q₁ ≤ 4 / (k * ∑ a, w₁ a) :=
    hq (k * ∑ a, w₁ a) (mul_pos hk hS₁) (by linarith)
  have ⟨hq₂0, hq₂1, hq₂t⟩ : 0 ≤ q₂ ∧ q₂ ≤ 1 ∧ q₂ ≤ 4 / (k * ∑ a, w₂ a) :=
    hq (k * ∑ a, w₂ a) (mul_pos hk hS₂) (by linarith)
  have hacc0 := acceptProb₂_nonneg T (normWeightPMF w₁ hw₁ hS₁) (normWeightPMF w₂ hw₂ hS₂)
  have hacc1 := acceptProb₂_le_one T (normWeightPMF w₁ hw₁ hS₁) (normWeightPMF w₂ hw₂ hS₂)
  have hprod_le : (1 - q₁) * (1 - q₂) ≤ 1 := by nlinarith
  have hprod_ge : 1 - (q₁ + q₂) ≤ (1 - q₁) * (1 - q₂) := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith

/-- Equivalence reorganizing a pair of histograms on `Fin m × Bool` into per-pair 4-tuples of
counts `Fin m → (ℕ × ℕ) × (ℕ × ℕ)`. -/
def pairHistEquiv (m : ℕ) :
    ((Fin m × Bool → ℕ) × (Fin m × Bool → ℕ)) ≃ (Fin m → (ℕ × ℕ) × (ℕ × ℕ)) where
  toFun
    | (c₁, c₂) => fun j => ((c₁ (j, false), c₁ (j, true)), (c₂ (j, false), c₂ (j, true)))
  invFun h :=
    (fun ⟨j, b⟩ => match h j with | ((x₀, x₁), _) => if b then x₁ else x₀,
     fun ⟨j, b⟩ => match h j with | (_, (y₀, y₁)) => if b then y₁ else y₀)
  left_inv
    | (c₁, c₂) => by ext ⟨j, b⟩ <;> cases b <;> rfl
  right_inv _ := rfl

/-- Independent pair of discrete Poisson distributions with rates `r₀` and `r₁`. -/
noncomputable def poissonPair (r₀ r₁ : ℝ) (h₀ : 0 ≤ r₀) (h₁ : 0 ≤ r₁) : PMF (ℕ × ℕ) :=
  (poissonPMF r₀ h₀).bind fun x₀ => (poissonPMF r₁ h₁).map (x₀, ·)

/-- Pointwise mass of `poissonPair`. -/
theorem poissonPair_apply (r₀ r₁ : ℝ) (h₀ : 0 ≤ r₀) (h₁ : 0 ≤ r₁) (p : ℕ × ℕ) :
    poissonPair r₀ r₁ h₀ h₁ p = poissonPMF r₀ h₀ p.1 * poissonPMF r₁ h₁ p.2 :=
  bind_map_prodMk_apply _ _ p

/-- Paired independent `poissonHist` laws on `Fin m × Bool` factor through `pairHistEquiv m` into
an independent `piFin` product over `Fin m`. -/
theorem poissonHist_pair_map_equiv {m : ℕ}
    (w₁ w₂ : Fin m × Bool → ℝ) (hw₁ : ∀ a, 0 ≤ w₁ a) (hw₂ : ∀ a, 0 ≤ w₂ a)
    (k : ℝ) (hk : 0 ≤ k) :
    ((poissonHist w₁ hw₁ k hk).bind fun c₁ =>
      (poissonHist w₂ hw₂ k hk).map fun c₂ => pairHistEquiv m (c₁, c₂)) =
    piFin fun j : Fin m =>
      (poissonPair (k * w₁ (j, false)) (k * w₁ (j, true))
        (mul_nonneg hk (hw₁ _)) (mul_nonneg hk (hw₁ _))).bind fun x =>
      (poissonPair (k * w₂ (j, false)) (k * w₂ (j, true))
        (mul_nonneg hk (hw₂ _)) (mul_nonneg hk (hw₂ _))).map (x, ·) := by
  ext h
  set c₁ := ((pairHistEquiv m).symm h).1
  set c₂ := ((pairHistEquiv m).symm h).2
  have hLHS : ((poissonHist w₁ hw₁ k hk).bind fun d₁ =>
      (poissonHist w₂ hw₂ k hk).map fun d₂ => pairHistEquiv m (d₁, d₂)) h =
      poissonHist w₁ hw₁ k hk c₁ * poissonHist w₂ hw₂ k hk c₂ :=
    bind_map_apply_eq_of_unique _ (by simp [c₁, c₂]) fun d₁ _ d₂ _ hEq => by
      have := congrArg (pairHistEquiv m).symm hEq
      simp only [Equiv.symm_apply_apply] at this
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  rw [hLHS, poissonHist, poissonHist, piFintype_apply, piFintype_apply, Fintype.prod_prod_type,
    Fintype.prod_prod_type, piFin_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.prod_bool, Fintype.prod_bool, bind_map_prodMk_apply, poissonPair_apply,
    poissonPair_apply]
  rcases hj : h j with ⟨⟨a₀, a₁⟩, ⟨b₀, b₁⟩⟩
  have hc₁ : c₁ (j, true) = a₁ ∧ c₁ (j, false) = a₀ := by simp [c₁, pairHistEquiv, hj]
  have hc₂ : c₂ (j, true) = b₁ ∧ c₂ (j, false) = b₀ := by simp [c₂, pairHistEquiv, hj]
  rw [hc₁.1, hc₁.2, hc₂.1, hc₂.2]
  ring

end Cslib.DistributionTesting.ClosenessLowerBound.Internal
