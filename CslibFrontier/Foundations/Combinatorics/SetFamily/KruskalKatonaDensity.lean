/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card

import CslibFrontier.Foundations.Data.Fin.Counting
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kruskal–Katona Slice-Density Inequalities on Hypercube Layers

This module formalizes uniform slice measures, one-step upper and lower shadows on layers
`Cslib.BitString.weightLayer n k` of the Boolean hypercube `Cslib.BitString n`, and the
real-exponent and additive-logarithmic slice-density corollaries of the Kruskal–Katona theorem
[ODonnellWimmer2013; Katona1968; Kruskal1963].

## Relation to exact Kruskal–Katona and Mathlib

The classical Kruskal–Katona theorem [Kruskal1963; Katona1968] (§2, Theorem 1, p. 189 of
[Katona1968]) characterizes the exact minimum shadow cardinality via cascade representations;
Mathlib already formalizes both that exact colexicographic form (`Finset.kruskal_katona`) and
Lovász's binomial form (`Finset.kruskal_katona_lovasz_form`) on `Finset (Finset (Fin n))` in
`Mathlib.Combinatorics.SetFamily.KruskalKatona`.

The slice-density inequalities proved here are strictly weaker consequences of exact
Kruskal–Katona, stated on hypercube layers in [ODonnellWimmer2013] (§1.2, p. 3, "Kruskal-Katona
Corollary", credited there to Bollobás and Thomason, *Combinatorica* 7(1):35–38, 1987):
`μ_{k + 1}(∂^u A) ≥ μ_k(A)^{1 - 1 / (n - k)} ≥ μ_k(A) + μ_k(A) ln(1 / μ_k(A)) / (n - k)`,
together with the dual lower-shadow inequality in footnote 5 (p. 3):
`μ_{k - 1}(∂^d A) ≥ μ_k(A)^{1 - 1 / k}`.
Here `kruskalKatona_upper_sharp` (`k + 2 ≤ n`) and `kruskalKatona_lower_sharp` (`2 ≤ k ≤ n`)
prove the two real-exponent inequalities; their hypotheses exclude the exponent-0 endpoints
`k = n - 1` and `k = 1`, where `0 ^ 0 = 1` in Lean fails when `A ∩ BitString.weightLayer n k = ∅`.
`kruskalKatona_upper_add_log` (`k < n`) proves the additive-logarithmic upper-shadow bound
`μ_k(A) + μ_k(A) ln(1 / μ_k(A)) / (n - k) ≤ μ_{k + 1}(∂^u A)` across all `k < n`, including the
endpoint `k = n - 1` and empty families.

## Representation choice (`Cslib.BitString n` vs `Finset (Finset (Fin n))`)

Mathlib's `Mathlib.Combinatorics.SetFamily.Shadow` defines `Finset.shadow` (`∂`) and
`Finset.upShadow` (`∂⁺`) on `Finset (Finset α)` over arbitrary subset sizes without restricting to
a single layer. Here we define `sliceMeasure`, `upperShadow`, and `lowerShadow` directly on
`Finset (BitString n)` and `Cslib.BitString.weightLayer n k` because Boolean-function analysis,
hypercube isoperimetry, and circuit/communication lower bounds in CSLib (e.g.,
`BitString.weightLayer` in `Khrapchenko` and `TopDown/Majority`, and the O'Donnell–Wimmer
slice-density framework [ODonnellWimmer2013]) operate natively on `BitString n` with its pointwise
Boolean order. Restricting inputs to `BitString.weightLayer n k` inside each operation avoids
`BitString.supportEquiv` conversions, keeps the shadow operators computable, and lets every density
inequality hold unconditionally for arbitrary `A : Finset (BitString n)` without requiring
`A ⊆ weightLayer n k`.

## Main definitions

* `Cslib.Combinatorics.SetFamily.sliceMeasure`: uniform slice density
  `|A ∩ BitString.weightLayer n k| / C(n, k)`.
* `Cslib.Combinatorics.SetFamily.upperShadow`, `Cslib.Combinatorics.SetFamily.lowerShadow`:
  computable one-step upper and lower shadows of `A ∩ BitString.weightLayer n k`.

## Main results

* `Cslib.Combinatorics.SetFamily.kruskalKatona_lower_sharp`:
  `μ_k(A) ^ (1 - 1 / k) ≤ μ_{k - 1}(∂^d A)` for `2 ≤ k ≤ n`.
* `Cslib.Combinatorics.SetFamily.kruskalKatona_upper_sharp`:
  `μ_k(A) ^ (1 - 1 / (n - k)) ≤ μ_{k + 1}(∂^u A)` for `k + 2 ≤ n`.
* `Cslib.Combinatorics.SetFamily.kruskalKatona_upper_add_log`:
  `μ_k(A) + μ_k(A) * ln(1 / μ_k(A)) / (n - k) ≤ μ_{k + 1}(∂^u A)` for `k < n`.

## References

* [R. O'Donnell, K. Wimmer, *KKL, Kruskal–Katona, and Monotone Nets*][ODonnellWimmer2013]
* [G. O. H. Katona, *A Theorem of Finite Sets*][Katona1968]
* [J. B. Kruskal, *The Number of Simplices in a Complex*][Kruskal1963]
-/

public section

open Cslib.ForMathlib.Fin (card_filter_zero_tail)

namespace Cslib.Combinatorics.SetFamily

open Finset Cslib

/-- The uniform measure `μ_k(A) = |A ∩ weightLayer n k| / binom(n, k)` of a family `A` on
layer `k` of the `n`-dimensional Boolean hypercube. -/
noncomputable def sliceMeasure (n k : ℕ) (A : Finset (BitString n)) : ℝ :=
  ((A ∩ BitString.weightLayer n k).card : ℝ) / (n.choose k : ℝ)

theorem sliceMeasure_eq (n k : ℕ) (A : Finset (BitString n)) :
    sliceMeasure n k A = ((A ∩ BitString.weightLayer n k).card : ℝ) / (n.choose k : ℝ) := by
  unfold sliceMeasure; rfl

/-- The one-step upper shadow
`∂^u A = {y ∈ weightLayer n (k + 1) | ∃ x ∈ A ∩ weightLayer n k, x < y}`.
Elements of `A` outside `BitString.weightLayer n k` are ignored. -/
@[expose] def upperShadow (n k : ℕ) (A : Finset (BitString n)) : Finset (BitString n) :=
  (BitString.weightLayer n (k + 1)).filter fun y ↦
    ∃ x ∈ A ∩ BitString.weightLayer n k, (∀ i, x i ≤ y i) ∧ x ≠ y

theorem mem_upperShadow {n k : ℕ} {A : Finset (BitString n)} {y : BitString n} :
    y ∈ upperShadow n k A ↔
      y ∈ BitString.weightLayer n (k + 1) ∧ ∃ x ∈ A, x ∈ BitString.weightLayer n k ∧ x < y := by
  simp only [upperShadow, Finset.mem_filter, Finset.mem_inter, and_assoc, ← Pi.le_def,
    ← lt_iff_le_and_ne]

/-- The one-step lower shadow
`∂^d A = {y ∈ weightLayer n (k - 1) | ∃ x ∈ A ∩ weightLayer n k, y < x}`.
Elements of `A` outside `BitString.weightLayer n k` are ignored. -/
@[expose] def lowerShadow (n k : ℕ) (A : Finset (BitString n)) : Finset (BitString n) :=
  (BitString.weightLayer n (k - 1)).filter fun y ↦
    ∃ x ∈ A ∩ BitString.weightLayer n k, (∀ i, y i ≤ x i) ∧ y ≠ x

theorem mem_lowerShadow {n k : ℕ} {A : Finset (BitString n)} {y : BitString n} :
    y ∈ lowerShadow n k A ↔
      y ∈ BitString.weightLayer n (k - 1) ∧ ∃ x ∈ A, x ∈ BitString.weightLayer n k ∧ y < x := by
  simp only [lowerShadow, Finset.mem_filter, Finset.mem_inter, and_assoc, ← Pi.le_def,
    ← lt_iff_le_and_ne]

/-! ### Basic slice-measure and shadow interface -/

theorem sliceMeasure_nonneg (n k : ℕ) (A : Finset (BitString n)) :
    0 ≤ sliceMeasure n k A := by
  rw [sliceMeasure_eq]
  positivity

theorem sliceMeasure_le_one {n k : ℕ} (hk : k ≤ n) (A : Finset (BitString n)) :
    sliceMeasure n k A ≤ 1 := by
  rw [sliceMeasure_eq, div_le_one (Nat.cast_pos.2 (Nat.choose_pos hk))]
  have hcard : (A ∩ BitString.weightLayer n k).card ≤ n.choose k := by
    rw [← BitString.card_weightLayer]
    exact Finset.card_le_card Finset.inter_subset_right
  exact_mod_cast hcard

theorem sliceMeasure_mono {n k : ℕ} {A B : Finset (BitString n)} (h : A ⊆ B) :
    sliceMeasure n k A ≤ sliceMeasure n k B := by
  rw [sliceMeasure_eq, sliceMeasure_eq]
  gcongr

theorem sliceMeasure_of_subset {n k : ℕ} {A : Finset (BitString n)}
    (hA : A ⊆ BitString.weightLayer n k) :
    sliceMeasure n k A = (A.card : ℝ) / (n.choose k : ℝ) := by
  rw [sliceMeasure_eq, Finset.inter_eq_left.2 hA]

theorem sliceMeasure_inter_weightLayer (n k : ℕ) (A : Finset (BitString n)) :
    sliceMeasure n k (A ∩ BitString.weightLayer n k) = sliceMeasure n k A := by
  rw [sliceMeasure_eq, sliceMeasure_eq, Finset.inter_assoc, Finset.inter_self]

theorem sliceMeasure_empty (n k : ℕ) : sliceMeasure n k ∅ = 0 := by
  simp [sliceMeasure_eq]

theorem lowerShadow_inter_weightLayer (n k : ℕ) (A : Finset (BitString n)) :
    lowerShadow n k (A ∩ BitString.weightLayer n k) = lowerShadow n k A := by
  rw [lowerShadow, lowerShadow, Finset.inter_assoc, Finset.inter_self]

theorem upperShadow_inter_weightLayer (n k : ℕ) (A : Finset (BitString n)) :
    upperShadow n k (A ∩ BitString.weightLayer n k) = upperShadow n k A := by
  rw [upperShadow, upperShadow, Finset.inter_assoc, Finset.inter_self]

/-! ### Private bitwise complementation duality helpers -/

private theorem compl_mem_weightLayer {n k : ℕ} (hk : k ≤ n) {x : BitString n} :
    xᶜ ∈ BitString.weightLayer n (n - k) ↔ x ∈ BitString.weightLayer n k := by
  rw [BitString.mem_weightLayer, BitString.mem_weightLayer]
  have hw : BitString.weight xᶜ = n - BitString.weight x := by
    change BitString.weight (fun i ↦ !(x i)) = n - BitString.weight x
    simpa [Fintype.card_fin] using BitString.weight_not x
  have hx := BitString.weight_le_length x
  omega

private theorem sliceMeasure_image_compl {n k : ℕ} (hk : k ≤ n)
    (A : Finset (BitString n)) :
    sliceMeasure n (n - k) (A.image compl) = sliceMeasure n k A := by
  rw [sliceMeasure_eq, sliceMeasure_eq, Nat.choose_symm hk]
  congr 1
  have heq : (A.image compl) ∩ BitString.weightLayer n (n - k) =
      (A ∩ BitString.weightLayer n k).image compl := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hxA, rfl⟩, hys⟩
      exact ⟨x, ⟨hxA, (compl_mem_weightLayer hk).1 hys⟩, rfl⟩
    · rintro ⟨x, ⟨hxA, hxs⟩, rfl⟩
      exact ⟨⟨x, hxA, rfl⟩, (compl_mem_weightLayer hk).2 hxs⟩
  rw [heq, Finset.card_image_of_injective _ compl_injective]

private theorem upperShadow_image_compl {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (A : Finset (BitString n)) :
    upperShadow n (n - k) (A.image compl) = (lowerShadow n k A).image compl := by
  have hnk : n - k + 1 = n - (k - 1) := by omega
  ext y
  rw [mem_upperShadow, Finset.mem_image]
  constructor
  · rintro ⟨hys, ⟨z, hzA, hzs, hzy⟩⟩
    rcases Finset.mem_image.1 hzA with ⟨x, hxA, rfl⟩
    refine ⟨yᶜ, ?_, compl_compl y⟩
    rw [mem_lowerShadow]
    refine ⟨?_, ⟨x, hxA, (compl_mem_weightLayer hkn).1 hzs, ?_⟩⟩
    · rw [hnk] at hys
      have hys' : yᶜᶜ ∈ BitString.weightLayer n (n - (k - 1)) := by
        rwa [compl_compl y]
      exact (compl_mem_weightLayer (k := k - 1) (by omega)).1 hys'
    · rwa [← compl_lt_compl_iff_lt, compl_compl]
  · rintro ⟨z, hz, rfl⟩
    rw [mem_lowerShadow] at hz
    rcases hz with ⟨hzs, ⟨x, hxA, hxs, hzx⟩⟩
    refine ⟨?_, ⟨xᶜ, Finset.mem_image_of_mem _ hxA,
      (compl_mem_weightLayer hkn).2 hxs, compl_lt_compl_iff_lt.2 hzx⟩⟩
    rw [hnk]
    exact (compl_mem_weightLayer (k := k - 1) (by omega)).2 hzs

private theorem lowerShadow_image_compl {n k : ℕ} (hkn : k < n)
    (A : Finset (BitString n)) :
    lowerShadow n (n - k) (A.image compl) = (upperShadow n k A).image compl := by
  have h := upperShadow_image_compl (n := n) (k := n - k) (by omega) (Nat.sub_le n k)
    (A.image compl)
  rw [Nat.sub_sub_self hkn.le, Finset.image_image] at h
  simp only [Function.comp_def, compl_compl, Finset.image_id'] at h
  have h' := congrArg (Finset.image compl) h
  rw [Finset.image_image] at h'
  simp only [Function.comp_def, compl_compl, Finset.image_id'] at h'
  exact h'.symm

/-! ### Density form of the Kruskal–Katona theorem -/

/-- Elementary weighted AM-GM inequality `u · v^{k - 1} ≤ ((u + (k - 1) · v) / k)^k` for
`u, v ≥ 0` and `k ≥ 1`, derived from Mathlib's `Real.geom_mean_le_arith_mean2_weighted`. -/
private theorem weighted_am_gm_nat {k : ℕ} (hk : 1 ≤ k) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u * v ^ (k - 1) ≤ ((u + ((k - 1 : ℕ) : ℝ) * v) / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  set w₁ : ℝ := (k : ℝ)⁻¹
  set w₂ : ℝ := ((k - 1 : ℕ) : ℝ) / (k : ℝ)
  have hw : w₁ + w₂ = 1 := by
    dsimp only [w₁, w₂]
    rw [Nat.cast_sub hk, Nat.cast_one]
    field_simp [hkpos.ne']
    ring
  have ham := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ w₁)
    (by positivity : 0 ≤ w₂) hu hv hw
  have hpow := pow_le_pow_left₀ (by positivity) ham k
  have hlhs : (u ^ w₁ * v ^ w₂) ^ k = u * v ^ (k - 1) := by
    rw [mul_pow, ← Real.rpow_natCast (u ^ w₁), ← Real.rpow_mul hu,
      ← Real.rpow_natCast (v ^ w₂), ← Real.rpow_mul hv]
    dsimp only [w₁, w₂]
    rw [inv_mul_cancel₀ hkpos.ne', Real.rpow_one, div_mul_cancel₀ _ hkpos.ne', Real.rpow_natCast]
  have hrhs : w₁ * u + w₂ * v = (u + ((k - 1 : ℕ) : ℝ) * v) / (k : ℝ) := by
    dsimp only [w₁, w₂]; field_simp [hkpos.ne']
  rwa [hlhs, hrhs] at hpow

/-- Key algebraic step for the Kruskal–Katona induction:
for `2 ≤ k < N` and `a₀, a₁, b₀, b₁ ≥ 0` satisfying `a₀^{k - 1} ≤ b₀^k` and
`a₁^{k - 1} ≤ b₀ · b₁^{k - 1}`,
`N · ((N - k) a₀ + k a₁)^{k - 1} ≤ ((N - k + 1) b₀ + (k - 1) b₁)^k`. -/
private theorem kk_induction_alg {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k < N)
    {a₀ a₁ b₀ b₁ : ℝ} (ha₀0 : 0 ≤ a₀) (ha₁0 : 0 ≤ a₁) (hb₀0 : 0 ≤ b₀) (hb₁0 : 0 ≤ b₁)
    (ha₀ : a₀ ^ (k - 1) ≤ b₀ ^ k) (ha₁ : a₁ ^ (k - 1) ≤ b₀ * b₁ ^ (k - 1)) :
    (N : ℝ) * (((N - k : ℕ) : ℝ) * a₀ + (k : ℝ) * a₁) ^ (k - 1) ≤
      (((N - k + 1 : ℕ) : ℝ) * b₀ + ((k - 1 : ℕ) : ℝ) * b₁) ^ k := by
  rcases eq_or_lt_of_le hb₀0 with rfl | hb₀pos
  · have ha₀z : a₀ = 0 := eq_zero_of_pow_eq_zero <|
      le_antisymm (ha₀.trans (by simp [zero_pow (by omega : k ≠ 0)])) (pow_nonneg ha₀0 _)
    have ha₁z : a₁ = 0 := eq_zero_of_pow_eq_zero <|
      le_antisymm (ha₁.trans (by simp)) (pow_nonneg ha₁0 _)
    simp only [ha₀z, ha₁z, mul_zero, add_zero, zero_pow (by omega : k - 1 ≠ 0)]
    positivity
  · set t : ℝ := b₀ ^ (((k - 1 : ℕ) : ℝ)⁻¹)
    have htpos : 0 < t := Real.rpow_pos_of_pos hb₀pos _
    have htpow : t ^ (k - 1) = b₀ := by
      have : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      real_log [t]
    have ha₀_le : a₀ ≤ b₀ * t :=
      le_of_pow_le_pow_left₀ (by omega : k - 1 ≠ 0) (by positivity) <| by
        rw [mul_pow, htpow, ← pow_succ, show k - 1 + 1 = k by omega]
        exact ha₀
    have ha₁_le : a₁ ≤ b₁ * t :=
      le_of_pow_le_pow_left₀ (by omega : k - 1 ≠ 0) (by positivity) <| by
        rw [mul_pow, htpow, mul_comm _ b₀]
        exact ha₁
    set A : ℝ := ((N - k : ℕ) : ℝ) * a₀ + (k : ℝ) * a₁
    set U : ℝ := (N : ℝ) * b₀
    set V : ℝ := A / t
    have hV_le : V ≤ ((N - k : ℕ) : ℝ) * b₀ + (k : ℝ) * b₁ := by
      rw [div_le_iff₀ htpos]
      have h1 := mul_le_mul_of_nonneg_left ha₀_le (Nat.cast_nonneg (α := ℝ) (N - k))
      have h2 := mul_le_mul_of_nonneg_left ha₁_le (Nat.cast_nonneg (α := ℝ) k)
      dsimp only [A]
      linarith
    have havg_le : (U + ((k - 1 : ℕ) : ℝ) * V) / (k : ℝ) ≤
        ((N - k + 1 : ℕ) : ℝ) * b₀ + ((k - 1 : ℕ) : ℝ) * b₁ := by
      rw [div_le_iff₀ (Nat.cast_pos.2 (by omega : 0 < k))]
      have hmul := mul_le_mul_of_nonneg_left hV_le (Nat.cast_nonneg (α := ℝ) (k - 1))
      have hid : (N : ℝ) * b₀ + ((k - 1 : ℕ) : ℝ) * (((N - k : ℕ) : ℝ) * b₀ + (k : ℝ) * b₁) =
          (((N - k + 1 : ℕ) : ℝ) * b₀ + ((k - 1 : ℕ) : ℝ) * b₁) * (k : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_add, Nat.cast_sub hkN.le, Nat.cast_one]
        ring
      dsimp only [U]
      linarith
    have hUV : U * V ^ (k - 1) = (N : ℝ) * A ^ (k - 1) := by
      dsimp only [U, V]
      rw [div_pow, htpow, mul_assoc, mul_div_cancel₀ _ hb₀pos.ne']
    calc (N : ℝ) * A ^ (k - 1) = U * V ^ (k - 1) := hUV.symm
      _ ≤ ((U + ((k - 1 : ℕ) : ℝ) * V) / (k : ℝ)) ^ k :=
        weighted_am_gm_nat (by omega) (by positivity) (by positivity)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) havg_le k

/-- The fiber `{u : BitString n | Fin.cons b u ∈ S}` obtained by fixing the first coordinate. -/
private def sliceCons {n : ℕ} (b : Bool) (S : Finset (BitString (n + 1))) : Finset (BitString n) :=
  Finset.univ.filter fun u ↦ Fin.cons b u ∈ S

private theorem card_eq_card_sliceCons {n : ℕ} (S : Finset (BitString (n + 1))) :
    S.card = (sliceCons false S).card + (sliceCons true S).card := by
  have h := card_filter_zero_tail (fun a u ↦ Fin.cons a u ∈ S)
  simpa [sliceCons, Fintype.sum_bool, Finset.filter_mem_eq_inter, add_comm] using h

private theorem weight_cons {n : ℕ} (b : Bool) (u : BitString n) :
    BitString.weight (Fin.cons b u) = b.toNat + BitString.weight u := by
  rw [BitString.weight_cons_succ]
  cases b <;> simp

private theorem sliceCons_subset_weightLayer {n j : ℕ} (b : Bool)
    {S : Finset (BitString (n + 1))} (hS : S ⊆ BitString.weightLayer (n + 1) j) :
    sliceCons b S ⊆ BitString.weightLayer n (j - b.toNat) :=
  fun u hu ↦ by
    have hw := BitString.mem_weightLayer.1 (hS (Finset.mem_filter.1 hu).2)
    rw [weight_cons] at hw
    exact BitString.mem_weightLayer.2 (by omega)

private theorem sliceMeasure_succ_eq {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {S : Finset (BitString (n + 1))} (hS : S ⊆ BitString.weightLayer (n + 1) j) :
    ((n + 1 : ℕ) : ℝ) * sliceMeasure (n + 1) j S =
      ((n + 1 - j : ℕ) : ℝ) * sliceMeasure n j (sliceCons false S) +
        (j : ℝ) * sliceMeasure n (j - 1) (sliceCons true S) := by
  have hS0 : sliceCons false S ⊆ BitString.weightLayer n j := sliceCons_subset_weightLayer false hS
  have hS1 : sliceCons true S ⊆ BitString.weightLayer n (j - 1) :=
    sliceCons_subset_weightLayer true hS
  have hposN : (0 : ℝ) < ((n + 1).choose j : ℝ) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hpos0 : (0 : ℝ) < (n.choose j : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hjn)
  have hpos1 : (0 : ℝ) < (n.choose (j - 1) : ℝ) := Nat.cast_pos.2 (Nat.choose_pos (by omega))
  have hrat0 : ((n + 1 : ℕ) : ℝ) / ((n + 1).choose j : ℝ) =
      ((n + 1 - j : ℕ) : ℝ) / (n.choose j : ℝ) := by
    rw [div_eq_div_iff hposN.ne' hpos0.ne']
    exact_mod_cast (by simpa [mul_comm] using Nat.choose_mul_succ_eq n j :
      (n + 1) * n.choose j = (n + 1 - j) * (n + 1).choose j)
  have hrat1 : ((n + 1 : ℕ) : ℝ) / ((n + 1).choose j : ℝ) =
      (j : ℝ) / (n.choose (j - 1) : ℝ) := by
    rw [div_eq_div_iff hposN.ne' hpos1.ne']
    have hnat := Nat.add_one_mul_choose_eq n (j - 1)
    rw [Nat.sub_add_cancel hj1, mul_comm ((n + 1).choose j) j] at hnat
    exact_mod_cast hnat
  rw [sliceMeasure_of_subset hS, sliceMeasure_of_subset hS0, sliceMeasure_of_subset hS1,
    card_eq_card_sliceCons S, Nat.cast_add (sliceCons false S).card (sliceCons true S).card,
    add_div, mul_add]
  congr 1
  · rw [← mul_div_assoc, mul_div_right_comm, hrat0, div_mul_eq_mul_div, mul_div_assoc]
  · rw [← mul_div_assoc, mul_div_right_comm, hrat1, div_mul_eq_mul_div, mul_div_assoc]

/-- Integer-power Kruskal–Katona induction: for `1 ≤ k ≤ n` and nonempty `A ⊆ weightLayer n k`,
`μ_k(A)^{k - 1} ≤ μ_{k - 1}(∂^d A)^k`. -/
private theorem lowerShadow_pow_le :
    ∀ (n k : ℕ), 1 ≤ k → k ≤ n → ∀ (A : Finset (BitString n)),
      A ⊆ BitString.weightLayer n k → A.Nonempty →
      sliceMeasure n k A ^ (k - 1) ≤ sliceMeasure n (k - 1) (lowerShadow n k A) ^ k := by
  intro n
  induction n with
  | zero => intro k hk1 hk0; omega
  | succ n ih =>
    intro k hk1 hkn A hA hAne
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      simp only [Nat.sub_self, pow_zero, pow_one]
      rcases hAne with ⟨x, hxA⟩
      have hwf : BitString.weight (fun _ : Fin (n + 1) ↦ false) = 0 := by simp [BitString.weight]
      have hlt : (fun _ : Fin (n + 1) ↦ false) < x :=
        lt_of_le_of_ne (fun _ ↦ Bool.false_le _) fun h ↦ by
          have := BitString.mem_weightLayer.1 (hA hxA)
          rw [← h, hwf] at this
          omega
      rw [sliceMeasure_eq, Nat.choose_zero_right, Nat.cast_one, div_one]
      exact_mod_cast Finset.card_pos.2 ⟨fun _ ↦ false, Finset.mem_inter.2
        ⟨mem_lowerShadow.2 ⟨BitString.mem_weightLayer.2 hwf, x, hxA, hA hxA, hlt⟩,
          BitString.mem_weightLayer.2 hwf⟩⟩
    · by_cases hk_top : k = n + 1
      · subst hk_top
        have hsub_all : BitString.weightLayer (n + 1) n ⊆ lowerShadow (n + 1) (n + 1) A := by
          rcases hAne with ⟨x, hxA⟩
          have hx1 : ∀ i : Fin (n + 1), x i = true := fun i ↦ by
            have hall := Finset.eq_univ_of_card
              (Finset.univ.filter fun j : Fin (n + 1) ↦ x j = true)
              (by simpa [BitString.weight] using BitString.mem_weightLayer.1 (hA hxA))
            have hi : i ∈ Finset.univ.filter fun j : Fin (n + 1) ↦ x j = true :=
              hall.symm ▸ Finset.mem_univ i
            exact (Finset.mem_filter.1 hi).2
          intro y hy
          refine mem_lowerShadow.2 ⟨hy, x, hxA, hA hxA,
            lt_of_le_of_ne (fun i ↦ by simp [hx1 i]) fun h ↦ ?_⟩
          have hwy := BitString.mem_weightLayer.1 hy
          rw [h, BitString.mem_weightLayer.1 (hA hxA)] at hwy
          omega
        have hμB : sliceMeasure (n + 1) n (lowerShadow (n + 1) (n + 1) A) = 1 := by
          rw [sliceMeasure_eq, Finset.inter_eq_right.2 hsub_all, BitString.card_weightLayer,
            div_self (Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne')]
        simp only [Nat.add_sub_cancel, hμB, one_pow]
        exact pow_le_one₀ (sliceMeasure_nonneg _ _ _) (sliceMeasure_le_one le_rfl A)
      · -- Main inductive step: `2 ≤ k ≤ n`.
        have hk2 : 2 ≤ k := by omega
        have hkle : k ≤ n := by omega
        let A0 := sliceCons false A
        let A1 := sliceCons true A
        let B := lowerShadow (n + 1) k A
        let B0 := sliceCons false B
        let B1 := sliceCons true B
        have hA0_sub : A0 ⊆ BitString.weightLayer n k := sliceCons_subset_weightLayer false hA
        have hA1_sub : A1 ⊆ BitString.weightLayer n (k - 1) := sliceCons_subset_weightLayer true hA
        have hB_sub : B ⊆ BitString.weightLayer (n + 1) (k - 1) :=
          fun _ hy ↦ (mem_lowerShadow.1 hy).1
        have hB_sh : ∀ (b : Bool), lowerShadow n (k - b.toNat) (sliceCons b A) ⊆ sliceCons b B := by
          intro b u hu
          rcases mem_lowerShadow.1 hu with ⟨hus, v, hvAb, _, huv⟩
          have hvA := (Finset.mem_filter.1 hvAb).2
          have hlt : (Fin.cons b u : BitString (n + 1)) < Fin.cons b v :=
            lt_of_le_of_ne (Fin.cases le_rfl fun j ↦ by simpa using huv.le j)
              fun h ↦ huv.ne <| funext fun j ↦ by simpa using congr_fun h j.succ
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _,
            mem_lowerShadow.2 ⟨?_, Fin.cons b v, hvA, hA hvA, hlt⟩⟩
          rw [BitString.mem_weightLayer, weight_cons]
          have hwu := BitString.mem_weightLayer.1 hus
          cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] at hwu ⊢ <;> omega
        have hB0_A1 : A1 ⊆ B0 := fun u hu ↦ by
          have huA := (Finset.mem_filter.1 hu).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_lowerShadow.2
            ⟨BitString.mem_weightLayer.2 (by
              rw [weight_cons]; simpa using BitString.mem_weightLayer.1 (hA1_sub hu)),
              Fin.cons true u, huA, hA huA,
              lt_of_le_of_ne (Fin.cases (Bool.false_le _) fun _ ↦ le_rfl)
                fun h ↦ by simpa using congr_fun h 0⟩⟩
        have ha₀ : sliceMeasure n k A0 ^ (k - 1) ≤ sliceMeasure n (k - 1) B0 ^ k := by
          by_cases hA0ne : A0.Nonempty
          · exact (ih k hk1 hkle A0 hA0_sub hA0ne).trans
              (pow_le_pow_left₀ (sliceMeasure_nonneg _ _ _) (sliceMeasure_mono (hB_sh false)) k)
          · rw [Finset.not_nonempty_iff_eq_empty.1 hA0ne, sliceMeasure_empty, zero_pow (by omega)]
            exact pow_nonneg (sliceMeasure_nonneg _ _ _) _
        have ha₁ : sliceMeasure n (k - 1) A1 ^ (k - 1) ≤
            sliceMeasure n (k - 1) B0 * sliceMeasure n (k - 2) B1 ^ (k - 1) := by
          by_cases hA1ne : A1.Nonempty
          · have hih1 : sliceMeasure n (k - 1) A1 ^ (k - 2) ≤
                sliceMeasure n (k - 2) B1 ^ (k - 1) := by
              have h := (ih (k - 1) (by omega) (by omega) A1 hA1_sub hA1ne).trans
                (pow_le_pow_left₀ (sliceMeasure_nonneg _ _ _) (sliceMeasure_mono (hB_sh true)) _)
              simpa only [show k - 1 - 1 = k - 2 by omega] using h
            calc sliceMeasure n (k - 1) A1 ^ (k - 1)
                = sliceMeasure n (k - 1) A1 * sliceMeasure n (k - 1) A1 ^ (k - 2) := by
                  rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
              _ ≤ sliceMeasure n (k - 1) B0 * sliceMeasure n (k - 2) B1 ^ (k - 1) :=
                  mul_le_mul (sliceMeasure_mono hB0_A1) hih1
                    (pow_nonneg (sliceMeasure_nonneg _ _ _) _) (sliceMeasure_nonneg _ _ _)
          · rw [Finset.not_nonempty_iff_eq_empty.1 hA1ne, sliceMeasure_empty, zero_pow (by omega)]
            exact mul_nonneg (sliceMeasure_nonneg _ _ _) (pow_nonneg (sliceMeasure_nonneg _ _ _) _)
        have halg := kk_induction_alg (N := n + 1) hk2 (by omega) (sliceMeasure_nonneg _ _ _)
          (sliceMeasure_nonneg _ _ _) (sliceMeasure_nonneg _ _ _) (sliceMeasure_nonneg _ _ _)
          ha₀ ha₁
        have hμB_eq := sliceMeasure_succ_eq (n := n) (j := k - 1) (by omega) (by omega) hB_sub
        rw [show n + 1 - (k - 1) = n + 1 - k + 1 by omega,
          show k - 1 - 1 = k - 2 by omega] at hμB_eq
        rw [← sliceMeasure_succ_eq hk1 hkle hA, ← hμB_eq] at halg
        refine le_of_mul_le_mul_left ?_ (pow_pos (Nat.cast_pos.2 (Nat.succ_pos n)) k)
        calc ((n + 1 : ℕ) : ℝ) ^ k * sliceMeasure (n + 1) k A ^ (k - 1)
            = ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * sliceMeasure (n + 1) k A) ^ (k - 1) := by
              rw [mul_pow, ← mul_assoc]
              congr 1
              rw [← pow_succ', show k - 1 + 1 = k by omega]
          _ ≤ (((n + 1 : ℕ) : ℝ) * sliceMeasure (n + 1) (k - 1) B) ^ k := halg
          _ = ((n + 1 : ℕ) : ℝ) ^ k * sliceMeasure (n + 1) (k - 1) B ^ k := mul_pow _ _ _

private theorem one_sub_inv_pos {m : ℕ} (hm : 2 ≤ m) : 0 < 1 - (m : ℝ)⁻¹ :=
  sub_pos.2 (inv_lt_one_of_one_lt₀ (by cast_linarith))

/-- Sharp lower-shadow Kruskal–Katona density corollary ([ODonnellWimmer2013], §1.2, p. 3,
footnote 5; strictly weaker consequence of [Kruskal1963; Katona1968]): for `2 ≤ k ≤ n` and any
family `A : Finset (BitString n)`, `μ_k(A)^{1 - 1/k} ≤ μ_{k - 1}(∂^d A)`.

The hypothesis `2 ≤ k` excludes the exponent-0 endpoint `k = 1`, where `0 ^ 0 = 1` in Lean fails
when `A ∩ BitString.weightLayer n 1 = ∅`. -/
theorem kruskalKatona_lower_sharp {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (A : Finset (BitString n)) :
    sliceMeasure n k A ^ (1 - (k : ℝ)⁻¹) ≤ sliceMeasure n (k - 1) (lowerShadow n k A) := by
  rw [← sliceMeasure_inter_weightLayer n k A, ← lowerShadow_inter_weightLayer n k A]
  set A' := A ∩ BitString.weightLayer n k
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hexp_pos : 0 < 1 - (k : ℝ)⁻¹ := one_sub_inv_pos hk2
  by_cases hAne : A'.Nonempty
  · have hpow := lowerShadow_pow_le n k (by omega) hkn A' Finset.inter_subset_right hAne
    have hcast : 1 - (k : ℝ)⁻¹ = ((k - 1 : ℕ) : ℝ) / (k : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      field_simp [hkpos.ne']
    rw [hcast]
    have hrpow_le :
        (sliceMeasure n k A' ^ (((k - 1 : ℕ) : ℝ) / (k : ℝ))) ^ k ≤
          sliceMeasure n (k - 1) (lowerShadow n k A') ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (sliceMeasure_nonneg _ _ _),
        div_mul_cancel₀ _ hkpos.ne', Real.rpow_natCast]
      exact hpow
    exact le_of_pow_le_pow_left₀ (by omega : k ≠ 0) (sliceMeasure_nonneg _ _ _) hrpow_le
  · rw [Finset.not_nonempty_iff_eq_empty.1 hAne, sliceMeasure_empty, Real.zero_rpow hexp_pos.ne']
    exact sliceMeasure_nonneg _ _ _

/-- Sharp upper-shadow Kruskal–Katona density corollary ([ODonnellWimmer2013], §1.2, p. 3,
first inequality of the "Kruskal-Katona Corollary"; strictly weaker consequence of
[Kruskal1963; Katona1968]): for `k + 2 ≤ n` and any family `A : Finset (BitString n)`,
`μ_k(A)^{1 - 1/(n - k)} ≤ μ_{k + 1}(∂^u A)`.

The hypothesis `k + 2 ≤ n` excludes the exponent-0 endpoint `k = n - 1`, where `0 ^ 0 = 1` in Lean
fails when `A ∩ BitString.weightLayer n (n - 1) = ∅`. -/
theorem kruskalKatona_upper_sharp {n k : ℕ} (hkn : k + 2 ≤ n) (A : Finset (BitString n)) :
    sliceMeasure n k A ^ (1 - ((n - k : ℕ) : ℝ)⁻¹) ≤
      sliceMeasure n (k + 1) (upperShadow n k A) := by
  have hlow := kruskalKatona_lower_sharp (n := n) (k := n - k) (by omega) (Nat.sub_le n k)
    (A.image compl)
  rw [sliceMeasure_image_compl (by omega), lowerShadow_image_compl (by omega),
    show n - k - 1 = n - (k + 1) by omega, sliceMeasure_image_compl (by omega)] at hlow
  exact hlow

private theorem add_mul_log_div_le_rpow {μ d : ℝ} (hμ : 0 ≤ μ) :
    μ + μ * Real.log (1 / μ) / d ≤ μ ^ (1 - d⁻¹) := by
  rcases eq_or_lt_of_le hμ with rfl | hμpos
  · simp only [zero_mul, zero_div, add_zero]
    exact Real.rpow_nonneg le_rfl _
  · have hlin := Real.add_one_le_exp (Real.log (1 / μ) / d)
    have hmul := mul_le_mul_of_nonneg_left hlin hμpos.le
    have hlhs : μ * (Real.log (1 / μ) / d + 1) = μ + μ * Real.log (1 / μ) / d := by ring
    have hrhs : μ * Real.exp (Real.log (1 / μ) / d) = μ ^ (1 - d⁻¹) := by real_log
    linarith [hlhs ▸ hrhs ▸ hmul]

/-- Additive-logarithmic upper-shadow Kruskal–Katona density corollary ([ODonnellWimmer2013],
§1.2, p. 3, second inequality of the "Kruskal-Katona Corollary"): for `k < n` and any family
`A : Finset (BitString n)`,
`μ_k(A) + μ_k(A) * ln(1 / μ_k(A)) / (n - k) ≤ μ_{k + 1}(∂^u A)`.

Unlike `kruskalKatona_upper_sharp`, this bound also covers the endpoint `k = n - 1` (including
when `A ∩ BitString.weightLayer n k = ∅`, since `0 * Real.log (1 / 0) = 0`). -/
theorem kruskalKatona_upper_add_log {n k : ℕ} (hkn : k < n) (A : Finset (BitString n)) :
    sliceMeasure n k A +
        sliceMeasure n k A * Real.log (1 / sliceMeasure n k A) / ((n - k : ℕ) : ℝ) ≤
      sliceMeasure n (k + 1) (upperShadow n k A) := by
  by_cases hk2 : k + 2 ≤ n
  · exact (add_mul_log_div_le_rpow (sliceMeasure_nonneg n k A)).trans
      (kruskalKatona_upper_sharp hk2 A)
  · have hnk : n - k = 1 := by omega
    rw [← sliceMeasure_inter_weightLayer n k A, ← upperShadow_inter_weightLayer n k A]
    set A' := A ∩ BitString.weightLayer n k
    by_cases hAne : A'.Nonempty
    · have hlow := lowerShadow_pow_le n 1 le_rfl (by omega) (A'.image compl)
        (fun y hy ↦ by
          rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
          exact hnk ▸ (compl_mem_weightLayer hkn.le).2 (Finset.inter_subset_right hx))
        (hAne.image compl)
      simp only [Nat.sub_self, pow_zero, pow_one] at hlow
      have hsh : lowerShadow n 1 (A'.image compl) = (upperShadow n k A').image compl := by
        simpa [hnk] using lowerShadow_image_compl hkn A'
      rw [hsh, show (0 : ℕ) = n - (k + 1) by omega, sliceMeasure_image_compl (by omega)] at hlow
      have hstep :
          sliceMeasure n k A' +
              sliceMeasure n k A' * Real.log (1 / sliceMeasure n k A') / ((n - k : ℕ) : ℝ) ≤ 1 := by
        have h := add_mul_log_div_le_rpow (d := ((n - k : ℕ) : ℝ)) (sliceMeasure_nonneg n k A')
        simpa [hnk] using h
      exact hstep.trans hlow
    · rw [Finset.not_nonempty_iff_eq_empty.1 hAne, sliceMeasure_empty]
      simp only [zero_mul, zero_div, add_zero]
      exact sliceMeasure_nonneg _ _ _

end Cslib.Combinatorics.SetFamily
