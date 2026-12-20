/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.QuadraticVariety
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Basic

import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.CubeFibreCounts
import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.FactorCounting
import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.VarietyCounts
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative Counting Lemma over High-Rank Quadratic Varieties (TR26-360 Prop. 4.3 / App. D)

This module proves the unconditional **Relative Counting Lemma** (Proposition 4.3 / Corollary D.1)
of Castro-Silva, Golovnev, Gur, and Wolf (*A Quadratic Bogolyubov Theorem and Quantum Worst-Case
to Average-Case Reductions*, ECCC TR26-360 / arXiv:2612.09000), consuming the weighted
Gowers–Cauchy–Schwarz inequality (`FactorCounting.lean`) and the uniform fibre-count and moment
estimates (`CubeFibreCounts.lean`).

## Main results

* `relative_counting_lemma` (Proposition 4.3 / Corollary D.1 / `prop:relative_counting`):
  for every `1`-bounded `fs : Fin 7 → 𝔽₂ⁿ → ℂ` supported on a high-rank quadratic variety `W`
  with `0 ∈ W`, `‖Λ(fs)‖ ≤ (‖fs s‖_{U³(W)} + ε) · ‖Λ(1_W)‖`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.BooleanAnalysis.QuadraticBogolyubov

open Finset Module
open Cslib.BooleanAnalysis.DicksonBent
open Cslib.Fourier
open scoped BigOperators ComplexConjugate

/-! ### Bilinear-Weight Moment Bounds `M₁₂`, `M₁₃`, `M₂₃` -/

/-- Weakening the rank hypothesis `2 ^ (-r / 2) ≤ η * 2 ^ (-20 d)` to any exponent `e ≥ -20 d`. -/
private theorem rpow_two_le_of_rank {r d : ℕ} {η e : ℝ} (hη0 : 0 < η) (he : -(20 * (d : ℝ)) ≤ e)
    (hrank : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ η * (2 : ℝ) ^ (-(20 * (d : ℝ)))) :
    (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ η * (2 : ℝ) ^ e :=
  hrank.trans <| mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) he) hη0.le

/-- Product of real powers of `2`. -/
private theorem rpow_two_add (a b : ℝ) : (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ (a + b) :=
  (Real.rpow_add (by norm_num) a b).symm

/-- Natural power of a real power of `2`. -/
private theorem rpow_two_pow (a : ℝ) (k : ℕ) : ((2 : ℝ) ^ a) ^ k = (2 : ℝ) ^ (a * k) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

/-- Product of two zero-default conditionals. -/
private theorem ite_zero_mul_ite_zero {α : Type*} [MulZeroClass α] (P Q : Prop)
    [Decidable P] [Decidable Q] (a b : α) :
    (if P then a else 0) * (if Q then b else 0) = if P ∧ Q then a * b else 0 := by
  split_ifs <;> simp_all

/-- Pointwise triple bilinear-weight product as a single conditional over `ℂ`. -/
private theorem bilinWeight_triple_eq_ite {n : ℕ} (W : QuadraticVariety n)
    (a b c : Fin n → ZMod 2) :
    (bilinWeight W a b : ℂ) * (bilinWeight W a c : ℂ) * (bilinWeight W b c : ℂ) =
      if (a, b) ∈ W.bilinVariety ∧ (a, c) ∈ W.bilinVariety ∧ (b, c) ∈ W.bilinVariety then
        ((((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 2 / (W.bilinVariety.card : ℝ)) ^ 3 : ℝ) : ℂ)
      else 0 := by
  simp only [← Complex.ofReal_mul, bilinWeight, ite_zero_mul_ite_zero, and_assoc]
  rw [apply_ite Complex.ofReal, Complex.ofReal_zero]
  exact if_congr Iff.rfl (congrArg Complex.ofReal (by ring)) rfl

/-- Lower bound on `κ ^ a * w ^ b` from individual lower bounds `(1 - η) * 2 ^ (-d) ≤ w, κ`. -/
private theorem pow_mul_pow_ge_of_density {d a b : ℕ} {η w κ : ℝ} (hη : η ≤ 1)
    (hw : (1 - η) * (2 : ℝ) ^ (-(d : ℝ)) ≤ w) (hκ : (1 - η) * (2 : ℝ) ^ (-(d : ℝ)) ≤ κ) :
    (1 - η) ^ (a + b) * (2 : ℝ) ^ (-(((a + b : ℕ) : ℝ) * (d : ℝ))) ≤ κ ^ a * w ^ b := by
  have h1m : 0 ≤ (1 - η) * (2 : ℝ) ^ (-(d : ℝ)) := mul_nonneg (sub_nonneg.mpr hη) (by positivity)
  calc _ = ((1 - η) * (2 : ℝ) ^ (-(d : ℝ))) ^ a * ((1 - η) * (2 : ℝ) ^ (-(d : ℝ))) ^ b := by
        have hexp : -(((a + b : ℕ) : ℝ) * (d : ℝ)) = -(d : ℝ) * a + -(d : ℝ) * b := by
          push_cast
          ring
        rw [pow_add, mul_pow, mul_pow, rpow_two_pow, rpow_two_pow, hexp, ← rpow_two_add]
        ring
    _ ≤ κ ^ a * w ^ b := mul_le_mul (pow_le_pow_left₀ h1m hκ a)
        (pow_le_pow_left₀ h1m hw b) (pow_nonneg h1m b) (pow_nonneg (h1m.trans hκ) a)

/-- Shared carrier and bilinear-variety density bounds under the rank hypothesis
`2 ^ (-r / 2) ≤ η * 2 ^ (-20 d)`. -/
private theorem bilin_carrier_density_bounds {n r : ℕ} (W : QuadraticVariety n)
    (hr : W.RankAtLeast r) {η : ℝ} (hη0 : 0 < η) (hη_tiny : η ≤ 1 / 1000000)
    (hrank : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ η * (2 : ℝ) ^ (-(20 * (W.quadCount : ℝ)))) :
    let d : ℕ := W.quadCount
    let Vcard : ℝ := (2 ^ Module.finrank (ZMod 2) W.dir : ℝ)
    let w : ℝ := (W.carrier.card : ℝ) / Vcard
    let κ : ℝ := (W.bilinVariety.card : ℝ) / Vcard ^ 2
    (1 - η) * (2 : ℝ) ^ (-(d : ℝ)) ≤ w ∧ w ≤ (1 + η) * (2 : ℝ) ^ (-(d : ℝ)) ∧
    (1 - η) * (2 : ℝ) ^ (-(d : ℝ)) ≤ κ ∧ κ ≤ (1 + η) * (2 : ℝ) ^ (-(d : ℝ)) ∧
    (W.carrier.card : ℝ) ≠ 0 ∧ (W.bilinVariety.card : ℝ) ≠ 0 ∧
    (κ ^ 12 * w ^ 6)⁻¹ ≤ (1 + 30 * η) * (2 : ℝ) ^ (18 * (d : ℝ)) := by
  intro d Vcard w κ
  have hδ1 : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ η * (2 : ℝ) ^ (-(d : ℝ)) :=
    rpow_two_le_of_rank hη0 (by linarith [Nat.cast_nonneg (α := ℝ) d]) hrank
  have hw_err : |w - (2 : ℝ) ^ (-(d : ℝ))| ≤ η * (2 : ℝ) ^ (-(d : ℝ)) := by
    simpa [w, Vcard, d] using (W.card_carrier_sub_le hr).trans hδ1
  have hκ_err : |κ - (2 : ℝ) ^ (-(d : ℝ))| ≤ η * (2 : ℝ) ^ (-(d : ℝ)) := by
    simpa [κ, Vcard, d] using (W.card_bilinVariety_sub_le hr).trans hδ1
  have h2d : 0 < (2 : ℝ) ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hw_lo : (1 - η) * (2 : ℝ) ^ (-(d : ℝ)) ≤ w := by linarith [(abs_le.mp hw_err).1]
  have hκ_lo : (1 - η) * (2 : ℝ) ^ (-(d : ℝ)) ≤ κ := by linarith [(abs_le.mp hκ_err).1]
  have hw_pos : 0 < w := lt_of_lt_of_le (by nlinarith) hw_lo
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by nlinarith) hκ_lo
  refine ⟨hw_lo, by linarith [(abs_le.mp hw_err).2], hκ_lo, by linarith [(abs_le.mp hκ_err).2],
    fun h => by simpa [w, h] using hw_pos.ne', fun h => by simpa [κ, h] using hκ_pos.ne', ?_⟩
  have hden18 : (1 - η) ^ 18 * (2 : ℝ) ^ (-(18 * (d : ℝ))) ≤ κ ^ 12 * w ^ 6 := by
    simpa [Nat.cast_ofNat] using pow_mul_pow_ge_of_density (a := 12) (b := 6)
      (by linarith) hw_lo hκ_lo
  have h18_lo : 1 - 18 * η ≤ (1 - η) ^ 18 := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -η) (by linarith) 18
  have h20 : (2 : ℝ) ^ (18 * (d : ℝ)) * (2 : ℝ) ^ (-(18 * (d : ℝ))) = 1 := by
    rw [rpow_two_add, add_neg_cancel, Real.rpow_zero]
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  calc (1 : ℝ) ≤ (1 + 30 * η) * (1 - η) ^ 18 := by nlinarith [sq_nonneg η]
    _ = (1 + 30 * η) * (2 : ℝ) ^ (18 * (d : ℝ)) *
          ((1 - η) ^ 18 * (2 : ℝ) ^ (-(18 * (d : ℝ)))) := by
        linear_combination -(1 + 30 * η) * (1 - η) ^ 18 * h20
    _ ≤ (1 + 30 * η) * (2 : ℝ) ^ (18 * (d : ℝ)) * (κ ^ 12 * w ^ 6) :=
        mul_le_mul_of_nonneg_left hden18 (by positivity)

/-- Shared ratio-bound lemma deriving `num / (κ ^ a * w ^ b) ≤ C` from an additive error bound
`|num - 2 ^ (-((a + b) * d))| ≤ 2 ^ (-r / 2)` and `1 + η ≤ C * (1 - η) ^ (a + b)`. -/
private theorem moment_ratio_le_of_rank {n r : ℕ} (W : QuadraticVariety n) (hr : W.RankAtLeast r)
    {η num C : ℝ} {a b : ℕ} (hab : a + b ≤ 20) (hη0 : 0 < η) (hη_tiny : η ≤ 1 / 1000000)
    (hrank : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ η * (2 : ℝ) ^ (-(20 * (W.quadCount : ℝ))))
    (hnum : |num - (2 : ℝ) ^ (-(((a + b : ℕ) : ℝ) * (W.quadCount : ℝ)))| ≤
      (2 : ℝ) ^ (-(r : ℝ) / 2))
    (h1η : 1 + η ≤ C * (1 - η) ^ (a + b)) :
    let Vcard : ℝ := (2 ^ Module.finrank (ZMod 2) W.dir : ℝ)
    let w : ℝ := (W.carrier.card : ℝ) / Vcard
    let κ : ℝ := (W.bilinVariety.card : ℝ) / Vcard ^ 2
    num / (κ ^ a * w ^ b) ≤ C := by
  intro Vcard w κ
  set d : ℕ := W.quadCount
  obtain ⟨hw_lo, _, hκ_lo, _, _, _, _⟩ :=
    bilin_carrier_density_bounds W hr hη0 hη_tiny hrank
  have h2d : 0 < (2 : ℝ) ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hw_pos : 0 < w := lt_of_lt_of_le (by nlinarith) hw_lo
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by nlinarith) hκ_lo
  have habR : ((a + b : ℕ) : ℝ) ≤ 20 := by exact_mod_cast hab
  have hnum_hi := (abs_le.mp (hnum.trans (rpow_two_le_of_rank
    (e := -(((a + b : ℕ) : ℝ) * (d : ℝ))) hη0
    (by nlinarith [Nat.cast_nonneg (α := ℝ) d]) hrank))).2
  have hden_lo := pow_mul_pow_ge_of_density (a := a) (b := b) (by linarith) hw_lo hκ_lo
  have hC_nn : 0 ≤ C := by nlinarith [pow_pos (by linarith : 0 < 1 - η) (a + b)]
  have h2pos : 0 < (2 : ℝ) ^ (-(((a + b : ℕ) : ℝ) * (d : ℝ))) :=
    Real.rpow_pos_of_pos (by norm_num) _
  rw [div_le_iff₀ (by positivity)]
  calc num ≤ (1 + η) * (2 : ℝ) ^ (-(((a + b : ℕ) : ℝ) * (d : ℝ))) := by linarith
    _ ≤ C * ((1 - η) ^ (a + b) * (2 : ℝ) ^ (-(((a + b : ℕ) : ℝ) * (d : ℝ)))) := by nlinarith
    _ ≤ C * (κ ^ a * w ^ b) := mul_le_mul_of_nonneg_left hden_lo hC_nn

/-- Exact ratio expression for the first bilinear-weight moment `M₁₂`. -/
private theorem expect_bilinWeight_eq {n : ℕ} (W : QuadraticVariety n)
    (hB : (W.bilinVariety.card : ℝ) ≠ 0) (hW : (W.carrier.card : ℝ) ≠ 0) :
    let Vcard : ℝ := (2 ^ Module.finrank (ZMod 2) W.dir : ℝ)
    let w : ℝ := (W.carrier.card : ℝ) / Vcard
    let κ : ℝ := (W.bilinVariety.card : ℝ) / Vcard ^ 2
    (𝔼 a : W.carrier, 𝔼 b : W.carrier, bilinWeight W a.val b.val) =
      ((W.bilinVariety.filter fun p => p.fst ∈ W.carrier ∧ p.snd ∈ W.carrier).card : ℝ) /
        Vcard ^ 2 / (κ * w ^ 2) := by
  intro Vcard w κ
  have hV_pos : 0 < Vcard := by positivity
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, Fintype.card_coe, κ, w]
  rw [← Fintype.sum_prod_type']
  simp only [bilinWeight, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Vcard]
  have hcard : (univ.filter fun p : W.carrier × W.carrier =>
      (p.fst.val, p.snd.val) ∈ W.bilinVariety).card =
      (W.bilinVariety.filter fun p => p.fst ∈ W.carrier ∧ p.snd ∈ W.carrier).card :=
    Finset.card_bij (fun p _ => (p.1.val, p.2.val))
      (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).2, p.1.property, p.2.property⟩)
      (fun _ _ _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h)))
      (fun q hq => by
        rcases mem_filter.mp hq with ⟨hb, h1, h2⟩
        exact ⟨(⟨q.1, h1⟩, ⟨q.2, h2⟩), mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩)
  rw [hcard]
  field_simp

/-- Upper bound `M₁₂ ≤ 1 + 8 η` under the high-rank hypothesis. -/
private theorem expect_bilinWeight_le {n r : ℕ} (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier)
    (hr : W.RankAtLeast r) {η : ℝ} (hη0 : 0 < η) (hη_tiny : η ≤ 1 / 1000000)
    (hrank : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ η * (2 : ℝ) ^ (-(20 * (W.quadCount : ℝ)))) :
    haveI : Nonempty W.carrier := ⟨⟨0, h0⟩⟩
    (𝔼 a : W.carrier, 𝔼 b : W.carrier, bilinWeight W a.val b.val) ≤ 1 + 8 * η := by
  have : Nonempty W.carrier := ⟨⟨0, h0⟩⟩
  obtain ⟨_, _, _, _, hWne, hBne, _⟩ := bilin_carrier_density_bounds W hr hη0 hη_tiny hrank
  rw [expect_bilinWeight_eq W hBne hWne]
  have h3 : 1 - 3 * η ≤ (1 - η) ^ (1 + 2) := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -η) (by linarith) 3
  simpa only [pow_one, Nat.cast_ofNat] using
    moment_ratio_le_of_rank (a := 1) (b := 2) W hr (by decide) hη0 hη_tiny hrank
      (by simpa [Nat.cast_ofNat] using W.card_bilinVariety_inter_carrier_sub_le h0 hr)
      (by nlinarith [sq_nonneg η])

/-- Exact ratio expression for the second bilinear-weight moment `M₁₃`. -/
private theorem expect_bilinWeight_sq_eq {n : ℕ} (W : QuadraticVariety n)
    (hB : (W.bilinVariety.card : ℝ) ≠ 0) (hW : (W.carrier.card : ℝ) ≠ 0) :
    let Vcard : ℝ := (2 ^ Module.finrank (ZMod 2) W.dir : ℝ)
    let w : ℝ := (W.carrier.card : ℝ) / Vcard
    let κ : ℝ := (W.bilinVariety.card : ℝ) / Vcard ^ 2
    (𝔼 a : W.carrier, 𝔼 c₀ : W.carrier, 𝔼 c₁ : W.carrier,
      bilinWeight W a.val c₀.val * bilinWeight W a.val c₁.val) =
      (((univ : Finset (W.carrier × W.carrier × W.carrier)).filter fun (a, c₀, c₁) =>
        (a.val, c₀.val) ∈ W.bilinVariety ∧ (a.val, c₁.val) ∈ W.bilinVariety).card : ℝ) /
        Vcard ^ 3 / (κ ^ 2 * w ^ 3) := by
  intro Vcard w κ
  have hV_pos : 0 < Vcard := by positivity
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, Fintype.card_coe, κ, w,
    Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Fintype.sum_prod_type, bilinWeight, ite_zero_mul_ite_zero, Vcard]
  simp_rw [show ∀ (P : Prop) [Decidable P] (a b : ℝ),
      (if P then a * b else 0) = (a * b) * if P then 1 else 0 from
    fun _ _ _ _ => by split_ifs <;> simp, ← Finset.mul_sum]
  field_simp

/-- Upper bound `M₁₃ ≤ 1 + 12 η` under the high-rank hypothesis. -/
private theorem expect_bilinWeight_sq_le {n r : ℕ} (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier)
    (hr : W.RankAtLeast r) {η : ℝ} (hη0 : 0 < η) (hη_tiny : η ≤ 1 / 1000000)
    (hrank : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ η * (2 : ℝ) ^ (-(20 * (W.quadCount : ℝ)))) :
    haveI : Nonempty W.carrier := ⟨⟨0, h0⟩⟩
    (𝔼 a : W.carrier, 𝔼 c₀ : W.carrier, 𝔼 c₁ : W.carrier,
      bilinWeight W a.val c₀.val * bilinWeight W a.val c₁.val) ≤ 1 + 12 * η := by
  have : Nonempty W.carrier := ⟨⟨0, h0⟩⟩
  obtain ⟨_, _, _, _, hWne, hBne, _⟩ := bilin_carrier_density_bounds W hr hη0 hη_tiny hrank
  rw [expect_bilinWeight_sq_eq W hBne hWne]
  have h5 : 1 - 5 * η ≤ (1 - η) ^ (2 + 3) := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -η) (by linarith) 5
  exact moment_ratio_le_of_rank (a := 2) (b := 3) W hr (by decide) hη0 hη_tiny hrank
    (by simpa [Nat.cast_ofNat] using card_moment13_sub_le W h0 hr)
    (by nlinarith [sq_nonneg η])

/-- Exact ratio expression for the fourth bilinear-weight moment `M₂₃`. -/
private theorem expect_bilinWeight_quad_eq {n : ℕ} (W : QuadraticVariety n)
    (hB : (W.bilinVariety.card : ℝ) ≠ 0) (hW : (W.carrier.card : ℝ) ≠ 0) :
    let Vcard : ℝ := (2 ^ Module.finrank (ZMod 2) W.dir : ℝ)
    let w : ℝ := (W.carrier.card : ℝ) / Vcard
    let κ : ℝ := (W.bilinVariety.card : ℝ) / Vcard ^ 2
    (𝔼 b₀ : W.carrier, 𝔼 b₁ : W.carrier, 𝔼 c₀ : W.carrier, 𝔼 c₁ : W.carrier,
      bilinWeight W b₀.val c₀.val * bilinWeight W b₀.val c₁.val *
      bilinWeight W b₁.val c₀.val * bilinWeight W b₁.val c₁.val) =
      (((univ : Finset ((W.carrier × W.carrier) × (W.carrier × W.carrier))).filter
        fun ((b₀, b₁), (c₀, c₁)) =>
        (b₀.val, c₀.val) ∈ W.bilinVariety ∧ (b₀.val, c₁.val) ∈ W.bilinVariety ∧
        (b₁.val, c₀.val) ∈ W.bilinVariety ∧ (b₁.val, c₁.val) ∈ W.bilinVariety).card : ℝ) /
        Vcard ^ 4 / (κ ^ 4 * w ^ 4) := by
  intro Vcard w κ
  have hV_pos : 0 < Vcard := by positivity
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, Fintype.card_coe, κ, w,
    Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Fintype.sum_prod_type, bilinWeight, ite_zero_mul_ite_zero, and_assoc, Vcard]
  simp_rw [show ∀ (P : Prop) [Decidable P] (a b : ℝ),
      (if P then a * b else 0) = (a * b) * if P then 1 else 0 from
    fun _ _ _ _ => by split_ifs <;> simp, ← Finset.mul_sum]
  field_simp

/-- Upper bound `M₂₃ ≤ 1 + 20 η` under the high-rank hypothesis. -/
private theorem expect_bilinWeight_quad_le {n r : ℕ} (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier)
    (hr : W.RankAtLeast r) {η : ℝ} (hη0 : 0 < η) (hη_tiny : η ≤ 1 / 1000000)
    (hrank : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ η * (2 : ℝ) ^ (-(20 * (W.quadCount : ℝ)))) :
    haveI : Nonempty W.carrier := ⟨⟨0, h0⟩⟩
    (𝔼 b₀ : W.carrier, 𝔼 b₁ : W.carrier, 𝔼 c₀ : W.carrier, 𝔼 c₁ : W.carrier,
      bilinWeight W b₀.val c₀.val * bilinWeight W b₀.val c₁.val *
      bilinWeight W b₁.val c₀.val * bilinWeight W b₁.val c₁.val) ≤ 1 + 20 * η := by
  have : Nonempty W.carrier := ⟨⟨0, h0⟩⟩
  obtain ⟨_, _, _, _, hWne, hBne, _⟩ := bilin_carrier_density_bounds W hr hη0 hη_tiny hrank
  rw [expect_bilinWeight_quad_eq W hBne hWne]
  have h8 : 1 - 8 * η ≤ (1 - η) ^ (4 + 4) := by
    simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -η) (by linarith) 8
  exact moment_ratio_le_of_rank (a := 4) (b := 4) W hr (by decide) hη0 hη_tiny hrank
    (by simpa [Nat.cast_ofNat] using card_moment23_sub_le W h0 hr)
    (by nlinarith [sq_nonneg η])

/-! ### Fibre Disintegration of the Weighted Cube Average `ℬ(F)` -/

/-- Eight-corner alternating product `∏_{ω ∈ {0, 1}³} C^{|ω|} f(c_ω)` on a 3-cube `c`. -/
private def cubeProdOf {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
    (c : QuadraticVariety.GowersCube3 n) : ℂ :=
  f c.root * conj (f (c.root + c.step1)) * conj (f (c.root + c.step2)) *
  f (c.root + c.step1 + c.step2) * conj (f (c.root + c.step3)) *
  f (c.root + c.step1 + c.step3) * f (c.root + c.step2 + c.step3) *
  conj (f (c.root + c.step1 + c.step2 + c.step3))

/-- Pointwise 12-weight bilinear product identity on `W.carrier⁶`: the product equals
`(|V|² / |B(W)|)¹²` on `W.sextupleSet` and `0` outside. -/
private theorem bilinWeight_twelve_prod_eq_ite {n : ℕ} (W : QuadraticVariety n)
    (a₀ a₁ b₀ b₁ c₀ c₁ : W.carrier) :
    let Vcard : ℝ := (2 ^ Module.finrank (ZMod 2) W.dir : ℝ)
    (bilinWeight W a₀.val b₀.val * bilinWeight W a₀.val b₁.val *
      bilinWeight W a₁.val b₀.val * bilinWeight W a₁.val b₁.val *
      bilinWeight W a₀.val c₀.val * bilinWeight W a₀.val c₁.val *
      bilinWeight W a₁.val c₀.val * bilinWeight W a₁.val c₁.val *
      bilinWeight W b₀.val c₀.val * bilinWeight W b₀.val c₁.val *
      bilinWeight W b₁.val c₀.val * bilinWeight W b₁.val c₁.val) =
      if (![a₀.val, a₁.val], ![b₀.val, b₁.val], ![c₀.val, c₁.val]) ∈ W.sextupleSet
        then (Vcard ^ 2 / (W.bilinVariety.card : ℝ)) ^ 12 else 0 := by
  classical
  intro Vcard
  simp only [bilinWeight, ite_zero_mul_ite_zero, QuadraticVariety.mem_sextupleSet,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, a₀.property, a₁.property,
    b₀.property, b₁.property, c₀.property, c₁.property, true_and, and_assoc, Vcard]
  split_ifs
  · ring
  · rfl

/-- Bijection between the 12-weight bilinear sum over `W.carrier⁶` and `W.sextupleSet`. -/
private theorem sum_bilinWeight_six_eq_sum_sextupleSet {n : ℕ} (W : QuadraticVariety n)
    (f : (Fin n → ZMod 2) → ℂ) :
    let Vcard : ℝ := (2 ^ Module.finrank (ZMod 2) W.dir : ℝ)
    (∑ a₀ : W.carrier, ∑ a₁ : W.carrier, ∑ b₀ : W.carrier, ∑ b₁ : W.carrier,
     ∑ c₀ : W.carrier, ∑ c₁ : W.carrier,
      ((bilinWeight W a₀.val b₀.val * bilinWeight W a₀.val b₁.val *
        bilinWeight W a₁.val b₀.val * bilinWeight W a₁.val b₁.val *
        bilinWeight W a₀.val c₀.val * bilinWeight W a₀.val c₁.val *
        bilinWeight W a₁.val c₀.val * bilinWeight W a₁.val c₁.val *
        bilinWeight W b₀.val c₀.val * bilinWeight W b₀.val c₁.val *
        bilinWeight W b₁.val c₀.val * bilinWeight W b₁.val c₁.val : ℝ) : ℂ) *
      cubeProdOf f (QuadraticVariety.cubeParamMap
        (![a₀.val, a₁.val], ![b₀.val, b₁.val], ![c₀.val, c₁.val]))) =
    (((Vcard ^ 2 / (W.bilinVariety.card : ℝ)) ^ 12 : ℝ) : ℂ) *
      ∑ t ∈ W.sextupleSet, cubeProdOf f (QuadraticVariety.cubeParamMap t) := by
  classical
  intro Vcard
  rw [Finset.mul_sum]
  trans ∑ p ∈ (univ : Finset ((W.carrier × W.carrier) × (W.carrier × W.carrier) ×
      (W.carrier × W.carrier))).filter (fun ((a₀, a₁), (b₀, b₁), (c₀, c₁)) =>
      (![a₀.val, a₁.val], ![b₀.val, b₁.val], ![c₀.val, c₁.val]) ∈ W.sextupleSet),
    (((Vcard ^ 2 / (W.bilinVariety.card : ℝ)) ^ 12 : ℝ) : ℂ) *
      cubeProdOf f (QuadraticVariety.cubeParamMap
        (![p.1.1.val, p.1.2.val], ![p.2.1.1.val, p.2.1.2.val], ![p.2.2.1.val, p.2.2.2.val]))
  · rw [Finset.sum_filter]
    simp only [Fintype.sum_prod_type, bilinWeight_twelve_prod_eq_ite, apply_ite Complex.ofReal,
      Complex.ofReal_zero, ite_mul, zero_mul, Vcard]
  · refine Finset.sum_bij
      (fun ((a₀, a₁), (b₀, b₁), (c₀, c₁)) _ =>
        (![a₀.val, a₁.val], ![b₀.val, b₁.val], ![c₀.val, c₁.val]))
      (fun ((_, _), (_, _), (_, _)) hp => (mem_filter.mp hp).2)
      (fun _ _ _ _ h => by
        rcases Prod.mk.inj h with ⟨hx, hyz⟩
        rcases Prod.mk.inj hyz with ⟨hy, hz⟩
        exact Prod.ext
          (Prod.ext (Subtype.ext (congrFun hx 0)) (Subtype.ext (congrFun hx 1)))
          (Prod.ext
            (Prod.ext (Subtype.ext (congrFun hy 0)) (Subtype.ext (congrFun hy 1)))
            (Prod.ext (Subtype.ext (congrFun hz 0)) (Subtype.ext (congrFun hz 1)))))
      (fun (x, y, z) ht => by
        rcases (QuadraticVariety.mem_sextupleSet W x y z).mp ht with ⟨hx, hy, hz, _⟩
        have heta : ∀ u : Fin 2 → Fin n → ZMod 2, ![u 0, u 1] = u := fun u =>
          funext fun i => by fin_cases i <;> rfl
        have ht' : (![x 0, x 1], ![y 0, y 1], ![z 0, z 1]) = (x, y, z) :=
          Prod.ext (heta x) (Prod.ext (heta y) (heta z))
        exact ⟨((⟨x 0, hx 0⟩, ⟨x 1, hx 1⟩),
          ((⟨y 0, hy 0⟩, ⟨y 1, hy 1⟩), (⟨z 0, hz 0⟩, ⟨z 1, hz 1⟩))),
          mem_filter.mpr ⟨mem_univ _, by simpa [ht'] using ht⟩, ht'⟩)
      (fun ((_, _), (_, _), (_, _)) _ => rfl)

/-- The 8-corner product on `cubeParamMap (![a₀, a₁], ![b₀, b₁], ![c₀, c₁])` matches the
weighted-cube-average integrand in characteristic `2`. -/
private theorem cubeProdOf_cubeParamMap {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
    (a₀ a₁ b₀ b₁ c₀ c₁ : Fin n → ZMod 2) :
    f (a₀ + b₀ + c₀) * conj (f (a₁ + b₀ + c₀)) *
    conj (f (a₀ + b₁ + c₀)) * f (a₁ + b₁ + c₀) *
    conj (f (a₀ + b₀ + c₁)) * f (a₁ + b₀ + c₁) *
    f (a₀ + b₁ + c₁) * conj (f (a₁ + b₁ + c₁)) =
    cubeProdOf f (QuadraticVariety.cubeParamMap (![a₀, a₁], ![b₀, b₁], ![c₀, c₁])) := by
  have h0 : ∀ x : Fin n → ZMod 2, x + x = 0 := fun x =>
    funext fun i => CharTwo.add_self_eq_zero (x i)
  have ha : ∀ x₀ x₁ y z : Fin n → ZMod 2, x₀ + y + z + (x₁ + x₀) = x₁ + y + z := fun x₀ x₁ y z => by
    rw [show x₀ + y + z + (x₁ + x₀) = x₁ + y + z + (x₀ + x₀) by abel, h0, add_zero]
  have hb : ∀ x y₀ y₁ z : Fin n → ZMod 2, x + y₀ + z + (y₁ + y₀) = x + y₁ + z := fun x y₀ y₁ z => by
    rw [show x + y₀ + z + (y₁ + y₀) = x + y₁ + z + (y₀ + y₀) by abel, h0, add_zero]
  have hc : ∀ x y z₀ z₁ : Fin n → ZMod 2, x + y + z₀ + (z₁ + z₀) = x + y + z₁ := fun x y z₀ z₁ => by
    rw [show x + y + z₀ + (z₁ + z₀) = x + y + z₁ + (z₀ + z₀) by abel, h0, add_zero]
  simp only [cubeProdOf, QuadraticVariety.cubeParamMap, Matrix.cons_val_zero, Matrix.cons_val_one,
    ha, hb, hc]

/-- Disintegration of `weightedCubeAvg` along `cubeParamMap : K(W) → Ω(W)`. -/
private theorem weightedCubeAvg_bilinWeight_eq_sum_fibres {n : ℕ} (W : QuadraticVariety n)
    (h0 : 0 ∈ W.carrier) (hB : (W.bilinVariety.card : ℝ) ≠ 0)
    (hW : (W.carrier.card : ℝ) ≠ 0) (f : (Fin n → ZMod 2) → ℂ) :
    haveI : Nonempty W.carrier := ⟨⟨0, h0⟩⟩
    let Vcard : ℝ := (2 ^ Module.finrank (ZMod 2) W.dir : ℝ)
    let w : ℝ := (W.carrier.card : ℝ) / Vcard
    let κ : ℝ := (W.bilinVariety.card : ℝ) / Vcard ^ 2
    weightedCubeAvg (Subtype.val : W.carrier → Fin n → ZMod 2) Subtype.val Subtype.val
      (fun a b : W.carrier => bilinWeight W a.val b.val)
      (fun a c : W.carrier => bilinWeight W a.val c.val)
      (fun b c : W.carrier => bilinWeight W b.val c.val) f =
    (((κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹ : ℝ) : ℂ) *
      ∑ c ∈ W.cubes,
        (((W.sextupleSet.filter fun t => QuadraticVariety.cubeParamMap t = c).card : ℝ) : ℂ) *
          cubeProdOf f c := by
  have : Nonempty W.carrier := ⟨⟨0, h0⟩⟩
  intro Vcard w κ
  have hV_pos : 0 < Vcard := by positivity
  unfold weightedCubeAvg
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, Fintype.card_coe,
    cubeProdOf_cubeParamMap, sum_bilinWeight_six_eq_sum_sextupleSet]
  rw [← Finset.sum_fiberwise_of_maps_to (g := QuadraticVariety.cubeParamMap) (t := W.cubes)
    (fun t ht => QuadraticVariety.cubeParamMap_mem_cubes W h0 ht)]
  rw [Finset.sum_congr rfl fun c _ => by
    rw [Finset.sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2],
      Finset.sum_const, nsmul_eq_mul, ← Complex.ofReal_natCast]]
  simp only [div_div, mul_div_right_comm]
  congr 1
  have hR : (Vcard ^ 2 / (W.bilinVariety.card : ℝ)) ^ 12 /
      ((W.carrier.card : ℝ) * (W.carrier.card : ℝ) * (W.carrier.card : ℝ) *
       (W.carrier.card : ℝ) * (W.carrier.card : ℝ) * (W.carrier.card : ℝ)) =
      (κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹ := by
    simp only [κ, w]
    field_simp
  simpa [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    Vcard] using congrArg Complex.ofReal hR

/-- Bad-cube fibre-size deviation bound: `∑_{c ∈ Ω_bad} |fib(c) - M₀| ≤ 3 η · 2^(-18 d) · |V|⁶`. -/
private theorem sum_badCubes_fibre_err_le {n r : ℕ} (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier)
    (hr : W.RankAtLeast r) {η : ℝ} (hη0 : 0 < η) (hη_tiny : η ≤ 1 / 1000000)
    (hrank : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ η * (2 : ℝ) ^ (-(20 * (W.quadCount : ℝ)))) :
    let d : ℕ := W.quadCount
    let Vcard : ℝ := (2 ^ Module.finrank (ZMod 2) W.dir : ℝ)
    let M0 : ℝ := (2 : ℝ) ^ (-(11 * (d : ℝ))) * Vcard ^ 2
    (∑ c ∈ W.badCubes,
      |((W.sextupleSet.filter fun t => QuadraticVariety.cubeParamMap t = c).card : ℝ) - M0|) ≤
      3 * η * (2 : ℝ) ^ (-(18 * (d : ℝ))) * Vcard ^ 6 := by
  classical
  intro d Vcard M0
  have hV_pos : 0 < Vcard := by positivity
  have hmul := mul_le_mul_of_nonneg_right
    (abs_le.mp ((W.card_bilinVariety_inter_carrier_sub_le h0 hr).trans
      (rpow_two_le_of_rank (e := -(3 * (d : ℝ))) hη0
        (by linarith [Nat.cast_nonneg (α := ℝ) d]) hrank))).2
    (pow_nonneg hV_pos.le 2)
  rw [sub_mul, div_mul_cancel₀ _ (by positivity)] at hmul
  have hM0_le : M0 ≤ (2 : ℝ) ^ (-(3 * (d : ℝ))) * Vcard ^ 2 :=
    mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
  have hM0_nn : 0 ≤ M0 := by positivity
  have hbad_each : ∀ c ∈ W.badCubes,
      |((W.sextupleSet.filter fun t => QuadraticVariety.cubeParamMap t = c).card : ℝ) - M0| ≤
        3 * (2 : ℝ) ^ (-(3 * (d : ℝ))) * Vcard ^ 2 := fun c _ => by
    have hle1 : ((W.sextupleSet.filter fun t =>
          QuadraticVariety.cubeParamMap t = c).card : ℝ) ≤
        ((W.bilinVariety.filter fun p => p.fst ∈ W.carrier ∧ p.snd ∈ W.carrier).card : ℝ) := by
      exact_mod_cast W.card_fibre_le_bilinVariety_inter c
    rw [abs_le]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ)
        (W.sextupleSet.filter fun t => QuadraticVariety.cubeParamMap t = c).card,
      Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(3 * (d : ℝ))), pow_pos hV_pos 2]
  have h2r : (2 : ℝ) ^ (-(r : ℝ)) ≤ η * (2 : ℝ) ^ (-(19 * (d : ℝ))) := by
    calc (2 : ℝ) ^ (-(r : ℝ)) = ((2 : ℝ) ^ (-(r : ℝ) / 2)) ^ 2 := by
          rw [rpow_two_pow, Nat.cast_ofNat, show -(r : ℝ) / 2 * 2 = -(r : ℝ) by ring]
      _ ≤ (η * (2 : ℝ) ^ (-(20 * (d : ℝ)))) ^ 2 := pow_le_pow_left₀ (by positivity) hrank 2
      _ = η ^ 2 * (2 : ℝ) ^ (-(40 * (d : ℝ))) := by
          rw [mul_pow, rpow_two_pow, Nat.cast_ofNat,
            show -(20 * (d : ℝ)) * 2 = -(40 * (d : ℝ)) by ring]
      _ ≤ η * (2 : ℝ) ^ (-(19 * (d : ℝ))) :=
          mul_le_mul (by nlinarith)
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity) hη0.le
  calc _ ≤ (W.badCubes.card : ℝ) * (3 * (2 : ℝ) ^ (-(3 * (d : ℝ))) * Vcard ^ 2) :=
        (Finset.sum_le_sum hbad_each).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ ((2 : ℝ) ^ (4 * d) * Vcard ^ 4 * (η * (2 : ℝ) ^ (-(19 * (d : ℝ))))) *
          (3 * (2 : ℝ) ^ (-(3 * (d : ℝ))) * Vcard ^ 2) :=
        mul_le_mul_of_nonneg_right
          ((W.card_badCubes_le h0 hr).trans (mul_le_mul_of_nonneg_left h2r (by positivity)))
          (by positivity)
    _ = 3 * η * (2 : ℝ) ^ (-(18 * (d : ℝ))) * Vcard ^ 6 := by
        have hpow : (2 : ℝ) ^ (4 * d) * (2 : ℝ) ^ (-(19 * (d : ℝ))) *
            (2 : ℝ) ^ (-(3 * (d : ℝ))) = (2 : ℝ) ^ (-(18 * (d : ℝ))) := by
          rw [← Real.rpow_natCast, rpow_two_add, rpow_two_add]
          congr 1
          push_cast
          ring
        linear_combination 3 * η * Vcard ^ 6 * hpow

/-- Total fibre-size deviation over good and bad cubes is bounded by `6 η` after normalization. -/
private theorem sum_fibre_err_le {n r : ℕ} (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier)
    (hr : W.RankAtLeast r) {η : ℝ} (hη0 : 0 < η) (hη_tiny : η ≤ 1 / 1000000)
    (hrank : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ η * (2 : ℝ) ^ (-(20 * (W.quadCount : ℝ))))
    (hinv18 : (((W.bilinVariety.card : ℝ) / (2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 2) ^ 12 *
        ((W.carrier.card : ℝ) / (2 ^ Module.finrank (ZMod 2) W.dir : ℝ)) ^ 6)⁻¹ ≤
      (1 + 30 * η) * (2 : ℝ) ^ (18 * (W.quadCount : ℝ)))
    (hmain_coef : (((W.bilinVariety.card : ℝ) / (2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 2) ^ 12 *
        ((W.carrier.card : ℝ) / (2 ^ Module.finrank (ZMod 2) W.dir : ℝ)) ^ 6 *
        (2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 6)⁻¹ *
        (((2 : ℝ) ^ (-(11 * (W.quadCount : ℝ))) * (2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 2) *
          (W.cubes.card : ℝ)) ≤ 1 + 40 * η) :
    let d : ℕ := W.quadCount
    let Vcard : ℝ := (2 ^ Module.finrank (ZMod 2) W.dir : ℝ)
    let w : ℝ := (W.carrier.card : ℝ) / Vcard
    let κ : ℝ := (W.bilinVariety.card : ℝ) / Vcard ^ 2
    let M0 : ℝ := (2 : ℝ) ^ (-(11 * (d : ℝ))) * Vcard ^ 2
    (κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹ *
      (∑ c ∈ W.cubes,
        |((W.sextupleSet.filter fun t => QuadraticVariety.cubeParamMap t = c).card : ℝ) - M0|) ≤
      6 * η := by
  classical
  intro d Vcard w κ M0
  have hV_pos : 0 < Vcard := by positivity
  have hδ11 : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ η * (2 : ℝ) ^ (-(11 * (d : ℝ))) :=
    rpow_two_le_of_rank hη0 (by linarith [Nat.cast_nonneg (α := ℝ) d]) hrank
  have hgood_part :
      (∑ c ∈ W.cubes \ W.badCubes,
        |((W.sextupleSet.filter fun t => QuadraticVariety.cubeParamMap t = c).card : ℝ) - M0|) ≤
        (W.cubes.card : ℝ) * (η * M0) := by
    calc _ ≤ ∑ _c ∈ W.cubes \ W.badCubes, (η * M0) := Finset.sum_le_sum fun c hc => by
          rcases mem_sdiff.mp hc with ⟨hcΩ, hng⟩
          have hle := (W.card_fibre_good_sub_le h0 hr hcΩ hng).trans hδ11
          have hmul := (abs_mul _ (Vcard ^ 2)).trans_le
            (mul_le_mul_of_nonneg_right hle (abs_nonneg (Vcard ^ 2)))
          rw [abs_of_pos (pow_pos hV_pos 2), mul_assoc] at hmul
          dsimp only [Vcard, d, M0] at hmul ⊢
          rwa [sub_mul, div_mul_cancel₀ _ (by positivity)] at hmul
      _ ≤ (W.cubes.card : ℝ) * (η * M0) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card sdiff_subset))
            (by positivity)
  have ht1 : (κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹ * ((W.cubes.card : ℝ) * (η * M0)) ≤ 2 * η := by
    nlinarith [mul_le_mul_of_nonneg_left hmain_coef hη0.le]
  have ht2 : (κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹ *
      (3 * η * (2 : ℝ) ^ (-(18 * (d : ℝ))) * Vcard ^ 6) ≤ 4 * η := by
    rw [show (κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹ *
        (3 * η * (2 : ℝ) ^ (-(18 * (d : ℝ))) * Vcard ^ 6) =
        3 * η * ((κ ^ 12 * w ^ 6)⁻¹ * (2 : ℝ) ^ (-(18 * (d : ℝ)))) by field_simp]
    have h1 : (κ ^ 12 * w ^ 6)⁻¹ * (2 : ℝ) ^ (-(18 * (d : ℝ))) ≤ 1 + 30 * η :=
      (mul_le_mul_of_nonneg_right hinv18 (by positivity)).trans_eq <| by
        rw [mul_assoc, rpow_two_add, add_neg_cancel, Real.rpow_zero, mul_one]
    nlinarith
  rw [← Finset.sdiff_union_of_subset W.badCubes_subset, Finset.sum_union Finset.sdiff_disjoint,
    mul_add]
  linarith [mul_le_mul_of_nonneg_left hgood_part
      (by positivity : 0 ≤ (κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹),
    mul_le_mul_of_nonneg_left (sum_badCubes_fibre_err_le W h0 hr hη0 hη_tiny hrank)
      (by positivity : 0 ≤ (κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹)]

/-- Upper bound `B ≤ (1 + 40 η) * ‖f‖_{U³(W)}⁸ + 6 η` for the nonnegative real scalar `B` equal to
`weightedCubeAvg` on `bilinWeight`. -/
private theorem weightedCubeAvg_bilinWeight_le {n r : ℕ} (W : QuadraticVariety n)
    (h0 : 0 ∈ W.carrier) (hr : W.RankAtLeast r) {η : ℝ} (hη0 : 0 < η) (hη_tiny : η ≤ 1 / 1000000)
    (hrank : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ η * (2 : ℝ) ^ (-(20 * (W.quadCount : ℝ))))
    {f : (Fin n → ZMod 2) → ℂ} (hf : ∀ x ∈ W.carrier, ‖f x‖ ≤ 1)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hB_eq : haveI : Nonempty W.carrier := ⟨⟨0, h0⟩⟩
      weightedCubeAvg (Subtype.val : W.carrier → Fin n → ZMod 2) Subtype.val Subtype.val
        (fun a b : W.carrier => bilinWeight W a.val b.val)
        (fun a c : W.carrier => bilinWeight W a.val c.val)
        (fun b c : W.carrier => bilinWeight W b.val c.val) f = (B : ℂ)) :
    B ≤ (1 + 40 * η) * localGowersU3 W f ^ 8 + 6 * η := by
  have : Nonempty W.carrier := ⟨⟨0, h0⟩⟩
  set d : ℕ := W.quadCount
  set Vcard : ℝ := (2 ^ Module.finrank (ZMod 2) W.dir : ℝ)
  set w : ℝ := (W.carrier.card : ℝ) / Vcard
  set κ : ℝ := (W.bilinVariety.card : ℝ) / Vcard ^ 2
  set ω : ℝ := (W.cubes.card : ℝ) / Vcard ^ 4
  set M0 : ℝ := (2 : ℝ) ^ (-(11 * (d : ℝ))) * Vcard ^ 2
  let fib : QuadraticVariety.GowersCube3 n → ℝ := fun c =>
    ((W.sextupleSet.filter fun t => QuadraticVariety.cubeParamMap t = c).card : ℝ)
  have hV_pos : 0 < Vcard := by positivity
  obtain ⟨_, _, _, _, hWne, hBne, hinv18⟩ :=
    bilin_carrier_density_bounds W hr hη0 hη_tiny hrank
  obtain ⟨hω_lo, hω_hi⟩ := abs_le.mp <| (W.card_cubes_sub_le h0 hr).trans
    (rpow_two_le_of_rank (e := -(7 * (d : ℝ))) hη0
      (by linarith [Nat.cast_nonneg (α := ℝ) d]) hrank)
  have hΩ_pos : 0 < W.cubes.card := Nat.pos_of_ne_zero fun h => by
    have hω0 : ω = 0 := by simp [ω, h]
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(7 * (d : ℝ)))]
  have hsplit : (∑ c ∈ W.cubes, (fib c : ℂ) * cubeProdOf f c) =
      (M0 : ℂ) * (∑ c ∈ W.cubes, cubeProdOf f c) +
        ∑ c ∈ W.cubes, ((fib c - M0 : ℝ) : ℂ) * cubeProdOf f c := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by
      push_cast
      ring
  have hB_norm : B ≤ (κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹ *
      (M0 * (localGowersU3 W f ^ 8 * (W.cubes.card : ℝ)) + ∑ c ∈ W.cubes, |fib c - M0|) := by
    rw [← Real.norm_of_nonneg hB_nn, ← Complex.norm_real,
      hB_eq.symm.trans (weightedCubeAvg_bilinWeight_eq_sum_fibres W h0 hBne hWne f),
      show (∑ c ∈ W.cubes, (((W.sextupleSet.filter fun t =>
        QuadraticVariety.cubeParamMap t = c).card : ℝ) : ℂ) * cubeProdOf f c) =
        ∑ c ∈ W.cubes, (fib c : ℂ) * cubeProdOf f c from rfl,
      hsplit, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (localGowersU3_pow_eight_mul_cubes W f hΩ_pos).symm.le (by positivity)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_cube_prod_le_one W hf hc)
  have hmain_coef : (κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹ * (M0 * (W.cubes.card : ℝ)) ≤ 1 + 40 * η := by
    calc (κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹ * (M0 * (W.cubes.card : ℝ))
        = (κ ^ 12 * w ^ 6)⁻¹ * ((2 : ℝ) ^ (-(11 * (d : ℝ))) * ω) := by
          simp only [M0, ω]
          field_simp
      _ ≤ ((1 + 30 * η) * (2 : ℝ) ^ (18 * (d : ℝ))) *
            ((2 : ℝ) ^ (-(11 * (d : ℝ))) * ((1 + η) * (2 : ℝ) ^ (-(7 * (d : ℝ))))) :=
          mul_le_mul hinv18 (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (by positivity) (by positivity)
      _ = (1 + 30 * η) * (1 + η) := by
          have hpow0 : (2 : ℝ) ^ (18 * (d : ℝ)) * ((2 : ℝ) ^ (-(11 * (d : ℝ))) *
              (2 : ℝ) ^ (-(7 * (d : ℝ)))) = 1 := by
            rw [rpow_two_add, rpow_two_add,
              show 18 * (d : ℝ) + (-(11 * (d : ℝ)) + -(7 * (d : ℝ))) = 0 by ring, Real.rpow_zero]
          linear_combination (1 + 30 * η) * (1 + η) * hpow0
      _ ≤ 1 + 40 * η := by nlinarith [sq_nonneg η]
  linarith [hB_norm, sum_fibre_err_le W h0 hr hη0 hη_tiny hrank hinv18 hmain_coef,
    mul_le_mul_of_nonneg_right hmain_coef (pow_nonneg (localGowersU3_nonneg W f) 8)]

/-! ### Corner `(1, 1, 1)` Bound, `GL₃(𝔽₂)` Invariance, and Relative Counting Lemma -/

/-- Rewriting `rootedVarietyExpect W fs` as a `weightedTrilinearAvg` with `1`-bounded bivariate
factors `P', Q', R'` on `W.carrier × W.carrier`. -/
private theorem rootedVarietyExpect_eq_weightedTrilinearAvg {n : ℕ} (W : QuadraticVariety n)
    (h0 : 0 ∈ W.carrier) (fs : Fin 7 → (Fin n → ZMod 2) → ℂ)
    (hfs : ∀ i x, x ∈ W.carrier → ‖fs i x‖ ≤ 1) :
    haveI : Nonempty W.carrier := ⟨⟨0, h0⟩⟩
    ∃ P' Q' R' : W.carrier → W.carrier → ℂ,
      (∀ a b, ‖P' a b‖ ≤ 1) ∧ (∀ a c, ‖Q' a c‖ ≤ 1) ∧ (∀ b c, ‖R' b c‖ ≤ 1) ∧
      rootedVarietyExpect W fs =
        weightedTrilinearAvg Subtype.val Subtype.val Subtype.val
          (fun a b : W.carrier => bilinWeight W a.val b.val)
          (fun a c : W.carrier => bilinWeight W a.val c.val)
          (fun b c : W.carrier => bilinWeight W b.val c.val) P' Q' R' (fs 6) := by
  classical
  have : Nonempty W.carrier := ⟨⟨0, h0⟩⟩
  let P' : W.carrier → W.carrier → ℂ :=
    fun a b => if (a.val, b.val) ∈ W.bilinVariety then fs 3 (a.val + b.val) else 0
  let Q' : W.carrier → W.carrier → ℂ := fun a c =>
    if (a.val, c.val) ∈ W.bilinVariety then fs 0 a.val * fs 2 c.val * fs 4 (a.val + c.val) else 0
  let R' : W.carrier → W.carrier → ℂ := fun b c =>
    if (b.val, c.val) ∈ W.bilinVariety then fs 1 b.val * fs 5 (b.val + c.val) else 0
  have hB0 : ∀ u ∈ W.dir, (u, 0) ∈ W.bilinVariety := fun u hu =>
    (QuadraticVariety.mem_bilinVariety W _ _).mpr ⟨hu, W.dir.zero_mem, fun j => by
      rw [quadPolarForm_symm]
      exact isAltSymBilin_zero_left (quadPolarForm_isAltSymBilin (W.quads_deg j)) u⟩
  have hmem_add : ∀ a b : W.carrier, (a.val, b.val) ∈ W.bilinVariety → a.val + b.val ∈ W.carrier :=
    fun a b hab =>
      ((QuadraticVariety.mem_carrier_cube_iff_bilin W h0 a.val b.val 0).mpr
        ⟨a.property, b.property, h0, hab,
          hB0 _ ((QuadraticVariety.mem_bilinVariety W _ _).mp hab).1,
          hB0 _ ((QuadraticVariety.mem_bilinVariety W _ _).mp hab).2.1⟩).2.2.2.1
  have hmul1 : ∀ {x y : ℂ}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x * y‖ ≤ 1 := fun hx hy =>
    (norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hy)
  have hite1 : ∀ {P : Prop} [Decidable P] {z : ℂ}, (P → ‖z‖ ≤ 1) → ‖if P then z else 0‖ ≤ 1 :=
    fun h => by
      split_ifs with hp
      · exact h hp
      · simp
  refine ⟨P', Q', R',
    fun a b => hite1 fun h => hfs 3 _ (hmem_add a b h),
    fun a c => hite1 fun h =>
      hmul1 (hmul1 (hfs 0 _ a.property) (hfs 2 _ c.property)) (hfs 4 _ (hmem_add a c h)),
    fun b c => hite1 fun h =>
      hmul1 (hfs 1 _ b.property) (hfs 5 _ (hmem_add b c h)), ?_⟩
  unfold rootedVarietyExpect weightedTrilinearAvg
  refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ =>
    Finset.expect_congr rfl fun c _ => ?_
  by_cases hab : (a.val, b.val) ∈ W.bilinVariety <;>
    by_cases hac : (a.val, c.val) ∈ W.bilinVariety <;>
    by_cases hbc : (b.val, c.val) ∈ W.bilinVariety <;>
    simp only [P', Q', R', bilinWeight, hab, hac, hbc, ite_true, ite_false,
      Complex.ofReal_zero, zero_mul, mul_zero]
  ring

/-- **Lemma D.12 (`lem:corner111`) of TR26-360**: under the explicit rank condition
`2 ^ (-r / 2) ≤ (ε / 64) ^ 8 * 2 ^ (-20 d₂)` (`0 < ε ≤ 1 / 2`),
`‖Φ_W(fs)‖ ≤ ‖fs 6‖_{U³(W)} + ε / 16`. -/
private theorem rootedVarietyExpect_le_localU3_corner111 {n r : ℕ} (W : QuadraticVariety n)
    (h0 : 0 ∈ W.carrier) (hr : W.RankAtLeast r) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hrank : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ (ε / 64) ^ 8 * (2 : ℝ) ^ (-(20 * (W.quadCount : ℝ))))
    (fs : Fin 7 → (Fin n → ZMod 2) → ℂ) (hfs : ∀ i x, x ∈ W.carrier → ‖fs i x‖ ≤ 1) :
    ‖rootedVarietyExpect W fs‖ ≤ localGowersU3 W (fs 6) + ε / 16 := by
  classical
  have : Nonempty W.carrier := ⟨⟨0, h0⟩⟩
  set η : ℝ := (ε / 64) ^ 8 with hη_def
  have hη0 : 0 < η := by positivity
  have hη_tiny : η ≤ 1 / 1000000 :=
    (pow_le_pow_left₀ (by positivity) (by linarith : ε / 64 ≤ 1 / 128) 8).trans (by norm_num)
  have hρ_nn : ∀ a b : W.carrier, 0 ≤ bilinWeight W a.val b.val := fun a b => by
    unfold bilinWeight
    split_ifs <;> positivity
  obtain ⟨P', Q', R', hP', hQ', hR', hrew⟩ :=
    rootedVarietyExpect_eq_weightedTrilinearAvg W h0 fs hfs
  obtain ⟨B, hB_nn, hB_eq, hbound⟩ := weighted_gowers_cauchy_schwarz
    (Subtype.val : W.carrier → Fin n → ZMod 2) Subtype.val Subtype.val
    (fun a b : W.carrier => bilinWeight W a.val b.val)
    (fun a c : W.carrier => bilinWeight W a.val c.val)
    (fun b c : W.carrier => bilinWeight W b.val c.val)
    hρ_nn hρ_nn hρ_nn P' Q' R' (fs 6) hP' hQ' hR'
  rw [← hrew] at hbound
  have hM12_le := expect_bilinWeight_le W h0 hr hη0 hη_tiny hrank
  have hM13_le := expect_bilinWeight_sq_le W h0 hr hη0 hη_tiny hrank
  have hM23_le := expect_bilinWeight_quad_le W h0 hr hη0 hη_tiny hrank
  have hB_le := weightedCubeAvg_bilinWeight_le W h0 hr hη0 hη_tiny hrank (hfs 6) hB_nn hB_eq
  have hnn : ∀ {g : W.carrier → ℝ}, (∀ x, 0 ≤ g x) → 0 ≤ 𝔼 x : W.carrier, g x :=
    fun hg => Finset.expect_nonneg fun x _ => hg x
  have hMprod := (mul_le_mul
    (mul_le_mul
      (pow_le_pow_left₀ (hnn fun _ => hnn fun _ => hρ_nn _ _) hM12_le 4)
      (pow_le_pow_left₀ (hnn fun _ => hnn fun _ => hnn fun _ =>
        mul_nonneg (hρ_nn _ _) (hρ_nn _ _)) hM13_le 2)
      (by positivity) (by positivity))
    hM23_le
    (hnn fun _ => hnn fun _ => hnn fun _ => hnn fun _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hρ_nn _ _) (hρ_nn _ _)) (hρ_nn _ _)) (hρ_nn _ _))
    (by positivity)).trans (show (1 + 8 * η) ^ 4 * (1 + 12 * η) ^ 2 *
      (1 + 20 * η) ≤ 1 + 100 * η by
    have ha : (1 + 8 * η) ^ 4 ≤ 1 + 33 * η := by nlinarith [sq_nonneg η, pow_nonneg hη0.le 3]
    have hb : (1 + 12 * η) ^ 2 ≤ 1 + 25 * η := by nlinarith [sq_nonneg η]
    nlinarith [mul_le_mul ha hb (by positivity) (by positivity)])
  set u := localGowersU3 W (fs 6)
  have hu_nn : 0 ≤ u := localGowersU3_nonneg W (fs 6)
  refine le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity) ?_
  have hu8 : u ^ 8 ≤ 1 := pow_le_one₀ hu_nn (localGowersU3_le_one W (hfs 6))
  have hu8_nn : 0 ≤ u ^ 8 := pow_nonneg hu_nn 8
  have h8_1 := hbound.trans (mul_le_mul hMprod hB_le hB_nn (by positivity))
  have h140 : (1 + 100 * η) * (1 + 40 * η) ≤ 1 + 141 * η := by nlinarith [sq_nonneg η]
  have h200 : 200 * η ≤ (ε / 16) ^ 8 := by
    nlinarith [show (ε / 16) ^ 8 = 4 ^ 8 * (ε / 64) ^ 8 by ring]
  have h2 : u ^ 2 + (ε / 16) ^ 2 ≤ (u + ε / 16) ^ 2 := by nlinarith
  have h4 : u ^ 4 + (ε / 16) ^ 4 ≤ (u + ε / 16) ^ 4 :=
    (show u ^ 4 + (ε / 16) ^ 4 ≤ (u ^ 2 + (ε / 16) ^ 2) ^ 2 by nlinarith [sq_nonneg u]).trans
      ((pow_le_pow_left₀ (by positivity) h2 2).trans_eq (by ring))
  have h8 : u ^ 8 + (ε / 16) ^ 8 ≤ (u + ε / 16) ^ 8 :=
    (show u ^ 8 + (ε / 16) ^ 8 ≤ (u ^ 4 + (ε / 16) ^ 4) ^ 2 by
        nlinarith [pow_nonneg hu_nn 4, pow_nonneg (by positivity : 0 ≤ ε / 16) 4]).trans
      ((pow_le_pow_left₀ (by positivity) h4 2).trans_eq (by ring))
  nlinarith [sq_nonneg η]

/-- Closure of pairwise bilinearly orthogonal triples in `W` under every `3 × 3` matrix over
`𝔽₂` (core of Lemma D.14). -/
private theorem bilinTriple_closed_under_matrix {n : ℕ} (W : QuadraticVariety n)
    (h0 : 0 ∈ W.carrier) (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) (y : Fin 3 → Fin n → ZMod 2)
    (hy : ∀ i, y i ∈ W.carrier) (hB : ∀ i j, i < j → (y i, y j) ∈ W.bilinVariety) :
    (∀ i, ∑ j : Fin 3, M i j • y j ∈ W.carrier) ∧
    (∀ i j, i < j → (∑ k, M i k • y k, ∑ l, M j l • y l) ∈ W.bilinVariety) := by
  have h0' := (QuadraticVariety.mem_carrier W 0).mp h0
  have horig : W.origin ∈ W.dir := by simpa using h0'.1
  have hy_dir : ∀ i, y i ∈ W.dir := fun i => by
    have h := W.dir.add_mem ((QuadraticVariety.mem_carrier W (y i)).mp (hy i)).1 horig
    rwa [add_assoc,
      show W.origin + W.origin = 0 from funext fun l => CharTwo.add_self_eq_zero (W.origin l),
      add_zero] at h
  have hBall : ∀ i j : Fin 3, ∀ k : Fin W.quadCount,
      quadPolarForm (W.quads k) (y i) (y j) = 0 := fun i j k => by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ((QuadraticVariety.mem_bilinVariety W _ _).mp (hB i j hij)).2.2 k
    · exact quadPolarForm_self (W.quads k) (y i)
    · rw [quadPolarForm_symm]
      exact ((QuadraticVariety.mem_bilinVariety W _ _).mp (hB j i hji)).2.2 k
  have hpol_smul : ∀ (a b : ZMod 2) (i j : Fin 3) (k : Fin W.quadCount),
      quadPolarForm (W.quads k) (a • y i) (b • y j) = 0 := fun a b i j k => by
    rw [quadPolarForm_smul_left, quadPolarForm_symm, quadPolarForm_smul_left, hBall j i k,
      mul_zero, mul_zero]
  refine ⟨fun i => (QuadraticVariety.mem_carrier W _).mpr
      ⟨W.dir.add_mem (W.dir.sum_mem fun j _ => W.dir.smul_mem _ (hy_dir j)) horig, fun k => ?_⟩,
    fun i j _ => (QuadraticVariety.mem_bilinVariety W _ _).mpr
      ⟨W.dir.sum_mem fun k _ => W.dir.smul_mem _ (hy_dir k),
       W.dir.sum_mem fun l _ => W.dir.smul_mem _ (hy_dir l), fun r => ?_⟩⟩
  · have hq : ∀ j : Fin 3, W.quads k (M i j • y j) = W.rhs k := fun j => by
      rcases ZMod.eq_zero_or_one (M i j) with h | h
      · rw [h, zero_smul, h0'.2 k]
      · rw [h, one_smul]
        exact ((QuadraticVariety.mem_carrier W (y j)).mp (hy j)).2 k
    rw [Fin.sum_univ_three, quad_add_eq (W.quads k), quad_add_eq (W.quads k), h0'.2 k,
      hq 0, hq 1, hq 2, quadPolarForm_add_left (W.quads_deg k), hpol_smul, hpol_smul, hpol_smul,
      add_zero, add_zero]
    linear_combination 2 * W.rhs k * (by decide : (2 : ZMod 2) = 0)
  · rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [quadPolarForm_add_left (W.quads_deg r), quadPolarForm_add_right (W.quads_deg r),
      hpol_smul, add_zero]

/-- Expressing `rootedVarietyExpect` as a sum over pairwise bilinearly orthogonal triples `D_W`. -/
private theorem rootedVarietyExpect_eq_sum_bilinTriple {n : ℕ} (W : QuadraticVariety n)
    (hs : Fin 7 → (Fin n → ZMod 2) → ℂ) :
    let DW : Finset (Fin 3 → W.carrier) := univ.filter fun y =>
      ((y 0).val, (y 1).val) ∈ W.bilinVariety ∧
      ((y 0).val, (y 2).val) ∈ W.bilinVariety ∧
      ((y 1).val, (y 2).val) ∈ W.bilinVariety
    rootedVarietyExpect W hs =
      ((((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 2 / (W.bilinVariety.card : ℝ)) ^ 3 /
        (W.carrier.card : ℝ) ^ 3 : ℝ) : ℂ) *
      ∑ y ∈ DW, ∏ k : Fin 7, hs k (∑ j : Fin 3, nonzeroFin3Vecs k j • (y j).val) := by
  intro DW
  unfold rootedVarietyExpect
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, Fintype.card_coe]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : (Fin 3 → W.carrier) ≃ ((W.carrier × W.carrier) × W.carrier) :=
    { toFun := fun y => ((y 0, y 1), y 2)
      invFun := fun p => ![p.1.1, p.1.2, p.2]
      left_inv := fun y => funext fun i => by fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_equiv e (fun y =>
    (bilinWeight W (y 0).val (y 1).val : ℂ) * (bilinWeight W (y 0).val (y 2).val : ℂ) *
    (bilinWeight W (y 1).val (y 2).val : ℂ) *
    hs 0 (y 0).val * hs 1 (y 1).val * hs 2 (y 2).val *
    hs 3 ((y 0).val + (y 1).val) * hs 4 ((y 0).val + (y 2).val) *
    hs 5 ((y 1).val + (y 2).val) * hs 6 ((y 0).val + (y 1).val + (y 2).val)) _ fun _ => rfl]
  simp_rw [bilinWeight_triple_eq_ite]
  simp only [ite_mul, zero_mul, ← Finset.sum_filter, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Fin.prod_univ_seven, nonzeroFin3Vecs, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_smul,
    one_smul, add_zero, zero_add, add_assoc]
  push_cast
  ring

/-- **Lemma D.14 (`lem:GL3-invariance`) & Proposition D.9 (`prop:direct-rooted-vn`) of TR26-360**:
`GL₃(𝔽₂)` invariance of `D_W` extends corner `(1, 1, 1)` control to every slot `s : Fin 7`. -/
private theorem rootedVarietyExpect_le_localU3 {n r : ℕ} (W : QuadraticVariety n)
    (h0 : 0 ∈ W.carrier) (hr : W.RankAtLeast r) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hrank : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ (ε / 64) ^ 8 * (2 : ℝ) ^ (-(20 * (W.quadCount : ℝ))))
    (fs : Fin 7 → (Fin n → ZMod 2) → ℂ) (hfs : ∀ i x, x ∈ W.carrier → ‖fs i x‖ ≤ 1) (s : Fin 7) :
    ‖rootedVarietyExpect W fs‖ ≤ localGowersU3 W (fs s) + ε / 16 := by
  classical
  have : Nonempty W.carrier := ⟨⟨0, h0⟩⟩
  have hν : nonzeroFin3Vecs s ≠ 0 := by fin_cases s <;> decide
  obtain ⟨A, hA⟩ := exists_gl3_zmod2_apply_ones (nonzeroFin3Vecs s) hν
  obtain ⟨σ, hσ, hσ6⟩ := gl3_permutes_nonzeroFin3Vecs A s hA
  let gs : Fin 7 → (Fin n → ZMod 2) → ℂ := fun k => fs (σ k)
  let DW : Finset (Fin 3 → W.carrier) := univ.filter fun y =>
    ((y 0).val, (y 1).val) ∈ W.bilinVariety ∧
    ((y 0).val, (y 2).val) ∈ W.bilinVariety ∧
    ((y 1).val, (y 2).val) ∈ W.bilinVariety
  have hB3 : ∀ y ∈ DW, ∀ a b : Fin 3, a < b → ((y a).val, (y b).val) ∈ W.bilinVariety :=
    fun y hy a b hab => by
      rcases (mem_filter.mp hy).2 with ⟨b01, b02, b12⟩
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | exact b01 | exact b02 | exact b12
  let act : Matrix (Fin 3) (Fin 3) (ZMod 2) → (y : Fin 3 → W.carrier) → y ∈ DW →
      Fin 3 → W.carrier := fun M y hy i =>
    ⟨∑ j, M i j • (y j).val,
      (bilinTriple_closed_under_matrix W h0 M (fun j => (y j).val)
        (fun j => (y j).property) (hB3 y hy)).1 i⟩
  have hDW_mem : ∀ M y hy, act M y hy ∈ DW := fun M y hy => by
    have hcl := (bilinTriple_closed_under_matrix W h0 M (fun j => (y j).val)
      (fun j => (y j).property) (hB3 y hy)).2
    exact mem_filter.mpr
      ⟨mem_univ _, hcl 0 1 (by decide), hcl 0 2 (by decide), hcl 1 2 (by decide)⟩
  have hmul : ∀ (M N : Matrix (Fin 3) (Fin 3) (ZMod 2)), M * N = 1 →
      ∀ (y : Fin 3 → Fin n → ZMod 2) (k : Fin 3),
        ∑ i : Fin 3, M k i • ∑ j : Fin 3, N i j • y j = y k := fun M N hMN y k => by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, ← Matrix.mul_apply, hMN, Matrix.one_apply]
  have heq : rootedVarietyExpect W fs = rootedVarietyExpect W gs := by
    rw [rootedVarietyExpect_eq_sum_bilinTriple W fs, rootedVarietyExpect_eq_sum_bilinTriple W gs]
    congr 1
    refine (Finset.sum_bij' (act A.inv) (act A.val) (hDW_mem A.inv) (hDW_mem A.val)
      (fun y _ => funext fun k => Subtype.ext (hmul A.val A.inv A.val_inv (fun j => (y j).val) k))
      (fun x _ => funext fun i => Subtype.ext (hmul A.inv A.val A.inv_val (fun j => (x j).val) i))
      (fun y _ => by
        conv_rhs => rw [← Fintype.prod_equiv σ _ _ fun _ => rfl]
        refine Finset.prod_congr rfl fun k _ => ?_
        dsimp only [gs, act]
        congr 1
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        have hlin : ∀ j, (∑ i : Fin 3, nonzeroFin3Vecs (σ k) i * A.inv i j) =
            A.inv.transpose.mulVec (nonzeroFin3Vecs (σ k)) j := fun j => by
          simp [Matrix.mulVec, dotProduct, mul_comm]
        simp only [← Finset.sum_smul]
        simp_rw [hlin, ← hσ k, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, A.val_inv,
          Matrix.transpose_one, Matrix.one_mulVec])).symm
  rw [heq]
  simpa only [gs, hσ6] using rootedVarietyExpect_le_localU3_corner111 W h0 hr hε0 hε1 hrank gs
    (fun i => hfs (σ i))

/-- Restricting a punctured-cube sum of `W.carrier`-supported functions to pairwise bilinearly
orthogonal triples in `W.carrier³`. -/
private theorem sum_puncturedCube_eq_filter_bilin {n : ℕ} (W : QuadraticVariety n)
    (h0 : 0 ∈ W.carrier) (fs : Fin 7 → (Fin n → ZMod 2) → ℂ)
    (hsupp : ∀ i x, x ∉ W.carrier → fs i x = 0) :
    (∑ x : Fin 3 → (Fin n → ZMod 2),
      fs 0 (x 0) * fs 1 (x 1) * fs 2 (x 2) *
      fs 3 (x 0 + x 1) * fs 4 (x 0 + x 2) * fs 5 (x 1 + x 2) * fs 6 (x 0 + x 1 + x 2)) =
    ∑ x ∈ univ.filter (fun x : Fin 3 → (Fin n → ZMod 2) =>
      x 0 ∈ W.carrier ∧ x 1 ∈ W.carrier ∧ x 2 ∈ W.carrier ∧
      (x 0, x 1) ∈ W.bilinVariety ∧ (x 0, x 2) ∈ W.bilinVariety ∧
      (x 1, x 2) ∈ W.bilinVariety),
      fs 0 (x 0) * fs 1 (x 1) * fs 2 (x 2) *
      fs 3 (x 0 + x 1) * fs 4 (x 0 + x 2) * fs 5 (x 1 + x 2) * fs 6 (x 0 + x 1 + x 2) := by
  classical
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h
  · rfl
  · by_contra hne
    simp only [mul_eq_zero, not_or] at hne
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h12⟩, h13⟩, h23⟩, _⟩ := hne
    have hm : ∀ i y, fs i y ≠ 0 → y ∈ W.carrier := fun i y hy =>
      by_contra fun hn => hy (hsupp i y hn)
    exact h ((QuadraticVariety.mem_carrier_cube_iff_bilin W h0 (x 0) (x 1) (x 2)).mp
      ⟨hm 0 _ h1, hm 1 _ h2, hm 2 _ h3, hm 3 _ h12, hm 4 _ h13, hm 5 _ h23⟩)

/-- Sum-level bijection between global 3-tuple punctured-cube sums for functions supported on
`W.carrier` and bilinear-weighted triple sums over `W.carrier³`. -/
private theorem sum_puncturedCube_eq_sum_bilinWeight {n : ℕ} (W : QuadraticVariety n)
    (h0 : 0 ∈ W.carrier) (hB : (W.bilinVariety.card : ℝ) ≠ 0)
    (fs : Fin 7 → (Fin n → ZMod 2) → ℂ) (hsupp : ∀ i x, x ∉ W.carrier → fs i x = 0) :
    let Vcard : ℝ := (2 ^ Module.finrank (ZMod 2) W.dir : ℝ)
    (∑ x : Fin 3 → (Fin n → ZMod 2),
      fs 0 (x 0) * fs 1 (x 1) * fs 2 (x 2) *
      fs 3 (x 0 + x 1) * fs 4 (x 0 + x 2) * fs 5 (x 1 + x 2) * fs 6 (x 0 + x 1 + x 2)) =
    (((W.bilinVariety.card : ℝ) / Vcard ^ 2 : ℝ) : ℂ) ^ 3 *
    ∑ a : W.carrier, ∑ b : W.carrier, ∑ c : W.carrier,
      (bilinWeight W a.val b.val : ℂ) * (bilinWeight W a.val c.val : ℂ) *
      (bilinWeight W b.val c.val : ℂ) *
      fs 0 a.val * fs 1 b.val * fs 2 c.val *
      fs 3 (a.val + b.val) * fs 4 (a.val + c.val) * fs 5 (b.val + c.val) *
      fs 6 (a.val + b.val + c.val) := by
  classical
  intro Vcard
  have hV_pos : 0 < Vcard := by positivity
  rw [sum_puncturedCube_eq_filter_bilin W h0 fs hsupp, ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type', Finset.mul_sum]
  simp_rw [bilinWeight_triple_eq_ite]
  have hcancel : (((W.bilinVariety.card : ℝ) / Vcard ^ 2 : ℝ) : ℂ) ^ 3 *
      (((Vcard ^ 2 / (W.bilinVariety.card : ℝ)) ^ 3 : ℝ) : ℂ) = 1 := by
    norm_cast
    field_simp
  simp only [Vcard, ite_mul, zero_mul, mul_ite, mul_zero, ← mul_assoc, hcancel, one_mul,
    ← Finset.sum_filter]
  refine Finset.sum_bij
    (fun x hx => ((⟨x 0, (mem_filter.mp hx).2.1⟩, ⟨x 1, (mem_filter.mp hx).2.2.1⟩),
      ⟨x 2, (mem_filter.mp hx).2.2.2.1⟩))
    (fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.2.2.2⟩)
    (fun _ _ _ _ h => funext fun i => by fin_cases i <;> simp_all)
    (fun p hp => ⟨![p.1.1.val, p.1.2.val, p.2.val],
      mem_filter.mpr
        ⟨mem_univ _, p.1.1.property, p.1.2.property, p.2.property, (mem_filter.mp hp).2⟩, rfl⟩)
    (fun _ _ => rfl)

/-- Global-to-local identity (Eq. `eq:global-local-identity` of TR26-360):
`Λ(fs) = 2 ^ (-3 d₁) * (|W| / |V|)³ * (|B(W)| / |V|²)³ * Φ_W(fs)` for functions supported on `W`. -/
private theorem puncturedCubeExpect_eq_mul_rootedVarietyExpect {n : ℕ} (W : QuadraticVariety n)
    (h0 : 0 ∈ W.carrier) (hB : (W.bilinVariety.card : ℝ) ≠ 0) (hW : (W.carrier.card : ℝ) ≠ 0)
    (fs : Fin 7 → (Fin n → ZMod 2) → ℂ) (hsupp : ∀ i x, x ∉ W.carrier → fs i x = 0) :
    let d₁ : ℕ := W.linCodim
    let Vcard : ℝ := (2 ^ Module.finrank (ZMod 2) W.dir : ℝ)
    let w : ℝ := (W.carrier.card : ℝ) / Vcard
    let κ : ℝ := (W.bilinVariety.card : ℝ) / Vcard ^ 2
    puncturedCubeExpect (fs 0) (fs 1) (fs 2) (fs 3) (fs 4) (fs 5) (fs 6) =
      (((2 : ℝ) ^ (-(3 * (d₁ : ℝ))) * w ^ 3 * κ ^ 3 : ℝ) : ℂ) * rootedVarietyExpect W fs := by
  classical
  intro d₁ Vcard w κ
  have hV_pos : 0 < Vcard := by positivity
  unfold puncturedCubeExpect rootedVarietyExpect
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div,
    sum_puncturedCube_eq_sum_bilinWeight W h0 hB fs hsupp,
    Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, ZMod.card, div_div]
  rw [← mul_div_assoc, mul_div_right_comm, mul_div_right_comm]
  congr 1
  have hcod := W.linCodim_add_finrank
  have hR : ((W.bilinVariety.card : ℝ) / Vcard ^ 2) ^ 3 / (((2 ^ n : ℕ) ^ 3 : ℕ) : ℝ) =
      ((2 : ℝ) ^ (-(3 * (d₁ : ℝ))) * w ^ 3 * κ ^ 3) /
        ((W.carrier.card : ℝ) * (W.carrier.card : ℝ) * (W.carrier.card : ℝ)) := by
    have h2n : (((2 ^ n : ℕ) ^ 3 : ℕ) : ℝ) = (2 : ℝ) ^ (3 * d₁) * Vcard ^ 3 := by
      dsimp only [Vcard, d₁]
      push_cast
      rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm n 3,
        mul_comm (Module.finrank (ZMod 2) W.dir) 3]
      congr 1
      omega
    have h3 : (3 * (d₁ : ℝ)) = ((3 * d₁ : ℕ) : ℝ) := by norm_cast
    rw [h2n, Real.rpow_neg (by norm_num), h3, Real.rpow_natCast]
    simp only [w, κ]
    field_simp
  simpa [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    Vcard] using congrArg Complex.ofReal hR

/-- **Proposition 4.3 / Corollary D.1 (`prop:relative_counting`) of TR26-360 — Relative Counting
Lemma**: for any quadratic variety `W ⊆ 𝔽₂ⁿ` containing `0` of complexity `(d₁, d₂)` and rank
`r` satisfying `2 ^ (-r / 2) ≤ (ε / 64) ^ 8 * 2 ^ (-20 d₂)` (`0 < ε ≤ 1 / 2`), and any seven
`1`-bounded functions `fs : Fin 7 → 𝔽₂ⁿ → ℂ` supported on `W.carrier`, for every slot `s : Fin 7`,
`‖Λ(fs 0, …, fs 6)‖ ≤ (‖fs s‖_{U³(W)} + ε) * ‖Λ(1_W)‖`. -/
theorem relative_counting_lemma {n r : ℕ} (W : QuadraticVariety n)
    (h0 : 0 ∈ W.carrier) (hr : W.RankAtLeast r) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hrank : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ (ε / 64) ^ 8 * (2 : ℝ) ^ (-(20 * (W.quadCount : ℝ))))
    (fs : Fin 7 → (Fin n → ZMod 2) → ℂ)
    (hsupp : ∀ i x, x ∉ W.carrier → fs i x = 0)
    (hfs : ∀ i x, x ∈ W.carrier → ‖fs i x‖ ≤ 1) (s : Fin 7) :
    ‖puncturedCubeExpect (fs 0) (fs 1) (fs 2) (fs 3) (fs 4) (fs 5) (fs 6)‖ ≤
      (localGowersU3 W (fs s) + ε) * ‖puncturedCubeExpectDiag (indicatorC W.carrier)‖ := by
  classical
  set d₁ : ℕ := W.linCodim
  set d₂ : ℕ := W.quadCount
  set Vcard : ℝ := (2 ^ Module.finrank (ZMod 2) W.dir : ℝ)
  set η : ℝ := (ε / 64) ^ 8 with hη_def
  set w : ℝ := (W.carrier.card : ℝ) / Vcard
  set κ : ℝ := (W.bilinVariety.card : ℝ) / Vcard ^ 2
  have hη0 : 0 < η := by positivity
  have hη_tiny : η ≤ 1 / 1000000 :=
    (pow_le_pow_left₀ (by positivity) (by linarith : ε / 64 ≤ 1 / 128) 8).trans (by norm_num)
  obtain ⟨_, hw_hi, _, hκ_hi, hWne, hBne, _⟩ :=
    bilin_carrier_density_bounds W hr hη0 hη_tiny hrank
  have hgl := puncturedCubeExpect_eq_mul_rootedVarietyExpect W h0 hBne hWne fs hsupp
  have hΦ := rootedVarietyExpect_le_localU3 W h0 hr hε0 hε1 hrank fs hfs s
  have hL1 : (1 - η) * (2 : ℝ) ^ (-(3 * (d₁ : ℝ)) - 6 * (d₂ : ℝ)) ≤
      ‖puncturedCubeExpectDiag (indicatorC W.carrier)‖ := by
    have htr : W.translate 0 = W := by
      cases W
      simp [QuadraticVariety.translate]
    have htri := norm_sub_norm_le (((2 : ℝ) ^ (-(3 * (d₁ : ℝ)) - 6 * (d₂ : ℝ)) : ℝ) : ℂ)
      (puncturedCubeExpectDiag (indicatorC W.carrier))
    rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at htri
    have h6 : (2 : ℝ) ^ (-(3 * (d₁ : ℝ)) - (r : ℝ) / 2) ≤
        η * (2 : ℝ) ^ (-(3 * (d₁ : ℝ)) - 6 * (d₂ : ℝ)) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_div, ← rpow_two_add, ← rpow_two_add,
        mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (rpow_two_le_of_rank (e := -(6 * (d₂ : ℝ))) hη0
          (by linarith [Nat.cast_nonneg (α := ℝ) d₂]) hrank) (by positivity)
    linarith [htr ▸ puncturedCubeExpect_indicator_sub_le W h0 hr]
  have hwκ_hi : (2 : ℝ) ^ (-(3 * (d₁ : ℝ))) * w ^ 3 * κ ^ 3 ≤
      (1 + η) ^ 6 * (2 : ℝ) ^ (-(3 * (d₁ : ℝ)) - 6 * (d₂ : ℝ)) := by
    calc _ ≤ (2 : ℝ) ^ (-(3 * (d₁ : ℝ))) * ((1 + η) * (2 : ℝ) ^ (-(d₂ : ℝ))) ^ 3 *
            ((1 + η) * (2 : ℝ) ^ (-(d₂ : ℝ))) ^ 3 :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw_hi 3) (by positivity))
            (pow_le_pow_left₀ (by positivity) hκ_hi 3) (by positivity) (by positivity)
      _ = _ := by
          rw [mul_pow, rpow_two_pow, Nat.cast_ofNat]
          have hpow : (2 : ℝ) ^ (-(3 * (d₁ : ℝ))) * (2 : ℝ) ^ (-(d₂ : ℝ) * 3) *
              (2 : ℝ) ^ (-(d₂ : ℝ) * 3) = (2 : ℝ) ^ (-(3 * (d₁ : ℝ)) - 6 * (d₂ : ℝ)) := by
            rw [rpow_two_add, rpow_two_add]
            congr 1
            ring
          linear_combination (1 + η) ^ 6 * hpow
  rw [hgl, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hfactor : (1 + η) ^ 6 * (localGowersU3 W (fs s) + ε / 16) ≤
      (1 - η) * (localGowersU3 W (fs s) + ε) := by
    have h3 : (1 + η) ^ 3 ≤ 1 + 4 * η := by nlinarith [sq_nonneg η]
    have h16 : (1 + η) ^ 6 ≤ 1 + 9 * η := by
      nlinarith [sq_nonneg η, pow_nonneg (by linarith : 0 ≤ 1 + η) 3,
        show (1 + η) ^ 6 = ((1 + η) ^ 3) ^ 2 by ring]
    nlinarith [localGowersU3_le_one W (hfs s), localGowersU3_nonneg W (fs s),
      pow_le_pow_left₀ (by positivity) (by linarith : ε / 64 ≤ 1 / 128) 7,
      show (ε / 64) ^ 8 = (ε / 64) * (ε / 64) ^ 7 by ring]
  have hstep1 := mul_le_mul hwκ_hi hΦ (norm_nonneg _) (by positivity)
  have hstep2 := mul_le_mul_of_nonneg_left hL1 (add_nonneg (localGowersU3_nonneg W (fs s)) hε0.le)
  nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(3 * (d₁ : ℝ)) - 6 * (d₂ : ℝ))]

end Cslib.BooleanAnalysis.QuadraticBogolyubov
