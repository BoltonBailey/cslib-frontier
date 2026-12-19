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
  have hV_pos : 0 < Vcard := by positivity
  have hδ1 : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ η * (2 : ℝ) ^ (-(d : ℝ)) :=
    hrank.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d]))
      hη0.le)
  have hw_err : |w - (2 : ℝ) ^ (-(d : ℝ))| ≤ η * (2 : ℝ) ^ (-(d : ℝ)) := by
    simpa [w, Vcard, d] using (W.card_carrier_sub_le hr).trans hδ1
  have hκ_err : |κ - (2 : ℝ) ^ (-(d : ℝ))| ≤ η * (2 : ℝ) ^ (-(d : ℝ)) := by
    simpa [κ, Vcard, d] using (W.card_bilinVariety_sub_le hr).trans hδ1
  have h2d : 0 < (2 : ℝ) ^ (-(d : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hw_lo : (1 - η) * (2 : ℝ) ^ (-(d : ℝ)) ≤ w := by linarith [(abs_le.mp hw_err).left]
  have hw_hi : w ≤ (1 + η) * (2 : ℝ) ^ (-(d : ℝ)) := by linarith [(abs_le.mp hw_err).right]
  have hκ_lo : (1 - η) * (2 : ℝ) ^ (-(d : ℝ)) ≤ κ := by linarith [(abs_le.mp hκ_err).left]
  have hκ_hi : κ ≤ (1 + η) * (2 : ℝ) ^ (-(d : ℝ)) := by linarith [(abs_le.mp hκ_err).right]
  have hw_pos : 0 < w := lt_of_lt_of_le (by nlinarith) hw_lo
  have hκ_pos : 0 < κ := lt_of_lt_of_le (by nlinarith) hκ_lo
  have hWne : (W.carrier.card : ℝ) ≠ 0 :=
    (show (0 : ℝ) < (W.carrier.card : ℝ) by
      have hpos := mul_pos hw_pos hV_pos
      simpa [w, div_mul_cancel₀ _ hV_pos.ne'] using hpos).ne'
  have hBne : (W.bilinVariety.card : ℝ) ≠ 0 :=
    (show (0 : ℝ) < (W.bilinVariety.card : ℝ) by
      have hpos := mul_pos hκ_pos (pow_pos hV_pos 2)
      simpa [κ, div_mul_cancel₀ _ (by positivity : Vcard ^ 2 ≠ 0)] using hpos).ne'
  refine ⟨hw_lo, hw_hi, hκ_lo, hκ_hi, hWne, hBne, ?_⟩
  have hpow18 : (2 : ℝ) ^ (-(18 * (d : ℝ))) =
      ((2 : ℝ) ^ (-(d : ℝ))) ^ 12 * ((2 : ℝ) ^ (-(d : ℝ))) ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have hden18 : (1 - η) ^ 18 * (2 : ℝ) ^ (-(18 * (d : ℝ))) ≤ κ ^ 12 * w ^ 6 := by
    rw [hpow18]
    calc (1 - η) ^ 18 * (((2 : ℝ) ^ (-(d : ℝ))) ^ 12 * ((2 : ℝ) ^ (-(d : ℝ))) ^ 6)
        = ((1 - η) * (2 : ℝ) ^ (-(d : ℝ))) ^ 12 * ((1 - η) * (2 : ℝ) ^ (-(d : ℝ))) ^ 6 := by ring
      _ ≤ κ ^ 12 * w ^ 6 := mul_le_mul (pow_le_pow_left₀ (by nlinarith) hκ_lo 12)
          (pow_le_pow_left₀ (by nlinarith) hw_lo 6) (by positivity) (by positivity)
  have h18_lo : 1 - 18 * η ≤ (1 - η) ^ 18 := by
    have hge1 : 1 - 3 * η ≤ (1 - η) ^ 3 := by nlinarith [sq_nonneg η]
    have hge2 : (1 - 3 * η) ^ 2 ≤ (1 - η) ^ 6 := by
      rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul]
      exact pow_le_pow_left₀ (by linarith) hge1 2
    have hge3 : 1 - 6 * η ≤ (1 - η) ^ 6 := by nlinarith [sq_nonneg η]
    have hge4 : (1 - 6 * η) ^ 3 ≤ (1 - η) ^ 18 := by
      rw [show (18 : ℕ) = 6 * 3 by decide, pow_mul]
      exact pow_le_pow_left₀ (by linarith) hge3 3
    nlinarith [sq_nonneg η]
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  calc (1 : ℝ) ≤ (1 + 30 * η) * (1 - η) ^ 18 := by nlinarith [sq_nonneg η]
    _ = (1 + 30 * η) * (2 : ℝ) ^ (18 * (d : ℝ)) *
          ((1 - η) ^ 18 * (2 : ℝ) ^ (-(18 * (d : ℝ)))) := by
        have h20 : (2 : ℝ) ^ (18 * (d : ℝ)) * (2 : ℝ) ^ (-(18 * (d : ℝ))) = 1 := by
          rw [← Real.rpow_add (by norm_num)]
          simp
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
  have hδ : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ η * (2 : ℝ) ^ (-(((a + b : ℕ) : ℝ) * (d : ℝ))) :=
    hrank.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by nlinarith [Nat.cast_nonneg (α := ℝ) d]))
      hη0.le)
  have hnum_hi := (abs_le.mp (hnum.trans hδ)).right
  have hpow : (2 : ℝ) ^ (-(((a + b : ℕ) : ℝ) * (d : ℝ))) =
      ((2 : ℝ) ^ (-(d : ℝ))) ^ a * ((2 : ℝ) ^ (-(d : ℝ))) ^ b := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  have hden_lo : (1 - η) ^ (a + b) * (2 : ℝ) ^ (-(((a + b : ℕ) : ℝ) * (d : ℝ))) ≤
      κ ^ a * w ^ b := by
    have h1m : 0 ≤ (1 - η) * (2 : ℝ) ^ (-(d : ℝ)) := by nlinarith
    rw [hpow, pow_add]
    calc (1 - η) ^ a * (1 - η) ^ b * (((2 : ℝ) ^ (-(d : ℝ))) ^ a * ((2 : ℝ) ^ (-(d : ℝ))) ^ b)
        = ((1 - η) * (2 : ℝ) ^ (-(d : ℝ))) ^ a * ((1 - η) * (2 : ℝ) ^ (-(d : ℝ))) ^ b := by
          rw [mul_pow, mul_pow]
          ring
      _ ≤ κ ^ a * w ^ b := mul_le_mul (pow_le_pow_left₀ h1m hκ_lo a)
          (pow_le_pow_left₀ h1m hw_lo b) (pow_nonneg h1m b) (by positivity)
  have hC_nn : 0 ≤ C := by
    have h1m_pos : 0 < (1 - η) ^ (a + b) := pow_pos (by linarith) _
    nlinarith
  have h2pos : 0 < (2 : ℝ) ^ (-(((a + b : ℕ) : ℝ) * (d : ℝ))) :=
    Real.rpow_pos_of_pos (by norm_num) _
  rw [div_le_iff₀ (by positivity)]
  calc num ≤ (1 + η) * (2 : ℝ) ^ (-(((a + b : ℕ) : ℝ) * (d : ℝ))) := by linarith
    _ ≤ C * ((1 - η) ^ (a + b) * (2 : ℝ) ^ (-(((a + b : ℕ) : ℝ) * (d : ℝ)))) := by
        nlinarith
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
  have hsum : (∑ a : W.carrier, ∑ b : W.carrier, bilinWeight W a.val b.val) =
      ((W.bilinVariety.filter fun p => p.fst ∈ W.carrier ∧ p.snd ∈ W.carrier).card : ℝ) *
        (Vcard ^ 2 / (W.bilinVariety.card : ℝ)) := by
    rw [← Fintype.sum_prod_type']
    have h1 : (∑ p : W.carrier × W.carrier, bilinWeight W p.fst.val p.snd.val) =
        ((univ.filter fun p : W.carrier × W.carrier =>
          (p.fst.val, p.snd.val) ∈ W.bilinVariety).card : ℝ) *
          (Vcard ^ 2 / (W.bilinVariety.card : ℝ)) := by
      simp only [bilinWeight, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Vcard]
    rw [h1]
    congr 1
    congr 1
    refine Finset.card_bij (fun p _ => (p.fst.val, p.snd.val))
      (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).right, p.fst.property, p.snd.property⟩)
      (fun _ _ _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h)))
      (fun q hq => by
        rcases mem_filter.mp hq with ⟨hb, h1, h2⟩
        exact ⟨(⟨q.fst, h1⟩, ⟨q.snd, h2⟩), mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩)
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, hsum, Fintype.card_coe, κ, w]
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
  have h1η : 1 + η ≤ (1 + 8 * η) * (1 - η) ^ 3 := by
    have h3 : 1 - 3 * η ≤ (1 - η) ^ 3 := by nlinarith [sq_nonneg η]
    nlinarith [sq_nonneg η]
  have hnum := W.card_bilinVariety_inter_carrier_sub_le h0 hr
  simpa only [pow_one, Nat.cast_ofNat] using
    moment_ratio_le_of_rank (a := 1) (b := 2) W hr (by decide) hη0 hη_tiny hrank
      (by simpa [Nat.cast_ofNat] using hnum) h1η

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
  have hsum : (∑ a : W.carrier, ∑ c₀ : W.carrier, ∑ c₁ : W.carrier,
      bilinWeight W a.val c₀.val * bilinWeight W a.val c₁.val) =
      (((univ : Finset (W.carrier × W.carrier × W.carrier)).filter fun (a, c₀, c₁) =>
        (a.val, c₀.val) ∈ W.bilinVariety ∧ (a.val, c₁.val) ∈ W.bilinVariety).card : ℝ) *
        (Vcard ^ 2 / (W.bilinVariety.card : ℝ)) ^ 2 := by
    rw [show (∑ a : W.carrier, ∑ c₀ : W.carrier, ∑ c₁ : W.carrier,
        bilinWeight W a.val c₀.val * bilinWeight W a.val c₁.val) =
        ∑ t : W.carrier × W.carrier × W.carrier,
          bilinWeight W t.fst.val t.snd.fst.val * bilinWeight W t.fst.val t.snd.snd.val by
      simp only [Fintype.sum_prod_type]]
    have hpt : ∀ t : W.carrier × W.carrier × W.carrier,
        bilinWeight W t.fst.val t.snd.fst.val * bilinWeight W t.fst.val t.snd.snd.val =
        if (match t with
          | (a, c₀, c₁) => (a.val, c₀.val) ∈ W.bilinVariety ∧ (a.val, c₁.val) ∈ W.bilinVariety)
          then (Vcard ^ 2 / (W.bilinVariety.card : ℝ)) ^ 2 else 0 := fun (a, c₀, c₁) => by
      by_cases h1 : (a.val, c₀.val) ∈ W.bilinVariety <;>
        by_cases h2 : (a.val, c₁.val) ∈ W.bilinVariety <;>
        simp [bilinWeight, h1, h2, Vcard, sq]
    rw [Finset.sum_congr rfl fun t _ => hpt t, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, hsum, Fintype.card_coe, κ, w]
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
  have h1η : 1 + η ≤ (1 + 12 * η) * (1 - η) ^ 5 := by
    have h2 : 1 - 2 * η ≤ (1 - η) ^ 2 := by nlinarith [sq_nonneg η]
    have h3 : 1 - 3 * η ≤ (1 - η) ^ 3 := by nlinarith [sq_nonneg η]
    have h5 : (1 - 2 * η) * (1 - 3 * η) ≤ (1 - η) ^ 5 := by
      rw [show (5 : ℕ) = 2 + 3 by decide, pow_add]
      exact mul_le_mul h2 h3 (by linarith) (by positivity)
    nlinarith [sq_nonneg η]
  exact moment_ratio_le_of_rank (a := 2) (b := 3) W hr (by decide) hη0 hη_tiny hrank
    (by simpa [Nat.cast_ofNat] using card_moment13_sub_le W h0 hr) h1η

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
  have hsum : (∑ b₀ : W.carrier, ∑ b₁ : W.carrier, ∑ c₀ : W.carrier, ∑ c₁ : W.carrier,
      bilinWeight W b₀.val c₀.val * bilinWeight W b₀.val c₁.val *
      bilinWeight W b₁.val c₀.val * bilinWeight W b₁.val c₁.val) =
      (((univ : Finset ((W.carrier × W.carrier) × (W.carrier × W.carrier))).filter
        fun ((b₀, b₁), (c₀, c₁)) =>
        (b₀.val, c₀.val) ∈ W.bilinVariety ∧ (b₀.val, c₁.val) ∈ W.bilinVariety ∧
        (b₁.val, c₀.val) ∈ W.bilinVariety ∧ (b₁.val, c₁.val) ∈ W.bilinVariety).card : ℝ) *
        (Vcard ^ 2 / (W.bilinVariety.card : ℝ)) ^ 4 := by
    let e4 : ((W.carrier × W.carrier) × (W.carrier × W.carrier)) ≃
        (((W.carrier × W.carrier) × W.carrier) × W.carrier) :=
      { toFun := fun ((b₀, b₁), (c₀, c₁)) => (((b₀, b₁), c₀), c₁)
        invFun := fun (((b₀, b₁), c₀), c₁) => ((b₀, b₁), (c₀, c₁))
        left_inv := fun ((_, _), (_, _)) => rfl
        right_inv := fun (((_, _), _), _) => rfl }
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
      ← Fintype.sum_equiv e4 _ _ fun _ => rfl]
    have hpt : ∀ t : (W.carrier × W.carrier) × (W.carrier × W.carrier),
        bilinWeight W t.fst.fst.val t.snd.fst.val * bilinWeight W t.fst.fst.val t.snd.snd.val *
        bilinWeight W t.fst.snd.val t.snd.fst.val * bilinWeight W t.fst.snd.val t.snd.snd.val =
        if (match t with
          | ((b₀, b₁), (c₀, c₁)) =>
            (b₀.val, c₀.val) ∈ W.bilinVariety ∧ (b₀.val, c₁.val) ∈ W.bilinVariety ∧
            (b₁.val, c₀.val) ∈ W.bilinVariety ∧ (b₁.val, c₁.val) ∈ W.bilinVariety)
          then (Vcard ^ 2 / (W.bilinVariety.card : ℝ)) ^ 4 else 0 := fun ((b₀, b₁), (c₀, c₁)) => by
      by_cases h1 : (b₀.val, c₀.val) ∈ W.bilinVariety
      · by_cases h2 : (b₀.val, c₁.val) ∈ W.bilinVariety
        · by_cases h3 : (b₁.val, c₀.val) ∈ W.bilinVariety
          · by_cases h4 : (b₁.val, c₁.val) ∈ W.bilinVariety
            · simp [bilinWeight, h1, h2, h3, h4, Vcard]
              ring
            · simp [bilinWeight, h1, h2, h3, h4]
          · simp [bilinWeight, h1, h2, h3]
        · simp [bilinWeight, h1, h2]
      · simp [bilinWeight, h1]
    have hsum_eq :
        (∑ x : (W.carrier × W.carrier) × (W.carrier × W.carrier),
          bilinWeight W (e4 x).fst.fst.fst.val (e4 x).fst.snd.val *
          bilinWeight W (e4 x).fst.fst.fst.val (e4 x).snd.val *
          bilinWeight W (e4 x).fst.fst.snd.val (e4 x).fst.snd.val *
          bilinWeight W (e4 x).fst.fst.snd.val (e4 x).snd.val) =
        ∑ t : (W.carrier × W.carrier) × (W.carrier × W.carrier),
          if (match t with
            | ((b₀, b₁), (c₀, c₁)) =>
              (b₀.val, c₀.val) ∈ W.bilinVariety ∧ (b₀.val, c₁.val) ∈ W.bilinVariety ∧
              (b₁.val, c₀.val) ∈ W.bilinVariety ∧ (b₁.val, c₁.val) ∈ W.bilinVariety)
          then (Vcard ^ 2 / (W.bilinVariety.card : ℝ)) ^ 4 else 0 :=
      Finset.sum_congr rfl fun ((b₀, b₁), (c₀, c₁)) _ => hpt ((b₀, b₁), (c₀, c₁))
    rw [hsum_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, hsum, Fintype.card_coe, κ, w]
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
  have h1η : 1 + η ≤ (1 + 20 * η) * (1 - η) ^ 8 := by
    have hge1 : 1 - 4 * η ≤ (1 - η) ^ 4 := by nlinarith [sq_nonneg η, pow_nonneg hη0.le 3]
    have hge2 : (1 - 4 * η) ^ 2 ≤ (1 - η) ^ 8 := by
      rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul]
      exact pow_le_pow_left₀ (by linarith) hge1 2
    nlinarith [sq_nonneg η]
  exact moment_ratio_le_of_rank (a := 4) (b := 4) W hr (by decide) hη0 hη_tiny hrank
    (by simpa [Nat.cast_ofNat] using card_moment23_sub_le W h0 hr) h1η

/-! ### Fibre Disintegration of the Weighted Cube Average `ℬ(F)` -/

/-- Eight-corner alternating product `∏_{ω ∈ {0, 1}³} C^{|ω|} f(c_ω)` on a 3-cube `c`. -/
private def cubeProdOf {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
    (c : QuadraticVariety.GowersCube3 n) : ℂ :=
  f c.root * conj (f (c.root + c.step1)) * conj (f (c.root + c.step2)) *
  f (c.root + c.step1 + c.step2) * conj (f (c.root + c.step3)) *
  f (c.root + c.step1 + c.step3) * f (c.root + c.step2 + c.step3) *
  conj (f (c.root + c.step1 + c.step2 + c.step3))

/-- Every `1`-bounded function on `W.carrier` satisfies `‖cubeProdOf f c‖ ≤ 1` for `c ∈ W.cubes`. -/
private theorem norm_cubeProdOf_le_one {n : ℕ} (W : QuadraticVariety n) {f : (Fin n → ZMod 2) → ℂ}
    (hf : ∀ x ∈ W.carrier, ‖f x‖ ≤ 1) {c : QuadraticVariety.GowersCube3 n} (hc : c ∈ W.cubes) :
    ‖cubeProdOf f c‖ ≤ 1 :=
  norm_cube_prod_le_one W hf hc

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
  by_cases hm : (![a₀.val, a₁.val], ![b₀.val, b₁.val], ![c₀.val, c₁.val]) ∈ W.sextupleSet
  · rw [ite_eq_left hm]
    rcases (QuadraticVariety.mem_sextupleSet W _ _ _).mp hm with ⟨_, _, _, hxy, hxz, hyz⟩
    have hbw : ∀ u v, (u, v) ∈ W.bilinVariety →
        bilinWeight W u v = Vcard ^ 2 / (W.bilinVariety.card : ℝ) := fun u v h => by
      simp [bilinWeight, h, Vcard]
    rw [hbw a₀.val b₀.val (hxy 0 0), hbw a₀.val b₁.val (hxy 0 1),
      hbw a₁.val b₀.val (hxy 1 0), hbw a₁.val b₁.val (hxy 1 1),
      hbw a₀.val c₀.val (hxz 0 0), hbw a₀.val c₁.val (hxz 0 1),
      hbw a₁.val c₀.val (hxz 1 0), hbw a₁.val c₁.val (hxz 1 1),
      hbw b₀.val c₀.val (hyz 0 0), hbw b₀.val c₁.val (hyz 0 1),
      hbw b₁.val c₀.val (hyz 1 0), hbw b₁.val c₁.val (hyz 1 1)]
    ring
  · rw [ite_eq_right hm]
    by_contra hne
    have hmem : ∀ u v, bilinWeight W u v ≠ 0 → (u, v) ∈ W.bilinVariety := fun u v h => by
      by_contra hn
      exact h (by simp [bilinWeight, hn])
    simp only [mul_eq_zero, not_or] at hne
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h00, h01⟩, h10⟩, h11⟩, g00⟩, g01⟩, g10⟩, g11⟩, k00⟩, k01⟩, k10⟩, k11⟩ := hne
    exact hm ((QuadraticVariety.mem_sextupleSet W _ _ _).mpr
      ⟨fun i => match i with | 0 => a₀.property | 1 => a₁.property,
       fun j => match j with | 0 => b₀.property | 1 => b₁.property,
       fun k => match k with | 0 => c₀.property | 1 => c₁.property,
       fun i j => match i, j with
         | 0, 0 => hmem _ _ h00 | 0, 1 => hmem _ _ h01
         | 1, 0 => hmem _ _ h10 | 1, 1 => hmem _ _ h11,
       fun i k => match i, k with
         | 0, 0 => hmem _ _ g00 | 0, 1 => hmem _ _ g01
         | 1, 0 => hmem _ _ g10 | 1, 1 => hmem _ _ g11,
       fun j k => match j, k with
         | 0, 0 => hmem _ _ k00 | 0, 1 => hmem _ _ k01
         | 1, 0 => hmem _ _ k10 | 1, 1 => hmem _ _ k11⟩)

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
  have hprod :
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
      ∑ p ∈ (univ : Finset ((W.carrier × W.carrier) × (W.carrier × W.carrier) ×
          (W.carrier × W.carrier))).filter (fun ((a₀, a₁), (b₀, b₁), (c₀, c₁)) =>
          (![a₀.val, a₁.val], ![b₀.val, b₁.val], ![c₀.val, c₁.val]) ∈ W.sextupleSet),
        (((Vcard ^ 2 / (W.bilinVariety.card : ℝ)) ^ 12 : ℝ) : ℂ) *
        cubeProdOf f (QuadraticVariety.cubeParamMap
          (![p.fst.fst.val, p.fst.snd.val], ![p.snd.fst.fst.val, p.snd.fst.snd.val],
           ![p.snd.snd.fst.val, p.snd.snd.snd.val])) := by
    rw [Finset.sum_filter]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₀ _ => Finset.sum_congr rfl fun a₁ _ =>
      Finset.sum_congr rfl fun b₀ _ => Finset.sum_congr rfl fun b₁ _ =>
      Finset.sum_congr rfl fun c₀ _ => Finset.sum_congr rfl fun c₁ _ => ?_
    rw [bilinWeight_twelve_prod_eq_ite W a₀ a₁ b₀ b₁ c₀ c₁]
    split_ifs <;> simp [Vcard]
  rw [hprod]
  refine Finset.sum_bij
    (fun ((a₀, a₁), (b₀, b₁), (c₀, c₁)) _ =>
      (![a₀.val, a₁.val], ![b₀.val, b₁.val], ![c₀.val, c₁.val]))
    (fun ((a₀, a₁), (b₀, b₁), (c₀, c₁)) hp => (mem_filter.mp hp).right)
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
      exact ⟨((⟨x 0, hx 0⟩, ⟨x 1, hx 1⟩),
        ((⟨y 0, hy 0⟩, ⟨y 1, hy 1⟩), (⟨z 0, hz 0⟩, ⟨z 1, hz 1⟩))),
        mem_filter.mpr ⟨mem_univ _, by
          have ht' : (![x 0, x 1], ![y 0, y 1], ![z 0, z 1]) = (x, y, z) :=
            Prod.ext (funext fun i => by fin_cases i <;> rfl)
              (Prod.ext (funext fun i => by fin_cases i <;> rfl)
                (funext fun i => by fin_cases i <;> rfl))
          simpa [ht'] using ht⟩,
        Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (Prod.ext (funext fun i => by fin_cases i <;> rfl)
            (funext fun i => by fin_cases i <;> rfl))⟩)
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
  simp only [cubeProdOf, QuadraticVariety.cubeParamMap, Matrix.cons_val_zero, Matrix.cons_val_one]
  have e1 : a₀ + b₀ + c₀ + (a₁ + a₀) = a₁ + b₀ + c₀ := by
    ext i
    simp only [Pi.add_apply]
    linear_combination CharTwo.add_self_eq_zero (a₀ i)
  have e2 : a₀ + b₀ + c₀ + (b₁ + b₀) = a₀ + b₁ + c₀ := by
    ext i
    simp only [Pi.add_apply]
    linear_combination CharTwo.add_self_eq_zero (b₀ i)
  have e3 : a₀ + b₀ + c₀ + (c₁ + c₀) = a₀ + b₀ + c₁ := by
    ext i
    simp only [Pi.add_apply]
    linear_combination CharTwo.add_self_eq_zero (c₀ i)
  have e12 : a₀ + b₀ + c₀ + (a₁ + a₀) + (b₁ + b₀) = a₁ + b₁ + c₀ := by
    rw [e1]
    ext i
    simp only [Pi.add_apply]
    linear_combination CharTwo.add_self_eq_zero (b₀ i)
  have e13 : a₀ + b₀ + c₀ + (a₁ + a₀) + (c₁ + c₀) = a₁ + b₀ + c₁ := by
    rw [e1]
    ext i
    simp only [Pi.add_apply]
    linear_combination CharTwo.add_self_eq_zero (c₀ i)
  have e23 : a₀ + b₀ + c₀ + (b₁ + b₀) + (c₁ + c₀) = a₀ + b₁ + c₁ := by
    rw [e2]
    ext i
    simp only [Pi.add_apply]
    linear_combination CharTwo.add_self_eq_zero (c₀ i)
  have e123 : a₀ + b₀ + c₀ + (a₁ + a₀) + (b₁ + b₀) + (c₁ + c₀) = a₁ + b₁ + c₁ := by
    rw [e12]
    ext i
    simp only [Pi.add_apply]
    linear_combination CharTwo.add_self_eq_zero (c₀ i)
  rw [e123, e12, e13, e23, e1, e2, e3]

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
  rw [weightedCubeAvg]
  have hsumK :
      (∑ a₀ : W.carrier, ∑ a₁ : W.carrier, ∑ b₀ : W.carrier, ∑ b₁ : W.carrier,
       ∑ c₀ : W.carrier, ∑ c₁ : W.carrier,
        ((bilinWeight W a₀.val b₀.val * bilinWeight W a₀.val b₁.val *
          bilinWeight W a₁.val b₀.val * bilinWeight W a₁.val b₁.val *
          bilinWeight W a₀.val c₀.val * bilinWeight W a₀.val c₁.val *
          bilinWeight W a₁.val c₀.val * bilinWeight W a₁.val c₁.val *
          bilinWeight W b₀.val c₀.val * bilinWeight W b₀.val c₁.val *
          bilinWeight W b₁.val c₀.val * bilinWeight W b₁.val c₁.val : ℝ) : ℂ) *
        (f (a₀.val + b₀.val + c₀.val) * conj (f (a₁.val + b₀.val + c₀.val)) *
         conj (f (a₀.val + b₁.val + c₀.val)) * f (a₁.val + b₁.val + c₀.val) *
         conj (f (a₀.val + b₀.val + c₁.val)) * f (a₁.val + b₀.val + c₁.val) *
         f (a₀.val + b₁.val + c₁.val) * conj (f (a₁.val + b₁.val + c₁.val)))) =
      (((Vcard ^ 2 / (W.bilinVariety.card : ℝ)) ^ 12 : ℝ) : ℂ) *
        ∑ t ∈ W.sextupleSet, cubeProdOf f (QuadraticVariety.cubeParamMap t) := by
    rw [← sum_bilinWeight_six_eq_sum_sextupleSet W f]
    simp_rw [cubeProdOf_cubeParamMap]
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, hsumK, Fintype.card_coe]
  rw [← Finset.sum_fiberwise_of_maps_to (g := QuadraticVariety.cubeParamMap) (t := W.cubes)
    (fun t ht => QuadraticVariety.cubeParamMap_mem_cubes W h0 ht)]
  have hfib_sum : ∀ c ∈ W.cubes,
      (∑ t ∈ W.sextupleSet.filter fun t => QuadraticVariety.cubeParamMap t = c,
        cubeProdOf f (QuadraticVariety.cubeParamMap t)) =
      (((W.sextupleSet.filter fun t => QuadraticVariety.cubeParamMap t = c).card : ℝ) : ℂ) *
        cubeProdOf f c := fun c _ => by
    rw [Finset.sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).right],
      Finset.sum_const, nsmul_eq_mul, Complex.ofReal_natCast]
  rw [Finset.sum_congr rfl hfib_sum]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    div_eq_mul_inv]
  have hcoef :
      (((Vcard ^ 2 / (W.bilinVariety.card : ℝ)) ^ 12 : ℝ) : ℂ) *
        ((W.carrier.card : ℂ)⁻¹ * (W.carrier.card : ℂ)⁻¹ * (W.carrier.card : ℂ)⁻¹ *
         (W.carrier.card : ℂ)⁻¹ * (W.carrier.card : ℂ)⁻¹ * (W.carrier.card : ℂ)⁻¹) =
      (((κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹ : ℝ) : ℂ) := by
    have hR : (Vcard ^ 2 / (W.bilinVariety.card : ℝ)) ^ 12 *
        ((W.carrier.card : ℝ)⁻¹ * (W.carrier.card : ℝ)⁻¹ * (W.carrier.card : ℝ)⁻¹ *
         (W.carrier.card : ℝ)⁻¹ * (W.carrier.card : ℝ)⁻¹ * (W.carrier.card : ℝ)⁻¹) =
        (κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹ := by
      simp only [κ, w]
      field_simp
    simpa [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] using
      congrArg Complex.ofReal hR
  calc _ = (((Vcard ^ 2 / (W.bilinVariety.card : ℝ)) ^ 12 : ℝ) : ℂ) *
        ((W.carrier.card : ℂ)⁻¹ * (W.carrier.card : ℂ)⁻¹ * (W.carrier.card : ℂ)⁻¹ *
         (W.carrier.card : ℂ)⁻¹ * (W.carrier.card : ℂ)⁻¹ * (W.carrier.card : ℂ)⁻¹) *
        ∑ c ∈ W.cubes,
          (((W.sextupleSet.filter fun t => QuadraticVariety.cubeParamMap t = c).card : ℝ) : ℂ) *
            cubeProdOf f c := by ring
    _ = _ := by rw [hcoef]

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
  have hV2_ne : Vcard ^ 2 ≠ 0 := by positivity
  have hδ3 : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ η * (2 : ℝ) ^ (-(3 * (d : ℝ))) :=
    hrank.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d]))
      hη0.le)
  have hbad_each : ∀ c ∈ W.badCubes,
      |((W.sextupleSet.filter fun t => QuadraticVariety.cubeParamMap t = c).card : ℝ) - M0| ≤
        3 * (2 : ℝ) ^ (-(3 * (d : ℝ))) * Vcard ^ 2 := fun c _ => by
    have hle1 : ((W.sextupleSet.filter fun t =>
          QuadraticVariety.cubeParamMap t = c).card : ℝ) ≤
        ((W.bilinVariety.filter fun p => p.fst ∈ W.carrier ∧ p.snd ∈ W.carrier).card : ℝ) := by
      exact_mod_cast W.card_fibre_le_bilinVariety_inter c
    have hle2 := (abs_le.mp ((W.card_bilinVariety_inter_carrier_sub_le h0 hr).trans hδ3)).right
    have hfib_hi : ((W.sextupleSet.filter fun t =>
          QuadraticVariety.cubeParamMap t = c).card : ℝ) ≤
        2 * (2 : ℝ) ^ (-(3 * (d : ℝ))) * Vcard ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hle2 (pow_nonneg hV_pos.le 2)
      have hmul' :
          ((W.bilinVariety.filter fun p => p.fst ∈ W.carrier ∧ p.snd ∈ W.carrier).card : ℝ) -
            (2 : ℝ) ^ (-(3 * (d : ℝ))) * Vcard ^ 2 ≤
          η * (2 : ℝ) ^ (-(3 * (d : ℝ))) * Vcard ^ 2 := by
        simpa [Vcard, d, sub_mul, div_mul_cancel₀ _ hV2_ne] using hmul
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(3 * (d : ℝ))),
        pow_pos hV_pos 2]
    have hM0_le : M0 ≤ (2 : ℝ) ^ (-(3 * (d : ℝ))) * Vcard ^ 2 :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
    rw [abs_le]
    have hnn_card : (0 : ℝ) ≤ ((W.sextupleSet.filter fun t =>
        QuadraticVariety.cubeParamMap t = c).card : ℝ) := Nat.cast_nonneg _
    have hM0_nn : 0 ≤ M0 := by
      dsimp only [M0]
      positivity
    constructor <;> linarith
  have h2r : (2 : ℝ) ^ (-(r : ℝ)) ≤ η * (2 : ℝ) ^ (-(19 * (d : ℝ))) := by
    have hsq : (2 : ℝ) ^ (-(r : ℝ)) = ((2 : ℝ) ^ (-(r : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rw [hsq]
    calc ((2 : ℝ) ^ (-(r : ℝ) / 2)) ^ 2
        ≤ (η * (2 : ℝ) ^ (-(20 * (d : ℝ)))) ^ 2 := pow_le_pow_left₀ (by positivity) hrank 2
      _ = η ^ 2 * (2 : ℝ) ^ (-(40 * (d : ℝ))) := by
          rw [mul_pow]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1
          ring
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
          rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1
          push_cast
          ring
        calc _ = 3 * η * ((2 : ℝ) ^ (4 * d) * (2 : ℝ) ^ (-(19 * (d : ℝ))) *
                (2 : ℝ) ^ (-(3 * (d : ℝ)))) * Vcard ^ 6 := by ring
          _ = _ := by rw [hpow]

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
  have hV2_ne : Vcard ^ 2 ≠ 0 := by positivity
  have hδ11 : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ η * (2 : ℝ) ^ (-(11 * (d : ℝ))) :=
    hrank.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d]))
      hη0.le)
  have hpart :
      (∑ c ∈ W.cubes,
        |((W.sextupleSet.filter fun t => QuadraticVariety.cubeParamMap t = c).card : ℝ) - M0|) =
      (∑ c ∈ W.cubes \ W.badCubes,
        |((W.sextupleSet.filter fun t => QuadraticVariety.cubeParamMap t = c).card : ℝ) - M0|) +
      (∑ c ∈ W.badCubes,
        |((W.sextupleSet.filter fun t => QuadraticVariety.cubeParamMap t = c).card : ℝ) - M0|) := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset W.badCubes_subset]
  have hgood_part :
      (∑ c ∈ W.cubes \ W.badCubes,
        |((W.sextupleSet.filter fun t => QuadraticVariety.cubeParamMap t = c).card : ℝ) - M0|) ≤
        (W.cubes.card : ℝ) * (η * M0) := by
    calc _ ≤ ∑ _c ∈ W.cubes \ W.badCubes, (η * M0) := Finset.sum_le_sum fun c hc => by
          rcases mem_sdiff.mp hc with ⟨hcΩ, hng⟩
          have hle := (W.card_fibre_good_sub_le h0 hr hcΩ hng).trans hδ11
          have heq : |((W.sextupleSet.filter fun t =>
                QuadraticVariety.cubeParamMap t = c).card : ℝ) - M0| =
              |((W.sextupleSet.filter fun t =>
                QuadraticVariety.cubeParamMap t = c).card : ℝ) / Vcard ^ 2 -
                (2 : ℝ) ^ (-(11 * (d : ℝ)))| * Vcard ^ 2 := by
            have hVabs : Vcard ^ 2 = |Vcard ^ 2| := (abs_of_pos (pow_pos hV_pos 2)).symm
            conv_rhs =>
              arg 2
              rw [hVabs]
            rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hV2_ne]
          rw [heq]
          calc _ ≤ (η * (2 : ℝ) ^ (-(11 * (d : ℝ)))) * Vcard ^ 2 :=
                mul_le_mul_of_nonneg_right hle (by positivity)
            _ = η * M0 := by
                dsimp only [M0]
                ring
      _ ≤ (W.cubes.card : ℝ) * (η * M0) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card sdiff_subset))
            (by positivity)
  have hbad_part := sum_badCubes_fibre_err_le W h0 hr hη0 hη_tiny hrank
  rw [hpart, mul_add]
  have ht1 : (κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹ * ((W.cubes.card : ℝ) * (η * M0)) ≤ 2 * η := by
    calc _ = η * ((κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹ * (M0 * (W.cubes.card : ℝ))) := by ring
      _ ≤ η * (1 + 40 * η) := mul_le_mul_of_nonneg_left hmain_coef hη0.le
      _ ≤ 2 * η := by nlinarith
  have ht2 : (κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹ *
      (3 * η * (2 : ℝ) ^ (-(18 * (d : ℝ))) * Vcard ^ 6) ≤ 4 * η := by
    have hrew2 : (κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹ *
        (3 * η * (2 : ℝ) ^ (-(18 * (d : ℝ))) * Vcard ^ 6) =
        3 * η * ((κ ^ 12 * w ^ 6)⁻¹ * (2 : ℝ) ^ (-(18 * (d : ℝ)))) := by field_simp
    rw [hrew2]
    have h1 : (κ ^ 12 * w ^ 6)⁻¹ * (2 : ℝ) ^ (-(18 * (d : ℝ))) ≤ 1 + 30 * η := by
      calc _ ≤ ((1 + 30 * η) * (2 : ℝ) ^ (18 * (d : ℝ))) * (2 : ℝ) ^ (-(18 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_right hinv18 (by positivity)
        _ = 1 + 30 * η := by
            rw [mul_assoc, ← Real.rpow_add (by norm_num)]
            simp
    nlinarith
  have hle1 := mul_le_mul_of_nonneg_left hgood_part
    (by positivity : 0 ≤ (κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹)
  have hle2 := mul_le_mul_of_nonneg_left hbad_part
    (by positivity : 0 ≤ (κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹)
  linarith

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
  have hV_pos : 0 < Vcard := by positivity
  obtain ⟨_, _, _, _, hWne, hBne, hinv18⟩ :=
    bilin_carrier_density_bounds W hr hη0 hη_tiny hrank
  have hδ7 : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ η * (2 : ℝ) ^ (-(7 * (d : ℝ))) :=
    hrank.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d]))
      hη0.le)
  have hω_err := (W.card_cubes_sub_le h0 hr).trans hδ7
  have hω_lo : (1 - η) * (2 : ℝ) ^ (-(7 * (d : ℝ))) ≤ ω := by linarith [(abs_le.mp hω_err).left]
  have hω_hi : ω ≤ (1 + η) * (2 : ℝ) ^ (-(7 * (d : ℝ))) := by linarith [(abs_le.mp hω_err).right]
  have hΩ_pos : 0 < W.cubes.card := by
    have hpos : 0 < ω := lt_of_lt_of_le
      (by nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(7 * (d : ℝ)))]) hω_lo
    have hnum : (0 : ℝ) < (W.cubes.card : ℝ) := by
      have hmul := mul_pos hpos (pow_pos hV_pos 4)
      simpa [ω, div_mul_cancel₀ _ (by positivity : Vcard ^ 4 ≠ 0)] using hmul
    exact_mod_cast hnum
  have hB_fib : (B : ℂ) = (((κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹ : ℝ) : ℂ) *
      ∑ c ∈ W.cubes,
        (((W.sextupleSet.filter fun t => QuadraticVariety.cubeParamMap t = c).card : ℝ) : ℂ) *
          cubeProdOf f c :=
    hB_eq.symm.trans (weightedCubeAvg_bilinWeight_eq_sum_fibres W h0 hBne hWne f)
  have hsplit :
      (∑ c ∈ W.cubes,
        (((W.sextupleSet.filter fun t => QuadraticVariety.cubeParamMap t = c).card : ℝ) : ℂ) *
          cubeProdOf f c) =
      (M0 : ℂ) * (∑ c ∈ W.cubes, cubeProdOf f c) +
      ∑ c ∈ W.cubes,
        ((((W.sextupleSet.filter fun t => QuadraticVariety.cubeParamMap t = c).card : ℝ) -
            M0 : ℝ) : ℂ) * cubeProdOf f c := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by
      push_cast
      ring
  have hB_norm : B ≤ (κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹ *
      (M0 * (localGowersU3 W f ^ 8 * (W.cubes.card : ℝ)) +
       ∑ c ∈ W.cubes,
         |((W.sextupleSet.filter fun t =>
             QuadraticVariety.cubeParamMap t = c).card : ℝ) - M0|) := by
    rw [← Real.norm_of_nonneg hB_nn, ← Complex.norm_real, hB_fib, hsplit, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (localGowersU3_pow_eight_mul_cubes W f hΩ_pos).symm.le (by positivity)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_cubeProdOf_le_one W hf hc)
  have hmain_coef : (κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹ * (M0 * (W.cubes.card : ℝ)) ≤ 1 + 40 * η := by
    have hrew_m : (κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹ * (M0 * (W.cubes.card : ℝ)) =
        (κ ^ 12 * w ^ 6)⁻¹ * ((2 : ℝ) ^ (-(11 * (d : ℝ))) * ω) := by
      simp only [M0, ω]
      field_simp
    rw [hrew_m]
    calc (κ ^ 12 * w ^ 6)⁻¹ * ((2 : ℝ) ^ (-(11 * (d : ℝ))) * ω)
        ≤ ((1 + 30 * η) * (2 : ℝ) ^ (18 * (d : ℝ))) *
            ((2 : ℝ) ^ (-(11 * (d : ℝ))) * ((1 + η) * (2 : ℝ) ^ (-(7 * (d : ℝ))))) :=
          mul_le_mul hinv18 (mul_le_mul_of_nonneg_left hω_hi (by positivity))
            (by positivity) (by positivity)
      _ = (1 + 30 * η) * (1 + η) := by
          have hpow0 : (2 : ℝ) ^ (18 * (d : ℝ)) * ((2 : ℝ) ^ (-(11 * (d : ℝ))) *
              (2 : ℝ) ^ (-(7 * (d : ℝ)))) = 1 := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            have h0' : 18 * (d : ℝ) + (-(11 * (d : ℝ)) + -(7 * (d : ℝ))) = 0 := by ring
            rw [h0', Real.rpow_zero]
          calc _ = (1 + 30 * η) * (1 + η) * ((2 : ℝ) ^ (18 * (d : ℝ)) *
                  ((2 : ℝ) ^ (-(11 * (d : ℝ))) * (2 : ℝ) ^ (-(7 * (d : ℝ))))) := by ring
            _ = (1 + 30 * η) * (1 + η) := by rw [hpow0, mul_one]
      _ ≤ 1 + 40 * η := by nlinarith [sq_nonneg η]
  have herr_sum := sum_fibre_err_le W h0 hr hη0 hη_tiny hrank hinv18 hmain_coef
  calc B ≤ (κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹ * (M0 * (W.cubes.card : ℝ)) * localGowersU3 W f ^ 8 +
          (κ ^ 12 * w ^ 6 * Vcard ^ 6)⁻¹ *
            (∑ c ∈ W.cubes,
              |((W.sextupleSet.filter fun t =>
                QuadraticVariety.cubeParamMap t = c).card : ℝ) - M0|) := by linarith [hB_norm]
    _ ≤ (1 + 40 * η) * localGowersU3 W f ^ 8 + 6 * η :=
        add_le_add (mul_le_mul_of_nonneg_right hmain_coef (by positivity)) herr_sum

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
  have hmem_add : ∀ a b : W.carrier, (a.val, b.val) ∈ W.bilinVariety → a.val + b.val ∈ W.carrier :=
    fun a b hab =>
      ((QuadraticVariety.mem_carrier_cube_iff_bilin W h0 a.val b.val 0).mpr
        ⟨a.property, b.property, h0, hab,
          (QuadraticVariety.mem_bilinVariety W _ _).mpr
            ⟨((QuadraticVariety.mem_bilinVariety W _ _).mp hab).left, W.dir.zero_mem, fun j => by
              rw [quadPolarForm_symm]
              exact isAltSymBilin_zero_left (quadPolarForm_isAltSymBilin (W.quads_deg j)) _⟩,
          (QuadraticVariety.mem_bilinVariety W _ _).mpr
            ⟨((QuadraticVariety.mem_bilinVariety W _ _).mp hab).right.left, W.dir.zero_mem,
              fun j => by
                rw [quadPolarForm_symm]
                exact isAltSymBilin_zero_left
                  (quadPolarForm_isAltSymBilin (W.quads_deg j)) _⟩⟩).right.right.right.left
  refine ⟨P', Q', R',
    fun a b => by
      dsimp only [P']
      split_ifs with h
      · exact hfs 3 _ (hmem_add a b h)
      · simp,
    fun a c => by
      dsimp only [Q']
      split_ifs with h
      · simp only [norm_mul]
        have h02 : ‖fs 0 a.val‖ * ‖fs 2 c.val‖ ≤ 1 :=
          (mul_le_mul (hfs 0 _ a.property) (hfs 2 _ c.property)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        exact (mul_le_mul h02 (hfs 4 _ (hmem_add a c h)) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul 1)
      · simp,
    fun b c => by
      dsimp only [R']
      split_ifs with h
      · simp only [norm_mul]
        exact (mul_le_mul (hfs 1 _ b.property) (hfs 5 _ (hmem_add b c h))
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      · simp, ?_⟩
  unfold rootedVarietyExpect weightedTrilinearAvg
  refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ =>
    Finset.expect_congr rfl fun c _ => ?_
  by_cases hab : (a.val, b.val) ∈ W.bilinVariety
  · by_cases hac : (a.val, c.val) ∈ W.bilinVariety
    · by_cases hbc : (b.val, c.val) ∈ W.bilinVariety
      · simp only [P', Q', R', hab, hac, hbc, ite_true]
        ring
      · simp [bilinWeight, hbc]
    · simp [bilinWeight, hac]
  · simp [bilinWeight, hab]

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
  set η : ℝ := (ε / 64) ^ 8
  have hη0 : 0 < η := by positivity
  have hη_tiny : η ≤ 1 / 1000000 := by
    have h1 : ε / 64 ≤ 1 / 128 := by linarith
    have h2 : (ε / 64) ^ 8 ≤ (1 / 128 : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) h1 8
    dsimp only [η]
    norm_num at h2 ⊢
    linarith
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
  have hMprod :
      (𝔼 a : W.carrier, 𝔼 b : W.carrier, bilinWeight W a.val b.val) ^ 4 *
      (𝔼 a : W.carrier, 𝔼 c₀ : W.carrier, 𝔼 c₁ : W.carrier,
        bilinWeight W a.val c₀.val * bilinWeight W a.val c₁.val) ^ 2 *
      (𝔼 b₀ : W.carrier, 𝔼 b₁ : W.carrier, 𝔼 c₀ : W.carrier, 𝔼 c₁ : W.carrier,
        bilinWeight W b₀.val c₀.val * bilinWeight W b₀.val c₁.val *
        bilinWeight W b₁.val c₀.val * bilinWeight W b₁.val c₁.val) ≤ 1 + 100 * η := by
    have hnn1 : 0 ≤ 𝔼 a : W.carrier, 𝔼 b : W.carrier, bilinWeight W a.val b.val :=
      Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => hρ_nn _ _
    have hnn2 : 0 ≤ 𝔼 a : W.carrier, 𝔼 c₀ : W.carrier, 𝔼 c₁ : W.carrier,
        bilinWeight W a.val c₀.val * bilinWeight W a.val c₁.val :=
      Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
        Finset.expect_nonneg fun _ _ => mul_nonneg (hρ_nn _ _) (hρ_nn _ _)
    have hnn3 : 0 ≤ 𝔼 b₀ : W.carrier, 𝔼 b₁ : W.carrier, 𝔼 c₀ : W.carrier, 𝔼 c₁ : W.carrier,
        bilinWeight W b₀.val c₀.val * bilinWeight W b₀.val c₁.val *
        bilinWeight W b₁.val c₀.val * bilinWeight W b₁.val c₁.val :=
      Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
        Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (hρ_nn _ _) (hρ_nn _ _)) (hρ_nn _ _)) (hρ_nn _ _)
    have h123 := mul_le_mul
      (mul_le_mul (pow_le_pow_left₀ hnn1 hM12_le 4) (pow_le_pow_left₀ hnn2 hM13_le 2)
        (by positivity) (by positivity))
      hM23_le hnn3 (by positivity)
    have ha : (1 + 8 * η) ^ 4 ≤ 1 + 33 * η := by nlinarith [sq_nonneg η, pow_nonneg hη0.le 3]
    have hb : (1 + 12 * η) ^ 2 ≤ 1 + 25 * η := by nlinarith [sq_nonneg η]
    have hab := mul_le_mul ha hb (by positivity) (by positivity)
    exact h123.trans (by nlinarith)
  have hgn_nn : 0 ≤ localGowersU3 W (fs 6) := localGowersU3_nonneg W (fs 6)
  have hpow8 : ‖rootedVarietyExpect W fs‖ ^ 8 ≤ (localGowersU3 W (fs 6) + ε / 16) ^ 8 := by
    have hgn8 : localGowersU3 W (fs 6) ^ 8 ≤ 1 :=
      pow_le_one₀ hgn_nn (localGowersU3_le_one W (hfs 6))
    have h8_1 := hbound.trans (mul_le_mul hMprod hB_le hB_nn (by positivity))
    have hgn8_nn : 0 ≤ localGowersU3 W (fs 6) ^ 8 := pow_nonneg hgn_nn 8
    have h140 : (1 + 100 * η) * (1 + 40 * η) ≤ 1 + 141 * η := by nlinarith [sq_nonneg η]
    have hprod_u : (1 + 100 * η) * (1 + 40 * η) * localGowersU3 W (fs 6) ^ 8 ≤
        localGowersU3 W (fs 6) ^ 8 + 141 * η := by nlinarith
    have h8_2 : (1 + 100 * η) * ((1 + 40 * η) * localGowersU3 W (fs 6) ^ 8 + 6 * η) ≤
        localGowersU3 W (fs 6) ^ 8 + 200 * η := by nlinarith [sq_nonneg η]
    have h200 : 200 * η ≤ (ε / 16) ^ 8 := by
      have h1 : (ε / 16) ^ 8 = 4 ^ 8 * η := by
        dsimp only [η]
        ring
      rw [h1]
      norm_num
      linarith
    have hbinom : localGowersU3 W (fs 6) ^ 8 + (ε / 16) ^ 8 ≤
        (localGowersU3 W (fs 6) + ε / 16) ^ 8 := by
      have hfac : (localGowersU3 W (fs 6) + ε / 16) ^ 8 - localGowersU3 W (fs 6) ^ 8 -
          (ε / 16) ^ 8 =
          8 * localGowersU3 W (fs 6) ^ 7 * (ε / 16) +
          28 * localGowersU3 W (fs 6) ^ 6 * (ε / 16) ^ 2 +
          56 * localGowersU3 W (fs 6) ^ 5 * (ε / 16) ^ 3 +
          70 * localGowersU3 W (fs 6) ^ 4 * (ε / 16) ^ 4 +
          56 * localGowersU3 W (fs 6) ^ 3 * (ε / 16) ^ 5 +
          28 * localGowersU3 W (fs 6) ^ 2 * (ε / 16) ^ 6 +
          8 * localGowersU3 W (fs 6) * (ε / 16) ^ 7 := by ring
      have hsub : 0 ≤ (localGowersU3 W (fs 6) + ε / 16) ^ 8 - localGowersU3 W (fs 6) ^ 8 -
          (ε / 16) ^ 8 := by
        rw [hfac]
        positivity
      linarith
    linarith
  exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity) hpow8

/-- Closure of pairwise bilinearly orthogonal triples in `W` under every `3 × 3` matrix over
`𝔽₂` (core of Lemma D.14). -/
private theorem bilinTriple_closed_under_matrix {n : ℕ} (W : QuadraticVariety n)
    (h0 : 0 ∈ W.carrier) (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) (y : Fin 3 → Fin n → ZMod 2)
    (hy : ∀ i, y i ∈ W.carrier) (hB : ∀ i j, i < j → (y i, y j) ∈ W.bilinVariety) :
    (∀ i, ∑ j : Fin 3, M i j • y j ∈ W.carrier) ∧
    (∀ i j, i < j → (∑ k, M i k • y k, ∑ l, M j l • y l) ∈ W.bilinVariety) := by
  have h0' := (QuadraticVariety.mem_carrier W 0).mp h0
  have horig : W.origin ∈ W.dir := by simpa using h0'.left
  have hy_dir : ∀ i, y i ∈ W.dir := fun i => by
    have h := W.dir.add_mem ((QuadraticVariety.mem_carrier W (y i)).mp (hy i)).left horig
    have heq : y i + W.origin + W.origin = y i := by
      ext l
      simp only [Pi.add_apply]
      linear_combination CharTwo.add_self_eq_zero (W.origin l)
    rwa [heq] at h
  have hBall : ∀ i j : Fin 3, ∀ k : Fin W.quadCount,
      quadPolarForm (W.quads k) (y i) (y j) = 0 := fun i j k => by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ((QuadraticVariety.mem_bilinVariety W _ _).mp (hB i j hij)).right.right k
    · exact quadPolarForm_self (W.quads k) (y i)
    · rw [quadPolarForm_symm]
      exact ((QuadraticVariety.mem_bilinVariety W _ _).mp (hB j i hji)).right.right k
  have hlin_mem : ∀ c : Fin 3 → ZMod 2, ∑ j : Fin 3, c j • y j ∈ W.carrier := fun c => by
    rw [QuadraticVariety.mem_carrier]
    refine ⟨W.dir.add_mem (W.dir.sum_mem fun j _ => W.dir.smul_mem _ (hy_dir j)) horig,
      fun k => ?_⟩
    rw [Fin.sum_univ_three]
    have hq : ∀ j : Fin 3, W.quads k (c j • y j) = W.rhs k := fun j => by
      rcases ZMod.eq_zero_or_one (c j) with h | h
      · rw [h, zero_smul, h0'.right k]
      · rw [h, one_smul]
        exact ((QuadraticVariety.mem_carrier W (y j)).mp (hy j)).right k
    have h2z : (2 : ZMod 2) = 0 := by decide
    rw [quad_add_eq (W.quads k), quad_add_eq (W.quads k), h0'.right k, hq 0, hq 1, hq 2,
      quadPolarForm_add_left (W.quads_deg k), quadPolarForm_smul_left, quadPolarForm_smul_left,
      quadPolarForm_smul_left,
      quadPolarForm_symm (W.quads k) (y 0) (c 1 • y 1), quadPolarForm_smul_left, hBall 1 0 k,
      quadPolarForm_symm (W.quads k) (y 0) (c 2 • y 2), quadPolarForm_smul_left, hBall 2 0 k,
      quadPolarForm_symm (W.quads k) (y 1) (c 2 • y 2), quadPolarForm_smul_left, hBall 2 1 k]
    simp only [mul_zero, add_zero]
    linear_combination 2 * W.rhs k * h2z
  refine ⟨fun i => hlin_mem (M i), fun i j _ => (QuadraticVariety.mem_bilinVariety W _ _).mpr
    ⟨W.dir.sum_mem fun k _ => W.dir.smul_mem _ (hy_dir k),
     W.dir.sum_mem fun l _ => W.dir.smul_mem _ (hy_dir l), fun r => ?_⟩⟩
  have hpol_ij : ∀ a b : Fin 3, quadPolarForm (W.quads r) (M i a • y a) (M j b • y b) = 0 :=
    fun a b => by
      rw [quadPolarForm_smul_left, quadPolarForm_symm, quadPolarForm_smul_left, hBall b a r,
        mul_zero, mul_zero]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [quadPolarForm_add_left (W.quads_deg r), quadPolarForm_add_right (W.quads_deg r),
    hpol_ij, add_zero]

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
  have hsum_eq :
      (∑ a : W.carrier, ∑ b : W.carrier, ∑ c : W.carrier,
        (bilinWeight W a.val b.val : ℂ) * (bilinWeight W a.val c.val : ℂ) *
        (bilinWeight W b.val c.val : ℂ) *
        hs 0 a.val * hs 1 b.val * hs 2 c.val *
        hs 3 (a.val + b.val) * hs 4 (a.val + c.val) * hs 5 (b.val + c.val) *
        hs 6 (a.val + b.val + c.val)) =
      ((((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 2 /
          (W.bilinVariety.card : ℝ)) ^ 3 : ℝ) : ℂ) *
      ∑ y ∈ DW, ∏ k : Fin 7, hs k (∑ j : Fin 3, nonzeroFin3Vecs k j • (y j).val) := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    have hreidx : ∀ y : Fin 3 → W.carrier,
        (bilinWeight W (y 0).val (y 1).val : ℂ) * (bilinWeight W (y 0).val (y 2).val : ℂ) *
        (bilinWeight W (y 1).val (y 2).val : ℂ) *
        hs 0 (y 0).val * hs 1 (y 1).val * hs 2 (y 2).val *
        hs 3 ((y 0).val + (y 1).val) * hs 4 ((y 0).val + (y 2).val) *
        hs 5 ((y 1).val + (y 2).val) * hs 6 ((y 0).val + (y 1).val + (y 2).val) =
        if y ∈ DW then
          ((((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 2 /
              (W.bilinVariety.card : ℝ)) ^ 3 : ℝ) : ℂ) *
            ∏ k : Fin 7, hs k (∑ j : Fin 3, nonzeroFin3Vecs k j • (y j).val)
        else 0 := fun y => by
      by_cases hy : y ∈ DW
      · rw [ite_eq_left hy]
        rcases (mem_filter.mp hy).right with ⟨b01, b02, b12⟩
        simp only [bilinWeight, b01, b02, b12, ite_true, Fin.prod_univ_seven, nonzeroFin3Vecs,
          Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, zero_smul, one_smul, add_zero, zero_add, add_assoc]
        push_cast
        ring
      · rw [ite_eq_right hy]
        have hnot : ¬ (((y 0).val, (y 1).val) ∈ W.bilinVariety ∧
            ((y 0).val, (y 2).val) ∈ W.bilinVariety ∧
            ((y 1).val, (y 2).val) ∈ W.bilinVariety) :=
          fun h => hy (mem_filter.mpr ⟨mem_univ _, h⟩)
        by_cases h1 : ((y 0).val, (y 1).val) ∈ W.bilinVariety
        · by_cases h2 : ((y 0).val, (y 2).val) ∈ W.bilinVariety
          · have h3 : ((y 1).val, (y 2).val) ∉ W.bilinVariety := fun h => hnot ⟨h1, h2, h⟩
            simp [bilinWeight, h3]
          · simp [bilinWeight, h2]
        · simp [bilinWeight, h1]
    have hstep := Fintype.sum_equiv
      { toFun := fun p : (W.carrier × W.carrier) × W.carrier => ![p.fst.fst, p.fst.snd, p.snd]
        invFun := fun y : Fin 3 → W.carrier => ((y 0, y 1), y 2)
        left_inv := fun _ => rfl
        right_inv := fun y => funext fun i => by fin_cases i <;> rfl }
      (fun p =>
        (bilinWeight W p.fst.fst.val p.fst.snd.val : ℂ) *
        (bilinWeight W p.fst.fst.val p.snd.val : ℂ) *
        (bilinWeight W p.fst.snd.val p.snd.val : ℂ) *
        hs 0 p.fst.fst.val * hs 1 p.fst.snd.val * hs 2 p.snd.val *
        hs 3 (p.fst.fst.val + p.fst.snd.val) * hs 4 (p.fst.fst.val + p.snd.val) *
        hs 5 (p.fst.snd.val + p.snd.val) * hs 6 (p.fst.fst.val + p.fst.snd.val + p.snd.val))
      (fun y =>
        (bilinWeight W (y 0).val (y 1).val : ℂ) * (bilinWeight W (y 0).val (y 2).val : ℂ) *
        (bilinWeight W (y 1).val (y 2).val : ℂ) *
        hs 0 (y 0).val * hs 1 (y 1).val * hs 2 (y 2).val *
        hs 3 ((y 0).val + (y 1).val) * hs 4 ((y 0).val + (y 2).val) *
        hs 5 ((y 1).val + (y 2).val) * hs 6 ((y 0).val + (y 1).val + (y 2).val))
      fun _ => rfl
    rw [hstep, Finset.sum_congr rfl fun y _ => hreidx y, ← Finset.sum_filter, ← Finset.mul_sum]
    congr 2
    ext y
    simp [DW]
  rw [hsum_eq]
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
      rcases (mem_filter.mp hy).right with ⟨b01, b02, b12⟩
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | exact b01 | exact b02 | exact b12
  have heq : rootedVarietyExpect W fs = rootedVarietyExpect W gs := by
    rw [rootedVarietyExpect_eq_sum_bilinTriple W fs, rootedVarietyExpect_eq_sum_bilinTriple W gs]
    congr 1
    refine (Finset.sum_bij
      (fun y hy => fun i : Fin 3 =>
        ⟨∑ j : Fin 3, A.inv i j • (y j).val,
          (bilinTriple_closed_under_matrix W h0 A.inv (fun j => (y j).val)
            (fun j => (y j).property) (hB3 y hy)).left i⟩)
      (fun y hy => by
        have hcl := (bilinTriple_closed_under_matrix W h0 A.inv (fun j => (y j).val)
          (fun j => (y j).property) (hB3 y hy)).right
        exact mem_filter.mpr
          ⟨mem_univ _, hcl 0 1 (by decide), hcl 0 2 (by decide), hcl 1 2 (by decide)⟩)
      (fun y₁ _ y₂ _ heq => funext fun k => Subtype.ext (by
        have h1 : ∀ i, ∑ j : Fin 3, A.inv i j • (y₁ j).val =
            ∑ j : Fin 3, A.inv i j • (y₂ j).val :=
          fun i => congrArg Subtype.val (congrFun heq i)
        have hmul : ∀ y : Fin 3 → Fin n → ZMod 2,
            ∑ i : Fin 3, A.val k i • ∑ j : Fin 3, A.inv i j • y j = y k := fun y => by
          calc ∑ i : Fin 3, A.val k i • ∑ j : Fin 3, A.inv i j • y j
              = ∑ j : Fin 3, (∑ i : Fin 3, A.val k i * A.inv i j) • y j := by
                simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
                rw [Finset.sum_comm]
            _ = ∑ j : Fin 3, (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) k j • y j :=
                Finset.sum_congr rfl fun j _ => by rw [← Matrix.mul_apply, A.val_inv]
            _ = y k := by simp [Matrix.one_apply]
        rw [← hmul (fun j => (y₁ j).val), ← hmul (fun j => (y₂ j).val)]
        exact Finset.sum_congr rfl fun i _ => by rw [h1 i]))
      (fun x hx => by
        have hcl := bilinTriple_closed_under_matrix W h0 A.val (fun j => (x j).val)
          (fun j => (x j).property) (hB3 x hx)
        refine ⟨fun i => ⟨∑ j : Fin 3, A.val i j • (x j).val, hcl.left i⟩,
          mem_filter.mpr ⟨mem_univ _, hcl.right 0 1 (by decide), hcl.right 0 2 (by decide),
            hcl.right 1 2 (by decide)⟩, funext fun i => Subtype.ext ?_⟩
        calc ∑ j : Fin 3, A.inv i j • ∑ k : Fin 3, A.val j k • (x k).val
            = ∑ k : Fin 3, (∑ j : Fin 3, A.inv i j * A.val j k) • (x k).val := by
              simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
              rw [Finset.sum_comm]
          _ = ∑ k : Fin 3, (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i k • (x k).val :=
              Finset.sum_congr rfl fun k _ => by rw [← Matrix.mul_apply, A.inv_val]
          _ = (x i).val := by simp [Matrix.one_apply])
      (fun y _ => by
        conv_rhs => rw [← Fintype.prod_equiv σ _ _ fun _ => rfl]
        refine Finset.prod_congr rfl fun k _ => ?_
        dsimp only [gs]
        congr 1
        have hlin : ∑ i : Fin 3, nonzeroFin3Vecs (σ k) i •
              (∑ j : Fin 3, A.inv i j • (y j).val) =
            ∑ j : Fin 3, (A.inv.transpose.mulVec (nonzeroFin3Vecs (σ k)) j) • (y j).val := by
          simp only [Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct,
            Matrix.transpose_apply, Finset.sum_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]
        rw [hlin, ← hσ k, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, A.val_inv,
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
  by_cases h : x 0 ∈ W.carrier ∧ x 1 ∈ W.carrier ∧ x 2 ∈ W.carrier ∧
      (x 0, x 1) ∈ W.bilinVariety ∧ (x 0, x 2) ∈ W.bilinVariety ∧ (x 1, x 2) ∈ W.bilinVariety
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    by_contra hne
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
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', Finset.mul_sum]
  have hRHS_filt :
      (∑ p : (W.carrier × W.carrier) × W.carrier,
        (((W.bilinVariety.card : ℝ) / Vcard ^ 2 : ℝ) : ℂ) ^ 3 *
        ((bilinWeight W p.fst.fst.val p.fst.snd.val : ℂ) *
         (bilinWeight W p.fst.fst.val p.snd.val : ℂ) *
         (bilinWeight W p.fst.snd.val p.snd.val : ℂ) *
         fs 0 p.fst.fst.val * fs 1 p.fst.snd.val * fs 2 p.snd.val *
         fs 3 (p.fst.fst.val + p.fst.snd.val) * fs 4 (p.fst.fst.val + p.snd.val) *
         fs 5 (p.fst.snd.val + p.snd.val) * fs 6 (p.fst.fst.val + p.fst.snd.val + p.snd.val))) =
      ∑ p ∈ univ.filter (fun p : (W.carrier × W.carrier) × W.carrier =>
        (p.fst.fst.val, p.fst.snd.val) ∈ W.bilinVariety ∧
        (p.fst.fst.val, p.snd.val) ∈ W.bilinVariety ∧
        (p.fst.snd.val, p.snd.val) ∈ W.bilinVariety),
        fs 0 p.fst.fst.val * fs 1 p.fst.snd.val * fs 2 p.snd.val *
        fs 3 (p.fst.fst.val + p.fst.snd.val) * fs 4 (p.fst.fst.val + p.snd.val) *
        fs 5 (p.fst.snd.val + p.snd.val) * fs 6 (p.fst.fst.val + p.fst.snd.val + p.snd.val) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : (p.fst.fst.val, p.fst.snd.val) ∈ W.bilinVariety
    · by_cases h2 : (p.fst.fst.val, p.snd.val) ∈ W.bilinVariety
      · by_cases h3 : (p.fst.snd.val, p.snd.val) ∈ W.bilinVariety
        · simp only [h1, h2, h3, and_self, ite_true, bilinWeight, Vcard]
          have hcancel : (((W.bilinVariety.card : ℝ) / Vcard ^ 2 : ℝ) : ℂ) ^ 3 *
              (((Vcard ^ 2 / (W.bilinVariety.card : ℝ) : ℝ) : ℂ) *
               ((Vcard ^ 2 / (W.bilinVariety.card : ℝ) : ℝ) : ℂ) *
               ((Vcard ^ 2 / (W.bilinVariety.card : ℝ) : ℝ) : ℂ)) = 1 := by
            have hR : ((W.bilinVariety.card : ℝ) / Vcard ^ 2) ^ 3 *
                ((Vcard ^ 2 / (W.bilinVariety.card : ℝ)) *
                 (Vcard ^ 2 / (W.bilinVariety.card : ℝ)) *
                 (Vcard ^ 2 / (W.bilinVariety.card : ℝ))) = 1 := by field_simp
            simpa [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] using
              congrArg Complex.ofReal hR
          calc _ = ((((W.bilinVariety.card : ℝ) / Vcard ^ 2 : ℝ) : ℂ) ^ 3 *
                (((Vcard ^ 2 / (W.bilinVariety.card : ℝ) : ℝ) : ℂ) *
                 ((Vcard ^ 2 / (W.bilinVariety.card : ℝ) : ℝ) : ℂ) *
                 ((Vcard ^ 2 / (W.bilinVariety.card : ℝ) : ℝ) : ℂ))) *
                (fs 0 p.fst.fst.val * fs 1 p.fst.snd.val * fs 2 p.snd.val *
                 fs 3 (p.fst.fst.val + p.fst.snd.val) * fs 4 (p.fst.fst.val + p.snd.val) *
                 fs 5 (p.fst.snd.val + p.snd.val) *
                 fs 6 (p.fst.fst.val + p.fst.snd.val + p.snd.val)) := by
                  dsimp only [Vcard]
                  ring
            _ = _ := by rw [hcancel, one_mul]
        · simp [bilinWeight, h3]
      · simp [bilinWeight, h2]
    · simp [bilinWeight, h1]
  rw [sum_puncturedCube_eq_filter_bilin W h0 fs hsupp, hRHS_filt]
  refine Finset.sum_bij
    (fun x hx => by
      rcases (mem_filter.mp hx).right with ⟨h1, h2, h3, _⟩
      exact ((⟨x 0, h1⟩, ⟨x 1, h2⟩), ⟨x 2, h3⟩))
    (fun x hx => by
      rcases (mem_filter.mp hx).right with ⟨_, _, _, b1, b2, b3⟩
      exact mem_filter.mpr ⟨mem_univ _, b1, b2, b3⟩)
    (fun x₁ _ x₂ _ h => funext fun i => by
      rcases Prod.mk.inj h with ⟨h12, h3⟩
      rcases Prod.mk.inj h12 with ⟨h1, h2⟩
      fin_cases i
      · exact congrArg Subtype.val h1
      · exact congrArg Subtype.val h2
      · exact congrArg Subtype.val h3)
    (fun p hp => by
      rcases (mem_filter.mp hp).right with ⟨b1, b2, b3⟩
      exact ⟨![p.fst.fst.val, p.fst.snd.val, p.snd.val],
        mem_filter.mpr
          ⟨mem_univ _, p.fst.fst.property, p.fst.snd.property, p.snd.property, b1, b2, b3⟩, rfl⟩)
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
  have hsum_eq := sum_puncturedCube_eq_sum_bilinWeight W h0 hB fs hsupp
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, hsum_eq,
    Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hcod := W.linCodim_add_finrank
  have hC : ((((W.bilinVariety.card : ℝ) / Vcard ^ 2 : ℝ) : ℂ) ^ 3) /
      (((2 ^ n : ℕ) ^ 3 : ℕ) : ℂ) =
      (((2 : ℝ) ^ (-(3 * (d₁ : ℝ))) * w ^ 3 * κ ^ 3 : ℝ) : ℂ) /
        ((W.carrier.card : ℂ) * (W.carrier.card : ℂ) * (W.carrier.card : ℂ)) := by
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
      rw [h2n, Real.rpow_neg (by norm_num),
        show (3 * (d₁ : ℝ)) = ((3 * d₁ : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
      simp only [w, κ]
      field_simp
    simpa [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] using
      congrArg Complex.ofReal hR
  calc _ = ((((W.bilinVariety.card : ℝ) / Vcard ^ 2 : ℝ) : ℂ) ^ 3 /
          (((2 ^ n : ℕ) ^ 3 : ℕ) : ℂ)) *
        (∑ a : W.carrier, ∑ b : W.carrier, ∑ c : W.carrier,
          (bilinWeight W a.val b.val : ℂ) * (bilinWeight W a.val c.val : ℂ) *
          (bilinWeight W b.val c.val : ℂ) *
          fs 0 a.val * fs 1 b.val * fs 2 c.val *
          fs 3 (a.val + b.val) * fs 4 (a.val + c.val) * fs 5 (b.val + c.val) *
          fs 6 (a.val + b.val + c.val)) := by ring
    _ = _ := by
        rw [hC]
        ring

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
  set η : ℝ := (ε / 64) ^ 8
  set w : ℝ := (W.carrier.card : ℝ) / Vcard
  set κ : ℝ := (W.bilinVariety.card : ℝ) / Vcard ^ 2
  have hη0 : 0 < η := by positivity
  have hη_tiny : η ≤ 1 / 1000000 := by
    have h1 : ε / 64 ≤ 1 / 128 := by linarith
    have h2 : (ε / 64) ^ 8 ≤ (1 / 128 : ℝ) ^ 8 := pow_le_pow_left₀ (by positivity) h1 8
    dsimp only [η]
    norm_num at h2 ⊢
    linarith
  obtain ⟨_, hw_hi, _, hκ_hi, hWne, hBne, _⟩ :=
    bilin_carrier_density_bounds W hr hη0 hη_tiny hrank
  have hδ6 : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ η * (2 : ℝ) ^ (-(6 * (d₂ : ℝ))) :=
    hrank.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d₂]))
      hη0.le)
  have hgl := puncturedCubeExpect_eq_mul_rootedVarietyExpect W h0 hBne hWne fs hsupp
  have hΦ := rootedVarietyExpect_le_localU3 W h0 hr hε0 hε1 hrank fs hfs s
  have hL1 : (1 - η) * (2 : ℝ) ^ (-(3 * (d₁ : ℝ)) - 6 * (d₂ : ℝ)) ≤
      ‖puncturedCubeExpectDiag (indicatorC W.carrier)‖ := by
    have htr : W.translate 0 = W := by
      cases W
      simp [QuadraticVariety.translate]
    have h44 := puncturedCubeExpect_indicator_sub_le W h0 hr
    rw [htr] at h44
    have htri := norm_sub_norm_le (((2 : ℝ) ^ (-(3 * (d₁ : ℝ)) - 6 * (d₂ : ℝ)) : ℝ) : ℂ)
      (puncturedCubeExpectDiag (indicatorC W.carrier))
    rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at htri
    have h6 : (2 : ℝ) ^ (-(3 * (d₁ : ℝ)) - (r : ℝ) / 2) ≤
        η * (2 : ℝ) ^ (-(3 * (d₁ : ℝ)) - 6 * (d₂ : ℝ)) := by
      have ha : (2 : ℝ) ^ (-(3 * (d₁ : ℝ)) - (r : ℝ) / 2) =
          (2 : ℝ) ^ (-(3 * (d₁ : ℝ))) * (2 : ℝ) ^ (-(r : ℝ) / 2) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        ring
      have hb : (2 : ℝ) ^ (-(3 * (d₁ : ℝ)) - 6 * (d₂ : ℝ)) =
          (2 : ℝ) ^ (-(3 * (d₁ : ℝ))) * (2 : ℝ) ^ (-(6 * (d₂ : ℝ))) := by
        rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
      rw [ha, hb, ← mul_assoc, mul_comm η, mul_assoc]
      exact mul_le_mul_of_nonneg_left hδ6 (by positivity)
    linarith
  have hwκ_hi : (2 : ℝ) ^ (-(3 * (d₁ : ℝ))) * w ^ 3 * κ ^ 3 ≤
      (1 + η) ^ 6 * (2 : ℝ) ^ (-(3 * (d₁ : ℝ)) - 6 * (d₂ : ℝ)) := by
    have hpow : (2 : ℝ) ^ (-(3 * (d₁ : ℝ)) - 6 * (d₂ : ℝ)) =
        (2 : ℝ) ^ (-(3 * (d₁ : ℝ))) * ((2 : ℝ) ^ (-(d₂ : ℝ))) ^ 3 *
          ((2 : ℝ) ^ (-(d₂ : ℝ))) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    rw [hpow]
    calc (2 : ℝ) ^ (-(3 * (d₁ : ℝ))) * w ^ 3 * κ ^ 3
        ≤ (2 : ℝ) ^ (-(3 * (d₁ : ℝ))) * ((1 + η) * (2 : ℝ) ^ (-(d₂ : ℝ))) ^ 3 *
            ((1 + η) * (2 : ℝ) ^ (-(d₂ : ℝ))) ^ 3 :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw_hi 3) (by positivity))
            (pow_le_pow_left₀ (by positivity) hκ_hi 3) (by positivity) (by positivity)
      _ = _ := by ring
  rw [hgl, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hgn_le1 : localGowersU3 W (fs s) ≤ 1 := localGowersU3_le_one W (hfs s)
  have hgn_nn : 0 ≤ localGowersU3 W (fs s) := localGowersU3_nonneg W (fs s)
  have hfactor : (1 + η) ^ 6 * (localGowersU3 W (fs s) + ε / 16) ≤
      (1 - η) * (localGowersU3 W (fs s) + ε) := by
    have h3 : (1 + η) ^ 3 ≤ 1 + 3.1 * η := by nlinarith [sq_nonneg η]
    have h6 : (1 + η) ^ 6 ≤ (1 + 3.1 * η) ^ 2 := by
      rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h3 2
    have h16 : (1 + η) ^ 6 ≤ 1 + 7 * η := by nlinarith [sq_nonneg η]
    have hη_eps : 8 * η ≤ ε / 16 := by
      have h1 : ε / 64 ≤ 1 / 128 := by linarith
      have h7 : (ε / 64) ^ 7 ≤ (1 / 128 : ℝ) ^ 7 := pow_le_pow_left₀ (by positivity) h1 7
      have h8 : η = (ε / 64) * (ε / 64) ^ 7 := by
        dsimp only [η]
        ring
      nlinarith
    nlinarith
  calc ((2 : ℝ) ^ (-(3 * (d₁ : ℝ))) * w ^ 3 * κ ^ 3) * ‖rootedVarietyExpect W fs‖
      ≤ ((1 + η) ^ 6 * (2 : ℝ) ^ (-(3 * (d₁ : ℝ)) - 6 * (d₂ : ℝ))) *
          (localGowersU3 W (fs s) + ε / 16) :=
        mul_le_mul hwκ_hi hΦ (norm_nonneg _) (by positivity)
    _ = ((1 + η) ^ 6 * (localGowersU3 W (fs s) + ε / 16)) *
          (2 : ℝ) ^ (-(3 * (d₁ : ℝ)) - 6 * (d₂ : ℝ)) := by ring
    _ ≤ ((1 - η) * (localGowersU3 W (fs s) + ε)) *
          (2 : ℝ) ^ (-(3 * (d₁ : ℝ)) - 6 * (d₂ : ℝ)) :=
        mul_le_mul_of_nonneg_right hfactor (by positivity)
    _ = (localGowersU3 W (fs s) + ε) *
          ((1 - η) * (2 : ℝ) ^ (-(3 * (d₁ : ℝ)) - 6 * (d₂ : ℝ))) := by ring
    _ ≤ (localGowersU3 W (fs s) + ε) * ‖puncturedCubeExpectDiag (indicatorC W.carrier)‖ :=
        mul_le_mul_of_nonneg_left hL1 (by positivity)

end Cslib.BooleanAnalysis.QuadraticBogolyubov
