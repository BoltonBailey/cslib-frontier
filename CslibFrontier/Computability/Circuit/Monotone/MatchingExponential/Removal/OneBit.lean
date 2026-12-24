/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Removal.Contraction
public import CslibFrontier.Probability.BinaryKL
public import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogRatio
import CslibFrontier.Probability.Divergence.Finite
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ExpectCalculus
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.Star.Real

/-!
# Two channels on a uniform bit

These are the two numerical cases in the proof of Lemma 3.6. In each, one outcome of the channel
arises from both values of
the bit, and merging these two sources loses a constant fraction of the relative entropy. The paper
bounds the loss by its
second derivative, and here it is bounded by the log-sum inequality with a remainder.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching.Removal

open _root_.Real Cslib.Probability InformationTheory unitInterval
open Cslib.Probability (binaryKL binaryKL_eq_mul_log binaryKL_nonneg)
open Cslib.ForMathlib.Real (sub_inv_div_two_le_log)

private theorem expect_coin (p : I) (φ : Bool → ℝ) :
    PMF.expect (PMF.coin p) φ = p * φ true + (1 - p) * φ false := by
  simp [PMF.expect, PMF.coin_apply_toReal]


private theorem support_subset_coin {q : I} (q0 : 0 < (q : ℝ)) (q1 : (q : ℝ) < 1) (P : PMF Bool) :
    P.support ⊆ (PMF.coin q).support := fun b _ => (PMF.mem_support_iff _ _).2 fun zero => by
  have := PMF.coin_apply_toReal q b
  rw [zero, ENNReal.toReal_zero] at this
  cases b <;> simp at this <;> linarith

/-- The divergence of a `p`-coin from a `q`-coin is the binary divergence. -/
private theorem klDiv_coin (p q : I) (q0 : 0 < (q : ℝ)) (q1 : (q : ℝ) < 1) :
    D[PMF.coin p, PMF.coin q] = binaryKL p q := by
  rw [binaryKL_eq_mul_log q0 q1, PMF.toReal_efDiv_klFun (support_subset_coin q0 q1 _), expect_coin]
  simp only [PMF.coin_apply_toReal, ite_true, Bool.false_eq_true, ite_false]

private theorem term_bounds {p q : ℝ} (p0 : 0 ≤ p) (q0 : 0 < q) :
    p - q ≤ p * log (p / q) ∧ p * log (p / q) ≤ p * (p / q - 1) := by
  rcases p0.eq_or_lt with rfl | p0
  · simpa using q0.le
  refine ⟨?_, mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos p0 q0)) p0.le⟩
  have := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (div_pos p0 q0)) p0.le
  rwa [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ p0.ne'] at this

/-- The binary divergence is at most the binary `χ²` divergence. -/
private theorem binaryKL_le_sq_div {p q : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 < q) (q1 : q < 1) :
    binaryKL p q ≤ (p - q) ^ 2 / (q * (1 - q)) := by
  rw [binaryKL_eq_mul_log q0 q1]
  have := q0.ne'
  have := (sub_pos.2 q1).ne'
  refine (add_le_add (term_bounds p0 q0).2 (term_bounds (sub_nonneg.2 p1) (sub_pos.2
      q1)).2).trans_eq ?_
  field_simp
  ring

/-- The function `x log (x / u)` lies above its tangent at `u` by a quadratic margin. -/
private theorem tangent_add_sq_le_mul_log {x u M : ℝ} (hx : 0 ≤ x) (hu : 0 < u) (hxM : x + u ≤ M)
    (huM : 2 * u ≤ M) :
    x - u + (x - u) ^ 2 / M ≤ x * log x - x * log u := by
  have := hu.ne'
  obtain rfl | pos := hx.eq_or_lt
  · have : (0 - u) ^ 2 / M ≤ u := (div_le_iff₀ (by linarith)).2 (by nlinarith)
    linarith
  have := pos.ne'
  rw [← mul_sub, ← log_div pos.ne' hu.ne']
  obtain small | large := le_total x u
  · calc _ ≤ x - u + (x - u) ^ 2 / (2 * u) := by gcongr
      _ = x * ((x / u - (x / u)⁻¹) / 2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_inv_div_two_le_log (div_pos pos hu) ((div_le_one
          hu).2 small)) hx
  · have := (add_pos pos hu).ne'
    have bound := le_log_one_add_of_nonneg (sub_nonneg.2 ((one_le_div hu).2 large))
    rw [add_sub_cancel, show x / u - 1 + 2 = (x + u) / u by field_simp; ring] at bound
    calc _ ≤ x - u + (x - u) ^ 2 / (x + u) := by gcongr
      _ = x * (2 * (x / u - 1) / ((x + u) / u)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bound hx

/-- One outcome has probability `a q`, against `a / 2` for a uniform bit, and another has
probability `c` in both cases.
Merging them loses a constant times the relative entropy of the bit. -/
private theorem merging_loses {a c q : ℝ} (ha : 0 < a) (hc : 0 < c) (q0 : 0 ≤ q) (q1 : q ≤ 1) :
    (a * q + c) * log ((a * q + c) / (a * (1 / 2) + c)) + a * c ^ 2 / ((a + 2 * c) * (2 * a + 3
        * c)) * binaryKL q (1 / 2) ≤
      a * (q * log (q / (1 / 2))) := by
  have total : 0 < a * (1 / 2) + c := by positivity
  have hu : 0 < (a * q + c) / (a * (1 / 2) + c) := by positivity
  have below : (a * q + c) / (a * (1 / 2) + c) ≤ (a * 1 + c) / (a * (1 / 2) + c) := by gcongr
  have two : (a * 1 + c) / (a * (1 / 2) + c) ≤ 2 := (div_le_iff₀ total).2 (by linarith)
  have mean := mul_div_cancel₀ (a * q + c) total.ne'
  have margin : a * c ^ 2 / ((a + 2 * c) * (2 * a + 3 * c)) * binaryKL q (1 / 2) ≤
      a / 2 * ((2 * q - (a * q + c) / (a * (1 / 2) + c)) ^ 2 / (2 + (a * 1 + c) / (a * (1 / 2)
          + c))) := by
    refine (mul_le_mul_of_nonneg_left (binaryKL_le_sq_div q0 q1 (by
        norm_num) (by norm_num)) (by positivity)).trans_eq ?_
    field_simp
    ring
  generalize (a * q + c) / (a * (1 / 2) + c) = u at *
  generalize (a * 1 + c) / (a * (1 / 2) + c) = u₁ at *
  have first := tangent_add_sq_le_mul_log (x := 2 * q) (M :=
      2 + u₁) (by linarith) hu (by linarith) (by linarith)
  have second := log_le_sub_one_of_pos hu
  rw [show q / (1 / 2) = 2 * q by ring]
  linarith [mul_le_mul_of_nonneg_left first ha.le, mul_le_mul_of_nonneg_left second hc.le]

/-- For a channel on a uniform bit, it is enough to try all coins as inputs. -/
private theorem contracts_of_coins {Z : Type} [Finite Z] {T : Bool → PMF Z} {η : ℝ}
    (h : ∀ q : I, D[(PMF.coin q).bind T, (PMF.coin half).bind T] ≤ η * binaryKL q (1 / 2)) :
    Contracts (PMF.uniformOfFintype Bool) T η 0 := by
  intro Q _
  obtain ⟨q, rfl⟩ : ∃ q : I, Q = PMF.coin q :=
    ⟨⟨(Q true).toReal, ENNReal.toReal_nonneg, PMF.toReal_apply_le_one _ _⟩, PMF.ext_bool
      ((ENNReal.ofReal_toReal (PMF.apply_ne_top Q true)).symm.trans (by
        simp only [PMF.coin_apply, ↓reduceIte]))⟩
  rw [← PMF.coin_eq_uniformOfFintype coe_half, klDiv_coin q half (by norm_num [coe_half])
    (by norm_num [coe_half]), add_zero]
  simpa only [coe_half] using h q

/-- The paper's `p`. With `1/2` in its place, both channels below would contract by `1/2` for
reasons of convexity alone. -/
def bias : I := ⟨53 / 100, by norm_num, by norm_num⟩

private theorem coe_bias : (bias : ℝ) = 53 / 100 := rfl

/-- The channel that keeps a one with probability `p` contracts by `1/2`. -/
theorem contracts_and_coin :
    Contracts (PMF.uniformOfFintype Bool) (fun b => (PMF.coin bias).map (b && ·)) (1 / 2) 0 := by
  have output (q : I) : ((PMF.coin q).bind fun b => (PMF.coin bias).map (b && ·)) =
      PMF.coin ⟨53 / 100 * q, by have := q.property.1; positivity,
        by have := q.property.2; nlinarith⟩ :=
    PMF.ext_bool (by
      refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ?_
      have := PMF.sum_bind_mul (PMF.coin q) (fun b => (PMF.coin bias).map (b && ·))
        fun b => if b = true then 1 else 0
      simp only [PMF.sum_map_mul] at this
      simp only [← PMF.expect.eq_1, expect_coin, Bool.true_and, Bool.false_and, ↓reduceIte,
        Bool.false_eq_true, coe_bias] at this
      rw [PMF.toReal_apply_eq_expect, this, PMF.coin_apply_toReal]
      simp only [↓reduceIte]
      ring)
  refine contracts_of_coins fun q => ?_
  have q0 := q.property.1
  have q1 := q.property.2
  have loss := merging_loses (a := 53 / 100) (c := 47 / 100) (q := 1 - q) (by norm_num)
    (by norm_num) (by linarith) (by linarith)
  have nonneg := binaryKL_nonneg (p := 1 / 2) ⟨q0, q1⟩ ⟨by norm_num, by norm_num⟩
  have zero (q : ℝ) : 1 - 53 / 100 * q = 53 / 100 * (1 - q) + 47 / 100 := by ring
  rw [output q, output half, klDiv_coin _ _ (by norm_num [coe_half]) (by norm_num [coe_half])]
  simp only [coe_half] at loss nonneg ⊢
  simp only [binaryKL_eq_mul_log (p := 1 / 2) (by norm_num) (by norm_num),
    binaryKL_eq_mul_log (p := 53 / 100 * (1 / 2)) (by norm_num) (by norm_num), zero,
    sub_sub_cancel, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    mul_div_mul_left _ _ (show (53 / 100 : ℝ) ≠ 0 by norm_num)] at loss nonneg ⊢
  linarith

/-- The channel that erases a zero with probability `1/2` and a one with probability `p` contracts
by a little less than `1/2`. -/
theorem contracts_biased_erase :
    Contracts (PMF.uniformOfFintype Bool) (fun b =>
        (PMF.coin (if b then bias else half)).map fun erase => if erase then none else some b)
      (1 / 2 - 1 / 300) 0 := by
  have output (q : I) (z : Option Bool) :
      (((PMF.coin q).bind fun b =>
          (PMF.coin (if b then bias else half)).map fun erase =>
            if erase then none else some b) z).toReal =
        match z with
        | none => 3 / 100 * q + 1 / 2
        | some true => 47 / 100 * q
        | some false => 1 / 2 * (1 - q) := by
    have := PMF.sum_bind_mul (PMF.coin q) (fun b =>
        (PMF.coin (if b then bias else half)).map fun erase => if erase then none else some b)
      fun w => if w = z then 1 else 0
    simp only [PMF.sum_map_mul] at this
    simp only [← PMF.expect.eq_1, expect_coin, ↓reduceIte, Bool.false_eq_true, coe_half,
      coe_bias] at this
    rw [PMF.toReal_apply_eq_expect, this]
    rcases z with _ | _ | _ <;> simp <;> ring
  refine contracts_of_coins fun q => ?_
  have q0 := q.property.1
  have q1 := q.property.2
  have loss := merging_loses (a := 3 / 100) (c := 1 / 2) (by norm_num) (by norm_num) q0 q1
  have nonneg := binaryKL_nonneg (p := 1 / 2) ⟨q0, q1⟩ ⟨by norm_num, by norm_num⟩
  have full (q : I) : ((PMF.coin q).bind fun b => (PMF.coin (if b then bias else half)).map
      fun erase => if erase then none else some b).support ⊆
        ((PMF.coin half).bind fun b => (PMF.coin (if b then bias else half)).map
          fun erase => if erase then none else some b).support := fun z _ =>
    (PMF.mem_support_iff _ _).2 fun zero => by
      have := output half z
      rw [zero, ENNReal.toReal_zero] at this
      rcases z with _ | _ | _ <;> simp [coe_half] at this <;> norm_num at this
  rw [PMF.toReal_efDiv_klFun (full q)]
  simp only [PMF.expect, Fintype.sum_option, Fintype.sum_bool, output, coe_half]
  simp only [binaryKL_eq_mul_log (p := 1 / 2) (by norm_num) (by norm_num),
    mul_div_mul_left _ _ (show (47 / 100 : ℝ) ≠ 0 by norm_num),
    mul_div_mul_left _ _ (show (1 / 2 : ℝ) ≠ 0 by norm_num)] at loss nonneg ⊢
  linarith

end MonotoneMatching.Removal

end Cslib.CryptoNotes
