/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SignedTranscript
import CslibFrontier.Probability.Minimax.Value
import CslibFrontier.Foundations.Analysis.Convex.ApproximateCaratheodory
import CslibFrontier.Foundations.Analysis.Convex.StdSimplex
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Sampling a signed margin

Minimax produces a mixed pair of tests with unit expected gap on every YES / NO pair.
Approximate Carathéodory on the input cube then gives two lists of uniform weight.
The sample is shared by all inputs. After integer scaling, the gap exceeds the
width of one of M intervals that cover the negative count.

## Main results

* `exists_signed_sample` extracts two equally long lists with a strict integer gap
  from the two-sided condition. This finite conversion is an original argument.
-/

namespace Cslib.Circuits.Boolean.Signed
open Cslib.BitString Finset Convexity
noncomputable section

variable {n s q M : ℕ} {Y Z : Finset (BitString n)}

private abbrev Column (n s : ℕ) := Test n s × Test n s

private def score (M : ℕ) (u : Column n s) (x : BitString n) : ℝ :=
  M * ((u.1.val x).toNat : ℝ) - ((M : ℝ) - 1) * ((u.2.val x).toNat : ℝ)

private def payoff (Y Z : Finset (BitString n)) (M : ℕ)
    (w : ↥Y × ↥Z) (u : Column n s) :=
  score M u w.1.val - score M u w.2.val

private theorem best_response [Nonempty (Test n s)] (h : HasMargin Y Z s q)
    (p : StdSimplex ℝ (↥Y × ↥Z)) :
    ∃ u : Column n s, 1 ≤ ∑ w, p.weights w * payoff Y Z (2 ^ q) w u := by
  classical
  let l : StdSimplex ℝ ↥Y := .ofFintype (fun y => ∑ z, p.weights (y, z))
    (fun _ => sum_nonneg fun _ _ => p.weights_nonneg _)
    (by rw [← Fintype.sum_prod_type]; exact p.total_of_fintype)
  let r : StdSimplex ℝ ↥Z := .ofFintype (fun z => ∑ y, p.weights (y, z))
    (fun _ => sum_nonneg fun _ _ => p.weights_nonneg _)
    (by rw [sum_comm, ← Fintype.sum_prod_type]; exact p.total_of_fintype)
  obtain ⟨g, hg⟩ := Finite.exists_max fun v : Test n s => acceptance l v - acceptance r v
  obtain ⟨t, ht⟩ := Finite.exists_max fun v : Test n s => acceptance r v - acceptance l v
  refine ⟨(g, t), (h l r _ _ hg ht).trans_eq ?_⟩
  have left (f : Test n s) :
      acceptance l f = ∑ w : ↥Y × ↥Z, p.weights w * (f.val w.1.val).toNat := by
    simp only [acceptance, l, StdSimplex.weights_ofFintype, Fintype.sum_prod_type, sum_mul]
  have right (f : Test n s) :
      acceptance r f = ∑ w : ↥Y × ↥Z, p.weights w * (f.val w.2.val).toNat := by
    simp only [acceptance, r, StdSimplex.weights_ofFintype, Fintype.sum_prod_type, sum_mul]
    rw [sum_comm]
  rw [left, left, right, right, ← sum_sub_distrib, ← sum_sub_distrib,
    mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  simp only [payoff, score, Nat.cast_pow, Nat.cast_ofNat]
  ring

open Classical in
private theorem mixed [Nonempty ↥Y] [Nonempty ↥Z] [Nonempty (Test n s)]
    (h : HasMargin Y Z s q) :
    ∃ p : StdSimplex ℝ (Column n s), ∀ y : Y, ∀ z : Z,
      1 ≤ ∑ u, p.weights u * (score (2 ^ q) u y.val - score (2 ^ q) u z.val) := by
  classical
  obtain ⟨v, hv⟩ := Cslib.Probability.exists_isMinimaxValue (payoff (s := s) Y Z (2 ^ q))
  obtain ⟨⟨p, hp⟩, r, hr⟩ := hv
  obtain ⟨u, hu⟩ := best_response h p
  exact ⟨r, fun y z => (hu.trans (hp u)).trans (hr (y, z))⟩

/-- Number of sampled pairs for `n` input bits and `M` transcript values. -/
@[expose] public def trials (n M : ℕ) : ℕ := 64 * (n + 1) * M ^ 4

private theorem tail (n : ℕ) (hm : 0 < M) :
    2 * (Fintype.card (BitString n) : ℝ) *
      Real.exp (-(trials n M * (1 / (4 * (M : ℝ) ^ 2)) ^ 2) / 2) < 1 := by
  have pos : (0 : ℝ) < M := by exact_mod_cast hm
  have e : -((trials n M : ℝ) * (1 / (4 * (M : ℝ) ^ 2)) ^ 2) / 2 =
      -(2 * (n + 1 : ℝ)) := by
    unfold trials
    push_cast
    field_simp
    ring
  have card : Fintype.card (BitString n) = 2 ^ n := by simp [BitString]
  rw [e, card, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  push_cast
  rw [← pow_succ']
  refine (Real.two_pow_le_exp (n + 1)).trans_lt (Real.exp_lt_exp.mpr ?_)
  push_cast
  linarith

private def normalized (M : ℕ) (u : Column n s) (x : BitString n) :=
  score M u x / M

private theorem bounded (hm : 0 < M) (u : Column n s) : ‖normalized M u‖ ≤ 1 := by
  have pos : (0 : ℝ) < M := by exact_mod_cast hm
  have one : (1 : ℝ) ≤ M := by exact_mod_cast hm
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro x
  rw [Real.norm_eq_abs, normalized, abs_div, abs_of_pos pos, div_le_one pos, abs_le]
  unfold score
  cases u.1.val x <;> cases u.2.val x <;> simp only [Bool.toNat_false, Bool.toNat_true,
    Nat.cast_zero, Nat.cast_one] <;> constructor <;> linarith

open Classical in
private theorem approximate (hm : 0 < M) (p : StdSimplex ℝ (Column n s)) :
    ∃ u : Fin (trials n M) → Column n s, ∀ x : BitString n,
      |(∑ j, p.weights j * score M j x) -
        (∑ i, score M (u i) x) / (trials n M : ℝ)| ≤ 1 / (4 * M : ℝ) := by
  classical
  let S := Set.range (normalized (n := n) (s := s) M)
  let v := ∑ j : Column n s, p.weights j • normalized M j
  have mem : v ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S).sum_mem (fun j _ => p.weights_nonneg j) p.total_of_fintype
      (fun j _ => subset_convexHull ℝ S (Set.mem_range_self j))
  have pos : (0 : ℝ) < M := by exact_mod_cast hm
  have count : 0 < trials n M := by unfold trials; positivity
  obtain ⟨y, hy, _, close⟩ := Cslib.Convex.approx_caratheodory_linf_uniform
    (S := S) (by rintro _ ⟨j, rfl⟩; exact bounded hm j) mem (by positivity) count (tail n hm)
  choose u hu using (show ∀ i, ∃ j : Column n s, normalized M j = y i from hy)
  refine ⟨u, fun x => ?_⟩
  have h := (norm_le_pi_norm _ x).trans close
  simp only [Real.norm_eq_abs, v, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ← hu, normalized, ← mul_div_assoc, ← sum_div] at h
  have e : (∑ j, p.weights j * score M j x) / M -
      (trials n M : ℝ)⁻¹ * (∑ i, score M (u i) x) / M =
        ((∑ j, p.weights j * score M j x) - (∑ i, score M (u i) x) / (trials n M : ℝ)) / M := by
    rw [sub_div, div_eq_inv_mul (∑ i, score M (u i) x) (trials n M : ℝ)]
  rw [e, abs_div, abs_of_pos pos, div_le_iff₀ pos] at h
  refine h.trans_eq ?_
  field_simp

private theorem scalar_gap {r m y z a b : ℝ} (hr : 0 < r) (hm : 0 < m)
    (margin : 1 ≤ a - b) (yes : |a - y / r| ≤ 1 / (4 * m))
    (no : |b - z / r| ≤ 1 / (4 * m)) :
    z * m + r * (m - 1) < y * m := by
  have bound : 1 ≤ y / r - z / r + 1 / (4 * m) + 1 / (4 * m) :=
    by linarith [(abs_le.mp yes).2, (abs_le.mp no).1]
  field_simp at bound
  linarith

private theorem score_sum {l : ℕ} (u : Fin l → Column n s)
    (hm : 0 < M) (x : BitString n) :
    (∑ i, score M (u i) x) * M =
      ((M * M * weight (fun i => (u i).1.val x) : ℕ) : ℝ) -
        ((M * (M - 1) * weight (fun i => (u i).2.val x) : ℕ) : ℝ) := by
  rw [weight_eq_sum_toNat, weight_eq_sum_toNat]
  simp only [score, sum_sub_distrib, ← mul_sum, Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ M from hm), Nat.cast_one, Nat.cast_sum]
  ring

/-- Two lists of monotone circuits with a strict integer gap.
After multiplication by M, the negative score ranges from zero to
M times the gap threshold. Thus M intervals suffice, including the last endpoint. -/
public theorem exists_signed_sample (Y Z : Finset (BitString n))
    (hs : 1 ≤ s) (h : HasMargin Y Z s q) :
    let M := 2 ^ q
    let r := trials n M
    ∃ G T : Fin r → Test n s, ∀ y ∈ Y, ∀ z ∈ Z,
      M * M * weight (fun i => (G i).val z) +
          M * (M - 1) * weight (fun i => (T i).val y) + r * (M - 1) <
      M * M * weight (fun i => (G i).val y) +
          M * (M - 1) * weight (fun i => (T i).val z) := by
  classical
  intro M r
  let fallback : Test n s := ⟨_, (IsTest.const false).mono hs⟩
  rcases Y.eq_empty_or_nonempty with rfl | hy
  · exact ⟨fun _ => fallback, fun _ => fallback, by simp⟩
  rcases Z.eq_empty_or_nonempty with rfl | hz
  · exact ⟨fun _ => fallback, fun _ => fallback, by simp⟩
  let : Nonempty ↥Y := hy.to_subtype
  let : Nonempty ↥Z := hz.to_subtype
  let : Nonempty (Test n s) := ⟨fallback⟩
  have hm : 0 < M := Nat.two_pow_pos _
  obtain ⟨p, hp⟩ := mixed h
  obtain ⟨u, hu⟩ := approximate hm p
  refine ⟨fun i => (u i).1, fun i => (u i).2, ?_⟩
  intro y yY z zZ
  have m := hp ⟨y, yY⟩ ⟨z, zZ⟩
  simp only [mul_sub, sum_sub_distrib] at m
  have hr : 0 < (trials n M : ℝ) := by unfold trials; positivity
  have e := scalar_gap hr (Nat.cast_pos.mpr hm) m (hu y) (hu z)
  rw [score_sum u hm, score_sum u hm] at e
  have back : (trials n M : ℝ) * (M - 1 : ℝ) = ((r * (M - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ M from hm), Nat.cast_one]
  rw [back] at e
  apply Nat.cast_lt (α := ℝ) |>.mp
  simp only [Nat.cast_add]
  linarith

end
end Cslib.Circuits.Boolean.Signed
