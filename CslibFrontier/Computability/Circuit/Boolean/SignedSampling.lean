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

* `exists_vote_gap` gives a shared list of votes separating all YES / NO pairs
  for a weighted family with pointwise success probability at least two thirds.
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

private theorem approximate {ι : Type*} [Fintype ι] (hm : 0 < M) (p : StdSimplex ℝ ι)
    (v : ι → BitString n → ℝ) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ∃ t : Fin (trials n M) → ι, ∀ x : BitString n,
      |(∑ j, p.weights j * v j x) - (∑ i, v (t i) x) / (trials n M : ℝ)| ≤
        1 / (4 * (M : ℝ) ^ 2) := by
  classical
  let S := Set.range v
  have mem : ∑ j, p.weights j • v j ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S).sum_mem (fun j _ => p.weights_nonneg j) p.total_of_fintype
      (fun j _ => subset_convexHull ℝ S (Set.mem_range_self j))
  have count : 0 < trials n M := by unfold trials; positivity
  obtain ⟨y, hy, _, close⟩ := Cslib.Convex.approx_caratheodory_linf_uniform
    (S := S) (by rintro _ ⟨j, rfl⟩; exact hv j) mem (by positivity) count (tail n hm)
  choose t ht using (show ∀ i, ∃ j, v j = y i from hy)
  refine ⟨t, fun x => ?_⟩
  simpa only [Real.norm_eq_abs, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ← ht, div_eq_inv_mul] using (norm_le_pi_norm _ x).trans close

/-- A single list of `1024 * (n + 1)` indices, with repetitions allowed, gives every
positive input at least one sixth of the list length more true votes than every negative
input. We approximate the correctness indicators simultaneously over the input cube. -/
public theorem exists_vote_gap {ι : Type*} [Fintype ι] (p : StdSimplex ℝ ι)
    (f : ι → BitString n → Bool) (g : BitString n → Bool)
    (good : ∀ x, (2 : ℝ) / 3 ≤ ∑ j, p.weights j * ((decide (f j x = g x)).toNat : ℝ)) :
    ∃ t : Fin (trials n 2) → ι, ∀ x y, g x = true → g y = false →
      trials n 2 + 6 * weight (fun i => f (t i) y) ≤ 6 * weight (fun i => f (t i) x) := by
  let correct j x := decide (f j x = g x)
  obtain ⟨t, ht⟩ := approximate (M := 2) (by decide) p
    (fun j x => ((correct j x).toNat : ℝ)) (by
      intro j
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro x
      cases correct j x <;> simp)
  have bound (z : BitString n) :
      7 * trials n 2 ≤ 12 * weight (fun i => correct (t i) z) := by
    have h := (abs_le.mp (ht z)).2
    have hz : (2 : ℝ) / 3 ≤ ∑ j, p.weights j * (correct j z).toNat := good z
    have frac : (7 : ℝ) / 12 ≤ (weight (fun i => correct (t i) z) : ℝ) / trials n 2 := by
      rw [weight_eq_sum_toNat, Nat.cast_sum]
      push_cast at h
      linarith
    have hr : (0 : ℝ) < trials n 2 := by unfold trials; positivity
    rw [div_le_div_iff₀ (by norm_num) hr, mul_comm _ (12 : ℝ)] at frac
    exact_mod_cast frac
  refine ⟨t, fun x y hx hy => ?_⟩
  have px := bound x
  have py := bound y
  have total := weight_not_add (fun i => f (t i) y)
  simp [correct, hx, hy] at px py total
  omega

-- On one bit, choosing the identity with probability 2/3 and negation otherwise
-- meets the success premise with equality on both inputs.
private example :
    ∃ t : Fin (trials 1 2) → Bool, trials 1 2 + 6 * weight (fun i => !(t i)) ≤
      6 * weight t := by
  let p : StdSimplex ℝ Bool := .ofFintype (fun b => if b then 2 / 3 else 1 / 3)
    (by intro b; split <;> norm_num) (by norm_num [Fintype.sum_bool])
  let f (b : Bool) (x : BitString 1) := if b then x 0 else !(x 0)
  obtain ⟨t, ht⟩ := exists_vote_gap p f (fun x => x 0) (by
    intro x
    simp [p, f])
  refine ⟨t, ?_⟩
  simpa [f] using ht (fun _ => true) (fun _ => false) rfl rfl

open Classical in
private theorem approximate_score (hm : 0 < M) (p : StdSimplex ℝ (Column n s)) :
    ∃ u : Fin (trials n M) → Column n s, ∀ x : BitString n,
      |(∑ j, p.weights j * score M j x) -
        (∑ i, score M (u i) x) / (trials n M : ℝ)| ≤ 1 / (4 * M : ℝ) := by
  obtain ⟨u, hu⟩ := approximate hm p (normalized M) (bounded hm)
  refine ⟨u, fun x => ?_⟩
  have pos : (0 : ℝ) < M := by exact_mod_cast hm
  have h := hu x
  simp only [normalized, ← mul_div_assoc, ← sum_div] at h
  rw [div_right_comm _ (M : ℝ), ← sub_div, abs_div, abs_of_pos pos, div_le_iff₀ pos] at h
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
  obtain ⟨u, hu⟩ := approximate_score hm p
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
