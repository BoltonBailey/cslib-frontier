/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.VisitCount
public import Mathlib.Analysis.Complex.Exponential
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# The expander Chernoff bound

A walk of length `t` on a graph with spectral expansion `λ = λ(G)`, started at a uniformly random
vertex, visits a set `B` of density `β` about `β (t + 1)` times: the fraction of its `t + 1`
vertices in `B` deviates from `β` by more than `δ` with probability at most
`2 exp (-(1 - λ) δ² (t + 1) / 36)`
(`Cslib.RotationMap.dens_filter_abs_visitCount_div_sub_dens_gt_le`). This is
[Arora and Barak, Theorem 7.41][AroraBarak07] with the sign of the exponent corrected and a
better constant; the draft's form is `Cslib.RotationMap.dens_filter_abs_visitCount_div_sub_gt_lt`.

The proof is the linear-algebra argument for walk Chernoff bounds. For a function `g` with mean
zero and `|g| ≤ 1`, the moment-generating function `𝔼 exp (r ∑ᵢ g (Xᵢ))` is the average of the
weighted walk with the constant weight `P = exp (r g)` (`Cslib.RotationMap.expect_weightedWalk`).
One step `x ↦ P * G.walk x` changes the mean `a` and the mean-zero part `y` of `x` by a
nonnegative `2 × 2` matrix: with `‖·‖` the root mean square and `|P - 1| ≤ ε`,
`|a'| ≤ 𝔼 P |a| + ε λ ‖y‖` and `‖y'‖ ≤ ε |a| + (1 + ε) λ ‖y‖`. The potential
`|a| + θ ‖y‖` with `θ = 4 r / (1 - λ)` then grows by at most `1 + 9 r² / (1 - λ)` per step when
`4 r ≤ 1 - λ` (`Cslib.RotationMap.expect_exp_mul_sum_walkAt_le`). Markov's inequality on each tail
and a union bound give the two-sided bound
(`Cslib.RotationMap.dens_filter_le_abs_sum_walkAt_le`).

## Main results

* `Cslib.RotationMap.expect_exp_mul_sum_walkAt_le`: the moment-generating function bound.
* `Cslib.RotationMap.dens_filter_le_abs_sum_walkAt_le`: the expander Chernoff bound for a bounded
  function with mean zero.
* `Cslib.RotationMap.dens_filter_abs_visitCount_div_sub_dens_gt_le`: the expander Chernoff bound
  for the visits to a set, with constant `36`.
* `Cslib.RotationMap.dens_filter_abs_visitCount_div_sub_gt_lt`: Arora–Barak Theorem 7.41 with the
  corrected exponent and the draft's constant `60`.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft
  2007-01-08][AroraBarak07]
-/

public section

namespace Cslib.RotationMap

open Finset Real
open scoped BigOperators

variable {V D : Type*} [Fintype V] [Fintype D] (G : RotationMap V D)

/-- The variance is at most the second moment about any constant. -/
private theorem expect_sub_expect_sq_le (f : V → ℝ) (c : ℝ) :
    𝔼 v, (f v - 𝔼 u, f u) ^ 2 ≤ 𝔼 v, (f v - c) ^ 2 :=
  (isEmpty_or_nonempty V).elim (fun _ => by simp) fun _ => by
    simp only [sub_sq, expect_add_distrib, expect_sub_distrib, ← expect_mul, ← mul_expect,
      Fintype.expect_const]
    nlinarith [sq_nonneg (𝔼 u, f u - c)]

/-- A function bounded by `ε` has root mean square at most `ε`. -/
private theorem sqrt_expect_sq_le {f : V → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hf : ∀ v, |f v| ≤ ε) :
    √(𝔼 v, f v ^ 2) ≤ ε :=
  Real.sqrt_le_iff.2 ⟨hε, (isEmpty_or_nonempty V).elim (fun _ => by simp [sq_nonneg]) fun _ =>
    expect_le univ_nonempty fun v _ => sq_le_sq.2 <| (hf v).trans_eq (abs_of_nonneg hε).symm⟩

/-- The root-mean-square deviation of `P * G.walk x` from its mean, and the mean itself, are
bounded by those of `x` through a `2 × 2` matrix, when `|P - 1| ≤ ε`. -/
private theorem mean_rms_mul_walk_le [Nonempty D] {P : V → ℝ} {ε : ℝ} (hP₀ : ∀ v, 0 ≤ P v)
    (hP : ∀ v, |P v - 1| ≤ ε) (hε : 0 ≤ ε) (x : V → ℝ) :
    |𝔼 v, P v * G.walk x v| ≤ (𝔼 v, P v) * |𝔼 v, x v| +
        ε * G.spectralExpansion * √(𝔼 v, (x v - 𝔼 u, x u) ^ 2) ∧
      √(𝔼 v, (P v * G.walk x v - 𝔼 u, P u * G.walk x u) ^ 2) ≤
        ε * |𝔼 v, x v| + (1 + ε) * G.spectralExpansion * √(𝔼 v, (x v - 𝔼 u, x u) ^ 2) := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp
  set ℓ := G.spectralExpansion
  set a := 𝔼 u, x u
  set Y := √(𝔼 v, (x v - a) ^ 2)
  set w : V → ℝ := G.walk fun v => x v - a
  have hℓ := G.spectralExpansion_nonneg
  have hy₀ : 𝔼 v, (x v - a) = 0 := Fintype.expect_balance x
  have hw₀ : 𝔼 v, w v = 0 := G.expect_walk_eq_zero hy₀
  have hw2 : 𝔼 v, w v ^ 2 ≤ (ℓ * Y) ^ 2 := (expect_walk_sq_le_spectralExpansion_sq_mul hy₀).trans_eq
    (by rw [mul_pow, Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)])
  have hwx (v : V) : G.walk x v = a + w v := by simp [w, walk_apply, expect_sub_distrib]
  have hP1 : 𝔼 v, (P v - 1) ^ 2 ≤ ε ^ 2 := (Real.sqrt_le_iff.1 (sqrt_expect_sq_le hε hP)).2
  constructor
  · rw [show 𝔼 v, P v * G.walk x v = (𝔼 v, P v) * a + 𝔼 v, (P v - 1) * w v by
      simp only [hwx, mul_add, sub_mul, one_mul, expect_add_distrib, expect_sub_distrib, hw₀,
        ← expect_mul]
      ring]
    exact (abs_add_le _ _).trans <| add_le_add
      (by rw [abs_mul, abs_of_nonneg (expect_nonneg fun v _ => hP₀ v)])
      (abs_le_of_sq_le_sq (b := ε * ℓ * Y) ((expect_mul_sq_le_sq_mul_sq _ _ _).trans
        ((mul_le_mul hP1 hw2 (expect_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)).trans_eq
          (by ring))) (by positivity))
  · refine Real.sqrt_le_iff.2 ⟨by positivity, (expect_sub_expect_sq_le _ a).trans ?_⟩
    simp only [show ∀ v, P v * G.walk x v - a = 1 * (a * (P v - 1)) + 1 * (P v * w v) from
      fun v => by linear_combination P v * hwx v]
    refine (Fintype.expect_add_sq_le (α := ε * |a|) (β := (1 + ε) * (ℓ * Y)) (A := 1)
      zero_le_one zero_le_one (by positivity) (by positivity) ?_ ?_).trans_eq (by ring)
    · simp only [mul_pow, ← mul_expect, mul_one, sq_abs]
      nlinarith [sq_nonneg a]
    · refine (expect_le_expect (g := fun v => (1 + ε) ^ 2 * w v ^ 2) fun v _ =>
        (mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hP₀ v) (by linarith [(abs_le.1 (hP v)).2]) 2) (sq_nonneg _))).trans ?_
      rw [← mul_expect]
      nlinarith [sq_nonneg (1 + ε)]

/-- Iterating the one-step bound with the potential `|a| + θ ‖y‖`: if the potential of one step
grows by at most `ρ`, the weighted walk with constant weight `P` has average at most
`ρ ^ (t + 1)`. -/
private theorem abs_expect_weightedWalk_const_le [Nonempty D] {P : V → ℝ} {ε θ ρ : ℝ}
    (hP₀ : ∀ v, 0 ≤ P v) (hP : ∀ v, |P v - 1| ≤ ε) (hε : 0 ≤ ε) (hθ : 0 ≤ θ)
    (h₁ : 𝔼 v, P v + θ * ε ≤ ρ)
    (h₂ : ε * G.spectralExpansion + θ * ((1 + ε) * G.spectralExpansion) ≤ ρ * θ) (t : ℕ) :
    |𝔼 v, G.weightedWalk t (fun _ => P) v| +
        θ * √(𝔼 v, (G.weightedWalk t (fun _ => P) v - 𝔼 u, G.weightedWalk t (fun _ => P) u) ^ 2)
      ≤ ρ ^ (t + 1) := by
  have hm : 0 ≤ 𝔼 v, P v := expect_nonneg fun v _ => hP₀ v
  have hρ : 0 ≤ ρ := by nlinarith
  induction t with
  | zero =>
    simp only [weightedWalk_zero, zero_add, pow_one, abs_of_nonneg hm]
    nlinarith [(Real.sqrt_le_sqrt (expect_sub_expect_sq_le P 1)).trans (sqrt_expect_sq_le hε hP)]
  | succ t ih =>
    obtain ⟨h₃, h₄⟩ := G.mean_rms_mul_walk_le hP₀ hP hε (G.weightedWalk t fun _ => P)
    simp only [weightedWalk_succ, Pi.mul_apply]
    nlinarith [pow_succ' ρ (t + 1), abs_nonneg (𝔼 v, G.weightedWalk t (fun _ => P) v),
      Real.sqrt_nonneg
        (𝔼 v, (G.weightedWalk t (fun _ => P) v - 𝔼 u, G.weightedWalk t (fun _ => P) u) ^ 2)]

/-- **The moment-generating function of an expander walk.** For `g` with mean zero and
`|g| ≤ 1`, `λ(G) < 1`, and `0 ≤ r` with `4 r ≤ 1 - λ(G)`, a uniformly started walk of length `t`
has `𝔼 exp (r ∑_{i ≤ t} g (Xᵢ)) ≤ exp (9 r² (t + 1) / (1 - λ(G)))`. -/
theorem expect_exp_mul_sum_walkAt_le [Nonempty D] (hlam : G.spectralExpansion < 1)
    {g : V → ℝ} (hg : 𝔼 v, g v = 0)
    (hg₁ : ∀ v, |g v| ≤ 1) {r : ℝ} (hr : 0 ≤ r) (hrl : 4 * r ≤ 1 - G.spectralExpansion) (t : ℕ) :
    𝔼 p : V × (Fin t → D), exp (r * ∑ i ∈ range (t + 1), g (G.walkAt p i)) ≤
      exp (9 * r ^ 2 * (t + 1) / (1 - G.spectralExpansion)) := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp [exp_nonneg]
  set s := 1 - G.spectralExpansion with hs_def
  set P : V → ℝ := fun v => exp (r * g v)
  have hs : 0 < s := sub_pos.2 hlam
  rw [show (𝔼 p : V × (Fin t → D), exp (r * ∑ i ∈ range (t + 1), g (G.walkAt p i))) =
      𝔼 v, G.weightedWalk t (fun _ => P) v from
    (expect_congr rfl fun p _ => by rw [mul_sum, Real.exp_sum]).trans
      (G.expect_weightedWalk t _).symm]
  have hrg (v : V) : |r * g v| ≤ r := by
    simpa only [abs_mul, abs_of_nonneg hr] using mul_le_of_le_one_right hr (hg₁ v)
  have hexp (v : V) : |P v - 1 - r * g v| ≤ r ^ 2 :=
    (Real.abs_exp_sub_one_sub_id_le (by linarith [hrg v, G.spectralExpansion_nonneg])).trans
      (sq_le_sq.2 <| (hrg v).trans_eq (abs_of_nonneg hr).symm)
  have hP1 (v : V) : |P v - 1| ≤ 2 * r := by
    nlinarith [abs_sub_abs_le_abs_sub (P v - 1) (r * g v), hexp v, hrg v,
      G.spectralExpansion_nonneg]
  have hm : 𝔼 v, P v ≤ 1 + r ^ 2 :=
    (expect_le_expect (g := fun v => 1 + r * g v + r ^ 2)
      fun v _ => by linarith [(abs_le.1 (hexp v)).2]).trans_eq <|
      by simp only [expect_add_distrib, ← mul_expect, hg, mul_zero, add_zero, Fintype.expect_const]
  refine ((le_abs_self _).trans ((le_add_of_nonneg_right (by positivity)).trans
    (G.abs_expect_weightedWalk_const_le (P := P) (θ := 4 * r / s) (ρ := 1 + 9 * r ^ 2 / s)
      (fun _ => (exp_pos _).le) hP1 (by positivity) (by positivity) ?_ ?_ t))).trans ?_
  · field_simp
    nlinarith [hm, sq_nonneg r, G.spectralExpansion_nonneg]
  · refine le_trans ?_
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))
    field_simp
    nlinarith [mul_nonneg hr (sq_nonneg s),
      mul_nonneg (mul_nonneg hr G.spectralExpansion_nonneg) (sub_nonneg.2 hrl)]
  · refine (pow_le_pow_left₀ (b := exp (9 * r ^ 2 / s)) (by positivity)
      (by linarith [Real.add_one_le_exp (9 * r ^ 2 / s)]) _).trans_eq ?_
    rw [← Real.exp_natCast_mul, Nat.cast_add, Nat.cast_one]
    exact congrArg exp (by ring)

/-- One tail of the expander Chernoff bound for a bounded function with mean zero. -/
private theorem dens_filter_le_sum_walkAt_le [Nonempty D] {g : V → ℝ} (hg : 𝔼 v, g v = 0)
    (hg₁ : ∀ v, |g v| ≤ 1) {δ : ℝ} (hδ : 0 < δ) (t : ℕ) :
    (dens {p : V × (Fin t → D) | δ * (t + 1) ≤ ∑ i ∈ range (t + 1), g (G.walkAt p i)} : ℝ) ≤
      exp (-(1 - G.spectralExpansion) * δ ^ 2 * (t + 1) / 36) := by
  rcases lt_or_ge 1 δ with hδ₁ | hδ₁
  · rw [show ({p : V × (Fin t → D) |
            δ * (t + 1) ≤ ∑ i ∈ range (t + 1), g (G.walkAt p i)} : Finset _) = ∅ from
      filter_eq_empty_iff.2 fun _ _ => not_le.2 <|
        (sum_le_card_nsmul _ _ 1 fun _ _ => (abs_le.1 (hg₁ _)).2).trans_lt (by
          simp only [card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
          nlinarith)]
    simp [exp_nonneg]
  rcases G.spectralExpansion_le_one.eq_or_lt with hℓ₁ | hℓ₁
  · simp only [hℓ₁, sub_self, neg_zero, zero_mul, zero_div, exp_zero]
    exact_mod_cast dens_le_one
  set r := δ * (1 - G.spectralExpansion) / 18
  have hr : 0 ≤ r :=
    div_nonneg (mul_nonneg hδ.le (sub_nonneg.2 G.spectralExpansion_le_one)) (by norm_num)
  refine ((le_div_iff₀' (b := exp (9 * r ^ 2 * (t + 1) / (1 - G.spectralExpansion)))
    (exp_pos (r * (δ * (t + 1))))).2 <|
      (mul_le_mul_of_nonneg_left (mod_cast dens_le_dens (monotone_filter_right _
        fun _ _ hp => exp_le_exp.2 (mul_le_mul_of_nonneg_left hp hr))) (exp_pos _).le).trans <|
        (Fintype.mul_dens_filter_le_expect (fun _ => (exp_pos _).le) _).trans
          (G.expect_exp_mul_sum_walkAt_le hℓ₁ hg hg₁ hr
            (show 4 * (δ * (1 - G.spectralExpansion) / 18) ≤ _ by nlinarith) t)).trans_eq ?_
  rw [← exp_sub]
  congr 1
  dsimp only [r]
  field_simp [sub_ne_zero.2 hℓ₁.ne']
  ring

/-- **The expander Chernoff bound** for a function `g` with mean zero and `|g| ≤ 1`: the sum of
`g` over the `t + 1` vertices of a uniformly started walk of length `t` has absolute value at
least `δ (t + 1)` with probability at most `2 exp (-(1 - λ(G)) δ² (t + 1) / 36)`. -/
theorem dens_filter_le_abs_sum_walkAt_le [Nonempty D] {g : V → ℝ} (hg : 𝔼 v, g v = 0)
    (hg₁ : ∀ v, |g v| ≤ 1) {δ : ℝ} (hδ : 0 < δ) (t : ℕ) :
    (dens {p : V × (Fin t → D) | δ * (t + 1) ≤ |∑ i ∈ range (t + 1), g (G.walkAt p i)|} : ℝ) ≤
      2 * exp (-(1 - G.spectralExpansion) * δ ^ 2 * (t + 1) / 36) := by
  classical
  refine le_trans (b := (dens {p : V × (Fin t → D) |
        δ * (t + 1) ≤ ∑ i ∈ range (t + 1), g (G.walkAt p i)} : ℝ) +
      dens {p : V × (Fin t → D) | δ * (t + 1) ≤ ∑ i ∈ range (t + 1), -g (G.walkAt p i)}) ?_ ?_
  · exact_mod_cast (dens_le_dens fun p hp => by
      simpa only [mem_filter, mem_univ, true_and, mem_union, sum_neg_distrib, le_abs] using
        hp).trans (dens_union_le _ _)
  · linarith [G.dens_filter_le_sum_walkAt_le hg hg₁ hδ t,
      G.dens_filter_le_sum_walkAt_le (g := fun v => -g v) (by simp [expect_neg_distrib, hg])
        (fun v => by simpa only [abs_neg] using hg₁ v) hδ t]

variable [DecidableEq V]

/-- **The expander Chernoff bound** for visits to a set `B`, with constant `36`: the fraction
of the `t + 1` vertices of a uniformly started walk of length `t` that lie in `B` deviates from
the density of `B` by more than `δ` with probability at most
`2 exp (-(1 - λ(G)) δ² (t + 1) / 36)`. This is [Arora and Barak, Theorem 7.41][AroraBarak07]
with the sign of the exponent corrected and the constant `60` improved to `36`; the draft's form
is `dens_filter_abs_visitCount_div_sub_gt_lt`. -/
theorem dens_filter_abs_visitCount_div_sub_dens_gt_le [Nonempty D] (B : Finset V) {δ : ℝ}
    (hδ : 0 < δ) (t : ℕ) :
    (dens {p : V × (Fin t → D) | δ < |(G.visitCount B p : ℝ) / (t + 1) - dens B|} : ℝ) ≤
      2 * exp (-(1 - G.spectralExpansion) * δ ^ 2 * (t + 1) / 36) := by
  rcases isEmpty_or_nonempty V with _ | _
  · simp [exp_nonneg]
  set g : V → ℝ := fun v => (if v ∈ B then 1 else 0) - dens B
  have hβ₁ : (dens B : ℝ) ≤ 1 := by exact_mod_cast dens_le_one
  refine le_trans ?_ (G.dens_filter_le_abs_sum_walkAt_le (g := g)
    (by simp only [g, expect_sub_distrib, Fintype.expect_boole_mem, Fintype.expect_const, sub_self])
    (fun v => by by_cases hv : v ∈ B <;> simp only [g, hv, ↓reduceIte, abs_le] <;>
      constructor <;> linarith [NNRat.cast_nonneg (α := ℝ) (dens B)]) hδ t)
  gcongr with p
  intro hp
  have ht : (0 : ℝ) < t + 1 := by positivity
  simpa only [show ∑ i ∈ range (t + 1), g (G.walkAt p i) =
      (t + 1) * ((G.visitCount B p : ℝ) / (t + 1) - dens B) by
    simp only [g, sum_sub_distrib, sum_boole, sum_const, card_range, nsmul_eq_mul, visitCount,
      Nat.cast_add, Nat.cast_one, mul_sub, mul_div_cancel₀ _ ht.ne'], abs_mul, abs_of_pos ht,
    mul_comm] using mul_le_mul_of_nonneg_left hp.le ht.le

/-- **Arora–Barak Theorem 7.41**, the expander Chernoff bound, in the draft's form with the sign
of the exponent corrected. Let `G` have spectral expansion at most `λ`, `B` a set of density
`β`, and `X₁, …, X_k` the `k = t + 1` vertices of a `t`-step walk from a uniformly random vertex.
Then for every `δ > 0`, `Pr[|∑ᵢ 1_B(Xᵢ) / k - β| > δ] < 2 exp (-(1 - λ) δ² k / 60)`.
[Arora and Barak, Theorem 7.41 (p. 145, PDF p. 161)][AroraBarak07] prints the exponent as
`+(1 - λ) δ² k / 60`, which makes the bound at least `2` and the theorem vacuous. The sharper
constant `36` is `dens_filter_abs_visitCount_div_sub_dens_gt_le`. -/
theorem dens_filter_abs_visitCount_div_sub_gt_lt [Nonempty D] (B : Finset V) {lam δ : ℝ}
    (hlam : G.spectralExpansion ≤ lam) (hδ : 0 < δ) (t : ℕ) :
    (dens {p : V × (Fin t → D) | δ < |(G.visitCount B p : ℝ) / (t + 1) - dens B|} : ℝ) <
      2 * exp (-(1 - lam) * δ ^ 2 * (t + 1) / 60) := by
  rcases G.spectralExpansion_le_one.eq_or_lt with hℓ | hℓ
  · have hd : (dens {p : V × (Fin t → D) |
        δ < |(G.visitCount B p : ℝ) / (t + 1) - dens B|} : ℝ) ≤ 1 := by exact_mod_cast dens_le_one
    linarith [Real.one_le_exp (show 0 ≤ -(1 - lam) * δ ^ 2 * (t + 1) / 60 by
      nlinarith [mul_nonneg (sq_nonneg δ) (by positivity : (0 : ℝ) ≤ t + 1)])]
  · refine (G.dens_filter_abs_visitCount_div_sub_dens_gt_le B hδ t).trans_lt
      (mul_lt_mul_of_pos_left (exp_lt_exp.2 ?_) two_pos)
    nlinarith [mul_pos (sq_pos_of_pos hδ) (by positivity : (0 : ℝ) < t + 1)]

end Cslib.RotationMap
