/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.Basic
public import CslibFrontier.GameTheory.Strategic.Smooth
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smoothness and price of anarchy of polynomial atomic congestion games

An atomic congestion game has **degree-`d` polynomial latencies** (`HasPolynomialLatencies d`) if
every resource latency has the form `latency e k = ∑ j ∈ range (d + 1), c e j * k ^ j` with
nonnegative coefficients `c e j ≥ 0` ([Roughgarden2015], Example 2.5;
[AlandDumraufGairingMonienSchoppmann2006]), generalizing the `d = 1` affine case of
[ChristodoulouKoutsoupias2005].

We prove two complementary smoothness theorems:

1. **General degree `d ≥ 1` (`isSmooth_of_hasPolynomialLatencies`)**: let `φ_d = polynomialRoot d`
   be the unique root `φ > 1` of `φ ^ (d + 1) = (1 + φ) ^ d` ([AwerbuchAzarEpstein2005];
   [AlandDumraufGairingMonienSchoppmann2006]). Every atomic congestion game with degree-`d`
   polynomial latencies is `(polynomialSmoothLam d, polynomialSmoothMu d)`-smooth with ratio
   `polynomialSmoothLam d / (1 - polynomialSmoothMu d) = φ_d ^ (d + 1) < (d + 1) ^ (d + 1)`,
   yielding a `d^{O(d)}` robust price-of-anarchy bound across pure Nash, mixed Nash, correlated,
   coarse correlated, and incomplete-information Bayes–Nash equilibria.
2. **Exact quadratic (`d = 2`) unweighted bound (`isSmooth_quadratic`,
   `exists_socialCost_eq_quadratic_poa`)**: on natural numbers,
   `y * (z + 1) ^ 2 ≤ 115 / 19 * y ^ 3 + 7 / 19 * z ^ 3`, so every unweighted congestion game with
   nonnegative quadratic latencies (`HasPolynomialLatencies 2`) is `(115 / 19, 7 / 19)`-smooth with
   exact robust price of anarchy `115 / 12` ([AlandDumraufGairingMonienSchoppmann2006]), attained
   by an explicit symmetric four-player, eight-resource pure Nash witness.

## Main definitions

* `Cslib.GameTheory.CongestionGame.HasPolynomialLatencies`: nonnegative polynomial latencies of
  degree at most `d`.
* `Cslib.GameTheory.CongestionGame.polynomialRoot`,
  `Cslib.GameTheory.CongestionGame.polynomialSmoothLam`,
  `Cslib.GameTheory.CongestionGame.polynomialSmoothMu`: the root `φ_d` of
  `φ ^ (d + 1) = (1 + φ) ^ d` and its `(λ_d, μ_d)` smoothness parameters.

## Main results

* `Cslib.GameTheory.CongestionGame.existsUnique_polynomialRoot`,
  `Cslib.GameTheory.CongestionGame.polynomialRoot_lt_succ`: existence, uniqueness, and
  `1 < φ_d < d + 1` bound for the characteristic root `φ_d`.
* `Cslib.GameTheory.CongestionGame.mul_add_pow_le_polynomialSmooth`: for `d : ℕ` and `x, z ≥ 0`,
  `x * (z + x) ^ d ≤ polynomialSmoothLam d * x ^ (d + 1) + polynomialSmoothMu d * z ^ (d + 1)`.
* `Cslib.GameTheory.CongestionGame.isSmooth_of_hasPolynomialLatencies`,
  `Cslib.GameTheory.CongestionGame.expected_socialCost_le_of_hasPolynomialLatencies`,
  `Cslib.GameTheory.CongestionGame.expected_socialCost_le_succ_pow_of_hasPolynomialLatencies`:
  general degree-`d` `(λ_d, μ_d)`-smoothness and `φ_d ^ (d + 1) ≤ (d + 1) ^ (d + 1)` robust price
  of anarchy.
* `Cslib.GameTheory.CongestionGame.mul_add_one_sq_le_quadraticSmooth`,
  `Cslib.GameTheory.CongestionGame.isSmooth_quadratic`,
  `Cslib.GameTheory.CongestionGame.expected_socialCost_le_quadratic`,
  `Cslib.GameTheory.CongestionGame.exists_socialCost_eq_quadratic_poa`: exact `(115 / 19, 7 / 19)`
  quadratic smoothness, `115 / 12` price of anarchy, and four-player tightness witness.

## References

* [AlandDumraufGairingMonienSchoppmann2006]
* [AwerbuchAzarEpstein2005]
* [ChristodoulouKoutsoupias2005]
* [Roughgarden2015]
-/

public section

namespace Cslib.GameTheory.CongestionGame

open Finset

section CharacteristicRoot

private theorem add_two_pow_lt_add_one_pow_succ {d : ℕ} (hd : 1 ≤ d) :
    ((d : ℝ) + 2) ^ d < ((d : ℝ) + 1) ^ (d + 1) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · norm_num
  set u : ℝ := (d : ℝ) + 1
  have hd2' : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hpow : (1 + 1 / u) ^ d < u :=
    (Real.one_add_pow_le_exp (by positivity) d).trans_lt <|
      (Real.exp_lt_exp.2 (by rw [mul_one_div, div_lt_one (by positivity)]; linarith)).trans
        (Real.exp_one_lt_d9.trans_le (by linarith))
  have hdiv : (d : ℝ) + 2 = u * (1 + 1 / u) := by
    field_simp [u]
    ring
  rw [hdiv, mul_pow, pow_succ]
  gcongr

private theorem pow_succ_div_strictMono (d : ℕ) :
    StrictMonoOn (fun x : ℝ => x ^ (d + 1) / (1 + x) ^ d) (Set.Ioi 0) := fun a ha b hb hab => by
  simp only [Set.mem_Ioi] at ha hb
  rw [div_lt_div_iff₀ (by positivity) (by positivity), pow_succ', pow_succ', mul_assoc, mul_assoc]
  have hpow : a ^ d * (1 + b) ^ d ≤ b ^ d * (1 + a) ^ d := by
    simpa only [mul_pow] using
      pow_le_pow_left₀ (by positivity) (by linarith : a * (1 + b) ≤ b * (1 + a)) d
  exact (mul_lt_mul_of_pos_right hab (by positivity)).trans_le
    (mul_le_mul_of_nonneg_left hpow hb.le)

/-- For every degree `d ≥ 1`, there is a unique real `φ > 0` satisfying `φ ^ (d + 1) = (1 + φ) ^ d`,
and it lies strictly between `1` and `d + 1`. -/
theorem existsUnique_polynomialRoot {d : ℕ} (hd : 1 ≤ d) :
    ∃! φ : ℝ, 0 < φ ∧ φ ^ (d + 1) = (1 + φ) ^ d := by
  let f : ℝ → ℝ := fun x => (1 + x) ^ d - x ^ (d + 1)
  have hf1 : 0 < f 1 := by
    simpa [f] using one_lt_pow₀ (by norm_num : (1 : ℝ) < 1 + 1) (Nat.ne_of_gt hd)
  have hfd : f ((d : ℝ) + 1) < 0 := by
    simpa only [f, add_left_comm (1 : ℝ) d 1, one_add_one_eq_two, sub_neg] using
      add_two_pow_lt_add_one_pow_succ hd
  obtain ⟨φ, hφ_mem, hφ_zero⟩ := intermediate_value_Icc'
    (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by fun_prop : ContinuousOn f _) ⟨hfd.le, hf1.le⟩
  have hφ_pos : 0 < φ := zero_lt_one.trans_le hφ_mem.1
  have hφ_eq : φ ^ (d + 1) = (1 + φ) ^ d := (sub_eq_zero.1 hφ_zero).symm
  exact ⟨φ, ⟨hφ_pos, hφ_eq⟩, fun y ⟨hy_pos, hy_eq⟩ =>
    (pow_succ_div_strictMono d).injOn hy_pos hφ_pos
      (by rw [hy_eq, hφ_eq, div_self (by positivity), div_self (by positivity)])⟩

/-- Characteristic root `φ_d` of `φ ^ (d + 1) = (1 + φ) ^ d` for `d ≥ 1` (and `1` for `d = 0`). -/
noncomputable def polynomialRoot (d : ℕ) : ℝ :=
  if hd : 1 ≤ d then Classical.choose (existsUnique_polynomialRoot hd).exists else 1

theorem polynomialRoot_pos (d : ℕ) : 0 < polynomialRoot d := by
  unfold polynomialRoot
  split_ifs with hd
  exacts [(Classical.choose_spec (existsUnique_polynomialRoot hd).exists).1, zero_lt_one]

theorem polynomialRoot_pow_eq (d : ℕ) :
    polynomialRoot d ^ (d + 1) = (1 + polynomialRoot d) ^ d := by
  unfold polynomialRoot
  split_ifs with hd
  · exact (Classical.choose_spec (existsUnique_polynomialRoot hd).exists).2
  · obtain rfl : d = 0 := by omega
    norm_num

theorem polynomialRoot_gt_one {d : ℕ} (hd : 1 ≤ d) : 1 < polynomialRoot d := by
  by_contra! hle
  have hpos := polynomialRoot_pos d
  linarith [polynomialRoot_pow_eq d, pow_le_one₀ (n := d + 1) hpos.le hle,
    one_lt_pow₀ (a := 1 + polynomialRoot d) (n := d) (by linarith) (by omega)]

/-- For every `d ≥ 1`, the characteristic root satisfies `polynomialRoot d < d + 1`. -/
theorem polynomialRoot_lt_succ {d : ℕ} (hd : 1 ≤ d) : polynomialRoot d < (d : ℝ) + 1 := by
  have hφ := polynomialRoot_pos d
  refine ((pow_succ_div_strictMono d).lt_iff_lt hφ (show (0 : ℝ) < (d : ℝ) + 1 by positivity)).1 ?_
  rw [polynomialRoot_pow_eq d, div_self (by positivity), one_lt_div (by positivity)]
  simpa only [add_left_comm (1 : ℝ) d 1, one_add_one_eq_two] using
    add_two_pow_lt_add_one_pow_succ hd

theorem polynomialRoot_strictMono : StrictMono polynomialRoot := fun j d hjd => by
  set φd := polynomialRoot d
  have hφj := polynomialRoot_pos j
  have hφd : 0 < φd := polynomialRoot_pos d
  refine ((pow_succ_div_strictMono j).lt_iff_lt hφj hφd).1 ?_
  rw [polynomialRoot_pow_eq j, div_self (by positivity), one_lt_div (by positivity)]
  have h1 : (1 + φd) ^ j * φd ^ (d - j) < (1 + φd) ^ j * (1 + φd) ^ (d - j) :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith) hφd.le (by omega)) (by positivity)
  rw [← pow_add, show j + (d - j) = d by omega, ← polynomialRoot_pow_eq d,
    show d + 1 = j + 1 + (d - j) by omega, pow_add] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

/-- Smoothness parameter `λ_d` for degree-`d` polynomial congestion games (`1` for `d = 0`). -/
noncomputable def polynomialSmoothLam (d : ℕ) : ℝ :=
  if d = 0 then 1
  else ((d : ℝ) + 1 + polynomialRoot d) / (((d : ℝ) + 1) * (1 + polynomialRoot d)) *
    polynomialRoot d ^ (d + 1)

/-- Smoothness parameter `μ_d` for degree-`d` polynomial congestion games (`0` for `d = 0`). -/
noncomputable def polynomialSmoothMu (d : ℕ) : ℝ :=
  if d = 0 then 0
  else (d : ℝ) * polynomialRoot d / (((d : ℝ) + 1) * (1 + polynomialRoot d))

private theorem polynomialSmoothLam_succ (k : ℕ) :
    polynomialSmoothLam (k + 1) =
      (1 + polynomialRoot (k + 1) / ((k : ℝ) + 2)) * (1 + polynomialRoot (k + 1)) ^ k := by
  have hφ : 0 < polynomialRoot (k + 1) := polynomialRoot_pos (k + 1)
  simp only [polynomialSmoothLam, Nat.succ_ne_zero, ↓reduceIte, polynomialRoot_pow_eq (k + 1),
    Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
  ring

theorem polynomialSmoothMu_nonneg (d : ℕ) : 0 ≤ polynomialSmoothMu d := by
  unfold polynomialSmoothMu
  have := polynomialRoot_pos d
  split_ifs <;> positivity

theorem polynomialSmoothMu_lt_one (d : ℕ) : polynomialSmoothMu d < 1 := by
  unfold polynomialSmoothMu
  have := polynomialRoot_pos d
  split_ifs
  exacts [zero_lt_one, (div_lt_one (by positivity)).2 (by nlinarith)]

theorem one_le_polynomialSmoothLam (d : ℕ) : 1 ≤ polynomialSmoothLam d := by
  rcases d with _ | k
  · simp [polynomialSmoothLam]
  rw [polynomialSmoothLam_succ]
  have hφ : 0 < polynomialRoot (k + 1) := polynomialRoot_pos (k + 1)
  have hdiv : 0 ≤ polynomialRoot (k + 1) / ((k : ℝ) + 2) := by positivity
  exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))

/-- Exact smoothness ratio: for every `d : ℕ`,
`polynomialSmoothLam d / (1 - polynomialSmoothMu d) = polynomialRoot d ^ (d + 1)`. -/
theorem polynomialSmoothRatio_eq (d : ℕ) :
    polynomialSmoothLam d / (1 - polynomialSmoothMu d) = polynomialRoot d ^ (d + 1) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [polynomialSmoothLam, polynomialSmoothMu, polynomialRoot]
  have hφ : 0 < polynomialRoot d := polynomialRoot_pos d
  rw [div_eq_iff (sub_pos.2 (polynomialSmoothMu_lt_one d)).ne']
  simp only [polynomialSmoothLam, polynomialSmoothMu, hd0, ↓reduceIte]
  field_simp
  ring

theorem polynomialSmoothMu_mono {j d : ℕ} (hjd : j ≤ d) :
    polynomialSmoothMu j ≤ polynomialSmoothMu d := by
  rcases eq_or_lt_of_le hjd with rfl | hlt
  · exact le_rfl
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa [polynomialSmoothMu] using polynomialSmoothMu_nonneg d
  have hφ_lt := polynomialRoot_strictMono hlt
  have hφj := polynomialRoot_pos j
  have hφd := polynomialRoot_pos d
  simp only [polynomialSmoothMu, hj.ne', (hj.trans hlt).ne', ↓reduceIte, mul_div_mul_comm]
  exact mul_le_mul
    ((div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith [Nat.cast_le (α := ℝ).2 hjd]))
    ((div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith))
    (by positivity) (by positivity)

theorem polynomialSmoothLam_mono {j d : ℕ} (hjd : j ≤ d) :
    polynomialSmoothLam j ≤ polynomialSmoothLam d := by
  induction hjd with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    rcases m with _ | k
    · simpa [polynomialSmoothLam] using one_le_polynomialSmoothLam 1
    rw [polynomialSmoothLam_succ k, polynomialSmoothLam_succ (k + 1), pow_succ', ← mul_assoc]
    have hφ_inc := polynomialRoot_strictMono (Nat.lt_succ_self (k + 1))
    have hφ_pos := polynomialRoot_pos (k + 1)
    have hφs_gt1 := polynomialRoot_gt_one (Nat.succ_pos (k + 1))
    have hdiv_lt : polynomialRoot (k + 1) / ((k : ℝ) + 2) < 1 :=
      (div_lt_one (by positivity)).2
        (by linarith [polynomialRoot_lt_succ (Nat.succ_pos k), Nat.cast_succ (R := ℝ) k])
    have hcoef : 1 + polynomialRoot (k + 1) / ((k : ℝ) + 2) ≤
        (1 + polynomialRoot (k + 2) / ((k + 1 : ℕ) + 2 : ℝ)) * (1 + polynomialRoot (k + 2)) := by
      nlinarith [show 0 ≤ polynomialRoot (k + 2) / ((k + 1 : ℕ) + 2 : ℝ) by positivity]
    gcongr

/-! ### Division-free polynomial smoothness inequalities -/

/-- **Real polynomial smoothness inequality**: for every degree `d : ℕ` and nonnegative reals
`x, z ≥ 0`,
`x * (z + x) ^ d ≤ polynomialSmoothLam d * x ^ (d + 1) + polynomialSmoothMu d * z ^ (d + 1)`. -/
theorem mul_add_pow_le_polynomialSmooth (d : ℕ) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    x * (z + x) ^ d ≤
      polynomialSmoothLam d * x ^ (d + 1) + polynomialSmoothMu d * z ^ (d + 1) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [polynomialSmoothLam, polynomialSmoothMu]
  rcases (add_nonneg hz hx).eq_or_lt with hzx0 | hzx
  · simp [show x = 0 by linarith, show z = 0 by linarith]
  set φ := polynomialRoot d
  have hφ : 0 < φ := polynomialRoot_pos d
  have heq : φ ^ (d + 1) = (1 + φ) ^ d := polynomialRoot_pow_eq d
  have hyoung : ((d : ℝ) + 1) * ((1 + φ) * x) * (z + x) ^ d ≤
      (1 + φ) * φ ^ (d + 1) * x ^ (d + 1) + (d : ℝ) * (z + x) ^ (d + 1) := by
    have hb := one_add_mul_sub_le_pow (a := (1 + φ) * x / (z + x))
      (by linarith [show 0 ≤ (1 + φ) * x / (z + x) by positivity]) (d + 1)
    rw [div_pow, mul_pow, pow_succ' (1 + φ), ← heq, Nat.cast_add, Nat.cast_one] at hb
    have hmul := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (z + x) ^ (d + 1))
    rw [div_mul_cancel₀ _ (by positivity), add_mul, one_mul, mul_assoc, sub_mul, one_mul,
      pow_succ' (z + x), ← mul_assoc, div_mul_cancel₀ _ hzx.ne', ← pow_succ' (z + x)] at hmul
    linarith
  have hw : (z + x) ^ (d + 1) ≤ φ ^ (d + 1) * x ^ (d + 1) + φ * z ^ (d + 1) := by
    have hconv := (convexOn_pow (𝕜 := ℝ) (d + 1)).2
      (by positivity : (0 : ℝ) ≤ (1 + φ) * x) (by positivity : (0 : ℝ) ≤ (1 + φ) / φ * z)
      (by positivity : (0 : ℝ) ≤ 1 / (1 + φ)) (by positivity : (0 : ℝ) ≤ φ / (1 + φ))
      (by field_simp)
    simp only [smul_eq_mul, mul_pow, div_pow, pow_succ (1 + φ), pow_succ φ, ← heq] at hconv
    field_simp at hconv
    rwa [add_comm x z, mul_add, ← mul_assoc, ← pow_succ' φ] at hconv
  simp only [polynomialSmoothLam, polynomialSmoothMu, hd0, ↓reduceIte,
    show polynomialRoot d = φ from rfl]
  field_simp
  nlinarith

theorem nat_mul_add_one_pow_le_polynomialSmooth {j d : ℕ} (hjd : j ≤ d) (y z : ℕ) :
    (y : ℝ) * ((z : ℝ) + 1) ^ j ≤
      polynomialSmoothLam d * (y : ℝ) ^ (j + 1) + polynomialSmoothMu d * (z : ℝ) ^ (j + 1) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp only [Nat.cast_zero, zero_mul, zero_pow (Nat.succ_ne_zero j), mul_zero, zero_add]
    exact mul_nonneg (polynomialSmoothMu_nonneg d) (by positivity)
  have hle : (y : ℝ) * ((z : ℝ) + 1) ^ j ≤ (y : ℝ) * ((z : ℝ) + y) ^ j := by
    gcongr
    exact_mod_cast hy
  refine (hle.trans (mul_add_pow_le_polynomialSmooth j (by positivity) (by positivity))).trans ?_
  have := polynomialSmoothLam_mono hjd
  have := polynomialSmoothMu_mono hjd
  gcongr

end CharacteristicRoot

section GeneralPolynomial

variable {ι : Type*} {S : ι → Type*} {E : Type*}

/-- `C` has **nonnegative polynomial latencies of degree at most `d`**: every latency has the form
`latency e k = ∑ j ∈ range (d + 1), c e j * k ^ j` with `c e j ≥ 0`
([Roughgarden2015], Example 2.5; [AlandDumraufGairingMonienSchoppmann2006]). -/
@[expose] def HasPolynomialLatencies (C : CongestionGame ι S E) (d : ℕ) : Prop :=
  ∃ c : E → ℕ → ℝ, (∀ e j, 0 ≤ c e j) ∧
    ∀ e k, C.latency e k = ∑ j ∈ range (d + 1), c e j * (k : ℝ) ^ j

theorem HasPolynomialLatencies.monotone_latency {C : CongestionGame ι S E} {d : ℕ}
    (h : C.HasPolynomialLatencies d) (e : E) : Monotone (C.latency e) := by
  obtain ⟨c, hc, hl⟩ := h
  intro k₁ k₂ hk
  rw [hl, hl]
  gcongr
  exact hc e _

variable [Fintype ι] [DecidableEq ι] [DecidableEq E] {C : CongestionGame ι S E}

private theorem isSmooth_of_latency_bound {lam μ : ℝ}
    (hmono : ∀ e, Monotone (C.latency e))
    (he : ∀ e (y z : ℕ), (y : ℝ) * C.latency e (z + 1) ≤
      lam * ((y : ℝ) * C.latency e y) + μ * ((z : ℝ) * C.latency e z)) :
    C.toCostGame.IsSmooth lam μ := by
  intro s s'
  let U := univ.biUnion fun i => C.resources i (s i) ∪ C.resources i (s' i)
  have hsum (t : ∀ i, S i) (ht : ∀ i, C.resources i (t i) ⊆ U) (g : E → ℝ) :
      ∑ i, ∑ e ∈ C.resources i (t i), g e = ∑ e ∈ U, (C.load t e : ℝ) * g e := by
    simp only [load, ← sum_boole, sum_mul, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [sum_ite_mem, inter_eq_right.2 (ht i)]
  have hsU (i) : C.resources i (s i) ⊆ U := fun _ h =>
    mem_biUnion.2 ⟨i, mem_univ i, mem_union_left _ h⟩
  have hs'U (i) : C.resources i (s' i) ⊆ U := fun _ h =>
    mem_biUnion.2 ⟨i, mem_univ i, mem_union_right _ h⟩
  calc ∑ i, C.toCostGame.cost i (Function.update s i (s' i))
      ≤ ∑ i, ∑ e ∈ C.resources i (s' i), C.latency e (C.load s e + 1) :=
        sum_le_sum fun i _ => by
          rw [toCostGame_cost, Function.update_self]
          exact sum_le_sum fun e _ => hmono e (C.load_update_le s i (s' i) e)
    _ = ∑ e ∈ U, (C.load s' e : ℝ) * C.latency e (C.load s e + 1) := hsum s' hs'U _
    _ ≤ ∑ e ∈ U, (lam * ((C.load s' e : ℝ) * C.latency e (C.load s' e)) +
          μ * ((C.load s e : ℝ) * C.latency e (C.load s e))) :=
        sum_le_sum fun e _ => he e (C.load s' e) (C.load s e)
    _ = lam * C.toCostGame.socialCost s' + μ * C.toCostGame.socialCost s := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← hsum s' hs'U, ← hsum s hsU]
        rfl

/-- **Degree-`d` polynomial atomic congestion games are `(λ_d, μ_d)`-smooth**
([Roughgarden2015], Example 2.5; [AwerbuchAzarEpstein2005];
[AlandDumraufGairingMonienSchoppmann2006]). -/
theorem isSmooth_of_hasPolynomialLatencies {d : ℕ} (h : C.HasPolynomialLatencies d) :
    C.toCostGame.IsSmooth (polynomialSmoothLam d) (polynomialSmoothMu d) := by
  refine isSmooth_of_latency_bound h.monotone_latency fun e y z => ?_
  obtain ⟨c, hc, hl⟩ := h
  rw [hl, hl, hl, mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hbase := nat_mul_add_one_pow_le_polynomialSmooth (Nat.lt_succ_iff.1 (mem_range.1 hj)) y z
  rw [pow_succ', pow_succ'] at hbase
  push_cast at hbase ⊢
  nlinarith [mul_le_mul_of_nonneg_left hbase (hc e j)]

/-- **Robust price of anarchy `φ_d ^ (d + 1)` for degree-`d` polynomial congestion games**: for
every `d : ℕ`, every coarse correlated equilibrium `σ` satisfies
`E_{s ∼ σ}[socialCost s] ≤ polynomialRoot d ^ (d + 1) * socialCost s'`. -/
theorem expected_socialCost_le_of_hasPolynomialLatencies {d : ℕ}
    (h : C.HasPolynomialLatencies d) {σ : Convexity.StdSimplex ℝ (∀ i, S i)}
    (hσ : C.toCostGame.IsCoarseCorrelatedEquilibrium σ) (s' : ∀ i, S i) :
    σ.weights.sum (fun s w => w * C.toCostGame.socialCost s) ≤
      polynomialRoot d ^ (d + 1) * C.toCostGame.socialCost s' := by
  simpa only [polynomialSmoothRatio_eq d] using
    (isSmooth_of_hasPolynomialLatencies h).expected_socialCost_le
      (polynomialSmoothMu_lt_one d) hσ s'

/-- **Explicit closed-form `d^{O(d)}` robust price of anarchy** ([AwerbuchAzarEpstein2005];
[Roughgarden2015], Example 2.5 and Theorem 3.2): for `d ≥ 1`, every coarse correlated equilibrium
of a degree-`d` polynomial congestion game has expected social cost at most
`(d + 1) ^ (d + 1) * socialCost s'`. -/
theorem expected_socialCost_le_succ_pow_of_hasPolynomialLatencies {d : ℕ} (hd : 1 ≤ d)
    (h : C.HasPolynomialLatencies d) {σ : Convexity.StdSimplex ℝ (∀ i, S i)}
    (hσ : C.toCostGame.IsCoarseCorrelatedEquilibrium σ) (s' : ∀ i, S i) :
    σ.weights.sum (fun s w => w * C.toCostGame.socialCost s) ≤
      ((d : ℝ) + 1) ^ (d + 1) * C.toCostGame.socialCost s' := by
  have hnonneg : 0 ≤ C.toCostGame.socialCost s' := by
    obtain ⟨c, hc, hl⟩ := h
    refine sum_nonneg fun i _ => sum_nonneg fun e _ => ?_
    rw [hl]
    exact sum_nonneg fun j _ => mul_nonneg (hc e j) (by positivity)
  refine (expected_socialCost_le_of_hasPolynomialLatencies h hσ s').trans ?_
  have := polynomialRoot_pos d
  have := polynomialRoot_lt_succ hd
  gcongr

end GeneralPolynomial

/-! ### Exact quadratic (`d = 2`) smoothness and `115 / 12` tightness -/

section Quadratic

/-- **Exact natural-number quadratic smoothness inequality**
([AlandDumraufGairingMonienSchoppmann2006]):
`y * (z + 1) ^ 2 ≤ 115 / 19 * y ^ 3 + 7 / 19 * z ^ 3` for all `y, z : ℕ`, with equality at
`(y, z) = (1, 2)` and `(y, z) = (1, 3)`. -/
theorem mul_add_one_sq_le_quadraticSmooth (y z : ℕ) :
    (y : ℝ) * ((z : ℝ) + 1) ^ 2 ≤ 115 / 19 * (y : ℝ) ^ 3 + 7 / 19 * (z : ℝ) ^ 3 := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp only [Nat.cast_zero, zero_mul]; positivity
  rcases eq_or_ne y 1 with rfl | hy1
  · have hz : (z : ℝ) ≤ 2 ∨ 3 ≤ (z : ℝ) := by exact_mod_cast (by omega : z ≤ 2 ∨ 3 ≤ z)
    have hfac : 0 ≤ ((z : ℝ) - 2) * ((z : ℝ) - 3) := by rcases hz with h | h <;> nlinarith
    nlinarith [mul_nonneg hfac (show (0 : ℝ) ≤ 7 * (z : ℝ) + 16 by positivity)]
  have hy2 : (2 : ℝ) ≤ y := Nat.ofNat_le_cast.mpr (by omega)
  have hstep : (2 * ((z : ℝ) + 1)) ^ 2 ≤ (2 * (z : ℝ) + y) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  nlinarith [mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg (α := ℝ) y),
    show 0 ≤ 252 * (z : ℝ) * ((z : ℝ) - 2 * y) ^ 2 +
      (y : ℝ) * ((18 * (z : ℝ) - 47 * y) ^ 2 + 1760 * (y : ℝ) ^ 2) by positivity]

variable {ι : Type*} {S : ι → Type*} {E : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq E]
  {C : CongestionGame ι S E}

/-- **Unweighted quadratic atomic congestion games are `(115 / 19, 7 / 19)`-smooth**
([AlandDumraufGairingMonienSchoppmann2006]). -/
theorem isSmooth_quadratic (h : C.HasPolynomialLatencies 2) :
    C.toCostGame.IsSmooth (115 / 19) (7 / 19) := by
  refine isSmooth_of_latency_bound h.monotone_latency fun e y z => ?_
  obtain ⟨c, hc, hl⟩ := h
  rw [hl, hl, hl]
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, Nat.cast_add,
    Nat.cast_one]
  have hlin : (y : ℝ) * ((z : ℝ) + 1) ≤ 115 / 19 * (y : ℝ) ^ 2 + 7 / 19 * (z : ℝ) ^ 2 := by
    nlinarith [show (y : ℝ) ≤ (y : ℝ) ^ 2 by exact_mod_cast Nat.le_self_pow two_ne_zero y,
      sq_nonneg (7 * (z : ℝ) - 19 / 2 * y)]
  nlinarith [mul_le_mul_of_nonneg_left hlin (hc e 1),
    mul_le_mul_of_nonneg_left (mul_add_one_sq_le_quadraticSmooth y z) (hc e 2),
    mul_nonneg (hc e 0) (Nat.cast_nonneg (α := ℝ) y),
    mul_nonneg (hc e 0) (Nat.cast_nonneg (α := ℝ) z)]

/-- **Exact robust price of anarchy `115 / 12` for quadratic congestion games**
([AlandDumraufGairingMonienSchoppmann2006], extended to coarse correlated equilibria via
[Roughgarden2015], Theorem 3.2): every coarse correlated equilibrium of an unweighted congestion
game with nonnegative quadratic latencies has expected social cost at most `115 / 12` times the
social cost of every profile `s'`. -/
theorem expected_socialCost_le_quadratic (h : C.HasPolynomialLatencies 2)
    {σ : Convexity.StdSimplex ℝ (∀ i, S i)} (hσ : C.toCostGame.IsCoarseCorrelatedEquilibrium σ)
    (s' : ∀ i, S i) :
    σ.weights.sum (fun s w => w * C.toCostGame.socialCost s) ≤
      115 / 12 * C.toCostGame.socialCost s' := by
  linarith [(isSmooth_quadratic h).expected_socialCost_le (by norm_num) hσ s']

/-- Resource sets of a symmetric four-player, eight-resource quadratic congestion game attaining
exact pure Nash price of anarchy `115 / 12`: resources `0..3` form ring 1 (weight `11`) and
resources `4..7` form ring 2 (weight `1`). Under `true` (social optimum), player `i` uses `{i, i+4}`
(load `1` everywhere, player cost `11 + 1 = 12`); under `false` (pure Nash), player `i` uses two
ring-1 resources `{i+1, i+2}` (load `2`) and three ring-2 resources `{i+1+4, i+2+4, i+3+4}`
(load `3`), giving equilibrium cost `2 * 44 + 3 * 9 = 115 = 11 * 9 + 1 * 16`. -/
private def quadraticTightResources : Fin 4 → Bool → Finset (Fin 8)
  | 0, true => {0, 4}
  | 0, false => {1, 2, 5, 6, 7}
  | 1, true => {1, 5}
  | 1, false => {2, 3, 6, 7, 4}
  | 2, true => {2, 6}
  | 2, false => {3, 0, 7, 4, 5}
  | 3, true => {3, 7}
  | 3, false => {0, 1, 4, 5, 6}

private def quadraticTightWeight (e : Fin 8) : ℕ :=
  if e.val < 4 then 11 else 1

private def quadraticTightGame : CongestionGame (Fin 4) (fun _ => Bool) (Fin 8) where
  resources := quadraticTightResources
  latency e k := (quadraticTightWeight e : ℝ) * (k : ℝ) ^ 2

/-- **The quadratic price-of-anarchy bound `115 / 12` is tight**: there is a four-player,
eight-resource atomic congestion game with nonnegative quadratic latencies
(`HasPolynomialLatencies 2`) possessing a pure Nash equilibrium `s` and a profile `s'` with
`socialCost s = 115 / 12 * socialCost s' > 0`. -/
theorem exists_socialCost_eq_quadratic_poa :
    ∃ (C : CongestionGame (Fin 4) (fun _ => Bool) (Fin 8)) (s s' : Fin 4 → Bool),
      C.HasPolynomialLatencies 2 ∧ C.toCostGame.IsPureNash s ∧
        0 < C.toCostGame.socialCost s' ∧
        C.toCostGame.socialCost s = 115 / 12 * C.toCostGame.socialCost s' := by
  have hsc (b : Bool) : quadraticTightGame.toCostGame.socialCost (fun _ => b) =
      if b then 48 else 460 := by
    simp only [socialCost_toCostGame, quadraticTightGame]
    cases b <;> exact_mod_cast (by decide :
      ∑ e : Fin 8, quadraticTightGame.load _ e *
        (quadraticTightWeight e * quadraticTightGame.load _ e ^ 2) = _)
  refine ⟨quadraticTightGame, fun _ => false, fun _ => true,
    ⟨fun e j => if j = 2 then (quadraticTightWeight e : ℝ) else 0,
      fun e j => by dsimp; split_ifs <;> positivity, fun e k => ?_⟩,
    fun i t => ?_, by norm_num [hsc true], by norm_num [hsc false, hsc true]⟩
  · simp only [quadraticTightGame, sum_range_succ, sum_range_zero, Nat.reduceEqDiff, ↓reduceIte,
      zero_mul, zero_add]
  · simp only [toCostGame_cost, quadraticTightGame]
    norm_cast
    clear hsc
    revert i t
    decide

end Quadratic

end Cslib.GameTheory.CongestionGame
