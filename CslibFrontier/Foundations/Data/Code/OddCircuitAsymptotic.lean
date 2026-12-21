/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.PuncturedBallFourier
import CslibFrontier.Foundations.Data.Code.BallVolume
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Linear codes beyond the Gilbert–Varshamov bound

Saglam's theorem [Saglam2027, abstract, Section 3.3, and Remark 3.2]: for fixed `0 < ε < 1 / 2`
and `log n ≪ d ≤ (1 / 2 - ε) n`, there are binary linear codes of length `n`, minimum distance `d`
and size at least `c_ε n 2 ^ n / ∑_{1 ≤ i < d} C(n, i)`, which is `Ω(n)` times the
Gilbert–Varshamov bound `2 ^ n / (V + 1)`. More sharply, for every `0 < ζ < 1`, there are codes
with `((1 - ζ) / 4) ln (2 ^ n / V) · 2 ^ n ≤ |C| V`, matching Saglam's leading constant
`lim inf 4 V |C| / (2 ^ n ln (2 ^ n / V)) ≥ 1` as `ζ → 0`.

All results here are **unconditional**, combining the odd-circuit Fourier reduction of
`CslibFrontier.Foundations.Data.Code.OddCircuitFourier` with the unconditional Lemma 3.1 proved in
`CslibFrontier.Foundations.Data.Code.PuncturedBallFourier` (via the Kirshner–Samorodnitsky moment
and tail bounds in `CslibFrontier.Foundations.BooleanAnalysis.KirshnerSamorodnitsky`):

* `Cslib.Code.exists_parityCheckCode_sharp_of_fourierBounds` and
  `Cslib.Code.exists_parityCheckCode_sharp`: for every `0 < ε < 1 / 2` and `0 < ζ < 1`, explicit
  `K` and `N` such that for all `n ≥ N` and `K log₂ n ≤ d ≤ (1 / 2 - ε) n`, some binary linear
  code `C = parityCheckCode H` has minimum distance at least `d` and
  `((1 - ζ) / 4) (n log 2 - log V) 2 ^ n ≤ |C| V`, where `V = ∑_{1 ≤ i < d} C(n, i)`.
* `Cslib.Code.exists_parityCheckCode`: the abstract existence theorem, with `c > 0`, `K`, and `N`
  giving `c n 2 ^ n ≤ |C| ∑_{1 ≤ i < d} C(n, i)` uniformly on `K log₂ n ≤ d ≤ (1 / 2 - ε) n`.
* `Cslib.Code.exists_linearIndep_kernel_sharp`: [Saglam2027, Remark 3.2] — for `0 < ε < 1 / 2`,
  `0 < ζ < 1`, and failure tolerance `η > 0`, the same redundancy `m` makes `B_d ∩ ker M` linearly
  independent over `𝔽₂` for all but at most an `η`-fraction of `m × n` binary matrices `M`.

## Main results

* `Cslib.Code.exists_parityCheckCode_sharp_of_fourierBounds`: sharp-constant Section 3.3 theorem
  from Lemma 3.1.
* `Cslib.Code.exists_parityCheckCode_sharp`: unconditional sharp-constant theorem
  [Saglam2027, Section 3.3].
* `Cslib.Code.exists_parityCheckCode`: unconditional abstract existence theorem
  [Saglam2027, abstract].
* `Cslib.Code.exists_linearIndep_kernel_sharp`: unconditional `1 - o(1)` linear independence of
  the kernel intersection `B_d ∩ ker M` [Saglam2027, Remark 3.2].

## References

* [M. Saglam, *Linear codes exceeding the Gilbert–Varshamov bound*][Saglam2027], STOC 2027
  submission 1516, abstract, Section 3.3, and Remark 3.2.
-/

public section

namespace Cslib.Code

open Finset Matrix Real

/-- `u log (e / u) ≤ 2 √u` for `u > 0`. -/
private theorem mul_log_exp_one_div_le {u : ℝ} (hu : 0 < u) : u * log (exp 1 / u) ≤ 2 * √u := by
  have hl := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (sqrt_pos.2 hu)) hu.le
  rw [log_sqrt hu.le] at hl
  rw [log_div (exp_pos 1).ne' hu.ne', log_exp]
  have hsq : u * (√u)⁻¹ = √u := by rw [← div_eq_mul_inv, div_sqrt]
  nlinarith

/-- The moment term: `(V / τ) s τ ^ 3 M ≤ s C / n` when `τ ≤ n` and `M ≤ C / (V n ^ 3)`. -/
private theorem moment_term_le {V τ M C n s : ℝ} (hV : 0 < V) (hτ : 0 < τ) (hτn : τ ≤ n)
    (hM0 : 0 ≤ M) (hM : M ≤ C / (V * n ^ 3)) (hs : 0 ≤ s) :
    V / τ * (s * τ ^ 3 * M) ≤ s * (C / n) := by
  have hn : 0 < n := hτ.trans_le hτn
  calc V / τ * (s * τ ^ 3 * M) = s * (V * τ ^ 2 * M) := by field_simp
    _ ≤ s * (V * n ^ 2 * (C / (V * n ^ 3))) := by gcongr
    _ = s * (C / n) := by field_simp

/-- Tail product bound: `(V / τ) (e ^ τ p) ≤ 1 / τ` when `p ≤ 2 ^ t` and `V e ^ τ 2 ^ t ≤ 1`. -/
private theorem tail_mul_le {V τ p t : ℝ} (hV : 0 ≤ V) (hτ : 0 < τ) (hp : p ≤ 2 ^ t)
    (hX : V * exp τ * (2 : ℝ) ^ t ≤ 1) : V / τ * (exp τ * p) ≤ 1 / τ :=
  calc V / τ * (exp τ * p) ≤ V / τ * (exp τ * (2 : ℝ) ^ t) := by gcongr
    _ = V * exp τ * (2 : ℝ) ^ t / τ := by ring
    _ ≤ 1 / τ := by gcongr

/-- Entropy gap `0 < log 2 - binEntropy (1 / 2 - ε)` for `0 < ε`. -/
private theorem sub_binEntropy_pos {ε : ℝ} (hε : 0 < ε) : 0 < log 2 - binEntropy (1 / 2 - ε) :=
  sub_pos.2 (binEntropy_lt_log_two.2 (by linarith))

/-- Volume and rate bounds on `V = ∑_{1 ≤ i < d} C(n, i)` for `2 ≤ d ≤ (1 / 2 - ε) n`. -/
private theorem ball_vol_entropy_bounds {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {n d : ℕ}
    (hd : 2 ≤ d) (hdn : (d : ℝ) ≤ (1 / 2 - ε) * n) :
    let V : ℝ := ∑ i ∈ Ico 1 d, (n.choose i : ℝ)
    (n : ℝ) ≤ V ∧ V ≤ exp (n * binEntropy (1 / 2 - ε)) ∧
      (log 2 - binEntropy (1 / 2 - ε)) * n ≤ n * log 2 - log V := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : d ≠ 0)
  have hnV : (n : ℝ) ≤ ∑ i ∈ Ico 1 (w + 1), (n.choose i : ℝ) := by
    have hle := single_le_sum (f := fun i => (n.choose i : ℝ)) (fun _ _ => by positivity)
      (mem_Ico.2 ⟨le_rfl, show 1 < w + 1 by omega⟩)
    simpa only [Nat.choose_one_right] using hle
  have hVexp : ∑ i ∈ Ico 1 (w + 1), (n.choose i : ℝ) ≤ exp (n * binEntropy (1 / 2 - ε)) :=
    (sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.2 (mem_Ico.1 hi).2)
      fun _ _ _ => by positivity).trans
      (sum_choose_le_exp_mul_binEntropy (by linarith) (by linarith) (by push_cast at hdn; linarith))
  have hnpos : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ (w + 1 : ℕ) := by exact_mod_cast hd
    nlinarith
  have hVpos : (0 : ℝ) < ∑ i ∈ Ico 1 (w + 1), (n.choose i : ℝ) := hnpos.trans_le hnV
  exact ⟨hnV, hVexp, by real_log [hVexp]⟩

/-- The tail exponent: with `R = n log 2 - log V ≥ δ n`, `0 < ζ < 1`, `τ < (1 - ζ) R`, and
`w ≥ K log₂ n` for `K ≥ 16 / (ζ δ) ^ 2`,
`V e ^ τ 2 ^ (-n + 2 n (log₂ n / w) log₂ (e w / log₂ n)) ≤ 1`. -/
private theorem tail_term_le {n w V τ δ ζ K : ℝ} (hV : 0 < V) (hn : 0 < n) (hδ : 0 < δ)
    (hζ0 : 0 < ζ) (hR : δ * n ≤ n * log 2 - log V) (hτ : τ < (1 - ζ) * (n * log 2 - log V))
    (hlg : 0 < logb 2 n) (hw : K * logb 2 n ≤ w) (hK : 16 / (ζ * δ) ^ 2 ≤ K) :
    V * exp τ * (2 : ℝ) ^ (-n + 2 * n * (logb 2 n / w) * logb 2 (exp 1 * w / logb 2 n)) ≤ 1 := by
  have hw0 : 0 < w := lt_of_lt_of_le (mul_pos (lt_of_lt_of_le (by positivity) hK) hlg) hw
  set u := logb 2 n / w with hu
  have huK : u ≤ (ζ * δ) ^ 2 / 16 := by
    rw [hu, div_le_div_iff₀ hw0 (by norm_num)]
    nlinarith [(div_le_iff₀ (sq_pos_of_pos (mul_pos hζ0 hδ))).1 hK,
      mul_le_mul_of_nonneg_right hw (sq_nonneg (ζ * δ))]
  have hsq : √u ≤ ζ * δ / 4 := by real_log [huK]
  have hn1 : 1 < n := (log_pos_iff hn.le).1 ((div_pos_iff_of_pos_right (log_pos one_lt_two)).1 hlg)
  rw [two_rpow_tail_eq hn1 hw0, ← hu]
  have h2nu : 2 * n * (u * log (exp 1 / u)) ≤ ζ * (n * log 2 - log V) :=
    by nlinarith [mul_log_exp_one_div_le (by positivity : 0 < u),
      mul_le_mul_of_nonneg_left hR hζ0.le]
  real_log [h2nu, hτ]

/-- Some power of two puts `τ = V / 2 ^ m` in `[(1 - ζ) R / 2, (1 - ζ) R)` when
`0 < (1 - ζ) R ≤ V`. -/
private theorem exists_div_pow_mem {V R ζ : ℝ} (hζ1 : ζ < 1) (hR : 0 < R)
    (hRV : (1 - ζ) * R ≤ V) :
    ∃ m : ℕ, (1 - ζ) * R / 2 ≤ V / 2 ^ m ∧ V / 2 ^ m < (1 - ζ) * R ∧
      2 ^ (m + 1) ≤ 4 * V / ((1 - ζ) * R) := by
  have h1ζR : 0 < (1 - ζ) * R := mul_pos (sub_pos.2 hζ1) hR
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near (x := 2 * V / ((1 - ζ) * R)) (y := (2 : ℝ))
    ((le_div_iff₀ h1ζR).2 (by linarith)) one_lt_two
  refine ⟨m, (le_div_iff₀ (by positivity)).2 (by linarith [(le_div_iff₀ h1ζR).1 hm1]),
    (div_lt_iff₀ (by positivity)).2 (by rw [pow_succ] at hm2; linarith [(div_lt_iff₀ h1ζR).1 hm2]),
    ?_⟩
  rw [pow_succ, show 4 * V / ((1 - ζ) * R) = 2 * V / ((1 - ζ) * R) * 2 by ring]
  gcongr

/-- The hypothesis of `exists_le_minDist_parityCheckCode_of_moment_tail` from the moment bound
`𝔼|μ̂|³ ≤ C / (V n ^ 3)` and a tail bound `Pr[μ̂ > 1 / τ] ≤ 2 ^ t` with `V e ^ τ 2 ^ t ≤ 1`,
when `2 < τ < n` and `C < n`. -/
private theorem moment_tail_lt_one {n : ℕ} (B : Finset (Fin n → ZMod 2)) {C τ t : ℝ}
    (hV : (0 : ℝ) < #B) (hτ : 2 < τ) (hτn : τ < n) (hCn : C < n)
    (hM : (∑ y, |charSum B y / #B| ^ 3) / 2 ^ n ≤ C / (#B * n ^ 3))
    (hT : (#{y | 1 / τ < charSum B y / #B} : ℝ) / 2 ^ n ≤ 2 ^ t)
    (hX : #B * exp τ * (2 : ℝ) ^ t ≤ 1) :
    (#B : ℝ) / τ * ((sinh 1 - 1) * τ ^ 3 * ((∑ y, |charSum B y / #B| ^ 3) / 2 ^ n) +
      exp τ / 2 * ((#{y | 1 / τ < charSum B y / #B} : ℝ) / 2 ^ n)) < 1 := by
  have hs0 : 0 ≤ sinh 1 - 1 := sub_nonneg.2 ((self_le_sinh_iff (x := 1)).2 zero_le_one)
  have hs1 : sinh 1 - 1 < 1 / 2 := by
    rw [sinh_eq]
    linarith [exp_pos (-1), exp_one_lt_d9]
  have hA := moment_term_le hV (by linarith) hτn.le (by positivity) hM hs0
  have hB := tail_mul_le hV.le (by linarith) hT hX
  have hCn' : C / n < 1 := (div_lt_one (by linarith)).2 hCn
  have h2τ : (1 / τ) / 2 < 1 / 4 := by
    rw [div_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [mul_add, show (#B : ℝ) / τ * (exp τ / 2 * ((#{y | 1 / τ < charSum B y / #B} : ℝ) / 2 ^ n)) =
    (#B : ℝ) / τ * (exp τ * ((#{y | 1 / τ < charSum B y / #B} : ℝ) / 2 ^ n)) / 2 by ring]
  nlinarith [mul_le_mul_of_nonneg_left hCn'.le hs0]

/-- The sharp code-size bound: `2 ^ (n - (m + 1)) ≥ ((1 - ζ) / 4) R 2 ^ n / V` when
`2 ^ (m + 1) ≤ 4 V / ((1 - ζ) R)` and `4 < (1 - ζ) R`. -/
private theorem le_card_mul_sharp {n m N : ℕ} {V R ζ : ℝ} (hV2n : V ≤ 2 ^ n)
    (hR4 : 4 < (1 - ζ) * R) (hτ1 : (1 - ζ) * R / 2 ≤ V / 2 ^ m)
    (hm : (2 : ℝ) ^ (m + 1) ≤ 4 * V / ((1 - ζ) * R)) (hN : 2 ^ (n - (m + 1)) ≤ N) :
    (1 - ζ) / 4 * R * 2 ^ n ≤ N * V := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hmn : (2 : ℝ) ^ (m + 1) < 2 ^ n :=
    hm.trans_lt ((div_lt_iff₀ (by linarith)).2 (by nlinarith))
  have hcard : (2 : ℝ) ^ n / 2 ^ (m + 1) ≤ N := by
    rw [div_eq_mul_inv,
      ← pow_sub₀ (2 : ℝ) two_ne_zero ((pow_lt_pow_iff_right₀ one_lt_two).1 hmn).le]
    exact_mod_cast hN
  have hV : 0 ≤ V :=
    ((div_pos_iff_of_pos_right (by positivity)).1 (lt_of_lt_of_le (by positivity) hτ1)).le
  calc (1 - ζ) / 4 * R * 2 ^ n ≤ 2 ^ n * (V / 2 ^ m) / 2 := by nlinarith
    _ = 2 ^ n / 2 ^ (m + 1) * V := by rw [pow_succ]; field_simp
    _ ≤ N * V := by gcongr

/-- Shared asymptotic parameter selection for [Saglam2027, Section 3.3 and Remark 3.2]: from
Lemma 3.1 bounds `PuncturedBallFourierBounds n w C`, choose `m : ℕ` so that `τ = |B| / 2 ^ m`
achieves the sharp code-size bound `2 ^ (n - (m + 1)) |B| ≥ ((1 - ζ) / 4) (n log 2 - log |B|) 2 ^ n`
together with the third-moment and upper-tail bounds on `B = {x ≠ 0 | |x| < d}`. -/
private theorem exists_sharp_m_of_fourierBounds {ε ζ : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) {C K₀ : ℝ} {N₀ : ℕ}
    (h31 : ∀ n ≥ N₀, ∀ w : ℕ, K₀ * logb 2 n ≤ w → (w : ℝ) ≤ (1 / 2 - ε) * n →
      PuncturedBallFourierBounds n w C) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, K * logb 2 n ≤ d → (d : ℝ) ≤ (1 / 2 - ε) * n →
      ∃ m : ℕ, ∃ t : ℝ,
        let B : Finset (Fin n → ZMod 2) := {x | x ≠ 0 ∧ hammingNorm x < d}
        let R : ℝ := n * log 2 - log #B
        let τ : ℝ := #B / 2 ^ m
        (#B : ℝ) = ∑ i ∈ Ico 1 d, (n.choose i : ℝ) ∧
        0 < (#B : ℝ) ∧
        (1 - ζ) * (log 2 - binEntropy (1 / 2 - ε)) * n / 2 ≤ τ ∧
        2 < τ ∧ τ < n ∧
        (1 - ζ) / 4 * R * 2 ^ n ≤ 2 ^ (n - (m + 1)) * (#B : ℝ) ∧
        (∑ y, |charSum B y / #B| ^ 3) / 2 ^ n ≤ C / (#B * n ^ 3) ∧
        (#{y | 1 / τ < charSum B y / #B} : ℝ) / 2 ^ n ≤ 2 ^ t ∧
        #B * exp τ * (2 : ℝ) ^ t ≤ 1 := by
  set δ : ℝ := log 2 - binEntropy (1 / 2 - ε)
  have hδ : 0 < δ := sub_binEntropy_pos hε
  have h1ζ : 0 < 1 - ζ := sub_pos.2 hζ1
  set K₁ : ℝ := max K₀ (max (16 / (ζ * δ) ^ 2) 1)
  have hK₀ : K₀ ≤ K₁ := le_max_left _ _
  have h16 : 16 / (ζ * δ) ^ 2 ≤ K₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hK₁ : 1 ≤ K₁ := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨2 * K₁, max N₀ (max 2 (⌈4 / ((1 - ζ) * δ)⌉₊ + 1)), fun n hn d hKd hdn => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left (le_of_max_le_right hn)
  have h4lt : 4 < (1 - ζ) * (δ * n) := by
    have := (div_lt_iff₀ (mul_pos h1ζ hδ)).1
      (Nat.lt_of_ceil_lt (le_of_max_le_right (le_of_max_le_right hn)))
    linarith
  have hlg : 1 ≤ logb 2 n := (le_logb_iff_rpow_le one_lt_two (by linarith)).2 (by rwa [rpow_one])
  have hd2 : 2 ≤ d := by exact_mod_cast (by nlinarith : (2 : ℝ) ≤ d)
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : d ≠ 0)
  have hw : K₁ * logb 2 n ≤ w := by push_cast at hKd; nlinarith
  have hwα : (w : ℝ) ≤ (1 / 2 - ε) * n := by push_cast at hdn; linarith
  set B : Finset (Fin n → ZMod 2) := {x | x ≠ 0 ∧ hammingNorm x < w + 1}
  have hVsum : (#B : ℝ) = ∑ i ∈ Ico 1 (w + 1), (n.choose i : ℝ) := by
    simpa only [Nat.cast_sum] using congrArg (Nat.cast (R := ℝ))
      (card_filter_ne_zero_hammingNorm_lt (n := n) (w + 1))
  obtain ⟨hnV, hVexp, hR⟩ := ball_vol_entropy_bounds hε hε2 hd2 hdn
  rw [← hVsum] at hnV hVexp hR
  have hVpos : (0 : ℝ) < #B := (by linarith : (0 : ℝ) < n).trans_le hnV
  have hV2n : (#B : ℝ) ≤ 2 ^ n := by real_log [hVexp, binEntropy_le_log_two (p := 1 / 2 - ε)]
  set R : ℝ := n * log 2 - log #B
  have hRn : R < n := by dsimp only [R]; real_log [log_two_lt_d9, hnV]
  have hRpos : 0 < R := (mul_pos hδ (by linarith)).trans_le hR
  have h1ζR4 : 4 < (1 - ζ) * R := h4lt.trans_le (mul_le_mul_of_nonneg_left hR h1ζ.le)
  have hRV : (1 - ζ) * R ≤ #B := by nlinarith
  obtain ⟨m, hτ1, hτ2, hm⟩ := exists_div_pow_mem hζ1 hRpos hRV
  set τ : ℝ := #B / 2 ^ m
  have hτ2lt : 2 < τ := by linarith
  have hτn : τ < n := by nlinarith
  have hX := tail_term_le (w := w) (K := K₁) hVpos (by linarith) hδ hζ0 hR hτ2 (by linarith) hw h16
  have hPQ : (#{y | 1 / τ < charSum B y / #B} : ℝ) / 2 ^ n ≤
      (#{y | 1 / (n : ℝ) < |charSum B y / #B|} : ℝ) / 2 ^ n :=
    div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun y hy => by
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact (one_div_lt_one_div_of_lt (by linarith) hτn).trans (hy.trans_le (le_abs_self _))))
      (by positivity)
  obtain ⟨hM, hT⟩ := h31 n (le_of_max_le_left hn) w
    ((mul_le_mul_of_nonneg_right hK₀ (by linarith)).trans hw) hwα
  exact ⟨m, -(n : ℝ) + 2 * n * (logb 2 n / w) * logb 2 (exp 1 * w / logb 2 n),
    hVsum, hVpos, by nlinarith, hτ2lt, hτn,
    by exact_mod_cast le_card_mul_sharp (N := 2 ^ (n - (m + 1))) hV2n h1ζR4 hτ1 hm le_rfl,
    hM, hPQ.trans hT, hX⟩

/-- **Saglam's sharp-constant theorem from Lemma 3.1** [Saglam2027, Section 3.3]: for every
`0 < ε < 1 / 2` and `0 < ζ < 1`, if `PuncturedBallFourierBounds n w C` holds for all `n ≥ N₀` and
`K₀ log₂ n ≤ w ≤ (1 / 2 - ε) n`, then there are `K` and `N` such that for all `n ≥ N` and
`K log₂ n ≤ d ≤ (1 / 2 - ε) n`, some binary parity-check matrix `H` defines a linear code of
minimum distance at least `d` with
`((1 - ζ) / 4) (n log 2 - log V) 2 ^ n ≤ |C| V`, where `V = ∑_{1 ≤ i < d} C(n, i)`. -/
theorem exists_parityCheckCode_sharp_of_fourierBounds {ε ζ : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (h31 : ∃ C K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ w : ℕ, K * logb 2 n ≤ w →
      (w : ℝ) ≤ (1 / 2 - ε) * n → PuncturedBallFourierBounds n w C) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, K * logb 2 n ≤ d → (d : ℝ) ≤ (1 / 2 - ε) * n →
      ∃ m : ℕ, ∃ H : Matrix (Fin m) (Fin n) (ZMod 2),
        (d : ℕ∞) ≤ minDist (parityCheckCode H : Set (Fin n → ZMod 2)) ∧
          (1 - ζ) / 4 * (n * log 2 - log (∑ i ∈ Ico 1 d, (n.choose i : ℝ))) * 2 ^ n ≤
            Nat.card (parityCheckCode H) * ∑ i ∈ Ico 1 d, (n.choose i : ℝ) := by
  obtain ⟨C, K₀, N₀, h31⟩ := h31
  obtain ⟨K, N, hsetup⟩ := exists_sharp_m_of_fourierBounds hε hε2 hζ0 hζ1 h31
  refine ⟨K, max N (⌈C⌉₊ + 1), fun n hn d hKd hdn => ?_⟩
  obtain ⟨m, t, hVsum, hVpos, -, hτ2, hτn, hcode, hM, hT, hX⟩ :=
    hsetup n (le_of_max_le_left hn) d hKd hdn
  obtain ⟨H, hHd, hHcard⟩ := exists_le_minDist_parityCheckCode_of_moment_tail (ι := Fin n) d m (by
    simpa only [Fintype.card_fin] using
      moment_tail_lt_one _ hVpos hτ2 hτn (Nat.lt_of_ceil_lt (le_of_max_le_right hn)) hM hT hX)
  exact ⟨m + 1, H, by exact_mod_cast hHd, hVsum ▸ hcode.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (by simpa only [Fintype.card_fin] using hHcard :
      2 ^ (n - (m + 1)) ≤ Nat.card (parityCheckCode H))) hVpos.le)⟩

/-- **Saglam's sharp-constant theorem** [Saglam2027, Section 3.3] (unconditional): for every
`0 < ε < 1 / 2` and `0 < ζ < 1`, there are `K` and `N` such that for all `n ≥ N` and
`K log₂ n ≤ d ≤ (1 / 2 - ε) n`, some binary parity-check matrix `H` defines a linear code of
length `n` and minimum distance at least `d` with
`((1 - ζ) / 4) (n log 2 - log V) 2 ^ n ≤ |C| V`, where `V = ∑_{1 ≤ i < d} C(n, i)`.
As `ζ → 0`, this yields Saglam's leading constant `lim inf 4 V |C| / (2 ^ n log (2 ^ n / V)) ≥ 1`.
-/
theorem exists_parityCheckCode_sharp {ε ζ : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, K * logb 2 n ≤ d → (d : ℝ) ≤ (1 / 2 - ε) * n →
      ∃ m : ℕ, ∃ H : Matrix (Fin m) (Fin n) (ZMod 2),
        (d : ℕ∞) ≤ minDist (parityCheckCode H : Set (Fin n → ZMod 2)) ∧
          (1 - ζ) / 4 * (n * log 2 - log (∑ i ∈ Ico 1 d, (n.choose i : ℝ))) * 2 ^ n ≤
            Nat.card (parityCheckCode H) * ∑ i ∈ Ico 1 d, (n.choose i : ℝ) := by
  obtain ⟨K, N, h⟩ := exists_puncturedBallFourierBounds hε
  exact exists_parityCheckCode_sharp_of_fourierBounds hε hε2 hζ0 hζ1 ⟨2, K, N, h⟩

/-- **Saglam's theorem: binary linear codes exceeding the Gilbert–Varshamov bound**
[Saglam2027, abstract] (unconditional): for every `0 < ε < 1 / 2`, there are `c > 0`, `K`, and `N`
such that for all `n ≥ N` and `K log₂ n ≤ d ≤ (1 / 2 - ε) n`, some binary parity-check matrix `H`
defines a linear code of length `n` and minimum distance at least `d` with
`c n 2 ^ n ≤ |C| ∑_{1 ≤ i < d} C(n, i)`. -/
theorem exists_parityCheckCode {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ c > 0, ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, K * logb 2 n ≤ d → (d : ℝ) ≤ (1 / 2 - ε) * n →
      ∃ m : ℕ, ∃ H : Matrix (Fin m) (Fin n) (ZMod 2),
        (d : ℕ∞) ≤ minDist (parityCheckCode H : Set (Fin n → ZMod 2)) ∧
          c * n * 2 ^ n ≤ Nat.card (parityCheckCode H) * ∑ i ∈ Ico 1 d, (n.choose i : ℝ) := by
  set δ : ℝ := log 2 - binEntropy (1 / 2 - ε)
  have hδ : 0 < δ := sub_binEntropy_pos hε
  obtain ⟨K, N, hsharp⟩ := exists_parityCheckCode_sharp hε hε2 (ζ := 1 / 2)
    (by norm_num) (by norm_num)
  refine ⟨δ / 8, by positivity, max K 2, max N 2, fun n hn d hKd hdn => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hlg : 1 ≤ logb 2 n := (le_logb_iff_rpow_le one_lt_two (by linarith)).2 (by rwa [rpow_one])
  obtain ⟨m, H, hHd, hcard⟩ := hsharp n (le_of_max_le_left hn) d
    ((mul_le_mul_of_nonneg_right (le_max_left K 2) (by linarith)).trans hKd) hdn
  have hd2 : 2 ≤ d := by exact_mod_cast (by nlinarith [le_max_right K 2] : (2 : ℝ) ≤ d)
  obtain ⟨-, -, hR⟩ := ball_vol_entropy_bounds hε hε2 hd2 hdn
  exact ⟨m, H, hHd, (show δ / 8 * n * 2 ^ n = (1 - 1 / 2) / 4 * (δ * n) * 2 ^ n by ring).trans_le
    ((by gcongr : (1 - 1 / 2) / 4 * (δ * n) * 2 ^ n ≤
      (1 - 1 / 2) / 4 * (n * log 2 - log (∑ i ∈ Ico 1 d, (n.choose i : ℝ))) * 2 ^ n).trans hcard)⟩

open Classical in
/-- **Linear independence of `B_d ∩ ker M` with probability `1 - o(1)`**
[Saglam2027, Remark 3.2] (unconditional): for every `0 < ε < 1 / 2`, `0 < ζ < 1`, and failure
tolerance `η > 0`, there are `K` and `N` such that for all `n ≥ N` and
`K log₂ n ≤ d ≤ (1 / 2 - ε) n`, some redundancy `m : ℕ` achieves both the sharp code-size bound
`((1 - ζ) / 4) (n log 2 - log V) 2 ^ n ≤ 2 ^ (n - (m + 1)) V` and linear independence of
`B_d ∩ ker M` over `𝔽₂` for all but at most an `η`-fraction of matrices
`M : Matrix (Fin m) (Fin n) (ZMod 2)`. -/
theorem exists_linearIndep_kernel_sharp {ε ζ η : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hη : 0 < η) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, K * logb 2 n ≤ d → (d : ℝ) ≤ (1 / 2 - ε) * n →
      ∃ m : ℕ,
        (1 - ζ) / 4 * (n * log 2 - log (∑ i ∈ Ico 1 d, (n.choose i : ℝ))) * 2 ^ n ≤
          2 ^ (n - (m + 1)) * ∑ i ∈ Ico 1 d, (n.choose i : ℝ) ∧
        let B : Finset (Fin n → ZMod 2) := {x | x ≠ 0 ∧ hammingNorm x < d}
        (#{M : Matrix (Fin m) (Fin n) (ZMod 2) |
            ¬ LinearIndepOn (ZMod 2) id
              (({x ∈ B | M *ᵥ x = 0} : Finset (Fin n → ZMod 2)) : Set (Fin n → ZMod 2))} : ℝ) /
          2 ^ (m * n) ≤ η := by
  obtain ⟨K₀, N₀, h31⟩ := exists_puncturedBallFourierBounds hε
  obtain ⟨K, N, hsetup⟩ := exists_sharp_m_of_fourierBounds hε hε2 hζ0 hζ1 h31
  set δ : ℝ := log 2 - binEntropy (1 / 2 - ε)
  have hδ : 0 < δ := sub_binEntropy_pos hε
  have h1ζ : 0 < 1 - ζ := sub_pos.2 hζ1
  have he52 : 0 ≤ exp 1 - 5 / 2 := by linarith [exp_one_gt_d9]
  set Bconst : ℝ := (exp 1 - 5 / 2) * 2 + 2 / ((1 - ζ) * δ)
  refine ⟨K, max N (⌈Bconst / η⌉₊ + 1), fun n hn d hKd hdn => ?_⟩
  obtain ⟨m, t, hVsum, hVpos, hτlo, hτ2, hτn, hcode, hM, hT, hX⟩ :=
    hsetup n (le_of_max_le_left hn) d hKd hdn
  set B : Finset (Fin n → ZMod 2) := {x | x ≠ 0 ∧ hammingNorm x < d}
  set τ : ℝ := #B / 2 ^ m
  have hτpos : 0 < τ := zero_lt_two.trans hτ2
  have hnpos : (0 : ℝ) < n := hτpos.trans hτn
  refine ⟨m, by rwa [← hVsum], ?_⟩
  have hbound := card_filter_not_linearIndepOn_div_le_moment_add_tail (ι := Fin n) d m
    (card_pos.1 (by exact_mod_cast hVpos))
  simp only [Fintype.card_fin] at hbound
  refine hbound.trans (le_trans ?_ ((div_le_iff₀ hnpos).2 <|
    ((div_lt_iff₀ hη).1 (Nat.lt_of_ceil_lt (le_of_max_le_right hn))).le.trans_eq (mul_comm _ _)))
  have hA := moment_term_le hVpos hτpos hτn.le (by positivity) hM he52
  have hBterm := tail_mul_le hVpos.le hτpos hT hX
  have hinvτ : 1 / τ ≤ 2 / ((1 - ζ) * δ) / n := by
    rwa [div_div, one_div_le hτpos (by positivity), one_div_div]
  rw [mul_add]
  dsimp only [B, τ] at hA hBterm hinvτ
  linarith only [hA, hBterm, hinvτ,
    show (exp 1 - 5 / 2) * (2 / n) + 2 / ((1 - ζ) * δ) / n = Bconst / n by
      dsimp only [Bconst]
      ring]

/-! ### Checked nonvacuous clients -/

/-- Nonvacuous client of the unconditional abstract existence theorem at `ε = 1 / 4`. -/
private example :
    ∃ c > 0, ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, K * logb 2 n ≤ d → (d : ℝ) ≤ (1 / 4 : ℝ) * n →
      ∃ m : ℕ, ∃ H : Matrix (Fin m) (Fin n) (ZMod 2),
        (d : ℕ∞) ≤ minDist (parityCheckCode H : Set (Fin n → ZMod 2)) ∧
          c * n * 2 ^ n ≤ Nat.card (parityCheckCode H) * ∑ i ∈ Ico 1 d, (n.choose i : ℝ) := by
  simpa only [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num] using
    exists_parityCheckCode (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)

open Classical in
/-- Nonvacuous client of Remark 3.2 at `ε = 1 / 4`, `ζ = 1 / 10`, and `η = 1 / 100`. -/
private example :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, K * logb 2 n ≤ d → (d : ℝ) ≤ (1 / 4 : ℝ) * n →
      ∃ m : ℕ,
        (9 / 40 : ℝ) * (n * log 2 - log (∑ i ∈ Ico 1 d, (n.choose i : ℝ))) * 2 ^ n ≤
          2 ^ (n - (m + 1)) * ∑ i ∈ Ico 1 d, (n.choose i : ℝ) ∧
        let B : Finset (Fin n → ZMod 2) := {x | x ≠ 0 ∧ hammingNorm x < d}
        (#{M : Matrix (Fin m) (Fin n) (ZMod 2) |
            ¬ LinearIndepOn (ZMod 2) id
              (({x ∈ B | M *ᵥ x = 0} : Finset (Fin n → ZMod 2)) : Set (Fin n → ZMod 2))} : ℝ) /
          2 ^ (m * n) ≤ 1 / 100 := by
  simpa only [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num,
    show (1 - (1 / 10 : ℝ)) / 4 = 9 / 40 by norm_num] using
    exists_linearIndep_kernel_sharp (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 100)

end Cslib.Code
