/-
Copyright (c) 2026 Sam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PlantedClique.CommonNeighborPolyTime
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Positivity

/-!
# Common-neighbor recovery above every fixed square-root threshold

The seed size depends only on the fixed positive constant in `k ≥ c √n`. Geometric shrinkage
of the common neighborhood then puts its retained clique in the base solver's recovery regime.
The exceptional probabilities vanish: the neighborhood-size tail is exponentially small in
`n`, the recovery and outside-degree tails are exponentially small in `k`, and the first-moment
bound for an outside clique of size `⌊k / 4⌋` tends to zero.

`exists_commonNeighborRecover_ppt_tendsto_failure` supplies one explicitly specified native
program for each fixed `c > 0`. The same program works for every target schedule eventually
above `c √n` and every prior on hidden sets of those sizes. The high-probability claim concerns
exact recovery of the hidden set. All graph construction, seed enumeration, reduced solving,
lifting and verification are charged by the native certificate.

This completes the constant-reduction mechanism of Section 2.3 of
[AlonKrivelevichSudakov1998] using the verified integer matrix-power algorithm as its base.
The literal raw-adjacency second-eigenvector specification and its mathematical correctness
are treated separately in `Eigenvector` and `EigenvectorFinal`.
-/

public section

namespace Cslib.Algorithms.PlantedClique

open Filter Real Cslib.ForMathlib.Real
open scoped Topology

private theorem commonNeighbor_size_promise {n k s : ℕ} {c : ℝ}
    (hc : 0 < c) (hsize : c * sqrt n ≤ k)
    (hs : 16 * (1024 : ℝ) ^ 2 * ((2 : ℝ) ^ s)⁻¹ ≤ c ^ 2)
    (hks : 2 * s ≤ k) (hk : 8 * 1024 ^ 2 ≤ k) :
    1024 * sqrt ((k : ℝ) + 2 * n * ((2 : ℝ) ^ s)⁻¹) ≤ (k - s : ℕ) := by
  have hsq := mul_self_le_mul_self (by positivity) hsize
  simp only [← sq, mul_pow, sq_sqrt (Nat.cast_nonneg n)] at hsq
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, sq_sqrt (by positivity), Nat.cast_sub (by omega : s ≤ k)]
  cast_nlinarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n), hks, hk]

private theorem tendsto_size_atTop {k : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hk : ∀ᶠ n : ℕ in atTop, c * sqrt n ≤ (k n : ℝ)) :
    Tendsto (fun n => (k n : ℝ)) atTop atTop :=
  tendsto_atTop_mono' _ hk
    ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)

private theorem eventually_sub_size {k : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hk : ∀ᶠ n : ℕ in atTop, c * sqrt n ≤ (k n : ℝ)) (s : ℕ) :
    ∀ᶠ n : ℕ in atTop, c / 2 * sqrt n ≤ (k n - s : ℕ) := by
  filter_upwards [hk, ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
    hc).eventually_ge_atTop (2 * s)] with n hn hlarge
  simp only [Function.comp_apply] at hlarge
  rw [Nat.cast_sub (by exact_mod_cast (by linarith : (s : ℝ) ≤ k n))]
  linarith

private theorem tendsto_nat_mul_exp_neg_div {k : ℕ → ℕ} {c a : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hk : ∀ᶠ n : ℕ in atTop, c * sqrt n ≤ (k n : ℝ)) :
    Tendsto (fun n : ℕ => (n : ℝ) * exp (-(k n : ℝ) / a)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n : ℕ => (n : ℝ) * exp (-(c / a * sqrt n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, rpow_one, ← sqrt_eq_rpow] using
      (tendsto_rpow_mul_exp_neg_mul_rpow 1 (div_pos hc ha) (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hsqrt
  filter_upwards [hk] with n hn
  gcongr
  rw [neg_div, neg_le_neg_iff, div_mul_eq_mul_div, div_le_div_iff_of_pos_right ha]
  exact hn

private theorem choose_mul_inv_pow_le_exp {n r : ℕ} (hn : 0 < n)
    (hlog : log n + 1 ≤ ((r : ℝ) - 1) / 2 * log 2) :
    (n.choose r : ℝ) * ((2 : ℝ) ^ r.choose 2)⁻¹ ≤ exp (-(r : ℝ)) := by
  calc (n.choose r : ℝ) * ((2 : ℝ) ^ r.choose 2)⁻¹
      ≤ (n : ℝ) ^ r * ((2 : ℝ) ^ r.choose 2)⁻¹ := by
        gcongr; exact_mod_cast Nat.choose_le_pow n r
    _ = exp ((r : ℝ) * log n - ((r : ℝ) * (r - 1) / 2) * log 2) := by
        rw [exp_sub, exp_natCast_mul, exp_log (by positivity), ← Nat.cast_choose_two,
          exp_natCast_mul, exp_log two_pos, div_eq_mul_inv]
    _ ≤ exp (-(r : ℝ)) :=
        exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg r)])

private theorem eventually_choose_log_bound {k : ℕ → ℕ} {c : ℝ}
    (hc : 0 < c) (hk : ∀ᶠ n : ℕ in atTop, c * sqrt n ≤ (k n : ℝ)) :
    ∀ᶠ n : ℕ in atTop, log n + 1 ≤ (((k n / 4 : ℕ) : ℝ) - 1) / 2 * log 2 := by
  filter_upwards [hk, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_mul_log_add_le_rpow (32 / c) (32 / c) (by norm_num : (0 : ℝ) < 1 / 2)),
    (tendsto_size_atTop hc hk).eventually_ge_atTop 16] with n hn hlogn hk16
  rw [← sqrt_eq_rpow] at hlogn
  have hlogn' : log n + 1 ≤ c / 32 * sqrt n := by
    have := mul_le_mul_of_nonneg_left hlogn (by positivity : (0 : ℝ) ≤ c / 32)
    have hmul : c / 32 * (32 / c * log n + 32 / c) = log n + 1 := by field_simp
    linarith
  have hfloor : k n < 4 * (k n / 4) + 4 := by omega
  have hr : (k n : ℝ) / 8 ≤ (k n / 4 : ℕ) - 1 := by cast_linarith [hfloor]
  nlinarith [mul_le_mul hr half_le_log_two (by norm_num) (by linarith)]

private theorem tendsto_choose_quarter_inv_pow {k : ℕ → ℕ} {c : ℝ}
    (hc : 0 < c) (hk : ∀ᶠ n : ℕ in atTop, c * sqrt n ≤ (k n : ℝ)) :
    Tendsto (fun n => (n.choose (k n / 4) : ℝ) * ((2 : ℝ) ^ (k n / 4).choose 2)⁻¹)
      atTop (𝓝 0) := by
  have hr : Tendsto (fun n => ((k n / 4 : ℕ) : ℝ)) atTop atTop :=
    tendsto_atTop_mono' _ (Eventually.of_forall fun n => by
      have : k n < 4 * (k n / 4) + 4 := by omega
      cast_linarith [this])
      (tendsto_atTop_add_const_right _ (-1)
        ((tendsto_size_atTop hc hk).atTop_div_const (by norm_num : (0 : ℝ) < 4)))
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
    (tendsto_exp_neg_atTop_nhds_zero.comp hr)
  filter_upwards [eventually_choose_log_bound hc hk, eventually_gt_atTop 0] with n hn hn0
  exact choose_mul_inv_pow_le_exp hn0 hn

private theorem tendsto_commonNeighbor_error {k : ℕ → ℕ} {c : ℝ}
    (hc : 0 < c) (hk : ∀ᶠ n : ℕ in atTop, c * sqrt n ≤ (k n : ℝ)) (s : ℕ) :
    Tendsto (fun n : ℕ =>
      (exp (-2 * n * (((2 : ℝ) ^ s)⁻¹) ^ 2) +
        (2 * exp (-((k n - s : ℕ) : ℝ)) + n * exp (-((k n - s : ℕ) : ℝ) / 32))) +
      (n * exp (-(k n : ℝ) / 32) +
        n.choose (k n / 4) * ((2 : ℝ) ^ (k n / 4).choose 2)⁻¹)) atTop (𝓝 0) := by
  have htail : Tendsto (fun n : ℕ => exp (-2 * n * (((2 : ℝ) ^ s)⁻¹) ^ 2)) atTop (𝓝 0) := by
    refine (tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
        (by positivity : 0 < 2 * (((2 : ℝ) ^ s)⁻¹) ^ 2))).congr fun n => ?_
    dsimp only [Function.comp_apply]
    congr 1
    ring
  have hks := eventually_sub_size hc hk s
  have hc2 : 0 < c / 2 := by positivity
  simpa only [Function.comp_def, mul_zero, zero_add] using
    (htail.add (((tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_size_atTop hc2 hks)).const_mul 2).add
      (tendsto_nat_mul_exp_neg_div hc2 (by norm_num) hks))).add
      ((tendsto_nat_mul_exp_neg_div hc (by norm_num) hk).add
        (tendsto_choose_quarter_inv_pow hc hk))

/-- For each fixed positive square-root coefficient, one fixed seed size puts every eventually
admissible target schedule in the common-neighbor recovery regime for all sufficiently large
dimensions. The seed size is chosen before the schedule and does not grow with the input. -/
theorem exists_commonNeighbor_seedSize {c : ℝ} (hc : 0 < c) :
    ∃ s : ℕ, ∀ k : ℕ → ℕ,
      (∀ᶠ n : ℕ in atTop, c * sqrt n ≤ (k n : ℝ)) →
      ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 6 ≤ k n - s ∧
        1024 * sqrt ((k n : ℝ) + 2 * n * ((2 : ℝ) ^ s)⁻¹) ≤ (k n - s : ℕ) := by
  obtain ⟨s, hs⟩ := (eventually_mul_pow_lt (16 * (1024 : ℝ) ^ 2) (2 : ℝ)⁻¹
    (by norm_num) (sq_pos_of_pos hc)).exists
  rw [inv_pow] at hs
  refine ⟨s, fun k hk => ?_⟩
  have hlarge := tendsto_size_atTop hc hk
  have hremaining := tendsto_size_atTop (half_pos hc) (eventually_sub_size hc hk s)
  filter_upwards [hk, eventually_ge_atTop 1, hlarge.eventually_ge_atTop (2 * (s : ℝ)),
    hlarge.eventually_ge_atTop (8 * (1024 : ℝ) ^ 2), hremaining.eventually_ge_atTop 6]
    with n hn hn1 hn2 hnC hn6
  exact ⟨hn1, by exact_mod_cast hn6,
    commonNeighbor_size_promise hc hn hs.le (by exact_mod_cast hn2) (by exact_mod_cast hnC)⟩

open Cslib.Probability Cslib.Probability.PlantedClique Turing.MultiTapeTM

/-- For every fixed `c > 0`, one fixed native polynomial-time program recovers the hidden
clique with probability tending to one whenever `k(n) ≥ c √n` eventually. The seed size is
chosen before the target schedule and before any priors. The priors may be arbitrary laws on
sets of the given cardinalities; the program receives only the dense graph and public target
size. This theorem proves both uniform native admissibility and vanishing actual failure. -/
theorem exists_commonNeighborRecover_ppt_tendsto_failure {c : ℝ} (hc : 0 < c) :
    ∃ s : ℕ,
      IsPPTOn encRecoveryInput (encList encUnary)
        (fun input => pure (commonNeighborRecover recoverInput s input)) ∧
      ∀ (k : ℕ → ℕ) (prior : ∀ n, PMF {S : Finset (Fin n) // S.card = k n}),
        (∀ᶠ n : ℕ in atTop, c * sqrt n ≤ (k n : ℝ)) →
        Tendsto (fun n => (searchProblem (prior n)).experiment
          (fun G => PMF.pure (vertexSet n
            (commonNeighborRecover recoverInput s (RecoveryInput.ofGraph G (k n))))) false)
          atTop (𝓝 0) := by
  obtain ⟨s, hs⟩ := exists_commonNeighbor_seedSize hc
  refine ⟨s,
    (computableInPolyTime_commonNeighborRecover s computableInPolyTime_recoverInput).isPPTOn,
    fun k prior hk => ?_⟩
  have hfail : Tendsto (fun n => commonNeighborFailureBound n (k n) s) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (tendsto_commonNeighbor_error hc hk s)
    rw [ENNReal.ofReal_zero] at h
    exact h.congr' <| (hs k hk).mono fun n hn => by
      simp only [commonNeighborFailureBound, ite_eq_left hn]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfail
    (fun _ => bot_le) (fun n => commonNeighborRecover_failure_le (prior n) s)

end Cslib.Algorithms.PlantedClique
