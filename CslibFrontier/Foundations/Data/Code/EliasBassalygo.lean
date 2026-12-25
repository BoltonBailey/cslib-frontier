/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Foundations.Data.Code.Linear
public import CslibFrontier.Foundations.Data.Code.ListDecoding.JohnsonBound
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Code.Johnson
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Elias–Bassalygo bound

Let `C` be a code of length `n` over an alphabet of `q` letters, and let
`V = ∑_{j ≤ e} (n choose j) (q - 1) ^ j` be the volume of a Hamming ball of radius `e`. Every
codeword lies in `V` balls of radius `e`, so on average a ball of radius `e` contains
`|C| V / q ^ n` codewords, and some ball contains at least that many
(`Cslib.Code.exists_card_mul_sum_choose_le_pow_mul`) [GuruswamiRudraSudan2019, Lemma 8.1.2]. If the
code has minimum distance at least `d` and `q e ≤ (q - 1) n`, the q-ary Johnson bound
(`Cslib.Code.card_filter_hammingDist_le_mul_le_of_mul_le`) bounds the number of codewords in that
ball, which gives the **Elias–Bassalygo bound** [Bassalygo1965], [GuruswamiRudraSudan2019,
Section 8.1] in finite form:
`|C| V ((q - 1) (n - e) ^ 2 + e ^ 2 - (q - 1) n (n - d)) ≤ q ^ n (q - 1) n d`
(`Cslib.Code.card_mul_sum_choose_mul_le`). Below the q-ary Johnson radius, that is when
`(q - 1) n (n - d) < (q - 1) (n - e) ^ 2 + e ^ 2`, this reads `|C| V ≤ q ^ n (q - 1) n d`
(`Cslib.Code.card_mul_sum_choose_le`): the Hamming bound `|C| V ≤ q ^ n` at a radius that may
exceed half the minimum distance, at the price of a polynomial factor.

Combining `Cslib.Code.card_mul_sum_choose_le` with the `q`-ary Johnson-radius bridge
`Cslib.Code.mul_le_sub_one_mul_and_lt_of_lt_johnsonRadius` and the single-term entropy lower bound
`Cslib.exp_mul_qaryEntropy_le_succ_mul_choose_mul_pow`
(`CslibFrontier.Foundations.Data.Nat.Choose.Entropy`) gives the finite rate upper bound
`rate C ≤ 1 - H_q(e / n) / log q + log_q((q - 1) n d (n + 1)) / n` for every `e / n < J_q(d / n)`
(`Cslib.Code.rate_le_of_lt_johnsonRadius`), and passing to the limit as `n → ∞` yields the
asymptotic **Elias–Bassalygo rate bound**
`rate (C s) ≤ 1 - H_q(J_q(δ)) / log q + ε` eventually along a filter
(`Cslib.Code.eventually_rate_le_one_sub_qaryEntropy_johnsonRadius`).

## Main results

* `Cslib.Code.exists_card_mul_sum_choose_le_pow_mul`: some Hamming ball contains its share of the
  codewords.
* `Cslib.Code.card_mul_sum_choose_mul_le`, `Cslib.Code.card_mul_sum_choose_le`: the
  Elias–Bassalygo bound in finite form.
* `Cslib.Code.rate_le_of_lt_johnsonRadius`: the finite Elias–Bassalygo rate upper bound for any
  radius strictly below the `q`-ary Johnson radius.
* `Cslib.Code.eventually_rate_le_one_sub_qaryEntropy_johnsonRadius`: the asymptotic
  Elias–Bassalygo rate upper bound as the block length tends to infinity.
* `Cslib.Code.eventually_rate_le_one_sub_qaryEntropy_half`: the asymptotic rate is at most
  `1 - H_q(δ / 2)`, [Roth2006], Theorem 4.9, derived here from the Elias–Bassalygo bound.

## References

* [L. A. Bassalygo, *New upper bounds for error-correcting codes*][Bassalygo1965]
  (locator unverified)
* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2019]
  (locator unverified for the rate bounds)
* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], §4.5, Theorem 4.9 (p. 107) and the
  comparison of the asymptotic bounds (p. 110).
-/

public section

namespace Cslib.Code

open Finset

section Finite

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] [Nonempty α]

/-- **Some Hamming ball contains its share of the code** [GuruswamiRudraSudan2019, Lemma 8.1.2]:
for a code `C` of length `n` over `q` letters and a radius `e`, some word `w` has at least
`|C| V / q ^ n` codewords within distance `e`, where `V = ∑_{j ≤ e} (n choose j) (q - 1) ^ j` is
the volume of a Hamming ball of radius `e`. -/
theorem exists_card_mul_sum_choose_le_pow_mul (C : Finset (ι → α)) (e : ℕ) :
    ∃ w : ι → α, #C * ∑ j ∈ range (e + 1), (Fintype.card ι).choose j * (Fintype.card α - 1) ^ j ≤
      Fintype.card α ^ Fintype.card ι * #{c ∈ C | hammingDist c w ≤ e} := by
  classical
  set V := ∑ j ∈ range (e + 1), (Fintype.card ι).choose j * (Fintype.card α - 1) ^ j
  have hball (x : ι → α) : #{y : ι → α | hammingDist x y ≤ e} = V := by
    rw [card_filter_hammingDist_le_eq_sum]
    exact sum_congr rfl fun j _ =>
      card_filter_hammingDist_eq_choose_mul_pow (β := fun _ => α) (fun _ => rfl) x j
  -- count the pairs `(w, c)` with `c ∈ C` within distance `e` of `w`
  have hcount : ∑ w : ι → α, #{c ∈ C | hammingDist c w ≤ e} = #C * V :=
    calc ∑ w : ι → α, #{c ∈ C | hammingDist c w ≤ e}
        = ∑ c ∈ C, #{w : ι → α | hammingDist c w ≤ e} := by
          simp only [card_filter]
          exact sum_comm
      _ = ∑ _c ∈ C, V := sum_congr rfl fun c _ => hball c
      _ = #C * V := by rw [sum_const, smul_eq_mul]
  refine (exists_le_of_sum_le univ_nonempty (?_ : ∑ _w : ι → α, #C * V ≤ _)).imp fun _ hw => hw.2
  rw [sum_const, card_univ, Fintype.card_fun, smul_eq_mul, ← mul_sum, hcount]

/-- **The Elias–Bassalygo bound**, finite form [Bassalygo1965], [GuruswamiRudraSudan2019,
Section 8.1]: a code `C` of length `n` and minimum distance at least `d` over `q` letters
satisfies `|C| V ((q - 1) (n - e) ^ 2 + e ^ 2 - (q - 1) n (n - d)) ≤ q ^ n (q - 1) n d` for every
radius `e` with `q e ≤ (q - 1) n`, where `V = ∑_{j ≤ e} (n choose j) (q - 1) ^ j` is the volume of
a Hamming ball of radius `e`. -/
theorem card_mul_sum_choose_mul_le {C : Finset (ι → α)} {d : ℕ}
    (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → α))) {e : ℕ}
    (he : Fintype.card α * e ≤ (Fintype.card α - 1) * Fintype.card ι) :
    #C * (∑ j ∈ range (e + 1), (Fintype.card ι).choose j * (Fintype.card α - 1) ^ j) *
        ((Fintype.card α - 1) * (Fintype.card ι - e) ^ 2 + e ^ 2 -
          (Fintype.card α - 1) * Fintype.card ι * (Fintype.card ι - d)) ≤
      Fintype.card α ^ Fintype.card ι * ((Fintype.card α - 1) * Fintype.card ι * d) := by
  obtain ⟨w, hw⟩ := exists_card_mul_sum_choose_le_pow_mul C e
  calc _ ≤ Fintype.card α ^ Fintype.card ι * #{c ∈ C | hammingDist c w ≤ e} *
        ((Fintype.card α - 1) * (Fintype.card ι - e) ^ 2 + e ^ 2 -
          (Fintype.card α - 1) * Fintype.card ι * (Fintype.card ι - d)) :=
        Nat.mul_le_mul_right _ hw
    _ ≤ _ := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (card_filter_hammingDist_le_mul_le_of_mul_le hd w he)

/-- **The Elias–Bassalygo bound**, finite form below the q-ary Johnson radius [Bassalygo1965],
[GuruswamiRudraSudan2019, Section 8.1]: if `q e ≤ (q - 1) n` and
`(q - 1) n (n - d) < (q - 1) (n - e) ^ 2 + e ^ 2`, a code `C` of length `n` and minimum distance at
least `d` over `q` letters satisfies `|C| V ≤ q ^ n (q - 1) n d`, where
`V = ∑_{j ≤ e} (n choose j) (q - 1) ^ j` is the volume of a Hamming ball of radius `e`. -/
theorem card_mul_sum_choose_le {C : Finset (ι → α)} {d e : ℕ}
    (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → α)))
    (he : Fintype.card α * e ≤ (Fintype.card α - 1) * Fintype.card ι)
    (h : (Fintype.card α - 1) * Fintype.card ι * (Fintype.card ι - d) <
      (Fintype.card α - 1) * (Fintype.card ι - e) ^ 2 + e ^ 2) :
    #C * ∑ j ∈ range (e + 1), (Fintype.card ι).choose j * (Fintype.card α - 1) ^ j ≤
      Fintype.card α ^ Fintype.card ι * ((Fintype.card α - 1) * Fintype.card ι * d) := by
  obtain ⟨w, hw⟩ := exists_card_mul_sum_choose_le_pow_mul C e
  exact hw.trans (Nat.mul_le_mul_left _ (card_filter_hammingDist_le_le_of_mul_le hd he h w))

end Finite

/-! ### Finite and asymptotic rate bounds -/

section Rate

open Filter

variable {ι α : Type*}

/-- **Finite Elias–Bassalygo rate bound** [Bassalygo1965] (locator unverified),
[GuruswamiRudraSudan2019] (locator unverified): for a code `C` of length `n ≥ 1` and minimum
distance at least `d ≤ n` over an alphabet of `q ≥ 2` letters, any integer radius `e` strictly below
the `q`-ary Johnson radius (`e / n < J_q(d / n)`) satisfies
`rate C ≤ 1 - H_q(e / n) / log q + log_q ((q - 1) * n * d * (n + 1)) / n`. -/
theorem rate_le_of_lt_johnsonRadius [Fintype ι] [Nonempty ι] [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) {C : Finset (ι → α)} {d e : ℕ}
    (hd : (d : ℕ∞) ≤ minDist (C : Set (ι → α))) (hdn : d ≤ Fintype.card ι)
    (he : (e : ℝ) / Fintype.card ι <
      johnsonRadius (Fintype.card α) ((d : ℝ) / Fintype.card ι)) :
    rate (C : Set (ι → α)) ≤
      1 - Real.qaryEntropy (Fintype.card α) ((e : ℝ) / Fintype.card ι) /
          Real.log (Fintype.card α) +
        Real.logb (Fintype.card α)
            (((Fintype.card α : ℝ) - 1) * Fintype.card ι * d * (Fintype.card ι + 1)) /
          Fintype.card ι := by
  set n : ℕ := Fintype.card ι
  set q : ℕ := Fintype.card α
  have hn0 : 0 < n := Fintype.card_pos
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hqR : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlogq : 0 < Real.log q := Real.log_pos hqR
  have hhyp := mul_le_sub_one_mul_and_lt_of_lt_johnsonRadius hq hn0 hdn he
  have hen : e ≤ n :=
    Nat.le_of_mul_le_mul_left (hhyp.1.trans (Nat.mul_le_mul_right n (Nat.sub_le q 1))) (by omega)
  have hd0 : 0 < d := Nat.pos_of_ne_zero <| by
    rintro rfl
    rw [Nat.cast_zero, zero_div, johnsonRadius_zero_right] at he
    exact (div_nonneg (Nat.cast_nonneg e) hnR.le).not_gt he
  rcases Nat.eq_zero_or_pos #C with hC0 | hCpos
  · rw [show rate (C : Set (ι → α)) = 0 by simp [rate, hC0]]
    have h1 : 0 ≤ 1 - Real.qaryEntropy q ((e : ℝ) / n) / Real.log q :=
      sub_nonneg.2 ((div_le_one hlogq).2
        (qaryEntropy_le_log hq (by positivity) ((div_le_one hnR).2 (by exact_mod_cast hen))))
    have hfac : 1 ≤ ((q : ℝ) - 1) * n * d * (n + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith [show (2 : ℝ) ≤ q from mod_cast hq])
          (mod_cast hn0)) (mod_cast hd0)) (by linarith)
    linarith [div_nonneg (Real.logb_nonneg hqR hfac) hnR.le]
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  have heb := card_mul_sum_choose_le hd hhyp.1 hhyp.2
  set V : ℕ := ∑ j ∈ range (e + 1), n.choose j * (q - 1) ^ j
  have hV_term : ((n.choose e : ℝ) * ((q : ℝ) - 1) ^ e) ≤ (V : ℝ) := by
    rw [← Nat.cast_pred (by omega)]
    exact_mod_cast Finset.single_le_sum (f := fun j => n.choose j * (q - 1) ^ j)
      (fun _ _ => Nat.zero_le _) (mem_range.2 (Nat.lt_succ_self e))
  have hvol : Real.exp (n * Real.qaryEntropy q ((e : ℝ) / n)) ≤ (n + 1 : ℝ) * V :=
    (exp_mul_qaryEntropy_le_succ_mul_choose_mul_pow hq hen).trans
      (mul_le_mul_of_nonneg_left hV_term (by positivity))
  have hcomb : (#C : ℝ) * Real.exp (n * Real.qaryEntropy q ((e : ℝ) / n)) ≤
      (q : ℝ) ^ n * (((q : ℝ) - 1) * n * d * (n + 1)) := by
    have hebR : ((#C * V : ℕ) : ℝ) ≤ ((q ^ n * ((q - 1) * n * d) : ℕ) : ℝ) := by
      exact_mod_cast heb
    push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at hebR
    linarith [mul_le_mul_of_nonneg_left hvol (Nat.cast_nonneg (α := ℝ) #C),
      mul_le_mul_of_nonneg_right hebR (by positivity : (0 : ℝ) ≤ n + 1)]
  have hCR : (0 : ℝ) < #C := Nat.cast_pos.2 hCpos
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := sub_pos.2 hqR
  have hlog :
      Real.logb q (#C : ℝ) +
          (n : ℝ) * Real.qaryEntropy q ((e : ℝ) / n) / Real.log q ≤
        n + Real.logb q (((q : ℝ) - 1) * n * d * (n + 1)) := by
    have h1 := Real.logb_le_logb_of_le hqR (by positivity) hcomb
    rw [Real.logb_mul hCR.ne' (Real.exp_pos _).ne',
      Real.logb_mul (pow_ne_zero n (by positivity)) (by positivity),
      Real.logb_self_pow (zero_lt_one.trans hqR) hqR.ne'] at h1
    simpa only [Real.logb, Real.log_exp] using h1
  simp only [rate, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hdiv := div_le_div_of_nonneg_right hlog hnR.le
  rw [add_div, add_div, div_self hnR.ne', mul_div_assoc, mul_div_cancel_left₀ _ hnR.ne'] at hdiv
  linarith

/-- **The asymptotic Elias–Bassalygo bound** [Bassalygo1965] (locator unverified),
[GuruswamiRudraSudan2019] (locator unverified): for any family of codes `C s` over `q ≥ 2` letters
whose block lengths `n_s = |ιs s|` tend to infinity along a filter `l` and whose relative minimum
distances are at least `δ` (`0 ≤ δ ≤ 1 - 1 / q`),
`rate (C s) ≤ 1 - H_q(J_q(δ)) / log q + ε` holds eventually along `l` for every `ε > 0`. -/
theorem eventually_rate_le_one_sub_qaryEntropy_johnsonRadius
    {σ : Type*} {ιs : σ → Type*} [∀ s, Fintype (ιs s)] [Fintype α] [DecidableEq α] [Nontrivial α]
    {l : Filter σ} {C : ∀ s, Finset (ιs s → α)} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : (Fintype.card α : ℝ) * δ ≤ Fintype.card α - 1)
    (hC : ∀ s, ∀ x ∈ C s, ∀ y ∈ C s, x ≠ y → δ * Fintype.card (ιs s) ≤ hammingDist x y)
    (hn : Tendsto (fun s => Fintype.card (ιs s)) l atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, rate (C s : Set (ιs s → α)) ≤
      1 - Real.qaryEntropy (Fintype.card α) (johnsonRadius (Fintype.card α) δ) /
        Real.log (Fintype.card α) + ε := by
  classical
  set q : ℕ := Fintype.card α
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hlogq : 0 < Real.log q := Real.log_pos hqR
  have hnR : Tendsto (fun s => (Fintype.card (ιs s) : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  rcases hδ0.eq_or_lt with rfl | hδpos
  · filter_upwards [hn.eventually_ge_atTop 1] with s hs1
    have hnpos : (0 : ℝ) < Fintype.card (ιs s) := Nat.cast_pos.2 hs1
    have htriv : rate (C s : Set (ιs s → α)) ≤ 1 := by
      simp only [rate, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      rcases Nat.eq_zero_or_pos #(C s) with h0 | h0
      · simp [h0]
      rw [div_le_one hnpos, Real.logb_le_iff_le_rpow hqR (by exact_mod_cast h0), Real.rpow_natCast]
      exact_mod_cast (card_le_univ (C s)).trans_eq Fintype.card_fun
    simpa [johnsonRadius_zero_right] using htriv.trans (by linarith)
  set J : ℝ := johnsonRadius q δ
  have hq1 : 0 < (q : ℝ) - 1 := by linarith
  have hJpos : 0 < J := mul_pos (sub_pos.2 ((div_lt_one (zero_lt_one.trans hqR)).2 hqR))
    (sub_pos.2 ((Real.sqrt_lt' one_pos).2 ((sub_lt_self 1
      (div_pos (mul_pos (zero_lt_one.trans hqR) hδpos) hq1)).trans_eq (one_pow 2).symm)))
  -- Use continuity of `Real.qaryEntropy q` at `J` to keep `H_q(e/n)` within `ε / 2 * log q`.
  obtain ⟨η₀, hη₀pos, hη₀⟩ :=
    Metric.tendsto_nhds_nhds.1 ((Real.qaryEntropy_continuous (q := q)).tendsto J)
      (ε / 2 * Real.log q) (by positivity)
  set η : ℝ := min (η₀ / 2) J
  have hηpos : 0 < η := lt_min (half_pos hη₀pos) hJpos
  have hη_le_η₀ : η < η₀ := (min_le_left _ _).trans_lt (half_lt_self hη₀pos)
  have hη_le_J : η ≤ J := min_le_right _ _
  have h_nconst :
      ∀ᶠ s in l, Real.log (2 * q) ≤ ε / 4 * Real.log q * (Fintype.card (ιs s) : ℝ) :=
    (hnR.eventually_ge_atTop (Real.log (2 * q) / (ε / 4 * Real.log q))).mono fun s hs => by
      linarith [(div_le_iff₀ (by positivity)).1 hs]
  filter_upwards [hn.eventually_ge_atTop 1, hnR.eventually_ge_atTop (2 / η), h_nconst,
    hnR.eventually (Real.eventually_log_le_mul_rpow one_pos
      (by positivity : 0 < ε / 12 * Real.log q))] with s hs1 hsη hsconst hslog
  rw [Real.rpow_one] at hslog
  have : Nonempty (ιs s) := Fintype.card_pos_iff.1 hs1
  set n : ℕ := Fintype.card (ιs s)
  have hnR' : (0 : ℝ) < n := Nat.cast_pos.2 hs1
  set d : ℕ := ⌈δ * n⌉₊
  have hdn : d ≤ n := Nat.ceil_le.2 (by nlinarith)
  have hdmin : (d : ℕ∞) ≤ minDist (C s : Set (ιs s → α)) :=
    le_minDist_iff.2 fun x hx y hy hxy => mod_cast Nat.ceil_le.2 (hC s x hx y hy hxy)
  have hJd : J ≤ johnsonRadius q ((d : ℝ) / n) :=
    johnsonRadius_mono_right hqR ((le_div_iff₀ hnR').2 (Nat.le_ceil _))
  set e : ℕ := ⌊(J - η / 2) * n⌋₊
  have he_le : (e : ℝ) ≤ (J - η / 2) * n := Nat.floor_le (mul_nonneg (by linarith) hnR'.le)
  have he_lower : J - η ≤ (e : ℝ) / n := (le_div_iff₀ hnR').2
    (by linarith [(div_le_iff₀ hηpos).1 hsη, Nat.lt_floor_add_one ((J - η / 2) * n)])
  have he_upper : (e : ℝ) / n ≤ J - η / 2 := (div_le_iff₀ hnR').2 he_le
  have he_radius : (e : ℝ) / n < johnsonRadius q ((d : ℝ) / n) := by linarith
  have hfinite := rate_le_of_lt_johnsonRadius (C := C s) hq hdmin hdn he_radius
  have hdistJ : dist ((e : ℝ) / n) J < η₀ :=
    Real.dist_eq ((e : ℝ) / n) J ▸ abs_lt.2 ⟨by linarith, by linarith⟩
  have hent' : (Real.qaryEntropy q J - Real.qaryEntropy q ((e : ℝ) / n)) / Real.log q ≤ ε / 2 := by
    rw [div_le_iff₀ hlogq]
    linarith [(abs_lt.1 ((Real.dist_eq _ _).symm.trans_lt (hη₀ hdistJ))).1]
  have hpoly : ((q : ℝ) - 1) * n * d * (n + 1) ≤ (2 * q) * (n : ℝ) ^ 3 :=
    calc ((q : ℝ) - 1) * n * d * (n + 1)
        ≤ (q : ℝ) * n * n * (2 * n) := by
          gcongr <;> linarith [show (d : ℝ) ≤ n from mod_cast hdn,
            show (1 : ℝ) ≤ n from mod_cast hs1]
      _ = (2 * q) * (n : ℝ) ^ 3 := by ring
  have hpoly_pos : 0 < ((q : ℝ) - 1) * n * d * (n + 1) :=
    mul_pos (mul_pos (mul_pos hq1 hnR') (Nat.cast_pos.2 (Nat.ceil_pos.2 (mul_pos hδpos hnR'))))
      (by positivity)
  have htail : Real.logb q (((q : ℝ) - 1) * n * d * (n + 1)) / n ≤ ε / 2 := by
    have h := Real.log_le_log hpoly_pos hpoly
    rw [Real.log_mul (by positivity : (2 * q : ℝ) ≠ 0) (by positivity : (n : ℝ) ^ 3 ≠ 0),
      Real.log_pow, Nat.cast_ofNat] at h
    rw [div_le_iff₀ hnR', Real.logb, div_le_iff₀ hlogq]; linarith
  rw [sub_div] at hent'
  dsimp only [q, n] at hent' htail ⊢
  linarith

/-- The Johnson radius is at least half the relative distance on `[0, 1 - 1 / q]`:
`√(1 - x) ≤ 1 - x / 2` for `x = q δ / (q - 1) ∈ [0, 1]`. -/
private theorem half_le_johnsonRadius {q δ : ℝ} (hq : 1 < q) (hδ0 : 0 ≤ δ)
    (hδ : q * δ ≤ q - 1) : δ / 2 ≤ johnsonRadius q δ := by
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  set x := q * δ / (q - 1)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := (div_le_one hq1).2 hδ
  have hsqrt : Real.sqrt (1 - x) ≤ 1 - x / 2 := by
    simpa [sub_eq_add_neg, neg_div] using Real.sqrt_one_add_le (x := -x) (by linarith)
  have hδx : δ / 2 = (1 - 1 / q) * (x / 2) := by
    simp only [x]
    field_simp
  rw [hδx, johnsonRadius]
  exact mul_le_mul_of_nonneg_left (by linarith)
    (sub_nonneg.2 ((div_le_one (zero_lt_one.trans hq)).2 hq.le))

/-- **The asymptotic sphere-packing bound** [Roth2006], Theorem 4.9 (p. 107): for any family of
codes `C s` over `q ≥ 2` letters whose lengths `n_s` tend to infinity along `l` and whose relative
minimum distances are at least `δ ∈ [0, 1]`, eventually `rate (C s) ≤ 1 - H_q(δ / 2) + ε` for every
`ε > 0`, with `H_q = Real.qaryEntropy q / log q` in base `q`.

Roth proves this from the sphere-packing bound and the lower volume estimate. Here it follows from
the Elias bound `eventually_rate_le_one_sub_qaryEntropy_johnsonRadius`, which Roth states (without
proof) is at least as strong, p. 110. The comparison here uses `δ / 2 ≤ J_q(δ)` and that `H_q`
increases on `[0, 1 - 1 / q]`. Above
`1 - 1 / q` the Elias bound at relative distance `1 - 1 / q` already gives rate at most `ε`. -/
theorem eventually_rate_le_one_sub_qaryEntropy_half
    {σ : Type*} {ιs : σ → Type*} [∀ s, Fintype (ιs s)] [Fintype α] [DecidableEq α] [Nontrivial α]
    {l : Filter σ} {C : ∀ s, Finset (ιs s → α)} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hC : ∀ s, ∀ x ∈ C s, ∀ y ∈ C s, x ≠ y → δ * Fintype.card (ιs s) ≤ hammingDist x y)
    (hn : Tendsto (fun s => Fintype.card (ιs s)) l atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, rate (C s : Set (ιs s → α)) ≤
      1 - Real.qaryEntropy (Fintype.card α) (δ / 2) / Real.log (Fintype.card α) + ε := by
  set q : ℕ := Fintype.card α
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hlogq : 0 < Real.log q := Real.log_pos hqR
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans hqR
  -- Apply the Elias bound at `δ' = min δ (1 - 1 / q)`.
  set δ' := min δ (1 - 1 / q)
  have hδ'0 : 0 ≤ δ' := le_min hδ0 (sub_nonneg.2 ((div_le_one hq0).2 hqR.le))
  have hδ' : (q : ℝ) * δ' ≤ q - 1 := by
    have := min_le_right δ (1 - 1 / (q : ℝ))
    calc (q : ℝ) * δ' ≤ q * (1 - 1 / q) := by gcongr
      _ = q - 1 := by field_simp
  have hC' : ∀ s, ∀ x ∈ C s, ∀ y ∈ C s, x ≠ y → δ' * Fintype.card (ιs s) ≤ hammingDist x y :=
    fun s x hx y hy hxy => (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans
      (hC s x hx y hy hxy)
  refine (eventually_rate_le_one_sub_qaryEntropy_johnsonRadius hδ'0 hδ' hC' hn hε).mono
    fun s hs => hs.trans ?_
  gcongr
  -- `H_q(δ / 2) ≤ H_q(J_q(δ'))`.
  have hJ := johnsonRadius_le_one_sub_inv (δ := δ') hqR
  have hJ0 := johnsonRadius_nonneg hqR hδ'0
  rcases le_total δ (1 - 1 / q) with hle | hlt
  · have hδ'eq : δ' = δ := min_eq_left hle
    rw [hδ'eq] at hJ hJ0 ⊢
    have hhalf := half_le_johnsonRadius hqR hδ0 (hδ'eq ▸ hδ')
    exact (Real.qaryEntropy_strictMonoOn hq).monotoneOn ⟨by positivity, by linarith⟩
      ⟨hJ0, hJ⟩ hhalf
  · have hδ'eq : δ' = 1 - 1 / q := min_eq_right hlt
    have hJeq : johnsonRadius q δ' = 1 - 1 / q := by
      refine le_antisymm hJ ?_
      have hsq : Real.sqrt (1 - q * δ' / (q - 1)) = 0 := by
        rw [Real.sqrt_eq_zero', hδ'eq]
        field_simp
        linarith
      rw [johnsonRadius, hsq, sub_zero, mul_one]
    rw [hJeq, qaryEntropy_one_sub_one_div hq]
    exact qaryEntropy_le_log hq (by positivity) (by linarith)

end Rate

end Cslib.Code
