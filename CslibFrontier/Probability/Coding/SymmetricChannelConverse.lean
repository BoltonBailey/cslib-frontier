/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Coding.SymmetricChannel
public import CslibFrontier.Foundations.Data.Code.GilbertVarshamov
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Finset.TopSelection
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal

/-!
# The converse coding theorem for the q-ary symmetric channel

Above capacity, every code on the q-ary symmetric channel misdecodes some message with probability
tending to one exponentially fast [Roth2006], Theorem 4.14 (p. 113). Some message has a decoding
region of at most `q ^ n / M` words. Error patterns of smaller weight are more likely when the
crossover probability `p` is at most `1 - 1 / q`, so that region captures at most the probability
of a Hamming ball of the same size. A ball of radius `t` has at least `q ^ (n H_q(t / n)) / (n + 1)`
words, and noise falls inside a ball of radius `θ n < p n` with probability at most
`exp (-n D(θ ‖ p))` (`Cslib.Code.qaryNoise_hammingNorm_le_le_exp`).

The alphabet is any finite additive group, so it may be noncommutative, whereas Roth takes an
Abelian group (p. 110). The commutative case is Roth's.

## Main results

* `Cslib.Code.exists_one_sub_le_memorylessError_qarySymmetric`: a finite form. If
  `q ^ n ≤ M · V_q(n, t)`, some message is misdecoded with probability at least the probability
  that the noise has weight above `t`.
* `Cslib.Code.eventually_one_sub_exp_le_memorylessError_qarySymmetric`: the Shannon converse
  coding theorem of [Roth2006], Theorem 4.14.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §4.6][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Real Filter Cslib.Probability

variable {F : Type*} [Fintype F] [DecidableEq F] {p : ℝ}

variable [AddGroup F] [Nontrivial F]

/-- **The finite converse.** If `q ^ n ≤ M · V_q(n, t)` and `p ≤ 1 - 1 / q`, then for any encoder
of `M` messages and any decoder, some message is misdecoded with probability at least the
probability that the noise has weight above `t`. This is the counting step of [Roth2006],
Theorem 4.14 (pp. 113–114). The alphabet `F` may be a noncommutative group; Roth's is Abelian. -/
theorem exists_one_sub_le_memorylessError_qarySymmetric (hp : p ∈ Set.Icc 0 1)
    (hp1 : p ≤ 1 - 1 / (Fintype.card F : ℝ)) {n t : ℕ} {M : Type*} [Fintype M]
    (E : M → Fin n → F) (D : (Fin n → F) → M)
    (hcard : Fintype.card F ^ n ≤ Fintype.card M * #{e : Fin n → F | hammingNorm e ≤ t}) :
    ∃ m, 1 - ((PMF.pi fun _ : Fin n => qaryNoise (F := F) hp).toOuterMeasure
        {e | hammingNorm e ≤ t}).toReal ≤ memorylessError (qarySymmetric hp) (E m) D m := by
  classical
  have : Nonempty M := ⟨D 0⟩
  set q := Fintype.card F
  set μ := PMF.pi fun _ : Fin n => qaryNoise (F := F) hp
  -- Some message has a decoding region of at most `q ^ n / M` words.
  obtain ⟨m, hm⟩ : ∃ m, #{y : Fin n → F | D y = m} * Fintype.card M ≤ q ^ n := by
    by_contra! h
    have hsum : ∑ m : M, #{y : Fin n → F | D y = m} = q ^ n := by
      rw [← card_eq_sum_card_fiberwise fun y _ => mem_univ (D y), card_univ, Fintype.card_fun,
        Fintype.card_fin]
    have := sum_lt_sum_of_nonempty univ_nonempty fun m _ => h m
    rw [← sum_mul, hsum, sum_const, card_univ, smul_eq_mul] at this
    exact lt_irrefl _ (this.trans_eq (mul_comm _ _))
  set S : Finset (Fin n → F) := {e | D (E m + e) = m}
  have hS : #S = #{y : Fin n → F | D y = m} :=
    card_nbij' (E m + ·) (-E m + ·) (fun e he => by simpa [S] using he)
      (fun y hy => by simpa [S] using hy) (fun e _ => by simp) (fun y _ => by simp)
  have hSB : #S ≤ #{e : Fin n → F | hammingNorm e ≤ t} := by
    refine Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := M))
    rw [mul_comm, hS]
    exact hm.trans hcard
  have hev (s : Set (Fin n → F)) :
      (μ.toOuterMeasure s).toReal = ∑ e ∈ univ.filter (· ∈ s), (μ e).toReal := by
    rw [PMF.toOuterMeasure_apply_toReal, sum_filter]
  -- The error is the mass outside the decoding region.
  have herr : memorylessError (qarySymmetric hp) (E m) D m = 1 - ∑ e ∈ S, (μ e).toReal := by
    rw [memorylessError_qarySymmetric, hev, ← PMF.sum_toReal μ,
      ← sum_filter_add_sum_filter_not univ fun e => D (E m + e) = m]
    simp only [S, Set.mem_ofPred_eq]
    ring
  refine ⟨m, ?_⟩
  rw [herr, hev]
  simp only [Set.mem_ofPred_eq]
  -- Rearrange: the region captures at most the mass of a ball of its size.
  have hab : p / (q - 1 : ℝ) ≤ 1 - p := by
    have hq1 : (1 : ℝ) < q := by exact_mod_cast Fintype.one_lt_card (α := F)
    rw [div_le_iff₀ (by linarith)]
    have : p * q ≤ q - 1 := by
      have := mul_le_mul_of_nonneg_right hp1 (by linarith : (0 : ℝ) ≤ q)
      rwa [sub_mul, one_div, inv_mul_cancel₀ (by linarith), one_mul] at this
    nlinarith
  have hrearr := ForMathlib.Finset.sum_le_sum_of_card_le (f := fun e => (μ e).toReal) hSB
    (fun e => ENNReal.toReal_nonneg) fun e _ he y hy => by
      simp only [mem_filter, mem_univ, true_and, not_le] at he hy
      simp only [μ, qaryNoise_mass, Fintype.card_fin]
      exact pow_mul_pow_sub_antitone (div_nonneg hp.1 (by
        have : (1 : ℝ) < q := by exact_mod_cast Fintype.one_lt_card (α := F)
        linarith)) hab (hy.trans he.le)
        (by simpa using hammingNorm_le_card_fintype (x := e))
  linarith

/-- **The Shannon converse coding theorem for the q-ary symmetric channel** [Roth2006],
Theorem 4.14 (p. 113). Let `p ≤ 1 - 1 / q` and `1 - H_q(p) < R ≤ 1`, with base-`q` entropy
`H_q = Real.qaryEntropy q / log q`, and let `θ = H_q⁻¹(1 - R)` on `[0, 1 - 1 / q]`. For every
`ε > 0` and all large `n`, every encoder of at least `q ^ (R n)` messages into length `n` and every
decoder misdecode some message with probability at least `1 - exp (-n (D(θ ‖ p) - ε))`, where
`D = binaryKL` is in nats. This is Roth's `1 - q ^ (-n (D_q(θ ‖ p) - o(1)))`: the bound holds for
every fixed `ε > 0` eventually, with a threshold uniform in the code.

Roth also assumes `p > 0`; it follows from `1 - H_q(p) < R ≤ 1`. Roth's codes have exactly
`q ^ (n R)` distinct codewords and his decoders may also declare failure. Here encoders may
repeat codewords and decoders return a message, which loses nothing: a failure symbol is an
error for every message. The alphabet `F` may be a noncommutative group; Roth's is Abelian
(p. 110). -/
theorem eventually_one_sub_exp_le_memorylessError_qarySymmetric (hp : p ∈ Set.Icc 0 1)
    (hp1 : p ≤ 1 - 1 / (Fintype.card F : ℝ)) {R : ℝ}
    (hR : 1 - qaryEntropy (Fintype.card F) p / log (Fintype.card F) < R) (hR1 : R ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {M : Type*} [Fintype M] (E : M → Fin n → F) (D : (Fin n → F) → M),
      (Fintype.card F : ℝ) ^ (R * n) ≤ Fintype.card M → ∃ m,
        1 - exp (-(n * (binaryKL (invQaryEntropy (Fintype.card F) (1 - R)) p - ε))) ≤
          memorylessError (qarySymmetric hp) (E m) D m := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans hqR
  have hlogq := log_pos hqR
  have hmono := qaryEntropy_strictMonoOn hq
  have hp' : p ∈ Set.Icc 0 (1 - 1 / (q : ℝ)) := ⟨hp.1, hp1⟩
  -- The rate gap: `s = 1 - R` lies below `H_q(p)`.
  set s := 1 - R
  have hs : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 hR1, by linarith [(div_le_one hlogq).2 (qaryEntropy_le_log hq hp.1 hp.2)]⟩
  set θ := invQaryEntropy q s
  obtain ⟨hθ, hHθ⟩ := (invQaryEntropy_eq_iff hq hs).1 rfl
  have hθp : θ < p := by
    by_contra! h
    have := hmono.monotoneOn hp' hθ h
    have : qaryEntropy q p / log q ≤ s := hHθ ▸ div_le_div_of_nonneg_right this hlogq.le
    simp only [s] at this
    linarith
  -- Choose `θ < θ₁ < θ₀ ≤ p` with `D(θ₀ ‖ p) > D(θ ‖ p) - ε`.
  obtain ⟨θ₀, hK₀, hθθ₀, hθ₀p⟩ := ((((continuous_binaryKL_left p).continuousAt.eventually
    (lt_mem_nhds (sub_lt_self _ hε))).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT hθp)).exists
  replace hθ₀p := hθ₀p.le
  set θ₁ := (θ + θ₀) / 2
  have hθ₁ : θ < θ₁ := by simp only [θ₁]; linarith
  have hθ₁₀ : θ₁ < θ₀ := by simp only [θ₁]; linarith
  have hgap : s * log q < qaryEntropy q θ₁ := by
    rw [← hHθ, div_mul_cancel₀ _ hlogq.ne']
    exact hmono ⟨hθ.1, hθ.2⟩ ⟨by linarith [hθ.1], by linarith⟩ hθ₁
  set g := qaryEntropy q θ₁ - s * log q
  have hg : 0 < g := sub_pos.2 hgap
  have hlogn : ∀ᶠ n : ℕ in atTop, log ((n : ℝ) + 1) ≤ g / 2 * ((n : ℝ) + 1) := by
    have := Real.eventually_log_le_mul_rpow one_pos (half_pos hg)
    simp only [Real.rpow_one] at this
    exact (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).eventually this
  filter_upwards [hlogn, eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / (θ₀ - θ₁))]
    with n hn hn1 hnθ M _ E D hM
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  -- The radius `t = ⌈θ₁ n⌉` satisfies `θ₁ n ≤ t ≤ θ₀ n`.
  set t := ⌈θ₁ * n⌉₊
  have hθ₁0 : 0 ≤ θ₁ := by linarith [hθ.1]
  have ht₁ : θ₁ * n ≤ t := Nat.le_ceil _
  have ht₀ : (t : ℝ) ≤ θ₀ * n := by
    have h1 := Nat.ceil_lt_add_one (mul_nonneg hθ₁0 hn0.le)
    have h2 : 1 ≤ (θ₀ - θ₁) * n := by
      rwa [div_le_iff₀ (by linarith), mul_comm] at hnθ
    linarith
  have htn : t ≤ n := by
    have : (t : ℝ) ≤ n := ht₀.trans (by nlinarith [hp.2])
    exact_mod_cast this
  -- The ball of radius `t` holds at least `q ^ ((1 - R) n)` words.
  have hball : (q : ℝ) ^ n ≤ Fintype.card M * #{e : Fin n → F | hammingNorm e ≤ t} := by
    have hvol := exp_mul_qaryEntropy_le_succ_mul_sum_choose_mul_pow hq htn
    have hcard := card_filter_hammingDist_le_eq_sum (β := fun _ : Fin n => F) 0 t
    rw [sum_congr rfl fun j _ => card_filter_hammingDist_eq_choose_mul_pow
      (β := fun _ : Fin n => F) (fun _ => rfl) 0 j, Fintype.card_fin] at hcard
    simp only [hammingDist_zero_left] at hcard
    have hHt : qaryEntropy q θ₁ ≤ qaryEntropy q ((t : ℝ) / n) :=
      hmono.monotoneOn ⟨hθ₁0, by linarith [hθ.2, hθ₀p]⟩
        ⟨by positivity, (div_le_iff₀ hn0).2 (ht₀.trans (by nlinarith))⟩ ((le_div_iff₀ hn0).2 ht₁)
    have hexp : (n + 1 : ℝ) * (q : ℝ) ^ (s * n) ≤ exp (n * qaryEntropy q θ₁) := by
      rw [← exp_log (by positivity : (0 : ℝ) < n + 1), Real.rpow_def_of_pos hq0, ← exp_add,
        exp_le_exp]
      have : log ((n : ℝ) + 1) ≤ g * n := by nlinarith
      simp only [g] at this
      nlinarith
    have hV : (q : ℝ) ^ (s * n) ≤ #{e : Fin n → F | hammingNorm e ≤ t} := by
      refine le_of_mul_le_mul_left ((hexp.trans ((exp_le_exp.2 (mul_le_mul_of_nonneg_left hHt
        hn0.le)).trans hvol)).trans_eq ?_) (by positivity : (0 : ℝ) < n + 1)
      rw [hcard]
    have hRs : (q : ℝ) ^ n = (q : ℝ) ^ (R * n) * (q : ℝ) ^ (s * n) := by
      rw [← Real.rpow_add hq0, ← Real.rpow_natCast]
      congr 1
      simp only [s]
      ring
    rw [hRs]
    exact mul_le_mul hM hV (by positivity) (by positivity)
  obtain ⟨m, hm⟩ := exists_one_sub_le_memorylessError_qarySymmetric hp hp1 E D
    (by exact_mod_cast hball)
  refine ⟨m, le_trans ?_ hm⟩
  -- The ball of radius `t` lies in the ball of radius `θ₀ n`, where the lower tail applies.
  have htail := qaryNoise_hammingNorm_le_le_exp (ι := Fin n) (F := F) hp
    (by linarith [hθ.1]) hθ₀p (by linarith [show (0 : ℝ) < 1 / q by positivity])
  rw [Fintype.card_fin] at htail
  have hsub : ((PMF.pi fun _ : Fin n => qaryNoise (F := F) hp).toOuterMeasure
      {e | hammingNorm e ≤ t}).toReal ≤
      ((PMF.pi fun _ : Fin n => qaryNoise (F := F) hp).toOuterMeasure
        {e | (hammingNorm e : ℝ) ≤ θ₀ * n}).toReal := by
    refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun e (he : hammingNorm e ≤ t) => ?_
    exact (Nat.cast_le.2 he).trans ht₀
  have hexpK : exp (-(n * binaryKL θ₀ p)) ≤ exp (-(n * (binaryKL θ p - ε))) :=
    exp_le_exp.2 (by nlinarith)
  linarith

end Cslib.Code
