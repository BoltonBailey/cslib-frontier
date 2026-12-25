/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.NearestDecoding
public import CslibFrontier.Probability.Coding.Concatenation
public import CslibFrontier.Probability.Coding.ConcatenationExponent
public import CslibFrontier.Probability.BinaryKL
public import CslibFrontier.Foundations.Data.Code.LinearCodeEnsemble
public import Mathlib.Algebra.Module.LinearMap.Defs
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Probability.Coding.RandomLinear
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Field.ZMod  -- shake: keep (Field instance for the binary example)
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear inner codes on the q-ary symmetric channel

Compare the two parts of a random linear coding bound against the *same* probability
distribution, tilted to the crossover where the two estimates meet. Summing over the
two complementary regions gives a common bound for every message and every nearest
decoder. This proves existence, without an algorithmic cost for selecting the matrix.

This gives the inner-code existence statement on p. 378 with a factor of one. The same comparison
bounds the average over all linear codes of a given dimension (Theorem 4.17), and Markov's
inequality then bounds the fraction of bad codes (Corollary 4.18). The noise weight is binomial,
so its tails obey the large-deviations bounds of Lemma 4.13.

## Main results

* `Cslib.Code.qaryNoise_hammingNorm_le_le_exp`, `Cslib.Code.qaryNoise_le_hammingNorm_le_exp`:
  the noise weight tails of [Roth2006], Lemma 4.13.
* `Cslib.Code.qarySymmetric_apply_toReal` gives the single-symbol probabilities.
* `Cslib.Code.memorylessError_qarySymmetric` writes conditional error as an additive noise event.
* `Cslib.Code.exists_linear_qarySymmetric_error_le` supplies a common linear encoder.
* `Cslib.Code.memorylessError_qarySymmetric_le`: decoding error of a linear code is bounded by a
  noise event that depends only on the code.
* `Cslib.Code.sum_linearCodes_qaryNoise_div_lt`: the Shannon coding theorem averaged over
  linear codes, [Roth2006], Theorem 4.17.
* `Cslib.Code.card_filter_linearCodes_qaryNoise_lt`: most linear codes are good, [Roth2006],
  Corollary 4.18.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], Lemma 4.13 (p. 112);
  pp. 117–118 and 378–380
-/

public section

namespace Cslib.Code

open Finset Real Cslib.Probability

variable {ι F : Type*} [Fintype ι] [Fintype F] [DecidableEq F] {p r : ℝ} {n k : ℕ}

section Noise

variable [Zero F] [Nontrivial F]

/-- A nonzero error is uniform among the other `q - 1` symbols. -/
noncomputable def qaryNoise (hp : p ∈ Set.Icc 0 1) : PMF F :=
  PMF.ofFintype (fun x => ENNReal.ofReal
    (if x = 0 then 1 - p else p / (Fintype.card F - 1 : ℝ))) (by
      have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
      have h := hp.1
      have h' := sub_nonneg.mpr hp.2
      rw [← ENNReal.ofReal_sum_of_nonneg (by intro x _; split <;> positivity)]
      rw [sum_ite, filter_eq', ite_eq_left (mem_univ _), sum_singleton, sum_const,
        nsmul_eq_mul, filter_ne', card_erase_of_mem (mem_univ _), card_univ,
        Nat.cast_sub (by exact Fintype.card_pos), Nat.cast_one,
        mul_div_cancel₀ _ (sub_pos.mpr hq).ne', sub_add_cancel, ENNReal.ofReal_one])

/-- The mass of each single-symbol error on the q-ary symmetric channel. -/
theorem qaryNoise_apply_toReal (hp : p ∈ Set.Icc 0 1) (x : F) :
    (qaryNoise hp x).toReal = if x ≠ 0 then p / (Fintype.card F - 1 : ℝ) else 1 - p := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have := hp.1
  rw [qaryNoise, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  · simp
  · split
    · exact sub_nonneg.mpr hp.2
    · positivity

/-- The probability of a specified noise pattern depends only on its weight. -/
theorem qaryNoise_mass (hp : p ∈ Set.Icc 0 1) (e : ι → F) :
    ((PMF.pi (fun _ => qaryNoise hp)) e).toReal =
      (p / (Fintype.card F - 1 : ℝ)) ^ hammingNorm e *
        (1 - p) ^ (Fintype.card ι - hammingNorm e) := by
  rw [PMF.pi_apply, ENNReal.toReal_prod]
  simp only [qaryNoise_apply_toReal]
  rw [prod_ite, prod_const, prod_const]
  have hc := card_filter_add_card_filter_not (s := univ) (fun i => e i ≠ 0)
  rw [card_univ] at hc
  unfold hammingNorm
  rw [Nat.sub_eq_of_eq_add (hc.symm.trans (add_comm _ _))]

/-- The weight of q-ary symmetric noise is binomial: the noise patterns whose weight satisfies
`P` have total probability `∑_{j ≤ n, P j} C(n, j) p ^ j (1 - p) ^ (n - j)`. -/
theorem qaryNoise_toOuterMeasure_hammingNorm (hp : p ∈ Set.Icc 0 1) (P : ℕ → Prop)
    [DecidablePred P] :
    ((PMF.pi (fun _ : ι => qaryNoise (F := F) hp)).toOuterMeasure
      {e | P (hammingNorm e)}).toReal =
      ∑ j ∈ range (Fintype.card ι + 1) with P j,
        ((Fintype.card ι).choose j : ℝ) * p ^ j * (1 - p) ^ (Fintype.card ι - j) := by
  classical
  set n := Fintype.card ι
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hq : (Fintype.card F - 1 : ℝ) ≠ 0 :=
    (sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card (α := F))).ne'
  calc ((PMF.pi (fun _ : ι => qaryNoise (F := F) hp)).toOuterMeasure
        {e | P (hammingNorm e)}).toReal
      = ∑ e ∈ univ.filter fun e : ι → F => P (hammingNorm e),
          (p / (Fintype.card F - 1 : ℝ)) ^ hammingNorm e * (1 - p) ^ (n - hammingNorm e) := by
        rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum fun e _ => ?_, sum_filter]
        · refine sum_congr rfl fun e _ => ?_
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]
          split_ifs
          · exact qaryNoise_mass hp e
          · rfl
        · simp only [Set.indicator_apply, Set.mem_ofPred_eq]
          split_ifs
          · exact PMF.apply_ne_top _ _
          · exact ENNReal.zero_ne_top
    _ = ∑ j ∈ range (n + 1) with P j, ∑ e ∈ (univ.filter fun e : ι → F => P (hammingNorm e))
          with hammingNorm e = j, (p / (Fintype.card F - 1 : ℝ)) ^ j * (1 - p) ^ (n - j) := by
        rw [← sum_fiberwise_of_maps_to (g := hammingNorm) fun e he => mem_filter.2
          ⟨mem_range.2 (Nat.lt_succ_of_le (hammingNorm_le_card_fintype)), (mem_filter.1 he).2⟩]
        refine sum_congr rfl fun j _ => sum_congr rfl fun e he => ?_
        rw [(mem_filter.1 he).2]
    _ = _ := by
        refine sum_congr rfl fun j hj => ?_
        have hPj := (mem_filter.1 hj).2
        rw [sum_const, nsmul_eq_mul, filter_filter,
          filter_congr fun e _ => show P (hammingNorm e) ∧ hammingNorm e = j ↔
            hammingDist 0 e = j by
              rw [hammingDist_zero_left]
              exact ⟨And.right, fun h => ⟨h ▸ hPj, h⟩⟩,
          card_filter_hammingDist_eq_choose_mul_pow (β := fun _ : ι => F) (fun _ => rfl) 0 j]
        push_cast [Nat.cast_sub hq1]
        rw [div_pow]
        field_simp
        ring

/-- **Large-deviation estimate, lower tail** [Roth2006], Lemma 4.13 (i) (p. 112): for
`0 ≤ θ ≤ p < 1`, q-ary symmetric noise on `n` symbols has weight at most `θ n` with probability
at most `exp (-n binaryKL θ p)`. With `binaryKL` in nats, this is Roth's `q ^ (-n D_q(θ ‖ p))`.
The alphabet needs only a distinguished zero symbol; Roth's is an Abelian group (p. 110). -/
theorem qaryNoise_hammingNorm_le_le_exp (hp : p ∈ Set.Icc 0 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθp : θ ≤ p) (hp1 : p < 1) :
    ((PMF.pi (fun _ : ι => qaryNoise (F := F) hp)).toOuterMeasure
      {e | (hammingNorm e : ℝ) ≤ θ * Fintype.card ι}).toReal ≤
      exp (-(Fintype.card ι * binaryKL θ p)) := by
  rw [qaryNoise_toOuterMeasure_hammingNorm hp fun j => (j : ℝ) ≤ θ * Fintype.card ι]
  exact sum_filter_le_choose_mul_pow_le_exp_binaryKL hθ hθp hp1

/-- **Large-deviation estimate, upper tail** [Roth2006], Lemma 4.13 (ii) (p. 112): for
`0 < p ≤ θ ≤ 1`, q-ary symmetric noise on `n` symbols has weight at least `θ n` with probability
at most `exp (-n binaryKL θ p)`. Roth bounds weight above `θ n`; the event here contains it.
The alphabet needs only a distinguished zero symbol; Roth's is an Abelian group (p. 110). -/
theorem qaryNoise_le_hammingNorm_le_exp (hp : p ∈ Set.Icc 0 1) {θ : ℝ} (hp0 : 0 < p)
    (hpθ : p ≤ θ) (hθ1 : θ ≤ 1) :
    ((PMF.pi (fun _ : ι => qaryNoise (F := F) hp)).toOuterMeasure
      {e | θ * Fintype.card ι ≤ (hammingNorm e : ℝ)}).toReal ≤
      exp (-(Fintype.card ι * binaryKL θ p)) := by
  rw [qaryNoise_toOuterMeasure_hammingNorm hp fun j => θ * Fintype.card ι ≤ (j : ℝ)]
  exact sum_filter_le_choose_mul_pow_le_exp_binaryKL' hp0 hpθ hθ1

end Noise

section Channel

variable [AddGroup F] [Nontrivial F]

/-- One use of the q-ary symmetric channel, implemented by addition of independent noise. -/
noncomputable def qarySymmetric (hp : p ∈ Set.Icc 0 1) (x : F) : PMF F :=
  (qaryNoise hp).map (x + ·)

/-- Single-symbol likelihood under a q-ary symmetric channel. -/
theorem qarySymmetric_apply_toReal (hp : p ∈ Set.Icc 0 1) (x y : F) :
    (qarySymmetric hp x y).toReal =
      if y = x then 1 - p else p / (Fintype.card F - 1 : ℝ) := by
  change ((qaryNoise hp).map (Equiv.addLeft x) y).toReal = _
  rw [PMF.map_equiv_apply, qaryNoise_apply_toReal]
  simp only [ne_eq, Equiv.symm_apply_eq, Equiv.coe_addLeft, add_zero, ite_not]

/-- Send a fixed vector through independent channel uses, or equivalently add
independent symbol errors to it. -/
theorem memorylessError_qarySymmetric (hp : p ∈ Set.Icc 0 1) {M : Type*}
    (x : ι → F) (D : (ι → F) → M) (m : M) :
    memorylessError (qarySymmetric hp) x D m =
      ((PMF.pi (fun _ : ι => qaryNoise hp)).toOuterMeasure {e | D (x + e) ≠ m}).toReal := by
  unfold memorylessError
  simp only [Function.comp_def, qarySymmetric, PMF.pi_map, PMF.toOuterMeasure_map_apply]
  rfl

end Channel

private theorem likelihood_le {q j : ℕ} {θ : ℝ} (hq : 2 ≤ q)
    (hp : p ∈ Set.Ioo 0 (1 - 1 / q : ℝ)) (hθ : θ ∈ Set.Ioo p (1 - 1 / q : ℝ))
    (heq : θ * (log (q - 1 : ℝ) + log (1 - p) - log p) =
      log (1 - p) + (1 - r) * log q)
    (hk : (k : ℝ) ≤ r * n) (hj : j ≤ n) :
    (if j ≤ ⌊θ * n⌋₊ then (q : ℝ) ^ k / (q : ℝ) ^ n
      else (p / (q - 1 : ℝ)) ^ j * (1 - p) ^ (n - j)) ≤
    (q : ℝ) ^ (-(n : ℝ) * (1 - qaryEntropy q θ / log q - r)) *
      ((θ / (q - 1 : ℝ)) ^ j * (1 - θ) ^ (n - j)) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 := zero_lt_one.trans hq1
  have hq' := sub_pos.mpr hq1
  have hp0 := hp.1
  have ht0 := hp0.trans hθ.1
  have ht1 := hθ.2.trans (sub_lt_self _ (show (0 : ℝ) < 1 / q by positivity))
  have hp1 := hθ.1.trans ht1
  have htp := sub_pos.mpr ht1
  have hpp := sub_pos.mpr hp1
  let L (x : ℝ) := log (q - 1 : ℝ) + log (1 - x) - log x
  obtain ⟨ht, hent⟩ := qaryInnerExponent_slope hq (p := θ) ⟨ht0, hθ.2⟩
  change 0 < L θ at ht
  change qaryEntropy q θ = θ * L θ - log (1 - θ) at hent
  have hlt : L θ < L p := by
    have h := log_lt_log hp0 hθ.1
    have h' := log_lt_log htp (sub_lt_sub_left hθ.1 1)
    unfold L
    linarith
  have hlog := log_pos hq1
  have hmass (x : ℝ) (hx : 0 < x) (hx' : 0 < 1 - x) :
      log ((x / (q - 1 : ℝ)) ^ j * (1 - x) ^ (n - j)) =
        n * log (1 - x) - j * L x := by
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_div hx.ne' hq'.ne',
      Nat.cast_sub hj]
    unfold L
    ring
  rw [← log_le_log_iff (by split <;> positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_rpow hq0, hmass θ ht0 htp,
    mul_assoc (-(n : ℝ)), sub_mul, sub_mul, div_mul_cancel₀ _ hlog.ne', hent]
  split
  next h =>
    rw [log_div (by positivity) (by positivity), log_pow, log_pow]
    have h' := (Nat.le_floor_iff (by positivity : 0 ≤ θ * n)).mp h
    linarith only [mul_le_mul_of_nonneg_right h' ht.le, mul_le_mul_of_nonneg_right hk hlog.le]
  next h =>
    rw [hmass p hp0 hpp]
    have h' := lt_of_not_ge (mt Nat.le_floor h)
    change θ * L p = _ at heq
    linarith only [mul_nonneg (sub_nonneg.mpr h'.le) (sub_nonneg.mpr hlt.le),
      congrArg (fun x : ℝ => n * x) heq]

/-- The tilted comparison behind Theorem 4.17 and §12.5: below capacity, some radius `t` makes
the ball volume times `q ^ k / q ^ n` plus the noise mass outside the ball at most
`q ^ (-n E_q(p, r))`. -/
private theorem sum_ite_le_rpow (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hp : p ∈ Set.Icc 0 1) (hp0 : 0 < p) (hp' : p < 1 - 1 / (Fintype.card F : ℝ)) (hr0 : 0 ≤ r)
    (hr : r < 1 - qaryEntropy (Fintype.card F) p / log (Fintype.card F))
    (hk : (k : ℝ) ≤ r * n) :
    0 < qaryInnerExponent (Fintype.card F) p r ∧ ∃ t : ℕ, ∑ e : Fin n → F,
      (if hammingNorm e ≤ t then (Fintype.card F : ℝ) ^ k / (Fintype.card F : ℝ) ^ n else
        ((PMF.pi fun _ : Fin n => qaryNoise (F := F) hp) e).toReal) ≤
      (Fintype.card F : ℝ) ^ (-(n : ℝ) * qaryInnerExponent (Fintype.card F) p r) := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨hE, θ, ht, heq, he⟩ := qaryInnerExponent_spec hq ⟨hp0, hp'⟩ ⟨hr0, hr⟩
  have ht' : θ ∈ Set.Icc 0 1 :=
    ⟨(hp0.trans ht.1).le, ht.2.le.trans (sub_le_self _ (by positivity))⟩
  let μ (x : ℝ) (h : x ∈ Set.Icc 0 1) := PMF.pi (fun _ : Fin n => qaryNoise (F := F) h)
  let t := ⌊θ * n⌋₊
  let R := (q : ℝ) ^ (-(n : ℝ) * qaryInnerExponent q p r)
  refine ⟨hE, t, ?_⟩
  change ∑ e : Fin n → F,
      (if hammingNorm e ≤ t then (q : ℝ) ^ k / (q : ℝ) ^ n else (μ p hp e).toReal) ≤ R
  calc
    _ ≤ ∑ e, R * (μ θ ht' e).toReal := by
      apply sum_le_sum
      intro e _
      unfold μ R
      rw [qaryNoise_mass, qaryNoise_mass, Fintype.card_fin, he]
      have hw : hammingNorm e ≤ n := by
        simpa using (hammingNorm_le_card_fintype (x := e))
      exact likelihood_le hq ⟨hp0, hp'⟩ ht heq hk hw
    _ = R := by rw [← mul_sum, PMF.sum_toReal, mul_one]

/-- Linear inner-code selection for [Roth2006], §12.5, pp. 378–379. At a rate
strictly below capacity the exponential bound holds for every message at once,
for any choice of nearest decoder. At zero crossover any linear injection works.
No complexity bound is asserted for finding the encoder. -/
theorem exists_linear_qarySymmetric_error_le (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hp : p ∈ Set.Icc 0 1) (hp' : p < 1 - 1 / (Fintype.card F : ℝ))
    (hr : r < 1 - qaryEntropy (Fintype.card F) p / log (Fintype.card F))
    (hk : (k : ℝ) ≤ r * n) :
    let q := Fintype.card F
    ∃ E : (Fin k → F) →ₗ[F] (Fin n → F), Function.Injective E ∧
      ∀ D, BitString.IsNearestDecoder E D → ∀ m,
        memorylessError (qarySymmetric hp) (E m) D m ≤
          (q : ℝ) ^ (-(n : ℝ) * qaryInnerExponent q p r) := by
  intro q
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 := zero_lt_one.trans hq1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hk0 : k = 0 := by simpa using hk
    subst k
    refine ⟨0, Function.injective_of_subsingleton _, fun D _ m => ?_⟩
    simp [memorylessError, show ∀ y, D y = m from fun _ => Subsingleton.elim _ _]
  have hr0 := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg k).trans hk)
    (by exact_mod_cast hn : (0 : ℝ) < n)
  rcases hp.1.eq_or_lt with he | hp0
  · subst p
    have hkn : k ≤ n := by
      simp only [qaryEntropy_zero, zero_div, sub_zero] at hr
      exact_mod_cast hk.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hr.le)
    obtain ⟨E, hi⟩ : ∃ E : (Fin k → F) →ₗ[F] (Fin n → F), Function.Injective E :=
      finrank_le_iff_exists_linearMap.mp (by simpa using hkn)
    have hz : qarySymmetric (F := F) hp = PMF.pure := by
      have hnz : qaryNoise (F := F) hp = PMF.pure 0 := by
        ext x
        by_cases h : x = 0 <;> simp [qaryNoise, h, PMF.pure_apply]
      funext x
      simp [qarySymmetric, hnz]
    refine ⟨E, hi, fun D hd m => ?_⟩
    rw [hz, (memorylessError_pure_eq_zero_iff _ _ _).mpr (hd.leftInverse hi m)]
    positivity
  obtain ⟨hE, t, hb⟩ := sum_ite_le_rpow F hp hp0 hp' hr0 hr hk
  let R := (q : ℝ) ^ (-(n : ℝ) * qaryInnerExponent q p r)
  obtain ⟨E, hi, herr⟩ := exists_linear_nearest_error_le
    (PMF.pi fun _ : Fin n => qaryNoise (F := F) hp) k t
  have hR : R < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1
    (mul_neg_of_neg_of_pos (by simp [hn]) hE)
  refine ⟨E, hi (hb.trans_lt hR), fun D hd m => ?_⟩
  rw [memorylessError_qarySymmetric]
  exact (herr D hd m).trans hb

-- One bit sent in two channel uses, with nonzero noise and a strict error guarantee.
private example :
    ∃ E : (Fin 1 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2), ∃ D,
      Function.Injective E ∧ BitString.IsNearestDecoder E D ∧
      ∀ m, memorylessError (qarySymmetric (p := 1 / 16) (by constructor <;> norm_num))
        (E m) D m < 1 := by
  have hr : (1 / 2 : ℝ) ∈ Set.Ico 0 (1 - qaryEntropy 2 (1 / 16) / log 2) := by
    refine ⟨by norm_num, ?_⟩
    rw [qaryEntropy_two, lt_sub_comm, div_lt_iff₀ (log_pos (by norm_num))]
    have h := binEntropy_le_mul_log_exp_one_div (y := 1 / 16) (by norm_num) (by norm_num)
    rw [log_div (by positivity) (by norm_num), log_exp, log_div (by norm_num) (by norm_num),
      log_one, show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow] at h
    norm_num at h
    linarith [one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
  obtain ⟨E, hi, herr⟩ := exists_linear_qarySymmetric_error_le (ZMod 2)
    (p := 1 / 16) (r := 1 / 2) (k := 1) (n := 2) (by constructor <;> norm_num)
    (by norm_num [ZMod.card]) (by simpa [ZMod.card] using hr.2) (by norm_num)
  obtain ⟨D, hd⟩ := BitString.exists_isNearestDecoder E
  refine ⟨E, D, hi, hd, fun m => (herr D hd m).trans_lt ?_⟩
  rw [ZMod.card]
  have he := (qaryInnerExponent_spec (q := 2) le_rfl (p := 1 / 16)
    (by constructor <;> norm_num) hr).1
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (mul_neg_of_neg_of_pos (by norm_num) he)


section Average

variable [Field F]

/-- On the q-ary symmetric channel, with an injective encoder into a linear code `C` and any
nearest-codeword decoder, a message is misdecoded only on noise `e` that some nonzero codeword
`u` brings at least as close to zero: `wt (e - u) ≤ wt e`. The probability of that event bounds
the decoding error probability `P_err(C)` of [Roth2006], §4.7, for every message and every
tie-breaking rule. -/
theorem memorylessError_qarySymmetric_le (hp : p ∈ Set.Icc 0 1) (C : Submodule F (Fin n → F))
    {M : Type*} {E : M → Fin n → F} (hE : Function.Injective E) (hC : ∀ m, E m ∈ C)
    {D : (Fin n → F) → M} (hD : BitString.IsNearestDecoder E D) (m : M) :
    memorylessError (qarySymmetric hp) (E m) D m ≤
      ((PMF.pi fun _ : Fin n => qaryNoise (F := F) hp).toOuterMeasure
        {e | ∃ u ∈ C, u ≠ 0 ∧ hammingNorm (e - u) ≤ hammingNorm e}).toReal := by
  rw [memorylessError_qarySymmetric]
  refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun e (he : D (E m + e) ≠ m) => ?_
  refine ⟨E (D (E m + e)) - E m, C.sub_mem (hC _) (hC m), sub_ne_zero.2 (hE.ne he), ?_⟩
  have h := hD (E m + e) m
  rw [hammingDist_eq_hammingNorm, hammingDist_eq_hammingNorm, neg_add_cancel_left] at h
  convert h using 2
  abel

/-- Theorem 4.17 for positive crossover and rate. -/
private theorem sum_linearCodes_qaryNoise_div_lt_of_pos (hp : p ∈ Set.Icc 0 1) (hp0 : 0 < p)
    (hp' : p < 1 - 1 / (Fintype.card F : ℝ)) (hr0 : 0 ≤ r)
    (hr : r < 1 - qaryEntropy (Fintype.card F) p / log (Fintype.card F))
    (hk : (k : ℝ) ≤ r * n) :
    (∑ C ∈ linearCodes F n k, ((PMF.pi fun _ : Fin n => qaryNoise (F := F) hp).toOuterMeasure
        {e | ∃ u ∈ C, u ≠ 0 ∧ hammingNorm (e - u) ≤ hammingNorm e}).toReal) /
        #(linearCodes F n k) <
      (Fintype.card F : ℝ) ^ (-(n : ℝ) * qaryInnerExponent (Fintype.card F) p r) := by
  classical
  set q := Fintype.card F
  set μ := PMF.pi fun _ : Fin n => qaryNoise (F := F) hp
  obtain ⟨-, t, hb⟩ := sum_ite_le_rpow F hp hp0 hp' hr0 hr hk
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos
  set N := #(linearCodes F n k)
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · rw [h0, Nat.cast_zero, div_zero]
    positivity
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set V := #{z : Fin n → F | hammingNorm z ≤ t}
  have hV : (1 : ℝ) ≤ V := by exact_mod_cast card_pos.2 ⟨0, by simp⟩
  set tail := (μ.toOuterMeasure {e | ¬hammingNorm e ≤ t}).toReal
  set s := (μ.toOuterMeasure {e | hammingNorm e ≤ t}).toReal
  set K : ℝ := ((q : ℝ) ^ k - 1) * V / (q : ℝ) ^ n
  have hqk : (1 : ℝ) ≤ (q : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  have hK : 0 ≤ K := by positivity
  have hs1 : s ≤ 1 := Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _
  -- Split each code's event at radius `t`.
  have hsplit (C : Submodule F (Fin n → F)) :
      (μ.toOuterMeasure {e | ∃ u ∈ C, u ≠ 0 ∧ hammingNorm (e - u) ≤ hammingNorm e}).toReal ≤
        tail + (μ.toOuterMeasure {e | hammingNorm e ≤ t ∧
          ∃ u ∈ C, u ≠ 0 ∧ hammingNorm (e - u) ≤ hammingNorm e}).toReal := by
    simp only [tail, PMF.toOuterMeasure_apply_toReal, ← sum_add_distrib, Set.mem_ofPred_eq]
    refine sum_le_sum fun e _ => ?_
    have := ENNReal.toReal_nonneg (a := μ e)
    split_ifs <;> first | linarith | (exfalso; simp_all)
  have hsum_eq : ∑ e : Fin n → F, (if hammingNorm e ≤ t then (q : ℝ) ^ k / (q : ℝ) ^ n else
      (μ e).toReal) = V * ((q : ℝ) ^ k / (q : ℝ) ^ n) + tail := by
    rw [sum_ite, sum_const, nsmul_eq_mul]
    simp [tail, PMF.toOuterMeasure_apply_toReal, sum_filter, V]
  calc _ ≤ (∑ C ∈ linearCodes F n k, (tail + (μ.toOuterMeasure {e | hammingNorm e ≤ t ∧
          ∃ u ∈ C, u ≠ 0 ∧ hammingNorm (e - u) ≤ hammingNorm e}).toReal)) / N :=
        div_le_div_of_nonneg_right (sum_le_sum fun C _ => hsplit C) hNR.le
    _ = tail + (∑ C ∈ linearCodes F n k, (μ.toOuterMeasure {e | hammingNorm e ≤ t ∧
          ∃ u ∈ C, u ≠ 0 ∧ hammingNorm (e - u) ≤ hammingNorm e}).toReal) / N := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hNR.ne']
    _ ≤ tail + s * K := by gcongr; exact sum_linearCodes_toOuterMeasure_div_le μ k t
    _ ≤ tail + K := by gcongr; exact mul_le_of_le_one_left hK hs1
    _ < tail + V * ((q : ℝ) ^ k / (q : ℝ) ^ n) := by
        have : K < V * ((q : ℝ) ^ k / (q : ℝ) ^ n) := by
          simp only [K]
          rw [mul_div_assoc', div_lt_div_iff_of_pos_right (by positivity)]
          nlinarith
        linarith
    _ = _ := by rw [hsum_eq]; ring
    _ ≤ _ := hb

/-- **The Shannon coding theorem for the q-ary symmetric channel, averaged over linear codes**
[Roth2006], Theorem 4.17 (p. 117). Let `p < 1 - 1 / q` and `r < 1 - H_q(p)`, with
`H_q = Real.qaryEntropy q / log q`, and let `k ≤ r n`. Averaged over all linear `[n, k]` codes
`C`, the probability of noise that can mislead a nearest-codeword decoder
(`memorylessError_qarySymmetric_le`) is below `q ^ (-n E_q(p, r))`, where
`E_q = qaryInnerExponent`.

Roth's bound is `2 q ^ (-n E_q(p, r))` for codes of dimension exactly `n r` and `0 < p`. Comparing
both error parts against one tilted distribution removes the factor 2. At `p = 0` the noise is
zero, the left side is `0`, and `qaryInnerExponent` takes the value `1 - r`. -/
theorem sum_linearCodes_qaryNoise_div_lt (hp : p ∈ Set.Icc 0 1)
    (hp' : p < 1 - 1 / (Fintype.card F : ℝ))
    (hr : r < 1 - qaryEntropy (Fintype.card F) p / log (Fintype.card F))
    (hk : (k : ℝ) ≤ r * n) :
    (∑ C ∈ linearCodes F n k, ((PMF.pi fun _ : Fin n => qaryNoise (F := F) hp).toOuterMeasure
        {e | ∃ u ∈ C, u ≠ 0 ∧ hammingNorm (e - u) ≤ hammingNorm e}).toReal) /
        #(linearCodes F n k) <
      (Fintype.card F : ℝ) ^ (-(n : ℝ) * qaryInnerExponent (Fintype.card F) p r) := by
  have hpos := Real.rpow_pos_of_pos (by exact_mod_cast Fintype.card_pos : (0 : ℝ) <
    Fintype.card F) (-(n : ℝ) * qaryInnerExponent (Fintype.card F) p r)
  -- Noise concentrated at zero never misleads the decoder.
  have hzero (h0 : ∀ e : Fin n → F, e ≠ 0 →
      ((PMF.pi fun _ : Fin n => qaryNoise (F := F) hp) e).toReal = 0) :
      (∑ C ∈ linearCodes F n k, ((PMF.pi fun _ : Fin n => qaryNoise (F := F) hp).toOuterMeasure
        {e | ∃ u ∈ C, u ≠ 0 ∧ hammingNorm (e - u) ≤ hammingNorm e}).toReal) /
        #(linearCodes F n k) = 0 := by
    rw [sum_eq_zero, zero_div]
    intro C _
    rw [PMF.toOuterMeasure_apply_toReal]
    refine sum_eq_zero fun e _ => ?_
    split_ifs with he
    · refine h0 e ?_
      rintro rfl
      obtain ⟨u, -, hu, h⟩ := he
      exact hu (by simpa using h)
    · rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hzero fun e he => absurd (Subsingleton.elim _ _) he]
    exact hpos
  have hr0 : 0 ≤ r := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg k).trans hk)
    (by exact_mod_cast hn)
  rcases hp.1.eq_or_lt with he | hp0
  · subst he
    rw [hzero fun e he => by rw [qaryNoise_mass]; simp [show hammingNorm e ≠ 0 by simpa using he]]
    exact hpos
  exact sum_linearCodes_qaryNoise_div_lt_of_pos hp hp0 hp' hr0 hr hk

open Classical in
/-- **Most linear codes attain the coding theorem** [Roth2006], Corollary 4.18 (p. 118). Under
the hypotheses of `sum_linearCodes_qaryNoise_div_lt`, for every `ρ > 0`, fewer than a
fraction `ρ` of the linear `[n, k]` codes have misleading-noise probability at least
`q ^ (-n E_q(p, r)) / ρ`. Roth states it for `ρ ∈ (0, 1]` with the bound
`2 q ^ (-n E_q(p, r)) / ρ`. -/
theorem card_filter_linearCodes_qaryNoise_lt (hp : p ∈ Set.Icc 0 1)
    (hp' : p < 1 - 1 / (Fintype.card F : ℝ))
    (hr : r < 1 - qaryEntropy (Fintype.card F) p / log (Fintype.card F))
    (hk : (k : ℝ) ≤ r * n) {ρ : ℝ} (hρ : 0 < ρ) :
    (#((linearCodes F n k).filter fun C =>
        (Fintype.card F : ℝ) ^ (-(n : ℝ) * qaryInnerExponent (Fintype.card F) p r) / ρ ≤
          ((PMF.pi fun _ : Fin n => qaryNoise (F := F) hp).toOuterMeasure
            {e | ∃ u ∈ C, u ≠ 0 ∧ hammingNorm (e - u) ≤ hammingNorm e}).toReal) : ℝ) <
      ρ * #(linearCodes F n k) := by
  set q := Fintype.card F
  set a := (q : ℝ) ^ (-(n : ℝ) * qaryInnerExponent q p r)
  set P : Submodule F (Fin n → F) → ℝ := fun C =>
    ((PMF.pi fun _ : Fin n => qaryNoise (F := F) hp).toOuterMeasure
      {e | ∃ u ∈ C, u ≠ 0 ∧ hammingNorm (e - u) ≤ hammingNorm e}).toReal
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have ha : 0 < a := Real.rpow_pos_of_pos (zero_lt_one.trans hq1) _
  -- The rate is at most one, so there are linear `[n, k]` codes.
  have hH : 0 ≤ qaryEntropy q p / log q :=
    div_nonneg (qaryEntropy_nonneg hp.1 hp.2) (log_pos hq1).le
  have hkn : k ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : (k : ℝ) ≤ 0 := by simpa using hk
      exact_mod_cast this
    have : (k : ℝ) ≤ n := hk.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) (by linarith))
    exact_mod_cast this
  have hN : (0 : ℝ) < #(linearCodes F n k) := by
    exact_mod_cast (linearCodes_nonempty hkn).card_pos
  have havg := sum_linearCodes_qaryNoise_div_lt hp hp' hr hk
  rw [div_lt_iff₀ hN] at havg
  have hbad : (#((linearCodes F n k).filter fun C => a / ρ ≤ P C) : ℝ) * (a / ρ) ≤
      ∑ C ∈ linearCodes F n k, P C := by
    rw [← nsmul_eq_mul]
    exact (card_nsmul_le_sum _ _ _ fun C hC => (mem_filter.1 hC).2).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => ENNReal.toReal_nonneg)
  have h := hbad.trans_lt havg
  rw [mul_div_assoc', div_lt_iff₀ hρ] at h
  nlinarith

end Average

end Cslib.Code
