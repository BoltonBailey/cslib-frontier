/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Karn Seth
-/

module
-- upstream: candidate

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.FDivergence
public import CslibFrontier.Probability.Hellinger
public import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SumRing

/-!
# Jensen–Shannon divergence and squared Hellinger distance

Defines the Jensen–Shannon divergence in bits (`jensenShannon`) for arbitrary finite probability
mass functions, establishes its entropy decomposition (`jensenShannon_eq_entropy_sub`), identifies
it with the Csiszár `f`-divergence for `jensenShannonGen` (`ofReal_jensenShannon_eq_efDiv`), and
derives nonnegativity, definiteness, data processing under Markov kernels, joint convexity under
mixtures, the factor-`1/2` Hellinger comparison `hellingerSq p q / 2 ≤ jensenShannon p q`
(`half_hellingerSq_le_jensenShannon`) from `FDivergence`, the sharp factor-`1` inequality
`hellingerSq p q ≤ jensenShannon p q` (`hellingerSq_le_jensenShannon`) via generator comparison
[BarYossefJayramKumarSivakumar2004, Lemma 6.2], and the Boolean error-to-Hellinger bound
`sq_sqrt_sub_le_hellingerSq_bool` [BarYossefJayramKumarSivakumar2004, Lemma 6.5].

## Main definitions

* `Cslib.Probability.PMF.jensenShannon`: Jensen–Shannon divergence in bits between two finite PMFs.

## Main results

* `Cslib.Probability.PMF.jensenShannon_eq_entropy_sub`: entropy decomposition of `jensenShannon`.
* `Cslib.Probability.PMF.ofReal_jensenShannon_eq_efDiv`: identification as a Csiszár
  `f`-divergence.
* `Cslib.Probability.PMF.jensenShannon_nonneg`, `jensenShannon_self`,
  `jensenShannon_eq_zero_iff`: nonnegativity and definiteness.
* `Cslib.Probability.PMF.jensenShannon_bind_le`: data processing under Markov kernels.
* `Cslib.Probability.PMF.jensenShannon_bind_le_sum`: joint convexity under mixtures.
* `Cslib.Probability.PMF.half_hellingerSq_le_jensenShannon`:
  `hellingerSq p q / 2 ≤ jensenShannon p q`.
* `Cslib.Probability.PMF.hellingerSq_le_jensenShannon`:
  `hellingerSq p q ≤ jensenShannon p q` [BarYossefJayramKumarSivakumar2004, Lemma 6.2].
* `Cslib.Probability.PMF.sq_sqrt_sub_le_hellingerSq_bool`:
  `(√(1 - ε) - √ε)² ≤ hellingerSq p q` for Boolean distributions with error at most `ε ≤ 1 / 2`
  [BarYossefJayramKumarSivakumar2004, Lemma 6.5].

## References

* [Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, *An information statistics approach
  to data stream and communication complexity*][BarYossefJayramKumarSivakumar2004], Lemmas 6.2
  and 6.5.
-/

public section

namespace Cslib.Probability.PMF

open Cslib.Probability Finset
open scoped ENNReal

variable {α β ι : Type*}

/-! ## Jensen–Shannon divergence and squared Hellinger distance -/

/-- The Jensen–Shannon divergence (in bits) between two finite distributions `p` and `q`,
defined as the mutual information `I(B : Z)` when `B ~ Unif(Bool)` selects `p` (`false`) or
`q` (`true`). -/
noncomputable def jensenShannon [Finite α] (p q : PMF α) : ℝ :=
  mutualInfo ((PMF.uniformOfFintype Bool).bind fun b ↦ (cond b q p).map (b, ·))

/-- Unfolding identity for `jensenShannon` in terms of `mutualInfo`. -/
theorem jensenShannon_eq_mutualInfo [Finite α] (p q : PMF α) :
    jensenShannon p q =
      mutualInfo ((PMF.uniformOfFintype Bool).bind fun b ↦ (cond b q p).map (b, ·)) := by
  rw [jensenShannon]

/-- Jensen–Shannon divergence is nonnegative. -/
theorem jensenShannon_nonneg [Finite α] (p q : PMF α) : 0 ≤ jensenShannon p q :=
  mutualInfo_nonneg _

/-- Explicit entropy formula for Jensen–Shannon divergence:
`JS(p, q) = H((p + q) / 2) - (H(p) + H(q)) / 2`. -/
theorem jensenShannon_eq_entropy_sub [Finite α] (p q : PMF α) :
    jensenShannon p q =
      entropy ((PMF.uniformOfFintype Bool).bind fun b ↦ cond b q p) -
        (entropy p + entropy q) / 2 := by
  have hmix : ((PMF.uniformOfFintype Bool).bind fun b ↦ (cond b q p).map (b, ·)).map Prod.snd =
      (PMF.uniformOfFintype Bool).bind fun b ↦ cond b q p := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact congrArg _ (funext fun b => PMF.map_id (cond b q p))
  rw [jensenShannon, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy, hmix,
    conditionalEntropy_bind_pair]
  simp only [Fintype.sum_bool, PMF.uniformOfFintype_bool_apply_toReal, Bool.cond_true,
    Bool.cond_false]
  ring

private lemma mixBool_apply_toReal (p q : PMF α) (a : α) :
    (((PMF.uniformOfFintype Bool).bind fun b ↦ cond b q p) a).toReal =
      ((p a).toReal + (q a).toReal) / 2 := by
  simp only [PMF.uniformOfFintype_bind_apply_toReal, Fintype.sum_bool, Fintype.card_bool,
    Nat.cast_ofNat, Bool.cond_true, Bool.cond_false, add_comm]

/-- Identification of Jensen–Shannon divergence (in bits) as a Csiszár `f`-divergence with
generator `jensenShannonGen` and recession slope `1 / 2`. -/
theorem ofReal_jensenShannon_eq_efDiv [Finite α] (p q : PMF α) :
    ENNReal.ofReal (jensenShannon p q) = efDiv jensenShannonGen (1 / 2) p q := by
  let := Fintype.ofFinite α
  let term : α → ℝ := fun a =>
    (Real.negMulLog (((p a).toReal + (q a).toReal) / 2) -
      (Real.negMulLog (p a).toReal + Real.negMulLog (q a).toReal) / 2) / Real.log 2
  have hjs_sum : jensenShannon p q = ∑ a, term a := by
    sum_ring [jensenShannon_eq_entropy_sub, entropy_eq_sum, term, mixBool_apply_toReal]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hhalf (x : ℝ) : (Real.negMulLog (x / 2) - Real.negMulLog x / 2) / Real.log 2 = x / 2 := by
    rw [div_eq_mul_inv x 2, Real.negMulLog_mul, Real.negMulLog, Real.negMulLog, Real.log_inv]
    field_simp [hlog2.ne']
    ring
  have hterm (a : α) :
      0 ≤ term a ∧ ENNReal.ofReal (term a) = efDivTerm jensenShannonGen (1 / 2) (p a) (q a) := by
    set x := (p a).toReal
    set y := (q a).toReal
    rcases eq_or_ne (q a) 0 with hqa | hqa
    · have hval : term a = x / 2 := by
        simpa only [term, x, hqa, ENNReal.toReal_zero, add_zero, Real.negMulLog_zero] using hhalf x
      rw [hqa, efDivTerm_zero_right, hval]
      refine ⟨by positivity, ?_⟩
      ennreal_to_real
      ring
    · have hy : 0 < y := ENNReal.toReal_pos hqa (q.apply_ne_top a)
      have hval : term a = y * jensenShannonGen (x / y) := by
        rcases eq_or_ne (p a) 0 with hpa | hpa
        · have h0 : jensenShannonGen 0 = 1 / 2 := by
            simp only [jensenShannonGen, zero_mul, zero_add, div_one]
            field_simp [hlog2.ne']
          simpa only [term, y, x, hpa, ENNReal.toReal_zero, zero_add, Real.negMulLog_zero,
            zero_div, h0, mul_one_div] using hhalf y
        · have hx : 0 < x := ENNReal.toReal_pos hpa (p.apply_ne_top a)
          have hxy : 0 < x + y := by linarith
          simp only [term, jensenShannonGen, Real.negMulLog]
          rw [show 2 * (x / y) / (x / y + 1) = 2 * x / (x + y) by field_simp [hy.ne'],
            show 2 / (x / y + 1) = 2 * y / (x + y) by field_simp [hy.ne'],
            Real.log_div (by positivity) hxy.ne', Real.log_mul two_ne_zero hx.ne',
            Real.log_div (by positivity) hxy.ne', Real.log_mul two_ne_zero hy.ne',
            Real.log_div hxy.ne' two_ne_zero]
          field_simp [hlog2.ne', hy.ne']
          ring
      refine ⟨hval ▸ mul_nonneg hy.le (jensenShannonGen_nonneg (by positivity)), ?_⟩
      rw [efDivTerm_of_ne_zero _ _ hqa, hval, ENNReal.ofReal_mul hy.le,
        ENNReal.ofReal_toReal (q.apply_ne_top a)]
  rw [hjs_sum, ENNReal.ofReal_sum_of_nonneg (fun a _ => (hterm a).1), efDiv_eq_tsum, tsum_fintype]
  exact Finset.sum_congr rfl fun a _ => (hterm a).2

/-- A distribution has zero Jensen–Shannon divergence from itself. -/
@[simp]
theorem jensenShannon_self [Finite α] (p : PMF α) : jensenShannon p p = 0 := by
  have h := ofReal_jensenShannon_eq_efDiv p p
  rw [efDiv_self jensenShannonGen_one] at h
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp h) (jensenShannon_nonneg p p)

/-- Jensen–Shannon divergence vanishes if and only if the two distributions are equal. -/
theorem jensenShannon_eq_zero_iff [Finite α] (p q : PMF α) :
    jensenShannon p q = 0 ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ jensenShannon_self p⟩
  have hef : efDiv jensenShannonGen (1 / 2) p q = 0 := by
    rw [← ofReal_jensenShannon_eq_efDiv, h, ENNReal.ofReal_zero]
  exact (efDiv_eq_zero_iff_of_strictConvexOn strictConvexOn_jensenShannonGen
    (fun _ ht => jensenShannonGen_nonneg ht) jensenShannonGen_one p q).mp hef

/-- **Data processing inequality** for Jensen–Shannon divergence under a Markov kernel,
derived from `efDiv_bind_le`. -/
theorem jensenShannon_bind_le [Finite α] [Finite β] (p q : PMF α) (K : α → PMF β) :
    jensenShannon (p.bind K) (q.bind K) ≤ jensenShannon p q := by
  have h := efDiv_bind_le isFDivGen_jensenShannonGen p q K
  rw [← ofReal_jensenShannon_eq_efDiv, ← ofReal_jensenShannon_eq_efDiv] at h
  exact (ENNReal.ofReal_le_ofReal_iff (jensenShannon_nonneg p q)).mp h

/-- **Joint convexity** of Jensen–Shannon divergence under finite mixtures, derived from
`efDiv_bind_mixture_le`. -/
theorem jensenShannon_bind_le_sum [Finite ι] [Finite α] (μ : PMF ι) (p q : ι → PMF α) :
    jensenShannon (μ.bind p) (μ.bind q) ≤ ∑' i, (μ i).toReal * jensenShannon (p i) (q i) := by
  let := Fintype.ofFinite ι
  have h := efDiv_bind_mixture_le isFDivGen_jensenShannonGen μ p q
  have : ∀ i, 0 ≤ jensenShannon (p i) (q i) := fun i => jensenShannon_nonneg _ _
  simp only [← ofReal_jensenShannon_eq_efDiv, tsum_fintype] at h ⊢
  ennreal_to_real using h

private lemma hellingerSqGen_le_jensenShannonGen {t : ℝ} (ht : 0 ≤ t) :
    hellingerSqGen t ≤ jensenShannonGen t := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [hellingerSqGen, jensenShannonGen, Real.sqrt_zero, zero_sub, neg_sq, one_pow,
      zero_mul, zero_add, div_one]
    rw [show Real.log 2 / (2 * Real.log 2) = 1 / 2 by field_simp [hlog2.ne']]
  let p : ℝ → ℝ := fun x =>
    2 * (x * Real.log x) - (x + x⁻¹) * Real.log (x ^ 2 + 1) + 2 * Real.log 2
  have hp_le1 {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : 0 ≤ p x := by
    have hd (y : ℝ) (hy : 0 < y) : HasDerivAt p
        ((y ^ 2 * Real.log (y ^ 2) + (1 - y ^ 2) * Real.log (y ^ 2 + 1)) / y ^ 2) y := by
      refine (((((Real.hasDerivAt_mul_log hy.ne').const_mul 2).sub
        (((hasDerivAt_id' y).add (hasDerivAt_inv hy.ne')).mul
          (((hasDerivAt_pow 2 y).add_const 1).log (by positivity)))).add_const
        (2 * Real.log 2)).congr_deriv ?_)
      simp only [Pi.add_apply, Real.log_pow, Nat.cast_ofNat]
      field_simp [hy.ne', show y ^ 2 + 1 ≠ 0 by positivity]
      ring
    have h1 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x 1)
      (fun y hy => (hd y (hx0.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (hx0.trans_le (interior_subset hy).1)).hasDerivWithinAt)
      (fun y hy => by
        rw [interior_Icc] at hy
        have : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.2, hx0.trans hy.1]
        exact div_nonpos_of_nonpos_of_nonneg (by
          nlinarith [sq_nonneg y, Real.log_le_sub_one_of_pos (sq_pos_of_pos (hx0.trans hy.1)),
            Real.log_le_sub_one_of_pos (show 0 < y ^ 2 + 1 by positivity)]) (sq_nonneg y))
      ⟨le_rfl, hx1⟩ ⟨hx1, le_rfl⟩ hx1
    linarith [show p 1 = 0 by norm_num [p]]
  set x := Real.sqrt t
  have hx : 0 < x := Real.sqrt_pos.mpr ht_pos
  have hpx : 0 ≤ p x := by
    rcases le_total x 1 with hle | hge
    · exact hp_le1 hx hle
    · have hinv : p x = p x⁻¹ := by
        dsimp only [p]
        rw [inv_inv, Real.log_inv, show x⁻¹ ^ 2 + 1 = (x ^ 2 + 1) / x ^ 2 by
            rw [add_div, div_self (sq_pos_of_pos hx).ne', one_div, inv_pow, add_comm],
          Real.log_div (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
        ring
      exact hinv ▸ hp_le1 (inv_pos.mpr hx) (inv_le_one_of_one_le₀ hge)
  have hdiff : x * p x = 2 * Real.log 2 * (jensenShannonGen t - hellingerSqGen t) := by
    have h1 : 0 < t + 1 := by linarith
    simp only [p, jensenShannonGen, hellingerSqGen, x, Real.sq_sqrt ht_pos.le,
      Real.log_sqrt ht_pos.le]
    rw [Real.log_div (by positivity) h1.ne', Real.log_div two_ne_zero h1.ne',
      Real.log_mul two_ne_zero ht_pos.ne', sub_sq, Real.sq_sqrt ht_pos.le]
    field_simp [hlog2.ne', (Real.sqrt_pos.mpr ht_pos).ne']
    rw [Real.sq_sqrt ht_pos.le]
    ring
  nlinarith [mul_nonneg hx.le hpx]

/-- **BJKS Lemma 6.2:** For any two discrete distributions `p, q : PMF α` on a finite type, the
squared Hellinger distance is at most the Jensen–Shannon divergence in bits:
`hellingerSq p q ≤ jensenShannon p q` [BarYossefJayramKumarSivakumar2004, Lemma 6.2]. -/
theorem hellingerSq_le_jensenShannon [Finite α] (p q : PMF α) :
    hellingerSq p q ≤ jensenShannon p q := by
  have h := efDiv_mono_gen (f := hellingerSqGen) (g := jensenShannonGen)
    (recF := 1 / 2) (recG := 1 / 2) (c := 1) zero_le_one
    (fun _ ht => by simpa only [one_mul] using hellingerSqGen_le_jensenShannonGen ht)
    (by simp) p q
  rw [← ofReal_hellingerSq_eq_efDiv, ← ofReal_jensenShannon_eq_efDiv, ENNReal.ofReal_one,
    one_mul] at h
  exact (ENNReal.ofReal_le_ofReal_iff (jensenShannon_nonneg p q)).mp h

/-- Jensen–Shannon divergence (in bits) is at least half the squared Hellinger distance:
`hellingerSq p q / 2 ≤ jensenShannon p q`, derived from `efDiv_mono_gen`. -/
theorem half_hellingerSq_le_jensenShannon [Finite α] (p q : PMF α) :
    hellingerSq p q / 2 ≤ jensenShannon p q := by
  linarith [hellingerSq_le_jensenShannon p q, hellingerSq_nonneg p q]

/-- **BJKS Lemma 6.5 (Boolean error-to-Hellinger bound):** for `0 ≤ ε ≤ 1 / 2` and two Boolean
distributions `p, q : PMF Bool` with `(p false).toReal ≤ ε` and `(q true).toReal ≤ ε`,
`(√(1 - ε) - √ε) ^ 2 ≤ hellingerSq p q`
[BarYossefJayramKumarSivakumar2004, Lemma 6.5]. -/
theorem sq_sqrt_sub_le_hellingerSq_bool {p q : PMF Bool} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hp : (p false).toReal ≤ ε) (hq : (q true).toReal ≤ ε) :
    (Real.sqrt (1 - ε) - Real.sqrt ε) ^ 2 ≤ hellingerSq p q := by
  set a := (p false).toReal
  set b := (q true).toReal
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hp1 : (p true).toReal = 1 - a := by
    linarith [show a + (p true).toReal = 1 by
      simpa only [Fintype.sum_bool, add_comm] using sum_toReal p]
  have hq1 : (q false).toReal = 1 - b := by
    linarith [show (q false).toReal + b = 1 by
      simpa only [Fintype.sum_bool, add_comm] using sum_toReal q]
  have hcross : Real.sqrt (a * (1 - b)) * Real.sqrt ((1 - a) * b) ≤ ε * (1 - ε) := by
    rw [← Real.sqrt_mul (by nlinarith),
      show a * (1 - b) * ((1 - a) * b) = (a * (1 - a)) * (b * (1 - b)) by ring]
    exact (Real.sqrt_le_sqrt (mul_le_mul (show a * (1 - a) ≤ ε * (1 - ε) by nlinarith)
      (show b * (1 - b) ≤ ε * (1 - ε) by nlinarith) (by nlinarith) (by nlinarith))).trans_eq
      (by rw [← sq, Real.sqrt_sq (by nlinarith)])
  have hbc : bhattacharyya p q ≤ 2 * Real.sqrt (ε * (1 - ε)) := by
    rw [bhattacharyya_eq_sum, Fintype.sum_bool, hp1, hq1, add_comm]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [add_sq, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith), mul_pow,
      Real.sq_sqrt (by nlinarith)]
    nlinarith
  rw [hellingerSq_eq_one_sub_bhattacharyya, sub_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt hε0,
    mul_assoc 2, ← Real.sqrt_mul (by linarith), mul_comm (1 - ε) ε]
  linarith

end Cslib.Probability.PMF
