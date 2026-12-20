/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.HardCore
public import CslibFrontier.Computability.Circuit.Boolean.HardCore.Set
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification
public import CslibFrontier.Computability.Circuit.Boolean.XorLemma
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Computability.Circuit.Boolean.PopulationCount
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Holenstein's optimal-density hard-core lemma and smooth boosting

Formalizes Holenstein's optimal-density (`2δ` from `δ`-hardness, equivalently density `δ` from
`δ / 2`-hardness) hard-core lemma ([Holenstein2005], Lemma 2.1), proved through a non-uniform
round-count analysis of the smooth multiplicative-weights / Kullback–Leibler Bregman-projection
boosting of Barak, Hardt, and Kale (after [BarakHardtKale2009], Theorems 1.1 and 3.1, Lemma 3.1).

Compared to Impagliazzo's `O(1 / (ε² δ²))`-round boosting in
`CslibFrontier.Computability.Circuit.Boolean.HardCore`, maintaining distributions in the smooth
polytope `{ p | (∀ x, 0 ≤ p x ∧ δ' 2 ^ n p x ≤ 1) ∧ ∑ x, p x = 1 }` via exact capped-scaling KL
projections `bregmanProject δ' w x = min (1 / (δ' 2 ^ n)) (c * w x)` yields:

1. **Exponentially fewer rounds (`O(log(1 / δ) / ε²)`):** `2 log(1 / (2 δ)) ≤ ε² T` suffices for
   a `2 δ`-dense hard-core measure (`exists_isHardCoreMeasure_two_mul`), cutting the boosting round
   complexity from `1 / (ε² δ²)` to `log(1 / δ) / ε²`.
2. **Factor-of-`2` optimal density:** a `δ`-hard function against circuits of size
   `T s + min (2(T+1)²) (476(T+1))` yields a hard-core measure of density `2 δ`
   (`IsHardCoreMeasure`) and,
   via `CslibFrontier/Computability/Circuit/Boolean/HardCore/Set.lean`, a hard-core `Finset` of
   density `2 δ` (`exists_isHardCoreSet_two_mul`), as well as a `(1 - 2 δ) ^ k` Yao XOR lemma
   (`card_eq_xorPower_div_le_two_mul`).
3. **Explicit density-`2 δ` tightness:** for every circuit size `S`, every `0 < δ ≤ 1 / 2`,
   every `δ' > 2 δ`, and every advantage `ε < (δ' - 2 δ) / (2 δ')`, there is an explicit
   subcube-parity function (`subcubeParityWitness`) that is `δ`-hard against circuits of size `S`
   yet admits no hard-core measure of density `δ'` and advantage `ε` even against constant size-`1`
   circuits (`exists_hard_not_isHardCoreMeasure_gt_two_mul`).
4. **Non-uniform oracle-boosting round bound:** for an arbitrary map `next` returning a
   `(1 / 2 + ε)`-advantaged predictor on every `2 δ`-dense measure, the `T` round predictors
   `bregmanBoostPredictor` with `2 log(1 / (2 δ)) < ε² T` have a threshold combination agreeing
   with `f` on strictly more than a `1 - δ` fraction of the inputs
   (`bregmanBoost_exists_threshold_agree_gt`), while their strict majority already beats `1 - 2 δ`
   (`bregmanBoost_strictMajority_agree_gt`).

## Scope

The boosting statements are information-theoretic, after [BarakHardtKale2009], Theorem 1.1: the
projections `bregmanProject` are exact and noncomputable (a `Classical.choose` root given by the
intermediate value theorem), `next` is an arbitrary function of the whole real-valued measure, and
`bregmanBoostBestThreshold` is a `Classical.choose` argmax that reads all of `f`. Nothing here is
stated about uniformity, oracle or sampling access, running time, success probability or
approximate projections, so the uniform hard-core lemma of [BarakHardtKale2009] is not
formalized here.

## Main definitions

* `Cslib.Circuits.Boolean.IsSmoothDist`: distributions satisfying `δ' 2 ^ n p x ≤ 1`.
* `Cslib.Circuits.Boolean.klDiv`: Kullback–Leibler divergence on `BitString n`.
* `Cslib.Circuits.Boolean.bregmanProject`: exact KL-Bregman projection onto `IsSmoothDist δ'`
  (with uniform fallback equation `Cslib.Circuits.Boolean.bregmanProject_of_not`).
* `Cslib.Circuits.Boolean.bregmanBoostDist`, `Cslib.Circuits.Boolean.bregmanBoostMeasure`,
  `Cslib.Circuits.Boolean.bregmanBoostPredictor`: smooth multiplicative-weights distributions,
  `δ'`-dense measures, and predictors across boosting rounds.
* `Cslib.Circuits.Boolean.bregmanBoostBestThreshold`: best majority/threshold aggregation index.
* `Cslib.Circuits.Boolean.bregmanRounds`: explicit `⌈2 log(1 / δ) / ε²⌉ + 1` round count.
* `Cslib.Circuits.Boolean.subcubeParityWitness`: tightness witness achieving optimal `2 δ` cap.

## Main results

* `Cslib.Circuits.Boolean.klDiv_nonneg`, `Cslib.Circuits.Boolean.klDiv_pythagorean_add`,
  `Cslib.Circuits.Boolean.klDiv_pythagorean`: Gibbs' inequality and exact generalized Pythagorean
  inequalities (with and without `klDiv p r` slack) for `bregmanProject`.
* `Cslib.Circuits.Boolean.bregmanBoost_kl_regret`: `O(η T + log(1 / δ') / η)` KL regret bound.
* `Cslib.Circuits.Boolean.exists_isHardCoreMeasure_two_mul`:
  Holenstein's optimal-density `2 δ` hard-core measure theorem.
* `Cslib.Circuits.Boolean.exists_isHardCoreSet_two_mul`,
  `Cslib.Circuits.Boolean.card_eq_xorPower_div_le_two_mul`,
  `Cslib.Circuits.Boolean.isAverageCaseHard_xorPower_two_mul`:
  optimal-density hard-core sets and sharper `(1 - 2 δ) ^ k` Yao XOR amplification.
* `Cslib.Circuits.Boolean.bregmanBoost_strictMajority_agree_gt`,
  `Cslib.Circuits.Boolean.bregmanBoost_exists_threshold_agree_gt`,
  `Cslib.Circuits.Boolean.exists_isHardCoreMeasure_or_bregmanBoost`:
  non-uniform round bounds for smooth oracle boosting.
* `Cslib.Circuits.Boolean.exists_hard_not_isHardCoreMeasure_gt_two_mul`:
  information-theoretic tightness of density `2 δ`.

## References

* [T. Holenstein, *Key Agreement from Weak Bit Agreement*, STOC 2005][Holenstein2005], Lemma 2.1
* [B. Barak, M. Hardt, S. Kale, *The Uniform Hardcore Lemma via Approximate Bregman Projections*,
  SODA 2009][BarakHardtKale2009], Theorems 1.1 and 3.1, Lemma 3.1
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Real

variable {n : ℕ}

/-! ### Smooth distributions and exact KL-Bregman projections -/

/-- A probability distribution `p` on `BitString n` is `δ'`-smooth when `δ' * 2 ^ n * p x ≤ 1`
for every input `x`, matching a `δ'`-dense `[0, 1]`-valued measure `M = δ' 2 ^ n · p`
[BarakHardtKale2009]. Stated without division so `δ' = 0` holds for every distribution rather than
collapsing via `1 / 0 = 0`; for `0 < δ'` this is equivalent to `p x ≤ 1 / (δ' * 2 ^ n)`. -/
@[expose] def IsSmoothDist (δ' : ℝ) (p : BitString n → ℝ) : Prop :=
  (∀ x, 0 ≤ p x ∧ δ' * 2 ^ n * p x ≤ 1) ∧ ∑ x, p x = 1

private theorem IsSmoothDist.le_one {δ' : ℝ} {p : BitString n → ℝ}
    (hp : IsSmoothDist δ' p) : δ' ≤ 1 := by
  have h : δ' * 2 ^ n ≤ 2 ^ n := by
    simpa [← mul_sum, hp.2, BitString.card] using sum_le_sum (s := univ) fun x _ => (hp.1 x).2
  exact (mul_le_iff_le_one_left (by positivity)).1 h

/-- The uniform distribution on `BitString n` is `δ'`-smooth whenever `δ' ≤ 1`. -/
theorem isSmoothDist_uniform {δ' : ℝ} (hδ1 : δ' ≤ 1) :
    IsSmoothDist (n := n) δ' fun _ => 1 / (2 ^ n : ℝ) := by
  have hN : (2 ^ n : ℝ) ≠ 0 := by positivity
  refine ⟨fun _ => ⟨by positivity, ?_⟩, by simp⟩
  simpa [mul_assoc, mul_one_div_cancel hN] using hδ1

/-- Every `[0, 1]`-valued measure of mass at least `δ' 2 ^ n` dominates a `δ'`-smooth distribution
by dividing `M` by its total mass. -/
theorem isSmoothDist_div_sum {δ' : ℝ} {M : BitString n → ℝ} (hδ0 : 0 < δ')
    (hM01 : ∀ x, M x ∈ Set.Icc (0 : ℝ) 1) (hMmass : δ' * 2 ^ n ≤ ∑ x, M x) :
    IsSmoothDist δ' fun x => M x / ∑ y, M y := by
  have hS : 0 < ∑ y, M y := lt_of_lt_of_le (by positivity) hMmass
  refine ⟨fun x => ⟨div_nonneg (hM01 x).1 hS.le, ?_⟩,
    by simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ hS.ne']⟩
  rw [mul_div_assoc', div_le_one hS]
  nlinarith [(hM01 x).2, show (0 : ℝ) ≤ δ' * 2 ^ n by positivity]

/-- Kullback–Leibler divergence `KL(p ‖ q) = ∑ x, p x * log (p x / q x)` on `BitString n`,
taking `0 * log 0 = 0`. It is defined for arbitrary real-valued `p` and `q`, rather than through
Mathlib's measure-theoretic KL divergence, because the boosting analysis applies it to unnormalized
positive weight vectors (`klDiv_pythagorean`). Where `q x = 0 < p x` the term is the junk value
`p x * Real.log 0 = 0` rather than `+∞`; every result here assumes `q` strictly positive. -/
@[expose] noncomputable def klDiv (p q : BitString n → ℝ) : ℝ :=
  ∑ x, if p x = 0 then 0 else p x * Real.log (p x / q x)

/-- Gibbs' inequality: `0 ≤ klDiv p q` whenever `p` and `q` are probability distributions with `q`
strictly positive. -/
theorem klDiv_nonneg {p q : BitString n → ℝ} (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 < q x)
    (hpsum : ∑ x, p x = 1) (hqsum : ∑ x, q x = 1) : 0 ≤ klDiv p q := by
  suffices ∑ x, (p x - q x) ≤ klDiv p q by
    rwa [sum_sub_distrib, hpsum, hqsum, sub_self] at this
  refine sum_le_sum fun x _ => ?_
  split_ifs with hx
  · linarith [hq0 x]
  · have hpx : 0 < p x := (hp0 x).lt_of_ne' hx
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hq0 x) hpx)) hpx.le
    rw [mul_sub, mul_div_cancel₀ _ hpx.ne', ← inv_div, Real.log_inv] at hlog
    linarith

/-- A `δ'`-smooth distribution has KL divergence at most `log (1 / δ')` from uniform. -/
theorem klDiv_uniform_le {δ' : ℝ} {p : BitString n → ℝ} (hδ0 : 0 < δ')
    (hp : IsSmoothDist (n := n) δ' p) :
    klDiv p (fun _ => 1 / (2 ^ n : ℝ)) ≤ Real.log (1 / δ') := by
  calc klDiv p (fun _ => 1 / (2 ^ n : ℝ))
      ≤ ∑ x, p x * Real.log (1 / δ') := sum_le_sum fun x _ => by
        split_ifs with hx
        · simp [hx]
        · have hpx : 0 < p x := (hp.1 x).1.lt_of_ne' hx
          refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hpx.le
          rw [one_div, div_inv_eq_mul, le_div_iff₀' hδ0]
          simpa only [mul_assoc, mul_comm (p x)] using (hp.1 x).2
    _ = Real.log (1 / δ') := by rw [← sum_mul, hp.2, one_mul]

/-- Existence of the exact KL-Bregman projection scaling factor `c > 0` satisfying
`∑ x, min (1 / (δ' 2 ^ n)) (c * w x) = 1` for any `0 < δ' ≤ 1` and strictly positive `w`. -/
private theorem exists_bregmanScale {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    {w : BitString n → ℝ} (hw : ∀ x, 0 < w x) :
    ∃ c : ℝ, 0 < c ∧ ∑ x, min (1 / (δ' * 2 ^ n)) (c * w x) = 1 := by
  let C : ℝ := 1 / (δ' * 2 ^ n)
  let cMax : ℝ := C / univ.inf' univ_nonempty w
  have hwMin : 0 < univ.inf' univ_nonempty w := (lt_inf'_iff univ_nonempty).2 fun x _ => hw x
  have hΦ0 : (∑ x, min C (0 * w x)) = 0 :=
    sum_eq_zero fun _ _ => by simpa only [zero_mul] using min_eq_right (by positivity)
  have hΦmax : 1 ≤ ∑ x, min C (cMax * w x) := by
    have hterm (x : BitString n) : min C (cMax * w x) = C :=
      min_eq_left <| (div_mul_cancel₀ C hwMin.ne').symm.le.trans <|
        mul_le_mul_of_nonneg_left (inf'_le w (mem_univ x)) (by positivity)
    simp only [hterm, sum_const, card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, C, ← div_eq_mul_one_div, one_le_div (by positivity : (0 : ℝ) < δ' * 2 ^ n)]
    nlinarith [show (0 : ℝ) < 2 ^ n by positivity]
  have hcont (s : Finset (BitString n)) : Continuous (fun c : ℝ => ∑ x ∈ s, min C (c * w x)) :=
    Finset.induction_on s (by simpa using continuous_const) fun _ _ hx ih => by
      simp only [sum_insert hx]
      exact (continuous_const.min (continuous_id.mul continuous_const)).add ih
  obtain ⟨c, hc, heq⟩ := intermediate_value_Icc (by positivity) (hcont univ).continuousOn
    ⟨by linarith, hΦmax⟩
  exact ⟨c, hc.1.lt_of_ne' fun h0 => by linarith [h0 ▸ heq], heq⟩

private noncomputable def bregmanScale {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    {w : BitString n → ℝ} (hw : ∀ x, 0 < w x) : ℝ :=
  Classical.choose (exists_bregmanScale hδ0 hδ1 hw)

private theorem bregmanScale_pos {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    {w : BitString n → ℝ} (hw : ∀ x, 0 < w x) :
    0 < bregmanScale hδ0 hδ1 hw :=
  (Classical.choose_spec (exists_bregmanScale hδ0 hδ1 hw)).1

private theorem bregmanScale_sum {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    {w : BitString n → ℝ} (hw : ∀ x, 0 < w x) :
    ∑ x, min (1 / (δ' * 2 ^ n)) (bregmanScale hδ0 hδ1 hw * w x) = 1 :=
  (Classical.choose_spec (exists_bregmanScale hδ0 hδ1 hw)).2

/-- The exact Kullback–Leibler Bregman projection onto `IsSmoothDist δ'`, given by the unique
capped scaling `x ↦ min (1 / (δ' 2 ^ n)) (c * w x)` summing to `1` ([BarakHardtKale2009],
Lemma 3.1). Outside `0 < δ' ≤ 1` and strictly positive `w`, defaults to uniform. -/
noncomputable def bregmanProject (δ' : ℝ) (w : BitString n → ℝ) : BitString n → ℝ :=
  if h : 0 < δ' ∧ δ' ≤ 1 ∧ ∀ x, 0 < w x then
    let ⟨hδ0, hδ1, hw⟩ := h
    fun x => min (1 / (δ' * 2 ^ n)) (bregmanScale hδ0 hδ1 hw * w x)
  else
    fun _ => 1 / (2 ^ n : ℝ)

private theorem bregmanProject_eq {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    {w : BitString n → ℝ} (hw : ∀ x, 0 < w x) (x : BitString n) :
    bregmanProject δ' w x = min (1 / (δ' * 2 ^ n)) (bregmanScale hδ0 hδ1 hw * w x) := by
  dsimp only [bregmanProject]
  rw [dite_eq_left ⟨hδ0, hδ1, hw⟩]

/-- Outside `0 < δ' ≤ 1` and strictly positive weights `w`, `bregmanProject δ' w` defaults to
the uniform distribution `fun _ => 1 / (2 ^ n : ℝ)`. -/
theorem bregmanProject_of_not {δ' : ℝ} {w : BitString n → ℝ}
    (h : ¬ (0 < δ' ∧ δ' ≤ 1 ∧ ∀ x, 0 < w x)) :
    bregmanProject δ' w = fun _ => 1 / (2 ^ n : ℝ) := by
  rw [bregmanProject, dite_eq_right fun hc => absurd hc h]

/-- The Bregman projection of a strictly positive vector is strictly positive everywhere. -/
theorem bregmanProject_pos {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    {w : BitString n → ℝ} (hw : ∀ x, 0 < w x) (x : BitString n) :
    0 < bregmanProject δ' w x := by
  rw [bregmanProject_eq hδ0 hδ1 hw]
  exact lt_min (by positivity) (mul_pos (bregmanScale_pos hδ0 hδ1 hw) (hw x))

/-- The Bregman projection onto `IsSmoothDist δ'` belongs to `IsSmoothDist δ'`. -/
theorem bregmanProject_isSmoothDist {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    {w : BitString n → ℝ} (hw : ∀ x, 0 < w x) :
    IsSmoothDist δ' (bregmanProject δ' w) :=
  ⟨fun x => ⟨(bregmanProject_pos hδ0 hδ1 hw x).le, by
      rw [bregmanProject_eq hδ0 hδ1 hw]
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq
        (mul_one_div_cancel (by positivity))⟩,
    by simpa only [bregmanProject_eq hδ0 hδ1 hw] using bregmanScale_sum hδ0 hδ1 hw⟩

/-- The Bregman projection is a capped scaling: for `0 < δ' ≤ 1` and strictly positive `w` there
is `c > 0` with `bregmanProject δ' w x = min (1 / (δ' 2 ^ n)) (c * w x)` for every `x`. -/
theorem bregmanProject_eq_min_mul {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    {w : BitString n → ℝ} (hw : ∀ x, 0 < w x) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, bregmanProject δ' w x = min (1 / (δ' * 2 ^ n)) (c * w x) :=
  ⟨bregmanScale hδ0 hδ1 hw, bregmanScale_pos hδ0 hδ1 hw, bregmanProject_eq hδ0 hδ1 hw⟩

/-- **Generalized Pythagorean inequality with slack for KL-Bregman projection**
([BarakHardtKale2009], Theorem 3.1): for `0 < δ'`, every `p*` in `IsSmoothDist δ'` (forcing
`δ' ≤ 1`), and positive weights `q`, with `p := bregmanProject δ' q` and normalized distribution
`r x := q x / ∑ y, q y`, `klDiv p* p + klDiv p r ≤ klDiv p* q + log (∑ y, q y)`. -/
theorem klDiv_pythagorean_add {δ' : ℝ} (hδ0 : 0 < δ')
    {pStar q : BitString n → ℝ} (hpStar : IsSmoothDist δ' pStar) (hq : ∀ x, 0 < q x) :
    klDiv pStar (bregmanProject δ' q) +
      klDiv (bregmanProject δ' q) (fun x => q x / ∑ y, q y) ≤
      klDiv pStar q + Real.log (∑ y, q y) := by
  have hδ1 : δ' ≤ 1 := hpStar.le_one
  set p := bregmanProject δ' q
  set c := bregmanScale hδ0 hδ1 hq
  set Z := ∑ y, q y
  have hZ : 0 < Z := sum_pos (fun y _ => hq y) univ_nonempty
  have hp_pos (x : BitString n) : 0 < p x := bregmanProject_pos hδ0 hδ1 hq x
  set r : BitString n → ℝ := fun x => q x / Z
  set θ := Real.log (c * Z)
  have hterm (x : BitString n) : 0 ≤ (pStar x - p x) * (Real.log (p x / r x) - θ) := by
    have hpeq : p x = min (1 / (δ' * 2 ^ n)) (c * q x) := bregmanProject_eq hδ0 hδ1 hq x
    rcases le_total (c * q x) (1 / (δ' * 2 ^ n)) with hle | hge
    · have hratio : p x / r x = c * Z := by
        rw [hpeq, min_eq_right hle]
        dsimp only [r]
        field_simp [hZ.ne', (hq x).ne']
      rw [hratio, sub_self, mul_zero]
    · have hpx : p x = 1 / (δ' * 2 ^ n) := hpeq.trans (min_eq_left hge)
      refine mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.2 <| hpx ▸ (le_div_iff₀' (by positivity)).2 (hpStar.1 x).2)
        (sub_nonpos.2 <| Real.log_le_log (div_pos (hp_pos x) (div_pos (hq x) hZ)) <| by
          dsimp only [r]
          rw [hpx, div_div_eq_mul_div, div_le_iff₀ (hq x)]
          nlinarith)
  have hdiff : klDiv pStar q + Real.log Z - klDiv pStar p - klDiv p r =
      ∑ x, (pStar x - p x) * (Real.log (p x / r x) - θ) := by
    have hlogZ : Real.log Z = ∑ x, pStar x * Real.log Z := by rw [← sum_mul, hpStar.2, one_mul]
    rw [klDiv, klDiv, klDiv, hlogZ, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    have hθ0 : ∑ x, θ * (pStar x - p x) = 0 := by
      rw [← mul_sum, sum_sub_distrib, hpStar.2, (bregmanProject_isSmoothDist hδ0 hδ1 hq).2,
        sub_self, mul_zero]
    calc _ = ∑ x, ((pStar x - p x) * (Real.log (p x / r x) - θ) + θ * (pStar x - p x)) :=
          sum_congr rfl fun x _ => by
            rw [ite_eq_right (hp_pos x).ne']
            split_ifs with hs0
            · rw [hs0]
              ring
            · have hps : 0 < pStar x := (hpStar.1 x).1.lt_of_ne' hs0
              rw [Real.log_div hps.ne' (hq x).ne', Real.log_div hps.ne' (hp_pos x).ne',
                Real.log_div (hp_pos x).ne' (div_pos (hq x) hZ).ne', Real.log_div (hq x).ne' hZ.ne']
              ring
      _ = _ := by rw [sum_add_distrib, hθ0, add_zero]
  linarith [sum_nonneg (s := univ) fun x _ => hterm x]

/-- **Generalized Pythagorean inequality for KL-Bregman projection** ([BarakHardtKale2009],
Theorem 3.1): for `0 < δ'`, every `p*` in `IsSmoothDist δ'`, and positive weights `q`,
`klDiv p* (bregmanProject δ' q) ≤ klDiv p* q + log (∑ y, q y)`. -/
theorem klDiv_pythagorean {δ' : ℝ} (hδ0 : 0 < δ')
    {pStar q : BitString n → ℝ} (hpStar : IsSmoothDist δ' pStar) (hq : ∀ x, 0 < q x) :
    klDiv pStar (bregmanProject δ' q) ≤ klDiv pStar q + Real.log (∑ y, q y) := by
  have hZ : 0 < ∑ y, q y := sum_pos (fun y _ => hq y) univ_nonempty
  have hkl := klDiv_nonneg (fun x => (bregmanProject_pos hδ0 hpStar.le_one hq x).le)
    (fun x => div_pos (hq x) hZ) (bregmanProject_isSmoothDist hδ0 hpStar.le_one hq).2
    (by simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ hZ.ne'])
  linarith [klDiv_pythagorean_add hδ0 hpStar hq]

/-! ### Barak–Hardt–Kale smooth multiplicative-weights boosting loop -/

/-- Round-`t` smooth distribution generated by Barak–Hardt–Kale multiplicative updates with step
size `η` and exact KL-Bregman projections onto `IsSmoothDist δ'`. -/
@[expose] noncomputable def bregmanBoostDist (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) (δ' η : ℝ) : ℕ → BitString n → ℝ
  | 0 => fun _ => 1 / (2 ^ n : ℝ)
  | t + 1 =>
      let p := bregmanBoostDist f next δ' η t
      let M := fun x => δ' * 2 ^ n * p x
      let h := next M
      bregmanProject δ' fun x => p x * Real.exp (-(η * if h x = f x then (1 : ℝ) else 0))

/-- Round-`t` `δ'`-dense `[0, 1]`-valued measure `M_t x = δ' 2 ^ n · p_t x`. -/
@[expose] noncomputable def bregmanBoostMeasure (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) (δ' η : ℝ) (t : ℕ) : BitString n → ℝ :=
  fun x => δ' * 2 ^ n * bregmanBoostDist f next δ' η t x

/-- Predictor returned by the oracle/adversary on round `t` of smooth boosting. -/
@[expose] noncomputable def bregmanBoostPredictor (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) (δ' η : ℝ) (t : ℕ) : BooleanFunction n :=
  next (bregmanBoostMeasure f next δ' η t)

/-- Every round distribution `bregmanBoostDist` is strictly positive on every input. -/
theorem bregmanBoostDist_pos (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    (η : ℝ) : ∀ t x, 0 < bregmanBoostDist f next δ' η t x
  | 0, _ => by simp only [bregmanBoostDist]; positivity
  | t + 1, x => bregmanProject_pos hδ0 hδ1
      (fun y => mul_pos (bregmanBoostDist_pos f next hδ0 hδ1 η t y) (Real.exp_pos _)) x

/-- Every round distribution `bregmanBoostDist` lies in the `δ'`-smooth polytope
`IsSmoothDist δ'`. -/
theorem bregmanBoostDist_isSmoothDist (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    (η : ℝ) : ∀ t, IsSmoothDist δ' (bregmanBoostDist f next δ' η t)
  | 0 => isSmoothDist_uniform hδ1
  | t + 1 => bregmanProject_isSmoothDist hδ0 hδ1
      fun y => mul_pos (bregmanBoostDist_pos f next hδ0 hδ1 η t y) (Real.exp_pos _)

/-- Every round measure `bregmanBoostMeasure` takes values in `[0, 1]`. -/
theorem bregmanBoostMeasure_mem_Icc (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    (η : ℝ) (t : ℕ) (x : BitString n) :
    bregmanBoostMeasure f next δ' η t x ∈ Set.Icc (0 : ℝ) 1 := by
  have hp := (bregmanBoostDist_isSmoothDist f next hδ0 hδ1 η t).1 x
  exact ⟨mul_nonneg (by positivity) hp.1, hp.2⟩

/-- Every round measure `bregmanBoostMeasure` has exact total mass `δ' * 2 ^ n`. -/
theorem sum_bregmanBoostMeasure (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ' : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    (η : ℝ) (t : ℕ) :
    ∑ x, bregmanBoostMeasure f next δ' η t x = δ' * 2 ^ n := by
  dsimp only [bregmanBoostMeasure]
  rw [← mul_sum, (bregmanBoostDist_isSmoothDist f next hδ0 hδ1 η t).2, mul_one]

/-- **Single-round KL progress** for `bregmanBoostDist`: for any comparator `p*` in
`IsSmoothDist δ'` and any `η ≥ 0`,
`klDiv p* p_{t+1} - klDiv p* p_t ≤ η * ⟨p*, a_t⟩ - η * ⟨p_t, a_t⟩ + η ^ 2 / 2`. -/
private theorem bregmanBoost_kl_step (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ' η : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    (hη : 0 ≤ η) {pStar : BitString n → ℝ} (hpStar : IsSmoothDist δ' pStar) (t : ℕ) :
    let p := bregmanBoostDist f next δ' η t
    let pNext := bregmanBoostDist f next δ' η (t + 1)
    let h := bregmanBoostPredictor f next δ' η t
    klDiv pStar pNext - klDiv pStar p ≤
      η * (∑ x with h x = f x, pStar x) - η * (∑ x with h x = f x, p x) + η ^ 2 / 2 := by
  intro p pNext h
  set q : BitString n → ℝ := fun x => p x * Real.exp (-(η * if h x = f x then 1 else 0))
  have hp_pos : ∀ x, 0 < p x := bregmanBoostDist_pos f next hδ0 hδ1 η t
  have hq_pos : ∀ x, 0 < q x := fun x => mul_pos (hp_pos x) (Real.exp_pos _)
  have hpyth : klDiv pStar pNext ≤ klDiv pStar q + Real.log (∑ x, q x) :=
    klDiv_pythagorean hδ0 hpStar hq_pos
  have hq_diff : klDiv pStar q - klDiv pStar p = η * (∑ x with h x = f x, pStar x) := by
    rw [klDiv, klDiv, ← sum_sub_distrib, sum_filter, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases hs0 : pStar x = 0
    · simp [hs0]
    · have hps : 0 < pStar x := (hpStar.1 x).1.lt_of_ne' hs0
      by_cases hhf : h x = f x
      · simp only [hs0, hhf, ↓reduceIte, q, mul_one]
        rw [Real.log_div hps.ne' (mul_pos (hp_pos x) (Real.exp_pos _)).ne',
          Real.log_div hps.ne' (hp_pos x).ne', Real.log_mul (hp_pos x).ne' (Real.exp_pos _).ne',
          Real.log_exp]
        ring
      · simp [q, hs0, hhf]
  have hZ_bound : ∑ x, q x ≤ 1 - η * (∑ x with h x = f x, p x) + η ^ 2 / 2 :=
    (sum_le_sum (g := fun x => p x * (1 + η ^ 2 / 2) - η * if h x = f x then p x else 0)
      fun x _ => by
      dsimp only [q]
      split_ifs with hhf
      · have := mul_le_mul_of_nonneg_left
          (Real.exp_neg_le_one_sub_add_sq_div_two hη) (hp_pos x).le
        rw [mul_one]
        linarith
      · rw [mul_zero, neg_zero, Real.exp_zero, mul_one]
        nlinarith [sq_nonneg η, hp_pos x]).trans_eq <| by
      rw [sum_sub_distrib, ← sum_mul, ← mul_sum, sum_filter,
        (bregmanBoostDist_isSmoothDist f next hδ0 hδ1 η t).2]
      ring
  linarith [Real.log_le_sub_one_of_pos (sum_pos (fun x _ => hq_pos x) univ_nonempty)]

/-- **Barak–Hardt–Kale KL regret bound** ([BarakHardtKale2009]): over `T` smooth boosting rounds
with learning rate `η > 0` and density cap `0 < δ' ≤ 1`, every `p*` in `IsSmoothDist δ'`
satisfies `∑ t < T, ⟨p_t, a_t⟩ ≤ ∑ t < T, ⟨p*, a_t⟩ + (η / 2) * T + log (1 / δ') / η`. -/
theorem bregmanBoost_kl_regret (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ' η : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1)
    (hη : 0 < η) (T : ℕ) {pStar : BitString n → ℝ} (hpStar : IsSmoothDist δ' pStar) :
    ∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' η t x = f x,
        bregmanBoostDist f next δ' η t x ≤
      ∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' η t x = f x, pStar x +
        (η / 2) * T + Real.log (1 / δ') / η := by
  have htel : klDiv pStar (bregmanBoostDist f next δ' η T) -
      klDiv pStar (bregmanBoostDist f next δ' η 0) ≤
      η * (∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' η t x = f x, pStar x) -
        η * (∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' η t x = f x,
          bregmanBoostDist f next δ' η t x) + (η ^ 2 / 2) * T := by
    rw [← sum_range_sub (fun t => klDiv pStar (bregmanBoostDist f next δ' η t)) T]
    calc _ ≤ ∑ t ∈ range T, (η * (∑ x with bregmanBoostPredictor f next δ' η t x = f x, pStar x) -
            η * (∑ x with bregmanBoostPredictor f next δ' η t x = f x,
              bregmanBoostDist f next δ' η t x) + η ^ 2 / 2) :=
          sum_le_sum fun t _ => bregmanBoost_kl_step f next hδ0 hδ1 hη.le hpStar t
      _ = _ := by
          simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range,
            nsmul_eq_mul]
          ring
  have h0 : klDiv pStar (bregmanBoostDist f next δ' η 0) ≤ Real.log (1 / δ') :=
    klDiv_uniform_le hδ0 hpStar
  have hT := klDiv_nonneg (fun x => (hpStar.1 x).1) (bregmanBoostDist_pos f next hδ0 hδ1 η T)
    hpStar.2 (bregmanBoostDist_isSmoothDist f next hδ0 hδ1 η T).2
  refine le_of_mul_le_mul_left ?_ hη
  rw [mul_add, mul_add, mul_div_cancel₀ _ hη.ne']
  nlinarith

/-- Core conversion from a strict smooth-boosting round-sum inequality on `bregmanBoostDist` to
strictly above-`1 / 2` average agreement on every `δ'`-dense measure `M`. -/
private theorem bregmanBoost_avg_agree_gt_of_round_sum (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ' ε : ℝ} {T : ℕ} (hδ0 : 0 < δ')
    (hδ1 : δ' ≤ 1) (hε : 0 < ε)
    (hsum_gt : (1 / 2 : ℝ) * T + (ε / 2) * T + Real.log (1 / δ') / ε <
      ∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' ε t x = f x,
        bregmanBoostDist f next δ' ε t x)
    {M : BitString n → ℝ} (hM01 : ∀ x, M x ∈ Set.Icc (0 : ℝ) 1)
    (hMmass : δ' * 2 ^ n ≤ ∑ x, M x) :
    (1 / 2 : ℝ) * T * ∑ x, M x <
      ∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' ε t x = f x, M x := by
  have hS : 0 < ∑ x, M x := lt_of_lt_of_le (by positivity) hMmass
  have hreg := bregmanBoost_kl_regret f next hδ0 hδ1 hε T (isSmoothDist_div_sum hδ0 hM01 hMmass)
  have hgt : (1 / 2 : ℝ) * T <
      (∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' ε t x = f x, M x) / ∑ y, M y := by
    simp only [div_eq_mul_inv, sum_mul] at hreg hsum_gt ⊢
    linarith
  exact (lt_div_iff₀ hS).1 hgt

/-- If each boosted round achieves non-strict agreement `(1 / 2 + ε) * ∑ M_t ≤ ∑_{h_t = f} M_t`
and `2 * log (1 / δ') < ε ^ 2 * T`, then the average agreement on every `δ'`-dense measure strictly
exceeds `1 / 2`. -/
private theorem bregmanBoost_avg_agree_gt_of_le (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ' ε : ℝ} {T : ℕ} (hδ0 : 0 < δ')
    (hδ1 : δ' ≤ 1) (hε : 0 < ε) (hT : 2 * Real.log (1 / δ') < ε ^ 2 * T)
    (hround : ∀ t < T, (1 / 2 + ε) * ∑ x, bregmanBoostMeasure f next δ' ε t x ≤
      ∑ x with bregmanBoostPredictor f next δ' ε t x = f x, bregmanBoostMeasure f next δ' ε t x)
    {M : BitString n → ℝ} (hM01 : ∀ x, M x ∈ Set.Icc (0 : ℝ) 1)
    (hMmass : δ' * 2 ^ n ≤ ∑ x, M x) :
    (1 / 2 : ℝ) * T * ∑ x, M x <
      ∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' ε t x = f x, M x := by
  have hsum : (1 / 2 + ε) * T ≤ ∑ t ∈ range T,
      ∑ x with bregmanBoostPredictor f next δ' ε t x = f x, bregmanBoostDist f next δ' ε t x := by
    rw [show (1 / 2 + ε) * T = ∑ _t ∈ range T, (1 / 2 + ε) by
      rw [sum_const, card_range, nsmul_eq_mul, mul_comm]]
    refine sum_le_sum fun t ht => le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < δ' * 2 ^ n)
    have hr := hround t (mem_range.1 ht)
    rw [sum_bregmanBoostMeasure f next hδ0 hδ1, mul_comm (1 / 2 + ε)] at hr
    simpa only [bregmanBoostMeasure, ← mul_sum] using hr
  have hlog : Real.log (1 / δ') / ε < (ε / 2) * T := (div_lt_iff₀ hε).2 (by nlinarith)
  exact bregmanBoost_avg_agree_gt_of_round_sum f next hδ0 hδ1 hε (by linarith) hM01 hMmass

/-- Variant of `bregmanBoost_avg_agree_gt_of_le` under strict round advantage `<` and the
non-strict round condition `2 * log (1 / δ') ≤ ε ^ 2 * T`. -/
private theorem bregmanBoost_avg_agree_gt_of_lt (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ' ε : ℝ} {T : ℕ} (hδ0 : 0 < δ')
    (hδ1 : δ' ≤ 1) (hε : 0 < ε) (hT0 : 1 ≤ T) (hT : 2 * Real.log (1 / δ') ≤ ε ^ 2 * T)
    (hround : ∀ t < T, (1 / 2 + ε) * ∑ x, bregmanBoostMeasure f next δ' ε t x <
      ∑ x with bregmanBoostPredictor f next δ' ε t x = f x, bregmanBoostMeasure f next δ' ε t x)
    {M : BitString n → ℝ} (hM01 : ∀ x, M x ∈ Set.Icc (0 : ℝ) 1)
    (hMmass : δ' * 2 ^ n ≤ ∑ x, M x) :
    (1 / 2 : ℝ) * T * ∑ x, M x <
      ∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next δ' ε t x = f x, M x := by
  have hsum : (1 / 2 + ε) * T < ∑ t ∈ range T,
      ∑ x with bregmanBoostPredictor f next δ' ε t x = f x, bregmanBoostDist f next δ' ε t x := by
    rw [show (1 / 2 + ε) * T = ∑ _t ∈ range T, (1 / 2 + ε) by
      rw [sum_const, card_range, nsmul_eq_mul, mul_comm]]
    refine sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) fun t ht =>
      lt_of_mul_lt_mul_left ?_ (by positivity : (0 : ℝ) ≤ δ' * 2 ^ n)
    have hr := hround t (mem_range.1 ht)
    rw [sum_bregmanBoostMeasure f next hδ0 hδ1, mul_comm (1 / 2 + ε)] at hr
    simpa only [bregmanBoostMeasure, ← mul_sum] using hr
  have hlog : Real.log (1 / δ') / ε ≤ (ε / 2) * T := (div_le_iff₀ hε).2 (by nlinarith)
  exact bregmanBoost_avg_agree_gt_of_round_sum f next hδ0 hδ1 hε (by linarith) hM01 hMmass

/-! ### Paired-threshold conversion from `2δ`-dense boosting to `< δ` error -/

/-- Disagreement count characterization for complementary thresholds `j` and `T + 1 - j` when
`j ≤ T`. -/
private lemma threshold_pair_disagree_iff (f : BooleanFunction n) {T : ℕ}
    (h : Fin T → BooleanFunction n) {j : ℕ} (hj : j ≤ T) (x : BitString n) :
    let α : ℕ := #{l : Fin T | h l x = f x}
    (threshold T j (fun l => h l x) ≠ f x ↔ (if f x = true then α < j else α ≤ T - j)) ∧
      (threshold T (T + 1 - j) (fun l => h l x) ≠ f x ↔
        (if f x = true then α ≤ T - j else α < j)) := by
  have hcT : BitString.weight (fun l : Fin T => h l x) ≤ T := by
    simpa [Fintype.card_fin] using BitString.weight_le (fun l : Fin T => h l x)
  cases hfx : f x
  · have hsum : BitString.weight (fun l : Fin T => h l x) + #{l : Fin T | h l x = false} = T := by
      simpa [BitString.weight, Bool.not_eq_true] using
        card_filter_add_card_filter_not (s := univ) (fun l : Fin T => h l x = true)
    simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, Bool.not_eq_false, threshold_eq_true_iff]
    constructor <;> omega
  · have hα : #{l : Fin T | h l x = true} = BitString.weight (fun l : Fin T => h l x) := by
      simp [BitString.weight]
    simp only [↓reduceIte, ne_eq, threshold_eq_true_iff, not_le, hα]
    constructor <;> constructor <;> omega

/-- Helper for sorted-tuple pairing: given `m` weights `1, …, 1, r` (`r ∈ [0, 1]`) and a sequence
`a : ℕ → ℝ` bounded pairwise by `a i + a (m - 1 - i) ≤ T` and midpoint `a 0 ≤ T / 2`, we have
`2 * ∑ i < m, w i * a i ≤ T * ∑ i < m, w i`. -/
private theorem pairing_weighted_sum_le {m : ℕ} (hm_pos : 1 ≤ m) {r T : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (a : ℕ → ℝ) (ha0 : a 0 ≤ T / 2)
    (hpair : ∀ i < m, a i + a (m - 1 - i) ≤ T) :
    let w : ℕ → ℝ := fun i => if i + 1 < m then 1 else if i + 1 = m then r else 0
    2 * ∑ i ∈ range m, w i * a i ≤ T * ∑ i ∈ range m, w i := by
  intro w
  have hrev (g : ℕ → ℝ) : ∑ i ∈ range m, g (m - 1 - i) = ∑ i ∈ range m, g i := by
    simpa only [Nat.add_comm] using Finset.sum_range_reflect g m
  have hterm (i : ℕ) (hi : i ∈ range m) :
      2 * (w i * a i + w (m - 1 - i) * a (m - 1 - i)) ≤ T * (w i + w (m - 1 - i)) := by
    rw [mem_range] at hi
    have hpi := hpair i hi
    rcases eq_or_ne i 0 with rfl | hi0
    · simp only [Nat.sub_zero, w] at hpi ⊢
      split_ifs <;> first | nlinarith | omega
    · rcases eq_or_ne i (m - 1) with rfl | him
      · simp only [Nat.sub_self, w] at hpi ⊢
        split_ifs <;> first | nlinarith | omega
      · simp only [w, show i + 1 < m by omega, show m - 1 - i + 1 < m by omega, ↓reduceIte]
        linarith
  have h4 : 4 * ∑ i ∈ range m, w i * a i ≤ 2 * T * ∑ i ∈ range m, w i :=
    calc 4 * ∑ i ∈ range m, w i * a i
        = ∑ i ∈ range m, 2 * (w i * a i + w (m - 1 - i) * a (m - 1 - i)) := by
          rw [← mul_sum, sum_add_distrib, hrev (fun i => w i * a i)]
          ring
      _ ≤ ∑ i ∈ range m, T * (w i + w (m - 1 - i)) := sum_le_sum hterm
      _ = 2 * T * ∑ i ∈ range m, w i := by
          rw [← mul_sum, sum_add_distrib, hrev w]
          ring
  linarith

/-- Sorted-index count bound: if `xs : Fin N ≃ BitString n` makes `i ↦ α (xs i)` monotone and
every element of `{x | P x}` has `α x < α (xs i)`, then `#{x | P x} ≤ i.val`. -/
private theorem card_filter_le_idx_of_monotone {N : ℕ} {α : BitString n → ℕ}
    {xs : Fin N ≃ BitString n} (hmono : Monotone fun i => α (xs i))
    (P : BitString n → Prop) [DecidablePred P] (i : Fin N)
    (hcut : ∀ x, P x → α x < α (xs i)) :
    #{x | P x} ≤ i.val := by
  have hbij : #{x | P x} = #{j : Fin N | P (xs j)} := card_equiv xs.symm fun _ => by simp
  rw [hbij, ← Fin.card_Iio i]
  refine card_le_card fun j hj => mem_Iio.2 ?_
  by_contra! hij
  have := hcut (xs j) (mem_filter.1 hj).2
  have hm : α (xs i) ≤ α (xs j) := hmono hij
  omega

/-- Complementary-threshold pairing along the sorted agreement order: if every threshold
`j ≤ T + 1` disagrees with `f` on at least `δ * 2 ^ n` inputs, then in the sorted order `xs` of
agreement counts `α x = #{l | h l x = f x}`, the first `m = ⌈2 δ 2 ^ n⌉` entries satisfy both
`α (xs i) ≤ T / 2` (for `2 * i < m`) and `α (xs i) + α (xs j) ≤ T` (for `i + j = m - 1`). -/
private theorem sorted_agreement_pair_bound (f : BooleanFunction n) {T : ℕ}
    (h : Fin T → BooleanFunction n) {δ : ℝ} {xs : Fin (2 ^ n) ≃ BitString n}
    (hmono : Monotone fun i => #{l : Fin T | h l (xs i) = f (xs i)})
    (hall : ∀ j ≤ T + 1, δ * 2 ^ n ≤ (#{x | threshold T j (fun l => h l x) ≠ f x} : ℝ)) :
    let α : BitString n → ℕ := fun x => #{l : Fin T | h l x = f x}
    let m : ℕ := Nat.ceil (2 * δ * (2 ^ n : ℕ))
    (∀ i : Fin (2 ^ n), 2 * i.val < m → α (xs i) ≤ T / 2) ∧
    (∀ i : Fin (2 ^ n), i.val < m → ∀ j : Fin (2 ^ n), j.val = m - 1 - i.val →
      α (xs i) + α (xs j) ≤ T) := by
  intro α m
  have hpair_sum (j : ℕ) (hj : j ≤ T) : m ≤ #{x | α x < j} + #{x | α x ≤ T - j} := by
    have hcard_eq : #{x | threshold T j (fun l => h l x) ≠ f x} +
        #{x | threshold T (T + 1 - j) (fun l => h l x) ≠ f x} =
        #{x | α x < j} + #{x | α x ≤ T - j} := by
      simp only [card_filter, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      have hp := threshold_pair_disagree_iff f h hj x
      cases hfx : f x
      · simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hp
        simp only [hp.1, hp.2, α, hfx, Nat.add_comm]
      · simp only [hfx, ↓reduceIte] at hp
        simp only [hp.1, hp.2, α, hfx]
    have hceil : m ≤ #{x | threshold T j (fun l => h l x) ≠ f x} +
        #{x | threshold T (T + 1 - j) (fun l => h l x) ≠ f x} :=
      Nat.ceil_le.2 (by cast_linarith [hall j (by omega), hall (T + 1 - j) (by omega)])
    omega
  have hmid_count : (m + 1) / 2 ≤ #{x | α x ≤ T / 2} := by
    rcases Nat.even_or_odd T with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hp := hpair_sum q (by omega)
      have hsub : #{x | α x < q} ≤ #{x | α x ≤ q} :=
        card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.le⟩
      rw [show T - q = q by omega] at hp
      rw [show T / 2 = q by omega]
      omega
    · have hsm_eq : #{x | threshold T (q + 1) (fun l => h l x) ≠ f x} = #{x | α x ≤ q} :=
        congrArg card <| filter_congr fun x _ => by
          have hp := (threshold_pair_disagree_iff f h (j := q + 1) (by omega) x).1
          cases hfx : f x <;> simpa only [hfx, α, Bool.false_eq_true, ↓reduceIte,
            Nat.lt_add_one_iff, show T - (q + 1) = q by omega] using hp
      have hceil_half : Nat.ceil (δ * (2 ^ n : ℕ)) ≤ #{x | α x ≤ q} :=
        Nat.ceil_le.2 (hsm_eq ▸ by simpa using hall (q + 1) (by omega))
      have hceil_le : m ≤ 2 * Nat.ceil (δ * (2 ^ n : ℕ)) :=
        Nat.ceil_le.2 (by cast_linarith [Nat.le_ceil (δ * (2 ^ n : ℕ))])
      rw [show T / 2 = q by omega]
      omega
  have hmid_idx (i : Fin (2 ^ n)) (hi : 2 * i.val < m) : α (xs i) ≤ T / 2 := by
    by_contra hgt
    have := card_filter_le_idx_of_monotone (α := α) hmono (fun x => α x ≤ T / 2) i (by omega)
    omega
  refine ⟨hmid_idx, fun i hi j hj => ?_⟩
  wlog h2i : 2 * i.val < m generalizing i j
  · rw [add_comm]
    exact this j (by omega) i (by omega) (by omega)
  have hα_mid : α (xs i) ≤ T / 2 := hmid_idx i h2i
  have hps := hpair_sum (α (xs i)) (hα_mid.trans (Nat.div_le_self T 2))
  have h1 := card_filter_le_idx_of_monotone (α := α) hmono (fun x => α x < α (xs i)) i fun _ h => h
  by_contra! hbad
  have h2 := card_filter_le_idx_of_monotone (α := α) hmono (fun x => α x ≤ T - α (xs i)) j
    (by omega)
  omega

/-- **Core Holenstein–Barak–Hardt–Kale threshold-pairing theorem**: if a collection of `T`
predictors beats `1 / 2` in average agreement on every `2 δ`-dense measure `M`, then at least one
threshold `j ≤ T + 1` of the predictors has disagreement count strictly below `δ * 2 ^ n`. -/
private theorem exists_threshold_card_ne_lt_of_forall_smooth (f : BooleanFunction n) {T : ℕ}
    (h : Fin T → BooleanFunction n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hsmooth : ∀ M : BitString n → ℝ, (∀ x, M x ∈ Set.Icc (0 : ℝ) 1) →
      2 * δ * 2 ^ n ≤ ∑ x, M x →
      (1 / 2 : ℝ) * T * ∑ x, M x < ∑ t : Fin T, ∑ x with h t x = f x, M x) :
    ∃ j ≤ T + 1, (#{x | threshold T j (fun l => h l x) ≠ f x} : ℝ) < δ * 2 ^ n := by
  by_contra! hall
  let α : BitString n → ℕ := fun x => #{l : Fin T | h l x = f x}
  let N : ℕ := 2 ^ n
  have hN_pos : 0 < N := pow_pos (by decide) n
  let e : Fin N ≃ BitString n := (BitString.equivFin n).symm
  let xs : Fin N ≃ BitString n := (Tuple.sort fun i => α (e i)).trans e
  have hmono : Monotone fun i => α (xs i) := Tuple.monotone_sort fun i => α (e i)
  let m : ℕ := Nat.ceil (2 * δ * N)
  have hm_pos : 1 ≤ m := Nat.one_le_ceil_iff.2 (by positivity)
  have hm_le_N : m ≤ N := Nat.ceil_le.2 (by nlinarith [show (0 : ℝ) < N by positivity])
  obtain ⟨hmid_idx, hpair_idx⟩ := sorted_agreement_pair_bound f h hmono hall
  let r : ℝ := 2 * δ * N - (m - 1 : ℕ)
  have hr_mem : r ∈ Set.Ioc (0 : ℝ) 1 := by
    have hm_lt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * δ * N)
    dsimp only [r]
    rw [Nat.cast_sub hm_pos, Nat.cast_one]
    exact ⟨by linarith, by linarith [Nat.le_ceil (2 * δ * (N : ℝ))]⟩
  let w : ℕ → ℝ := fun i => if i + 1 < m then 1 else if i + 1 = m then r else 0
  have hw_zero_tail (g : ℕ → ℝ) :
      ∑ i : Fin N, w i.val * g i.val = ∑ i ∈ range m, w i * g i := by
    rw [Fin.sum_univ_eq_sum_range (fun i => w i * g i) N, ← sum_range_add_sum_Ico _ hm_le_N,
      sum_eq_zero (s := Ico m N), add_zero]
    intro i hi
    rw [mem_Ico] at hi
    simp [w, show ¬i + 1 < m by omega, show ¬i + 1 = m by omega]
  have hw_sum : ∑ i ∈ range m, w i = 2 * δ * N := by
    rw [show m = (m - 1) + 1 by omega, sum_range_succ,
      sum_congr rfl fun i hi => show w i = 1 by
        have := mem_range.1 hi
        simp [w, show i + 1 < m by omega],
      sum_const, card_range, nsmul_eq_mul, mul_one,
      show w (m - 1) = r by simp [w, show m - 1 + 1 = m by omega]]
    dsimp only [r]
    ring
  let M : BitString n → ℝ := fun x => w (xs.symm x).val
  have hw_eq_M : ∑ x, M x = ∑ i ∈ range m, w i := by
    rw [← Equiv.sum_comp xs, ← show ∑ i : Fin N, w i.val = ∑ i ∈ range m, w i by
      simpa only [mul_one] using hw_zero_tail fun _ => 1]
    exact sum_congr rfl fun i _ => by simp only [M, Equiv.symm_apply_apply]
  have hgood := hsmooth M (fun x => by
      dsimp only [M, w]
      split_ifs <;> constructor <;> linarith [hr_mem.1, hr_mem.2])
    (by simp [hw_eq_M, hw_sum, N])
  let a : ℕ → ℝ := fun i => if hi : i < N then (α (xs ⟨i, hi⟩) : ℝ) else 0
  have hswap : (∑ t : Fin T, ∑ x with h t x = f x, M x) = ∑ i ∈ range m, w i * a i := by
    calc (∑ t : Fin T, ∑ x with h t x = f x, M x)
        = ∑ x, M x * (α x : ℝ) := by
          simp_rw [sum_filter]
          rw [sum_comm]
          exact sum_congr rfl fun x _ => by
            simp only [α, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
              mul_sum, mul_ite, mul_one, mul_zero]
      _ = ∑ i : Fin N, w i.val * a i.val := by
          rw [← Equiv.sum_comp xs]
          exact sum_congr rfl fun i _ => by
            simp only [M, a, Equiv.symm_apply_apply, i.isLt, ↓reduceDIte]
      _ = ∑ i ∈ range m, w i * a i := hw_zero_tail a
  have ha0 : a 0 ≤ (T : ℝ) / 2 := by
    have hmid0 : α (xs ⟨0, hN_pos⟩) ≤ T / 2 :=
      hmid_idx ⟨0, hN_pos⟩ (by dsimp only [m, N] at hm_pos; dsimp only; omega)
    simp only [a, hN_pos, ↓reduceDIte]
    cast_linarith [show 2 * α (xs ⟨0, hN_pos⟩) ≤ T by omega]
  have ha_pair (i : ℕ) (hi : i < m) : a i + a (m - 1 - i) ≤ T := by
    simp only [a, show i < N by omega, show m - 1 - i < N by omega, ↓reduceDIte]
    exact_mod_cast hpair_idx ⟨i, by omega⟩ hi ⟨m - 1 - i, by omega⟩ rfl
  have hpair_le : 2 * ∑ i ∈ range m, w i * a i ≤ (T : ℝ) * ∑ i ∈ range m, w i :=
    pairing_weighted_sum_le hm_pos hr_mem.1.le hr_mem.2 a ha0 ha_pair
  rw [hw_eq_M, hswap] at hgood
  linarith

private theorem bregmanBoost_exists_threshold_agree_of_avg (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ ε : ℝ} {T : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (havg : ∀ M : BitString n → ℝ, (∀ x, M x ∈ Set.Icc (0 : ℝ) 1) →
      2 * δ * 2 ^ n ≤ ∑ x, M x →
      (1 / 2 : ℝ) * T * ∑ x, M x <
        ∑ t ∈ range T, ∑ x with bregmanBoostPredictor f next (2 * δ) ε t x = f x, M x) :
    ∃ j ≤ T + 1, 1 - δ < (#{x | threshold T j
      (fun l : Fin T => bregmanBoostPredictor f next (2 * δ) ε l.val x) = f x} : ℝ) / 2 ^ n := by
  obtain ⟨j, hj, hj_lt⟩ := exists_threshold_card_ne_lt_of_forall_smooth f
    (fun l : Fin T => bregmanBoostPredictor f next (2 * δ) ε l.val) hδ0 hδ1 fun M hM01 hMmass => by
      rw [Fin.sum_univ_eq_sum_range (fun t =>
        ∑ x with bregmanBoostPredictor f next (2 * δ) ε t x = f x, M x) T]
      exact havg M hM01 hMmass
  refine ⟨j, hj, (lt_div_iff₀ (by positivity)).2 ?_⟩
  have hsplit := card_filter_add_card_filter_not (s := univ) fun x =>
    threshold T j (fun l : Fin T => bregmanBoostPredictor f next (2 * δ) ε l.val x) = f x
  simp only [card_univ, BitString.card] at hsplit
  cast_linarith [hsplit]

/-! ### Optimal-density (`2δ` / `δ`-from-`δ/2`) hard-core measure and `O(log(1/δ) / ε²)` bounds -/

/-- Explicit round count `⌈2 log (1 / δ') / ε ^ 2⌉ + 1` for Barak–Hardt–Kale smooth boosting,
giving `T = O(log (1 / δ') / ε ^ 2)` rounds. -/
@[expose] noncomputable def bregmanRounds (δ' ε : ℝ) : ℕ :=
  Nat.ceil (2 * Real.log (1 / δ') / ε ^ 2) + 1

/-- `bregmanRounds` is always positive. -/
theorem one_le_bregmanRounds (δ' ε : ℝ) : 1 ≤ bregmanRounds δ' ε :=
  Nat.le_add_left 1 _

/-- `bregmanRounds δ' ε` satisfies the strict smooth-boosting round condition
`2 log (1 / δ') < ε ^ 2 * T` whenever `ε ≠ 0`. -/
theorem two_mul_log_lt_sq_mul_bregmanRounds {δ' ε : ℝ} (hε : ε ≠ 0) :
    2 * Real.log (1 / δ') < ε ^ 2 * bregmanRounds δ' ε := by
  rw [bregmanRounds, Nat.cast_add, Nat.cast_one]
  exact (div_lt_iff₀' (sq_pos_iff.2 hε)).1
    ((Nat.le_ceil (2 * Real.log (1 / δ') / ε ^ 2)).trans_lt (lt_add_one _))

/-- Quantitative upper bound `bregmanRounds δ' ε ≤ 2 log (1 / δ') / ε ^ 2 + 2` for `0 < δ' ≤ 1`
and `0 < ε`. -/
theorem bregmanRounds_le {δ' ε : ℝ} (hδ0 : 0 < δ') (hδ1 : δ' ≤ 1) (hε : 0 < ε) :
    (bregmanRounds δ' ε : ℝ) ≤ 2 * Real.log (1 / δ') / ε ^ 2 + 2 := by
  have hlog0 : 0 ≤ Real.log (1 / δ') := Real.log_nonneg ((one_le_div hδ0).2 hδ1)
  rw [bregmanRounds, Nat.cast_add, Nat.cast_one]
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * Real.log (1 / δ') / ε ^ 2)]

/-- Best-threshold index over `j ∈ {0, …, T + 1}` maximizing agreement with `f`, chosen by
`Classical.choose`; it reads all of `f`, so it is not an algorithm. -/
noncomputable def bregmanBoostBestThreshold (f : BooleanFunction n) {T : ℕ}
    (h : Fin T → BooleanFunction n) : ℕ :=
  Classical.choose <| (range (T + 2)).exists_max_image
    (fun j => #{x | threshold T j (fun l => h l x) = f x}) (nonempty_range_iff.2 (by omega))

/-- `bregmanBoostBestThreshold` lies in `{0, …, T + 1}`. -/
theorem bregmanBoostBestThreshold_le (f : BooleanFunction n) {T : ℕ}
    (h : Fin T → BooleanFunction n) :
    bregmanBoostBestThreshold f h ≤ T + 1 :=
  Nat.lt_succ_iff.1 <| mem_range.1 (Classical.choose_spec <| (range (T + 2)).exists_max_image
    (fun j => #{x | threshold T j (fun l => h l x) = f x}) (nonempty_range_iff.2 (by omega))).1

/-- `bregmanBoostBestThreshold` achieves at least the agreement of every threshold `j ≤ T + 1`. -/
theorem le_card_eq_bregmanBoostBestThreshold (f : BooleanFunction n) {T : ℕ}
    (h : Fin T → BooleanFunction n) {j : ℕ} (hj : j ≤ T + 1) :
    #{x | threshold T j (fun l => h l x) = f x} ≤
      #{x | threshold T (bregmanBoostBestThreshold f h) (fun l => h l x) = f x} :=
  (Classical.choose_spec <| (range (T + 2)).exists_max_image
    (fun k => #{x | threshold T k (fun l => h l x) = f x})
    (nonempty_range_iff.2 (by omega))).2 j (mem_range.mpr (by omega))

/-- Core boosting step combining per-round strict-advantage predictors into a threshold predictor
with complexity `≤ T s + min (2(T+1)²) (476(T+1))` beating `1 - δ` overall. -/
private theorem bregmanBoost_threshold_of_round_spec (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {s T : ℕ} {δ ε : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hε : 0 < ε) (hT0 : 1 ≤ T) (hT : 2 * Real.log (1 / (2 * δ)) ≤ ε ^ 2 * T)
    (hround : ∀ t < T,
      complexity interpretation (single (bregmanBoostPredictor f next (2 * δ) ε t)) ≤ s ∧
        (1 / 2 + ε) * ∑ x, bregmanBoostMeasure f next (2 * δ) ε t x <
          ∑ x with bregmanBoostPredictor f next (2 * δ) ε t x = f x,
            bregmanBoostMeasure f next (2 * δ) ε t x) :
    let j := bregmanBoostBestThreshold f
      (fun l : Fin T => bregmanBoostPredictor f next (2 * δ) ε l.val)
    let g : BooleanFunction n := fun x =>
      threshold T j fun l : Fin T => bregmanBoostPredictor f next (2 * δ) ε l.val x
    j ≤ T + 1 ∧
      complexity interpretation (single g) ≤ T * s + min (2 + T * (2 * (T + 2))) (476 * (T + 1)) ∧
      1 - δ < (#{x | g x = f x} : ℝ) / 2 ^ n := by
  have hδ'0 : 0 < 2 * δ := by positivity
  have hδ'1 : 2 * δ ≤ 1 := by linarith
  obtain ⟨j₀, hj₀, hgt₀⟩ := bregmanBoost_exists_threshold_agree_of_avg f next hδ0 hδ1
    fun _ hM01 hMmass => bregmanBoost_avg_agree_gt_of_lt f next hδ'0 hδ'1 hε hT0 hT
      (fun t ht => (hround t ht).2) hM01 hMmass
  let hvec : Fin T → BooleanFunction n :=
    fun l => bregmanBoostPredictor f next (2 * δ) ε l.val
  let j := bregmanBoostBestThreshold f hvec
  let g : BooleanFunction n := fun x => threshold T j fun l => hvec l x
  exact ⟨bregmanBoostBestThreshold_le f hvec,
    complexity_threshold_pi_le_min_of_le hvec fun l => (hround l.val l.isLt).1,
    lt_of_lt_of_le hgt₀ (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (le_card_eq_bregmanBoostBestThreshold f hvec hj₀)) (by positivity))⟩

/-- **Holenstein's optimal-density hard-core lemma** ([Holenstein2005], Lemma 2.1;
[BarakHardtKale2009]), measure form: let `0 < δ ≤ 1 / 2`, `0 < ε`, and `1 ≤ T` with
`2 log (1 / (2 δ)) ≤ ε ^ 2 * T`. If every De Morgan circuit of complexity at most
`T s + min (2(T+1)²) (476(T+1))` agrees with `f` on at most a `1 - δ` fraction of inputs, then `f`
has a hard-core measure of **optimal density `2 δ`** against circuits of size `s` with advantage
`ε`. -/
theorem exists_isHardCoreMeasure_two_mul {f : BooleanFunction n} {s T : ℕ} {δ ε : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hε : 0 < ε) (hT0 : 1 ≤ T) (hT : 2 * Real.log (1 / (2 * δ)) ≤ ε ^ 2 * T)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤ T * s + min (2 + T * (2 * (T + 2))) (476 * (T + 1)) →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ) :
    ∃ M, IsHardCoreMeasure f s (2 * δ) ε M := by
  by_contra hno
  have key (M : BitString n → ℝ) : ∃ g : BooleanFunction n,
      (∀ x, M x ∈ Set.Icc (0 : ℝ) 1) → 2 * δ * 2 ^ n ≤ ∑ x, M x →
        complexity interpretation (single g) ≤ s ∧
          (1 / 2 + ε) * ∑ x, M x < ∑ x with g x = f x, M x := by
    by_cases hM : (∀ x, M x ∈ Set.Icc (0 : ℝ) 1) ∧ 2 * δ * 2 ^ n ≤ ∑ x, M x
    · by_contra! hall
      exact hno ⟨M, hM.1, hM.2, fun g hg => (hall g).2.2 hg⟩
    · exact ⟨fun _ => false, fun h1 h2 => absurd ⟨h1, h2⟩ hM⟩
  choose next hnext using key
  obtain ⟨-, hcomp, hj_gt⟩ := bregmanBoost_threshold_of_round_spec f next hδ hδ1 hε hT0 hT
    fun t _ => hnext _ (bregmanBoostMeasure_mem_Icc f next (by positivity) (by linarith) ε t)
      (sum_bregmanBoostMeasure f next (by positivity) (by linarith) ε t).ge
  exact absurd (hf _ hcomp) (not_le_of_gt hj_gt)

/-! ### Optimal-density hard-core sets and sharper Yao XOR lemma -/

/-- **Holenstein's optimal-density hard-core lemma, set form** ([Holenstein2005], Lemma 2.1;
[BarakHardtKale2009]): from `δ`-hardness (`0 < δ < 1 / 2`) in `T` rounds with
`2 log (1 / (2 δ)) ≤ ε ^ 2 * T` and the
`CslibFrontier/Computability/Circuit/Boolean/HardCore/Set.lean` counting condition, `f` has a
hard-core set `H` of density `2 δ` (`#H ≥ 2 δ * 2 ^ n`) with advantage `ε + 2 γ`. -/
theorem exists_isHardCoreSet_two_mul {f : BooleanFunction n} {s T : ℕ} {δ ε γ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1 / 2) (hε : 0 < ε) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hT : 2 * Real.log (1 / (2 * δ)) ≤ ε ^ 2 * T)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤ T * s + min (2 + T * (2 * (T + 2))) (476 * (T + 1)) →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ)
    (hcount : ((computableFunctions n s).ncard + 1) *
      Real.exp (-2 * (γ * (2 * δ) * (1 - 2 * δ)) ^ 2 * 2 ^ n) < 1) :
    ∃ H, IsHardCoreSet f s (2 * δ) (ε + 2 * γ) H := by
  have hT0 : 1 ≤ T := by
    rcases Nat.eq_zero_or_pos T with rfl | hpos
    · have hlog : 0 < Real.log (1 / (2 * δ)) :=
        Real.log_pos ((one_lt_div (by positivity)).mpr (by linarith))
      simp only [Nat.cast_zero, mul_zero] at hT
      linarith
    · omega
  obtain ⟨M, hM⟩ := exists_isHardCoreMeasure_two_mul hδ hδ1.le hε hT0 hT hf
  exact hM.exists_isHardCoreSet (by positivity) (by linarith) hε.le hγ hγ1 hcount

/-- **Sharper Yao's XOR lemma** from Holenstein–Barak–Hardt–Kale boosting: under `δ`-hardness
(`0 < δ ≤ 1 / 2`) in `T = O(log (1 / δ) / ε ^ 2)` rounds (`2 log (1 / (2 δ)) ≤ ε ^ 2 * T`),
every circuit of size `s` agrees with `xorPower f k` on at most
`1 / 2 + ε + (1 / 2 - ε) (1 - 2 δ) ^ k` fraction of inputs, doubling the decay rate from
`1 - δ` to `1 - 2 δ` and reducing boosting round loss from `1 / (ε² δ²)` to `log (1 / δ) / ε²`. -/
theorem card_eq_xorPower_div_le_two_mul {f : BooleanFunction n} {s T : ℕ} {δ ε : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hT0 : 1 ≤ T)
    (hT : 2 * Real.log (1 / (2 * δ)) ≤ ε ^ 2 * T)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤
        T * (s + 3) + min (2 + T * (2 * (T + 2))) (476 * (T + 1)) →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ)
    (k : ℕ) {g : BooleanFunction (k * n)} (hg : complexity interpretation (single g) ≤ s) :
    (#{x | g x = xorPower f k x} : ℝ) / 2 ^ (k * n) ≤
      1 / 2 + ε + (1 / 2 - ε) * (1 - 2 * δ) ^ k :=
  let ⟨_, hM⟩ := exists_isHardCoreMeasure_two_mul hδ hδ1 hε hT0 hT hf
  hM.card_eq_xorPower_div_le hε' k hg

/-- Average-case hardness (`IsAverageCaseHard`) for `xorPower f k` under Holenstein–BHK
parameters. -/
theorem isAverageCaseHard_xorPower_two_mul {f : BooleanFunction n} {s T : ℕ} {δ ε : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (hT0 : 1 ≤ T)
    (hT : 2 * Real.log (1 / (2 * δ)) ≤ ε ^ 2 * T)
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤
        T * (s + 3) + min (2 + T * (2 * (T + 2))) (476 * (T + 1)) →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ)
    {k : ℕ} (hk : (ε + (1 / 2 - ε) * (1 - 2 * δ) ^ k) * s ≤ 1) :
    IsAverageCaseHard (xorPower f k) s := fun _ hg => by
  have h := card_eq_xorPower_div_le_two_mul hδ hδ1 hε hε' hT0 hT hf k hg
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  nlinarith

/-! ### Non-uniform smooth oracle boosting (after [BarakHardtKale2009], Theorem 1.1) -/

/-- **Smooth oracle boosting with fixed `strictMajority`** (after [BarakHardtKale2009],
Theorem 1.1, as a non-uniform round bound with exact projections): for an arbitrary map `next`
returning a predictor with agreement at least `1 / 2 + ε` on every `δ'`-dense measure
(`0 < δ' ≤ 1`), the `T` predictors of the Bregman-projected multiplicative-weight rounds with
`2 log (1 / δ') < ε ^ 2 * T` have a strict majority agreeing with `f` on strictly more than a
`1 - δ'` fraction of `BitString n`. -/
theorem bregmanBoost_strictMajority_agree_gt (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ' ε : ℝ} {T : ℕ} (hδ0 : 0 < δ')
    (hδ1 : δ' ≤ 1) (hε : 0 < ε) (hT : 2 * Real.log (1 / δ') < ε ^ 2 * T)
    (horacle : ∀ M : BitString n → ℝ, (∀ x, M x ∈ Set.Icc (0 : ℝ) 1) →
      δ' * 2 ^ n ≤ ∑ x, M x → (1 / 2 + ε) * ∑ x, M x ≤ ∑ x with next M x = f x, M x) :
    1 - δ' <
      (#{x | strictMajority T (fun l : Fin T => bregmanBoostPredictor f next δ' ε l.val x) =
        f x} : ℝ) / 2 ^ n := by
  let g : BooleanFunction n :=
    fun x => strictMajority T fun l : Fin T => bregmanBoostPredictor f next δ' ε l.val x
  rw [lt_div_iff₀ (by positivity)]
  by_contra! hle
  let B : Finset (BitString n) := univ.filter fun x => g x ≠ f x
  have hsplit := card_filter_add_card_filter_not (s := univ) fun x => g x = f x
  simp only [card_univ, BitString.card] at hsplit
  have hBmass : δ' * 2 ^ n ≤ (#B : ℝ) := by cast_linarith [hsplit]
  let M : BitString n → ℝ := fun x => if x ∈ B then 1 else 0
  have hMsum : ∑ x, M x = (#B : ℝ) := by simp [M]
  have havg := bregmanBoost_avg_agree_gt_of_le f next hδ0 hδ1 hε hT
    (fun t _ => horacle _ (bregmanBoostMeasure_mem_Icc f next hδ0 hδ1 ε t)
      (sum_bregmanBoostMeasure f next hδ0 hδ1 ε t).ge)
    (fun x => by dsimp only [M]; split_ifs <;> norm_num) (hMsum ▸ hBmass)
  rw [← Fin.sum_univ_eq_sum_range (fun t =>
    ∑ x with bregmanBoostPredictor f next δ' ε t x = f x, M x) T, hMsum] at havg
  have hupper : ∑ t : Fin T, ∑ x with bregmanBoostPredictor f next δ' ε t.val x = f x, M x ≤
      (1 / 2 : ℝ) * T * (#B : ℝ) :=
    calc ∑ t : Fin T, ∑ x with bregmanBoostPredictor f next δ' ε t.val x = f x, M x
        = ∑ x ∈ B, (#{l : Fin T | bregmanBoostPredictor f next δ' ε l.val x = f x} : ℝ) := by
          simp_rw [sum_filter]
          rw [sum_comm, ← sum_subset (subset_univ B) fun x _ hx => by simp [M, hx]]
          exact sum_congr rfl fun x hx => by simp [M, hx]
      _ ≤ ∑ _x ∈ B, ((T : ℝ) / 2) := sum_le_sum fun x hx => by
          have hcard := BitString.card_filter_eq_le_half_of_strictMajorityOn_ne univ
            (fun l : Fin T => bregmanBoostPredictor f next δ' ε l.val x) (f x)
            (strictMajority_eq_strictMajorityOn (n := T) _ ▸ (mem_filter.1 hx).2)
          simp only [card_univ, Fintype.card_fin] at hcard
          cast_linarith [show 2 * #{l : Fin T | bregmanBoostPredictor f next δ' ε l.val x = f x} ≤ T
            by omega]
      _ = (1 / 2 : ℝ) * T * (#B : ℝ) := by
          simp only [sum_const, nsmul_eq_mul]
          ring
  linarith

/-- **Optimal-density smooth oracle boosting** (after [Holenstein2005], Lemma 2.1, and
[BarakHardtKale2009], Theorem 1.1, as a non-uniform round bound): for an arbitrary map `next` with
agreement `≥ 1 / 2 + ε` on every `2 δ`-dense measure (`0 < δ ≤ 1 / 2`), `T` rounds with
`2 log (1 / (2 δ)) < ε ^ 2 * T` yield a threshold `j ≤ T + 1` beating `1 - δ` overall (one such
index is `bregmanBoostBestThreshold`). -/
theorem bregmanBoost_exists_threshold_agree_gt (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {δ ε : ℝ} {T : ℕ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hε : 0 < ε) (hT : 2 * Real.log (1 / (2 * δ)) < ε ^ 2 * T)
    (horacle : ∀ M : BitString n → ℝ, (∀ x, M x ∈ Set.Icc (0 : ℝ) 1) →
      2 * δ * 2 ^ n ≤ ∑ x, M x → (1 / 2 + ε) * ∑ x, M x ≤ ∑ x with next M x = f x, M x) :
    ∃ j ≤ T + 1, 1 - δ <
      (#{x | threshold T j (fun l : Fin T =>
        bregmanBoostPredictor f next (2 * δ) ε l.val x) = f x} : ℝ) / 2 ^ n :=
  bregmanBoost_exists_threshold_agree_of_avg f next hδ0 hδ1 fun _ hM01 hMmass =>
    bregmanBoost_avg_agree_gt_of_le f next (by positivity) (by linarith) hε hT
      (fun t _ => horacle _ (bregmanBoostMeasure_mem_Icc f next (by positivity) (by linarith) ε t)
        (sum_bregmanBoostMeasure f next (by positivity) (by linarith) ε t).ge)
      hM01 hMmass

/-- **Boosting dichotomy** (non-uniform): given a map `next` that, whenever a `2 δ`-dense measure
`M` fails to be hard-core against size `s` with advantage `ε`, returns a circuit `next M` of
complexity at most `s` beating `1 / 2 + ε` on `M`, the first `T` round measures of
Bregman-projected smooth boosting (`2 log (1 / (2 δ)) ≤ ε ^ 2 * T`) either include a `2 δ`-dense
`IsHardCoreMeasure`, or the threshold of the `T` round predictors at the index
`bregmanBoostBestThreshold` costs at most `T s + min (2(T+1)²) (476(T+1))` and beats `1 - δ`
overall. -/
theorem exists_isHardCoreMeasure_or_bregmanBoost (f : BooleanFunction n)
    (next : (BitString n → ℝ) → BooleanFunction n) {s T : ℕ} {δ ε : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hε : 0 < ε) (hT0 : 1 ≤ T) (hT : 2 * Real.log (1 / (2 * δ)) ≤ ε ^ 2 * T)
    (horacle : ∀ M : BitString n → ℝ, (∀ x, M x ∈ Set.Icc (0 : ℝ) 1) →
      2 * δ * 2 ^ n ≤ ∑ x, M x → ¬IsHardCoreMeasure f s (2 * δ) ε M →
      complexity interpretation (single (next M)) ≤ s ∧
        (1 / 2 + ε) * ∑ x, M x < ∑ x with next M x = f x, M x) :
    (∃ t < T, IsHardCoreMeasure f s (2 * δ) ε (bregmanBoostMeasure f next (2 * δ) ε t)) ∨
      let j := bregmanBoostBestThreshold f
        (fun l : Fin T => bregmanBoostPredictor f next (2 * δ) ε l.val)
      let g : BooleanFunction n := fun x =>
        threshold T j fun l : Fin T => bregmanBoostPredictor f next (2 * δ) ε l.val x
      j ≤ T + 1 ∧
        complexity interpretation (single g) ≤ T * s + min (2 + T * (2 * (T + 2))) (476 * (T + 1)) ∧
        1 - δ < (#{x | g x = f x} : ℝ) / 2 ^ n := by
  by_cases hhc : ∃ t < T, IsHardCoreMeasure f s (2 * δ) ε (bregmanBoostMeasure f next (2 * δ) ε t)
  · exact Or.inl hhc
  · refine Or.inr ?_
    push Not at hhc
    exact bregmanBoost_threshold_of_round_spec f next hδ0 hδ1 hε hT0 hT fun t ht =>
      horacle _ (bregmanBoostMeasure_mem_Icc f next (by positivity) (by linarith) ε t)
        (sum_bregmanBoostMeasure f next (by positivity) (by linarith) ε t).ge (hhc t ht)

/-! ### Explicit tightness of density `2 δ` (factor-of-`2` optimality) -/

/-- The number of `m`-bit strings whose `BitString.equivFin m` index is strictly below `r`. -/
private theorem card_bitString_equivFin_lt (m r : ℕ) (hr : r ≤ 2 ^ m) :
    #{u : BitString m | (BitString.equivFin m u : ℕ) < r} = r := by
  rw [card_equiv (t := univ.filter fun j : Fin (2 ^ m) => j.val < r) (BitString.equivFin m)
      fun _ => by simp,
    show (univ.filter fun j : Fin (2 ^ m) => j.val < r) =
      (range r).attachFin fun _ hk => (mem_range.1 hk).trans_le hr from Finset.ext fun j => by
        simp [mem_range],
    card_attachFin, card_range]

/-- Explicit subcube-parity function on `m + (2 * S + 2)` bits: equals the parity of the last
`2 * S + 2` bits on the `r * 2 ^ (2 * S + 2)` inputs whose `m`-bit prefix is `< r`, and `false`
outside. -/
@[expose] def subcubeParityWitness (m S r : ℕ) : BooleanFunction (m + (2 * S + 2)) :=
  fun x =>
    if (BitString.equivFin m (BitString.fstBits x) : ℕ) < r then
      parity (2 * S + 2) (BitString.sndBits x)
    else false

/-- Any Boolean function invariant under flipping a suffix coordinate `k` disagrees with
`subcubeParityWitness m S r` on exactly `r * 2 ^ (2 * S + 1)` inputs inside the active subcube. -/
private theorem card_subcubeParityWitness_disagree_of_flip_inv (m S r : ℕ) (hr : r ≤ 2 ^ m)
    {g : BooleanFunction (m + (2 * S + 2))} (k : Fin (2 * S + 2))
    (hflip_g : ∀ x, g (Function.update x (Fin.natAdd m k) (!(x (Fin.natAdd m k)))) = g x) :
    #{x : BitString (m + (2 * S + 2)) |
        (BitString.equivFin m (BitString.fstBits x) : ℕ) < r ∧
        g x ≠ subcubeParityWitness m S r x} = r * 2 ^ (2 * S + 1) := by
  let flip (x : BitString (m + (2 * S + 2))) : BitString (m + (2 * S + 2)) :=
    Function.update x (Fin.natAdd m k) (!(x (Fin.natAdd m k)))
  have hflip_invol (x : BitString (m + (2 * S + 2))) : flip (flip x) = x :=
    funext fun i => by by_cases hi : i = Fin.natAdd m k <;> simp [flip, hi]
  have hflip_fst (x : BitString (m + (2 * S + 2))) :
      BitString.fstBits (flip x) = BitString.fstBits x :=
    funext fun i => by
      simp only [BitString.fstBits_apply, flip]
      exact Function.update_of_ne (by fin_index) _ _
  have hflip_parity (x : BitString (m + (2 * S + 2))) :
      parity (2 * S + 2) (BitString.sndBits (flip x)) =
        !(parity (2 * S + 2) (BitString.sndBits x)) := by
    rw [← parity_update_not (BitString.sndBits x) k]
    refine congrArg (parity (2 * S + 2)) <| funext fun i => ?_
    by_cases hi : i = k
    · subst hi
      simp [BitString.sndBits, flip]
    · simp only [BitString.sndBits_apply, flip]
      rw [Function.update_of_ne (by fin_index), Function.update_of_ne hi]
      rfl
  let E : Finset (BitString (m + (2 * S + 2))) :=
    univ.filter fun x => (BitString.equivFin m (BitString.fstBits x) : ℕ) < r
  have hE_card : E.card = 2 * (r * 2 ^ (2 * S + 1)) := by
    rw [card_equiv (t := (univ.filter fun u : BitString m => (BitString.equivFin m u : ℕ) < r) ×ˢ
        (univ : Finset (BitString (2 * S + 2)))) (Fin.appendEquiv m (2 * S + 2)).symm
        fun _ => by simp [E, BitString.fstBits],
      card_product, card_univ, BitString.card, card_bitString_equivFin_lt m r hr, pow_succ]
    ring
  have hstep {x} (hxE : x ∈ E) : flip x ∈ E ∧
      (g (flip x) = subcubeParityWitness m S r (flip x) ↔ g x ≠ subcubeParityWitness m S r x) := by
    have hxE' : (BitString.equivFin m (BitString.fstBits x) : ℕ) < r := (mem_filter.1 hxE).2
    refine ⟨mem_filter.2 ⟨mem_univ _, by rwa [hflip_fst]⟩, ?_⟩
    rw [hflip_g x]
    simp only [subcubeParityWitness, hflip_fst, hxE', ↓reduceIte, hflip_parity]
    cases g x <;> cases parity (2 * S + 2) (BitString.sndBits x) <;> decide
  have hbij : #{x ∈ E | g x ≠ subcubeParityWitness m S r x} =
      #{x ∈ E | g x = subcubeParityWitness m S r x} :=
    card_bij (fun x _ => flip x)
      (fun x hx => mem_filter.2 ⟨(hstep (mem_filter.1 hx).1).1,
        (hstep (mem_filter.1 hx).1).2.2 (mem_filter.1 hx).2⟩)
      (fun _ _ _ _ h => by simpa [hflip_invol] using congrArg flip h)
      (fun y hy => ⟨flip y, mem_filter.2 ⟨(hstep (mem_filter.1 hy).1).1,
        fun hbad => ((hstep (mem_filter.1 hy).1).2.1 hbad) (mem_filter.1 hy).2⟩, hflip_invol y⟩)
  have hsplitE := card_filter_add_card_filter_not (s := E)
    (fun x => g x = subcubeParityWitness m S r x)
  rw [show (univ.filter fun x : BitString (m + (2 * S + 2)) =>
      (BitString.equivFin m (BitString.fstBits x) : ℕ) < r ∧
      g x ≠ subcubeParityWitness m S r x) = E.filter fun x => g x ≠ subcubeParityWitness m S r x
    from Finset.ext fun _ => by simp [E]]
  simp only [ne_eq] at hbij ⊢
  omega

/-- `subcubeParityWitness m S r` is `(r / 2 ^ (m + 1))`-hard against De Morgan circuits of size at
most `S`: each such circuit agrees with it on at most a `1 - r / 2 ^ (m + 1)` fraction of inputs. -/
theorem card_eq_subcubeParityWitness_le (m S r : ℕ) (hr : r ≤ 2 ^ m)
    {g : BooleanFunction (m + (2 * S + 2))}
    (hg : complexity Boolean.interpretation (single g) ≤ S) :
    (#{x | g x = subcubeParityWitness m S r x} : ℝ) / 2 ^ (m + (2 * S + 2)) ≤
      1 - (r : ℝ) / 2 ^ (m + 1) := by
  obtain ⟨c, hc, hcsize⟩ := exists_computes_size_eq_complexity (I := Boolean.interpretation)
    (f := single g)
  have hvars : c.inputSupport.card ≤ S + 1 := by
    have := c.card_inputSupport_le_size
      (Circuit.fanInAtMost_of_arity_le (r := 2) (fun op => by cases op <;> simp) c)
    omega
  obtain ⟨k, hk⟩ : ∃ k : Fin (2 * S + 2), Fin.natAdd m k ∉ c.inputSupport := by
    by_contra! hall
    have hle : (univ.image (Fin.natAdd m : Fin (2 * S + 2) → Fin (m + (2 * S + 2)))).card ≤
        c.inputSupport.card := card_le_card fun _ hi => by
      obtain ⟨k, _, rfl⟩ := mem_image.1 hi
      exact hall k
    rw [card_image_of_injective _ (Fin.natAdd_injective _ _), card_univ, Fintype.card_fin] at hle
    omega
  have hge : r * 2 ^ (2 * S + 1) ≤ #{x | g x ≠ subcubeParityWitness m S r x} := by
    rw [← card_subcubeParityWitness_disagree_of_flip_inv m S r hr k fun x =>
      congrFun (hc.dependsOn fun i hi =>
        Function.update_of_ne (fun (h : i = Fin.natAdd m k) => hk (h ▸ hi)) _ _) 0]
    exact card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.2⟩
  have hsplit := card_filter_add_card_filter_not (s := univ)
    (fun x : BitString (m + (2 * S + 2)) => g x = subcubeParityWitness m S r x)
  simp only [card_univ, BitString.card] at hsplit
  rw [div_le_iff₀ (by positivity)]
  have hid : (1 - (r : ℝ) / 2 ^ (m + 1)) * 2 ^ (m + (2 * S + 2)) =
      (2 : ℝ) ^ (m + (2 * S + 2)) - (r : ℝ) * 2 ^ (2 * S + 1) := by
    rw [pow_add 2 m (2 * S + 2), pow_add 2 m 1, pow_succ 2 (2 * S + 1)]
    field_simp
  simp only [ne_eq] at hge
  cast_linarith [show #{x | g x = subcubeParityWitness m S r x} + r * 2 ^ (2 * S + 1) ≤
    2 ^ (m + (2 * S + 2)) by omega]

/-- `subcubeParityWitness m S r` admits NO hard-core measure of density `δ' > 2 * (r / 2 ^ (m + 1))`
against any circuit size `s ≥ 1` with advantage `ε < (δ' - 2 * (r / 2 ^ (m + 1))) / (2 * δ')`:
the constant circuit `fun _ => false` (complexity `1`) agrees on at least `1 - δ / δ'`. -/
theorem not_isHardCoreMeasure_subcubeParityWitness (m S r : ℕ) (hr : r ≤ 2 ^ m) {s : ℕ}
    (hs : 1 ≤ s) {δ' ε : ℝ} (hδ' : 2 * ((r : ℝ) / 2 ^ (m + 1)) < δ')
    (hε : ε < (δ' - 2 * ((r : ℝ) / 2 ^ (m + 1))) / (2 * δ'))
    (M : BitString (m + (2 * S + 2)) → ℝ) :
    ¬IsHardCoreMeasure (subcubeParityWitness m S r) s δ' ε M := by
  intro hM
  have hδ'pos : 0 < δ' := lt_of_le_of_lt (by positivity) hδ'
  let E_true : Finset (BitString (m + (2 * S + 2))) :=
    univ.filter fun x => subcubeParityWitness m S r x = true
  have hE_true_card : E_true.card = r * 2 ^ (2 * S + 1) := by
    rw [card_equiv (t := (univ.filter fun u : BitString m => (BitString.equivFin m u : ℕ) < r) ×ˢ
        (univ.filter fun v : BitString (2 * S + 2) => parity (2 * S + 2) v = true))
        (Fin.appendEquiv m (2 * S + 2)).symm fun x => by
        simp only [E_true, mem_filter, mem_univ, true_and, mem_product, subcubeParityWitness,
          BitString.fstBits, BitString.sndBits, Fin.appendEquiv_symm_apply]
        split_ifs with hx <;> simp [hx],
      card_product, card_bitString_equivFin_lt m r hr,
      show #{v : BitString (2 * S + 2) | parity (2 * S + 2) v = true} = 2 ^ (2 * S + 1) by
        simpa only [show 2 * S + 2 - 1 = 2 * S + 1 by omega] using
          card_filter_parity_eq_true (n := 2 * S + 2) (by omega)]
  have hagree := hM.sum_agree_le (fun _ => false) <| complexity_le_iff.2
    ⟨({ size := 1, program := Program.empty.gate ⟨.const false, Fin.elim0⟩,
        outputs := fun _ => .gate 0 } : Circuit Boolean.signature (m + (2 * S + 2)) 1),
      Circuit.computes_single_iff.2 fun _ => rfl, hs⟩
  have hsplit : (∑ x with (fun _ => false) x = subcubeParityWitness m S r x, M x) +
      ∑ x ∈ E_true, M x = ∑ x, M x := by
    rw [show E_true = univ.filter fun x => ¬ (fun _ : BitString (m + (2 * S + 2)) => false) x =
        subcubeParityWitness m S r x
      from Finset.ext fun x => by cases subcubeParityWitness m S r x <;> simp [E_true]]
    exact sum_filter_add_sum_filter_not univ _ M
  have hE_mass : ∑ x ∈ E_true, M x ≤ (r : ℝ) * 2 ^ (2 * S + 1) :=
    (sum_le_sum fun x _ => (hM.mem_Icc x).2).trans_eq (by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hE_true_card)
  have hdelta_eq :
      (r : ℝ) * 2 ^ (2 * S + 1) = ((r : ℝ) / 2 ^ (m + 1)) * 2 ^ (m + (2 * S + 2)) := by
    rw [pow_add 2 m (2 * S + 2), pow_add 2 m 1, pow_succ 2 (2 * S + 1)]
    field_simp
  rw [lt_div_iff₀ (by positivity)] at hε
  have h0le : 0 ≤ 1 / 2 - ε := by
    nlinarith [show 0 ≤ (r : ℝ) / 2 ^ (m + 1) by positivity]
  have hcomb : ((1 / 2 - ε) * δ') * 2 ^ (m + (2 * S + 2)) ≤
      ((r : ℝ) / 2 ^ (m + 1)) * 2 ^ (m + (2 * S + 2)) := by
    nlinarith [mul_le_mul_of_nonneg_left hM.mul_two_pow_le_sum h0le]
  nlinarith [le_of_mul_le_mul_right hcomb (by positivity : (0 : ℝ) < 2 ^ (m + (2 * S + 2)))]

/-- **Information-theoretic tightness of density `2 δ`** ([Holenstein2005], Lemma 2.1): for every
circuit size `S : ℕ`, every hardness `0 < δ ≤ 1 / 2`, every target density `δ' > 2 * δ`, and every
advantage `ε < (δ' - 2 * δ) / (2 * δ')`, there exists `n : ℕ` and an explicit Boolean function
`f : BooleanFunction n` (`subcubeParityWitness`) that is `δ`-hard against circuits of size `S` yet
admits **no** hard-core measure of density `δ'` even against size-`1` circuits with
advantage `ε`. -/
theorem exists_hard_not_isHardCoreMeasure_gt_two_mul (S : ℕ) {δ δ' ε : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (hδ' : 2 * δ < δ') (hε : ε < (δ' - 2 * δ) / (2 * δ')) :
    ∃ n : ℕ, ∃ f : BooleanFunction n,
      (∀ g : BooleanFunction n, complexity Boolean.interpretation (single g) ≤ S →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 - δ) ∧
      ∀ s : ℕ, 1 ≤ s → ¬∃ M, IsHardCoreMeasure f s δ' ε M := by
  by_cases hhalf : δ = 1 / 2
  · subst hhalf
    refine ⟨0 + (2 * S + 2), subcubeParityWitness 0 S 1,
      fun g hg => by simpa using card_eq_subcubeParityWitness_le 0 S 1 (by decide) hg,
      fun s _ ⟨M, hM⟩ => ?_⟩
    have := lt_mul_of_one_lt_left (by positivity : (0 : ℝ) < 2 ^ (0 + (2 * S + 2)))
      (by linarith : 1 < δ')
    linarith [hM.sum_le, hM.mul_two_pow_le_sum]
  · have hδ'pos : 0 < δ' := by linarith
    rw [lt_div_iff₀ (by positivity)] at hε
    let U : ℝ := min (1 / 2) (min (δ' / 2) (δ' * (1 - 2 * ε) / 2))
    have hδ_lt_U : δ < U := lt_min (hδ1.lt_of_ne hhalf) (lt_min (by linarith) (by linarith))
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hδ_lt_U) (by norm_num : (1 / 2 : ℝ) < 1)
    have hN1 : (0 : ℝ) < 2 ^ (m + 1) := by positivity
    let r : ℕ := Nat.ceil (δ * 2 ^ (m + 1))
    have hr_lt_U : (r : ℝ) / 2 ^ (m + 1) < U := by
      have hm_gap : (1 : ℝ) / 2 ^ (m + 1) < U - δ :=
        ((by rw [one_div, ← inv_pow, ← one_div] :
            (1 : ℝ) / 2 ^ (m + 1) = (1 / 2 : ℝ) ^ (m + 1)).le.trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m))).trans_lt hm
      have hceil := Nat.ceil_lt_add_one (mul_nonneg hδ0.le hN1.le)
      rw [div_lt_iff₀ hN1] at hm_gap ⊢
      linarith
    have hr_le_2m : r ≤ 2 ^ m := by
      have hhalf' := hr_lt_U.trans_le (min_le_left _ _)
      rw [div_lt_iff₀ hN1, pow_succ 2 m] at hhalf'
      exact_mod_cast (by linarith : (r : ℝ) ≤ 2 ^ m)
    refine ⟨m + (2 * S + 2), subcubeParityWitness m S r,
      fun g hg => (card_eq_subcubeParityWitness_le m S r hr_le_2m hg).trans <| by
        linarith [(le_div_iff₀ hN1).2 (Nat.le_ceil (δ * 2 ^ (m + 1)))],
      fun s hs ⟨M, hM⟩ => not_isHardCoreMeasure_subcubeParityWitness m S r hr_le_2m hs
        (by linarith [hr_lt_U.trans_le ((min_le_right _ _).trans (min_le_left _ _))])
        ((lt_div_iff₀ (by positivity)).2 <| by
          linarith [hr_lt_U.trans_le ((min_le_right _ _).trans (min_le_right _ _))]) M hM⟩

end Cslib.Circuits.Boolean
