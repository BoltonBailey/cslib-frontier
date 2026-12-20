/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PrivateCoinCollapse.Protocol
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Good events, heavy-set cardinality bounds, and light bad-query bounds

Proves the structural concentration and counting results for
`Cslib.Complexity.PrivateCoinCollapse.InstanceSpec`:

1. **Histogram concentration (`GoodPi`)**: `Pr[¬ GoodPi] ≤ 1 / 1000`, and on `GoodPi` both
   `π(t) ≤ 2 · π̃(t)` and `∑ t, π̃(t) < 2`.
2. **Mid-band Markov bound (`GoodMid`)**: `Mid_j` sets are pairwise disjoint across `j : Fin R`,
   giving `Pr[¬ GoodMid | piCoins] ≤ 41 / 1000` and joint probability `Pr[GoodPi ∧ GoodMid] ≥
   958 / 1000`.
3. **Heavy-set cardinality bound (`card_heavySet_lt`)**: on `GoodPi`, `#(H_j(t)) < 2^(bWeight t +
   2 R B + 4)`.
4. **Bad-light pooled bound (`q_mul_pBL_lt`)**: under any counting bound `< 2^(bWeight t + 1)`,
   `q · p_BL < 1 / 10^14`.

All definitions and theorems in this module are original formalizations.
-/

public section

namespace Cslib.Complexity.PrivateCoinCollapse

open Finset Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

/-! ### Uniform probability bridge -/

lemma dens_eq_toOuterMeasure_uniformOfFintype {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) [DecidablePred P] :
    (Finset.dens {ω : Ω | P ω} : ℝ) =
      ((PMF.uniformOfFintype Ω).toOuterMeasure {ω : Ω | P ω}).toReal := by
  rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
    toOuterMeasure_apply_toReal, Finset.card_filter, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : P ω <;> simp [PMF.uniformOfFintype_apply, Set.mem_ofPred_eq, h]

/-- Complement density identity on a nonempty finite type: `Pr[P] = 1 - Pr[¬ P]`. -/
lemma dens_compl_eq_one_sub {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) [DecidablePred P] [DecidablePred fun ω => ¬ P ω] :
    (Finset.dens {ω : Ω | P ω} : ℝ) = 1 - (Finset.dens {ω : Ω | ¬ P ω} : ℝ) := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) (p := P)
  have hc0 : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hcast : (#{ω : Ω | P ω} : ℝ) + (#{ω : Ω | ¬ P ω} : ℝ) = Fintype.card Ω := by
    exact_mod_cast hsum
  simp only [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast]
  field_simp; linarith

/-! ### Good event `GoodPi` and histogram concentration -/

/-- Tolerance threshold `τ_min = 1 / (10000 * q * P)`. -/
@[expose] noncomputable def tauMin (q P : ℕ) : ℝ := 1 / ((10000 * q * P : ℕ) : ℝ)

/-- Empirical histogram proportion `π̂(t) = piHatNum t / N_π`. -/
@[expose] noncomputable def piHatReal (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (t : Fin spec.P) : ℝ :=
  (piHatNum spec piCoins t : ℝ) / (paramNpi spec.q spec.P : ℝ)

/-- Good histogram event `E_π`: every tag estimate is within `τ_min / 2` of `π(t)`. -/
@[expose] def GoodPi (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P) : Prop :=
  ∀ t : Fin spec.P, |piHatReal spec piCoins t - piReal spec t| ≤ tauMin spec.q spec.P / 2

lemma piReal_le_one (spec : InstanceSpec) (t : Fin spec.P) : piReal spec t ≤ 1 := by
  have hq : (0 : ℝ) < spec.q := Nat.cast_pos.mpr spec.hq
  have hden : (0 : ℝ) < (spec.q : ℝ) * (2 : ℝ) ^ spec.m := by positivity
  have hle : piPoolCount spec t ≤ spec.q * 2 ^ spec.m := by
    have hcard := Finset.card_filter_le (Finset.univ : Finset (Fin spec.q × BitString spec.m))
      (fun p => spec.isNonTrivial (spec.Q p.1 p.2) = true ∧ spec.tagOf (spec.Q p.1 p.2) = t)
    simpa [piPoolCount] using hcard
  rw [piReal, div_le_one hden]
  exact_mod_cast hle

private lemma q_div_two_pow_Ki_le_tauMin_div_four {q P : ℕ} (hq : 0 < q) (hP : 0 < P) :
    (q : ℝ) / (2 : ℝ) ^ paramKi q P ≤ tauMin q P / 4 := by
  have hpow : 40000 * q * q * P ≤ 2 ^ paramKi q P := by
    have hqlog : q ≤ 2 ^ Nat.clog 2 q := Nat.le_pow_clog Nat.one_lt_two q
    have hPlog : P + 1 ≤ 2 ^ Nat.clog 2 (P + 1) := Nat.le_pow_clog Nat.one_lt_two (P + 1)
    have hP40 : 40000 * P ≤ 2 ^ Nat.clog 2 (P + 1) * 2 ^ 40 := by
      have : 40000 ≤ 2 ^ 40 := by norm_num
      nlinarith
    calc 40000 * q * q * P = q * q * (40000 * P) := by ring
      _ ≤ 2 ^ Nat.clog 2 q * 2 ^ Nat.clog 2 q * (2 ^ Nat.clog 2 (P + 1) * 2 ^ 40) := by gcongr
      _ = 2 ^ (2 * Nat.clog 2 q + Nat.clog 2 (P + 1) + 40) := by
          rw [two_mul, pow_add, pow_add, pow_add]; ring
      _ = 2 ^ paramKi q P := rfl
  have h1 : (q : ℝ) * (4 * ((10000 * q * P : ℕ) : ℝ)) ≤ (2 : ℝ) ^ paramKi q P := by
    have hnat : (40000 * q * q * P : ℝ) ≤ (2 : ℝ) ^ paramKi q P := by exact_mod_cast hpow
    push_cast; linarith
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ paramKi q P := by positivity
  have hpos2 : (0 : ℝ) < (10000 * q * P : ℕ) := by
    exact_mod_cast (by positivity : 0 < 10000 * q * P)
  rw [tauMin, div_div, div_le_div_iff₀ hpos1 (by positivity), one_mul]
  linarith

private lemma sum_piTrial_eq (spec : InstanceSpec) (t : Fin spec.P) :
    (∑ c : PiTrialCoins spec.q spec.m spec.P,
        if spec.isNonTrivial (spec.Q (modIdx spec.hq c.idx) c.rand) = true ∧
            spec.tagOf (spec.Q (modIdx spec.hq c.idx) c.rand) = t then (1 : ℝ) else 0) =
      ∑ r : BitString spec.m, ∑ v : BitString (paramKi spec.q spec.P),
        if spec.isNonTrivial (spec.Q (modIdx spec.hq v) r) = true ∧
            spec.tagOf (spec.Q (modIdx spec.hq v) r) = t then (1 : ℝ) else 0 := by
  let e : PiTrialCoins spec.q spec.m spec.P ≃
      BitString spec.m × BitString (paramKi spec.q spec.P) :=
    { toFun := fun c => (c.rand, c.idx)
      invFun := fun p => ⟨p.2, p.1⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have h1 : (∑ c : PiTrialCoins spec.q spec.m spec.P,
        if spec.isNonTrivial (spec.Q (modIdx spec.hq c.idx) c.rand) = true ∧
            spec.tagOf (spec.Q (modIdx spec.hq c.idx) c.rand) = t then (1 : ℝ) else 0) =
      ∑ p : BitString spec.m × BitString (paramKi spec.q spec.P),
        if spec.isNonTrivial (spec.Q (modIdx spec.hq p.2) p.1) = true ∧
            spec.tagOf (spec.Q (modIdx spec.hq p.2) p.1) = t then (1 : ℝ) else 0 :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  exact h1.trans (Fintype.sum_prod_type _)

private lemma piReal_eq_sum (spec : InstanceSpec) (t : Fin spec.P) :
    piReal spec t = (∑ r : BitString spec.m, ∑ i : Fin spec.q,
      if spec.isNonTrivial (spec.Q i r) = true ∧ spec.tagOf (spec.Q i r) = t then
        (1 : ℝ) else 0) / ((spec.q : ℝ) * (2 : ℝ) ^ spec.m) := by
  rw [piReal, piPoolCount, Finset.card_filter, Nat.cast_sum]
  have h1 : (∑ p : Fin spec.q × BitString spec.m,
        ((if spec.isNonTrivial (spec.Q p.1 p.2) = true ∧
            spec.tagOf (spec.Q p.1 p.2) = t then 1 else 0 : ℕ) : ℝ)) =
      ∑ r : BitString spec.m, ∑ i : Fin spec.q,
        if spec.isNonTrivial (spec.Q i r) = true ∧
            spec.tagOf (spec.Q i r) = t then (1 : ℝ) else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [h1]

private lemma piTrial_mean_bounds (spec : InstanceSpec) (t : Fin spec.P) :
    let g : PiTrialCoins spec.q spec.m spec.P → ℝ := fun c =>
      if spec.isNonTrivial (spec.Q (modIdx spec.hq c.idx) c.rand) = true ∧
          spec.tagOf (spec.Q (modIdx spec.hq c.idx) c.rand) = t then 1 else 0
    let μ := (∑ c : PiTrialCoins spec.q spec.m spec.P, g c) /
      (Fintype.card (PiTrialCoins spec.q spec.m spec.P) : ℝ)
    |μ - piReal spec t| ≤ tauMin spec.q spec.P / 4 := by
  dsimp only
  have hcard : (Fintype.card (PiTrialCoins spec.q spec.m spec.P) : ℝ) =
      (2 : ℝ) ^ paramKi spec.q spec.P * (2 : ℝ) ^ spec.m := by
    rw [card_piTrialCoins, pow_add]; push_cast; rfl
  have hup_row (r : BitString spec.m) :=
    modIdx_expect_le (K := paramKi spec.q spec.P) spec.hq
      (fun i => if spec.isNonTrivial (spec.Q i r) = true ∧
        spec.tagOf (spec.Q i r) = t then (1 : ℝ) else 0)
      fun _ => by split_ifs <;> norm_num
  have hlo_row (r : BitString spec.m) :=
    modIdx_expect_ge (K := paramKi spec.q spec.P) spec.hq
      (fun i => if spec.isNonTrivial (spec.Q i r) = true ∧
        spec.tagOf (spec.Q i r) = t then (1 : ℝ) else 0)
      fun _ => by split_ifs <;> norm_num
  have h2m : (0 : ℝ) < (2 : ℝ) ^ spec.m := by positivity
  have hq0 : (0 : ℝ) < spec.q := Nat.cast_pos.mpr spec.hq
  have h2Ki0 : (0 : ℝ) < (2 : ℝ) ^ paramKi spec.q spec.P := by positivity
  have hsum_up : (∑ c : PiTrialCoins spec.q spec.m spec.P,
      if spec.isNonTrivial (spec.Q (modIdx spec.hq c.idx) c.rand) = true ∧
          spec.tagOf (spec.Q (modIdx spec.hq c.idx) c.rand) = t then (1 : ℝ) else 0) /
      (Fintype.card (PiTrialCoins spec.q spec.m spec.P) : ℝ) ≤
        (1 + (spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P) * piReal spec t := by
    rw [sum_piTrial_eq, hcard, piReal_eq_sum]
    have hsum1 : ∑ r : BitString spec.m, _ ≤ ∑ r : BitString spec.m, _ :=
      Finset.sum_le_sum fun r _ => hup_row r
    have hsum := div_le_div_of_nonneg_right hsum1 h2m.le
    rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div, div_div] at hsum
    refine hsum.trans_eq ?_
    field_simp
  have hsum_lo : (1 - (spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P) * piReal spec t ≤
      (∑ c : PiTrialCoins spec.q spec.m spec.P,
        if spec.isNonTrivial (spec.Q (modIdx spec.hq c.idx) c.rand) = true ∧
            spec.tagOf (spec.Q (modIdx spec.hq c.idx) c.rand) = t then (1 : ℝ) else 0) /
        (Fintype.card (PiTrialCoins spec.q spec.m spec.P) : ℝ) := by
    rw [sum_piTrial_eq, hcard, piReal_eq_sum]
    have hsum1 : ∑ r : BitString spec.m, _ ≤ ∑ r : BitString spec.m, _ :=
      Finset.sum_le_sum fun r _ => hlo_row r
    have hsum := div_le_div_of_nonneg_right hsum1 h2m.le
    rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div, div_div] at hsum
    refine (le_of_eq ?_).trans hsum
    field_simp
  have hqdiv := q_div_two_pow_Ki_le_tauMin_div_four spec.hq spec.hP
  have hpi1 := piReal_le_one spec t
  have hpi0 : 0 ≤ piReal spec t := by dsimp only [piReal]; positivity
  have hqnonneg : 0 ≤ (spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P := by positivity
  have hmul_le : ((spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P) * piReal spec t ≤
      tauMin spec.q spec.P / 4 := by
    calc ((spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P) * piReal spec t
        ≤ ((spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P) * 1 :=
          mul_le_mul_of_nonneg_left hpi1 hqnonneg
      _ ≤ tauMin spec.q spec.P / 4 := by linarith
  rw [abs_sub_le_iff]; constructor <;> nlinarith

private lemma exp_npi_tauMin_le (spec : InstanceSpec) :
    Real.exp (-2 * (paramNpi spec.q spec.P : ℝ) * (tauMin spec.q spec.P / 4) ^ 2 / 1 ^ 2) ≤
      ((2000 * spec.P : ℕ) : ℝ)⁻¹ ^ 4 := by
  have hX : 1 ≤ 2000 * spec.P := Nat.mul_pos (by norm_num) spec.hP
  rw [show (-2 * (paramNpi spec.q spec.P : ℝ) * (tauMin spec.q spec.P / 4) ^ 2 / 1 ^ 2) =
      -(2 * (paramNpi spec.q spec.P : ℝ) * (tauMin spec.q spec.P / 4) ^ 2 / 1 ^ 2) from by ring]
  refine exp_neg_four_log_le hX ?_
  have hq0 : (spec.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr spec.hq.ne'
  have hP0 : (spec.P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr spec.hP.ne'
  have hmax : (Nat.clog 2 (2000 * spec.P) : ℝ) ≤ (max 1 (Nat.clog 2 (2000 * spec.P)) : ℕ) :=
    Nat.cast_le.mpr (le_max_right _ _)
  have hcalc : -(-2 * (paramNpi spec.q spec.P : ℝ) * (tauMin spec.q spec.P / 4) ^ 2 / 1 ^ 2) =
      4 * ((max 1 (Nat.clog 2 (2000 * spec.P)) : ℕ) : ℝ) := by
    simp only [paramNpi, tauMin]
    push_cast
    field_simp
    ring
  linarith

private lemma dens_filter_badPi_tag_le (spec : InstanceSpec) (t : Fin spec.P) :
    (Finset.dens {piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P |
        tauMin spec.q spec.P / 2 < |piHatReal spec piCoins t - piReal spec t|} : ℝ) ≤
      2 * ((2000 * spec.P : ℕ) : ℝ)⁻¹ ^ 4 := by
  classical
  have hN : 0 < paramNpi spec.q spec.P := paramNpi_pos spec.hq spec.hP
  let g : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P → ℝ := fun _ c =>
    if spec.isNonTrivial (spec.Q (modIdx spec.hq c.idx) c.rand) = true ∧
        spec.tagOf (spec.Q (modIdx spec.hq c.idx) c.rand) = t then 1 else 0
  have hg0 (k) (c) : 0 ≤ g k c := by dsimp only [g]; split_ifs <;> norm_num
  have hg1 (k) (c) : g k c ≤ 1 := by dsimp only [g]; split_ifs <;> norm_num
  have havg (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P) :
      (∑ k : Fin (paramNpi spec.q spec.P), g k (piCoins k)) / (paramNpi spec.q spec.P : ℝ) =
        piHatReal spec piCoins t := by
    simp [g, piHatReal, piHatNum, Finset.sum_boole]
  have hmean : (∑ k : Fin (paramNpi spec.q spec.P),
      (∑ ω : PiTrialCoins spec.q spec.m spec.P, g k ω) /
        (Fintype.card (PiTrialCoins spec.q spec.m spec.P) : ℝ)) /
        (paramNpi spec.q spec.P : ℝ) =
      (∑ ω : PiTrialCoins spec.q spec.m spec.P, g ⟨0, hN⟩ ω) /
        (Fintype.card (PiTrialCoins spec.q spec.m spec.P) : ℝ) := by
    have hN0 : (paramNpi spec.q spec.P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, g]
    field_simp
  let μ := (∑ ω : PiTrialCoins spec.q spec.m spec.P, g ⟨0, hN⟩ ω) /
    (Fintype.card (PiTrialCoins spec.q spec.m spec.P) : ℝ)
  have hmb : |μ - piReal spec t| ≤ tauMin spec.q spec.P / 4 := piTrial_mean_bounds spec t
  have hτ : 0 ≤ tauMin spec.q spec.P / 4 := by simp only [tauMin]; positivity
  have hle := hoeffding_pi_uniform_le hN g one_pos hg0 hg1 hτ
  have hge := hoeffding_pi_uniform_ge hN g one_pos hg0 hg1 hτ
  dsimp only at hle hge
  have hp_eq : PMF.pi (fun _ : Fin (paramNpi spec.q spec.P) =>
      PMF.uniformOfFintype (PiTrialCoins spec.q spec.m spec.P)) =
      PMF.uniformOfFintype (Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P) :=
    PMF.pi_uniformOfFintype
  rw [hmean, hp_eq] at hle hge
  simp_rw [havg] at hle hge
  have hexp := exp_npi_tauMin_le spec
  have hsub : {piCoins | tauMin spec.q spec.P / 2 < |piHatReal spec piCoins t - piReal spec t|} ⊆
      {piCoins | piHatReal spec piCoins t ≤ μ - tauMin spec.q spec.P / 4} ∪
        {piCoins | μ + tauMin spec.q spec.P / 4 ≤ piHatReal spec piCoins t} := by
    intro piCoins hlt
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hlt ⊢
    rcases lt_abs.mp hlt with h | h
    · exact Or.inr (by linarith [(abs_sub_le_iff.1 hmb).1])
    · exact Or.inl (by linarith [(abs_sub_le_iff.1 hmb).2])
  rw [dens_eq_toOuterMeasure_uniformOfFintype]
  have hmono := (PMF.uniformOfFintype _).toOuterMeasure.mono hsub
  have hunion := MeasureTheory.measure_union_le
    (μ := (PMF.uniformOfFintype
      (Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)).toOuterMeasure)
    {piCoins | piHatReal spec piCoins t ≤ μ - tauMin spec.q spec.P / 4}
    {piCoins | μ + tauMin spec.q spec.P / 4 ≤ piHatReal spec piCoins t}
  have hto : ((PMF.uniformOfFintype _).toOuterMeasure
      {piCoins | tauMin spec.q spec.P / 2 < |piHatReal spec piCoins t - piReal spec t|}).toReal ≤
      ((PMF.uniformOfFintype _).toOuterMeasure
        {piCoins | piHatReal spec piCoins t ≤ μ - tauMin spec.q spec.P / 4}).toReal +
      ((PMF.uniformOfFintype _).toOuterMeasure
        {piCoins | μ + tauMin spec.q spec.P / 4 ≤ piHatReal spec piCoins t}).toReal :=
    (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _,
      toOuterMeasure_ne_top _ _⟩) (hmono.trans hunion)).trans_eq
      (ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _))
  linarith [hle.trans hexp, hge.trans hexp]

/-- **`Pr[¬ GoodPi] ≤ 1 / 1000`**. -/
theorem dens_filter_not_goodPi_le (spec : InstanceSpec)
    [DecidablePred fun piCoins : Fin (paramNpi spec.q spec.P) →
      PiTrialCoins spec.q spec.m spec.P => ¬ GoodPi spec piCoins] :
    (Finset.dens {piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P |
        ¬ GoodPi spec piCoins} : ℝ) ≤ 1 / 1000 := by
  classical
  have hsub : {piCoins | ¬ GoodPi spec piCoins} ⊆
      ⋃ t ∈ (Finset.univ : Finset (Fin spec.P)),
        {piCoins | tauMin spec.q spec.P / 2 < |piHatReal spec piCoins t - piReal spec t|} := by
    intro piCoins hnot
    simp only [GoodPi, not_forall, not_le] at hnot
    obtain ⟨t, ht⟩ := hnot
    exact Set.mem_iUnion₂.mpr ⟨t, Finset.mem_univ t, ht⟩
  rw [dens_eq_toOuterMeasure_uniformOfFintype]
  have hmono : ((PMF.uniformOfFintype _).toOuterMeasure {piCoins | ¬ GoodPi spec piCoins}).toReal ≤
      ((PMF.uniformOfFintype _).toOuterMeasure
        (⋃ t ∈ (Finset.univ : Finset (Fin spec.P)),
          {piCoins | tauMin spec.q spec.P / 2 <
            |piHatReal spec piCoins t - piReal spec t|})).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((PMF.uniformOfFintype _).toOuterMeasure.mono hsub)
  have hub := toOuterMeasure_toReal_biUnion_finset_le
    (PMF.uniformOfFintype (Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P))
    Finset.univ
    (fun t => {piCoins | tauMin spec.q spec.P / 2 < |piHatReal spec piCoins t - piReal spec t|})
  have hterm (t : Fin spec.P) :
      ((PMF.uniformOfFintype _).toOuterMeasure
        {piCoins | tauMin spec.q spec.P / 2 < |piHatReal spec piCoins t - piReal spec t|}).toReal ≤
        2 * ((2000 * spec.P : ℕ) : ℝ)⁻¹ ^ 4 := by
    rw [← dens_eq_toOuterMeasure_uniformOfFintype]
    exact dens_filter_badPi_tag_le spec t
  have hsum : ∑ t : Fin spec.P, ((PMF.uniformOfFintype _).toOuterMeasure
      {piCoins | tauMin spec.q spec.P / 2 < |piHatReal spec piCoins t - piReal spec t|}).toReal ≤
      (spec.P : ℝ) * (2 * ((2000 * spec.P : ℕ) : ℝ)⁻¹ ^ 4) := by
    calc ∑ t : Fin spec.P, ((PMF.uniformOfFintype _).toOuterMeasure
          {piCoins | tauMin spec.q spec.P / 2 < |piHatReal spec piCoins t - piReal spec t|}).toReal
        ≤ ∑ _t : Fin spec.P, 2 * ((2000 * spec.P : ℕ) : ℝ)⁻¹ ^ 4 :=
          Finset.sum_le_sum fun t _ => hterm t
      _ = (spec.P : ℝ) * (2 * ((2000 * spec.P : ℕ) : ℝ)⁻¹ ^ 4) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hbound : (spec.P : ℝ) * (2 * ((2000 * spec.P : ℕ) : ℝ)⁻¹ ^ 4) ≤ 1 / 1000 := by
    have hP1 : (1 : ℝ) ≤ spec.P := by exact_mod_cast spec.hP
    have hPpos : (0 : ℝ) < spec.P := by positivity
    rw [inv_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow,
      show (spec.P : ℝ) * (2 * ((2000 : ℝ) ^ 4 * (spec.P : ℝ) ^ 4)⁻¹) =
        2 / ((2000 : ℝ) ^ 4 * (spec.P : ℝ) ^ 3) from by field_simp]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow3 : (1 : ℝ) ≤ (spec.P : ℝ) ^ 3 := one_le_pow₀ hP1
    nlinarith
  exact hmono.trans (hub.trans (hsum.trans hbound))

private lemma piTilde_bounds (spec : InstanceSpec) (piCoins) (t : Fin spec.P) :
    2 * tauMin spec.q spec.P ≤ piTildeReal spec piCoins t ∧
      piHatReal spec piCoins t ≤ piTildeReal spec piCoins t ∧
      piTildeReal spec piCoins t ≤ piHatReal spec piCoins t + 2 * tauMin spec.q spec.P := by
  have hN : 0 < paramNpi spec.q spec.P := paramNpi_pos spec.hq spec.hP
  have hq0 : (0 : ℝ) < spec.q := Nat.cast_pos.mpr spec.hq
  have hP0 : (0 : ℝ) < spec.P := Nat.cast_pos.mpr spec.hP
  have hN0 : (0 : ℝ) < paramNpi spec.q spec.P := Nat.cast_pos.mpr hN
  have hDpos : (0 : ℝ) < (5000 * spec.q * spec.P * paramNpi spec.q spec.P : ℕ) := by
    have := spec.hq; have := spec.hP
    exact_mod_cast (by positivity : 0 < 5000 * spec.q * spec.P * paramNpi spec.q spec.P)
  simp only [piTildeReal, piTildeRealOfHat, piTildeNumOfHat, piHatReal, tauMin]
  refine ⟨?_, ?_, ?_⟩
  · have hle : (paramNpi spec.q spec.P : ℝ) ≤
        (max (5000 * spec.q * spec.P * piHatNum spec piCoins t) (paramNpi spec.q spec.P) : ℕ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    rw [le_div_iff₀ hDpos]
    have heq : 2 * (1 / ((10000 * spec.q * spec.P : ℕ) : ℝ)) *
        ((5000 * spec.q * spec.P * paramNpi spec.q spec.P : ℕ) : ℝ) = paramNpi spec.q spec.P := by
      push_cast; field_simp; ring
    linarith
  · have hle : ((5000 * spec.q * spec.P * piHatNum spec piCoins t : ℕ) : ℝ) ≤
        (max (5000 * spec.q * spec.P * piHatNum spec piCoins t) (paramNpi spec.q spec.P) : ℕ) :=
      Nat.cast_le.mpr (le_max_left _ _)
    rw [div_le_div_iff₀ hN0 hDpos]
    push_cast at hle ⊢; nlinarith
  · have hle : ((max (5000 * spec.q * spec.P * piHatNum spec piCoins t)
        (paramNpi spec.q spec.P) : ℕ) : ℝ) ≤
        (5000 * spec.q * spec.P * piHatNum spec piCoins t : ℝ) + (paramNpi spec.q spec.P : ℝ) :=
      mod_cast max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    rw [div_le_iff₀ hDpos]
    have heq : (piHatNum spec piCoins t / (paramNpi spec.q spec.P : ℝ) +
        2 * (1 / ((10000 * spec.q * spec.P : ℕ) : ℝ))) *
        ((5000 * spec.q * spec.P * paramNpi spec.q spec.P : ℕ) : ℝ) =
        5000 * spec.q * spec.P * piHatNum spec piCoins t + paramNpi spec.q spec.P := by
      push_cast; field_simp; ring
    linarith

theorem piReal_le_two_mul_piTildeReal {spec : InstanceSpec} {piCoins} (hpi : GoodPi spec piCoins)
    (t : Fin spec.P) :
    piReal spec t ≤ 2 * piTildeReal spec piCoins t := by
  have hτ : 0 ≤ tauMin spec.q spec.P := by
    have hq0 : (0 : ℝ) < spec.q := Nat.cast_pos.mpr spec.hq
    have hP0 : (0 : ℝ) < spec.P := Nat.cast_pos.mpr spec.hP
    dsimp only [tauMin]; positivity
  obtain ⟨hge1, hge2, _⟩ := piTilde_bounds spec piCoins t
  by_cases hsmall : piReal spec t ≤ 4 * tauMin spec.q spec.P
  · linarith
  · have hgood := (abs_sub_le_iff.1 (hpi t)).2
    linarith

theorem sum_piTildeReal_lt_two (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P) :
    ∑ t : Fin spec.P, piTildeReal spec piCoins t < 2 := by
  have hN0 : (0 : ℝ) < paramNpi spec.q spec.P := Nat.cast_pos.mpr (paramNpi_pos spec.hq spec.hP)
  have hsum_hat : ∑ t : Fin spec.P, piHatReal spec piCoins t ≤ 1 := by
    have hdisj : ∑ t : Fin spec.P, piHatNum spec piCoins t ≤ paramNpi spec.q spec.P := by
      have hcard : ∑ t : Fin spec.P, piHatNum spec piCoins t =
          #{k : Fin (paramNpi spec.q spec.P) |
            spec.isNonTrivial
              (spec.Q (modIdx spec.hq (piCoins k).idx) (piCoins k).rand) = true} := by
        simp only [piHatNum]
        rw [← Finset.card_biUnion]
        · congr 1; ext k; simp
        · intro t₁ _ t₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro k hk₁ hk₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
          exact hne (hk₁.2.symm.trans hk₂.2)
      have hle_filter := Finset.card_filter_le
        (Finset.univ : Finset (Fin (paramNpi spec.q spec.P)))
        (fun k => spec.isNonTrivial (spec.Q (modIdx spec.hq (piCoins k).idx) (piCoins k).rand) =
          true)
      simp only [Finset.card_univ, Fintype.card_fin] at hle_filter
      exact hcard.symm ▸ hle_filter
    simp only [piHatReal, ← Finset.sum_div, div_le_one hN0]
    exact_mod_cast hdisj
  have hsum_tau : ∑ _t : Fin spec.P, (2 * tauMin spec.q spec.P) < 1 := by
    have hP0 : (0 : ℝ) < spec.P := Nat.cast_pos.mpr spec.hP
    have hq0 : (0 : ℝ) < spec.q := Nat.cast_pos.mpr spec.hq
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, tauMin]
    rw [show (spec.P : ℝ) * (2 * (1 / ((10000 * spec.q * spec.P : ℕ) : ℝ))) =
        1 / ((5000 * spec.q : ℕ) : ℝ) from by push_cast; field_simp; ring]
    have h5q : (0 : ℝ) < ((5000 * spec.q : ℕ) : ℝ) := by
      have := spec.hq; exact_mod_cast (by positivity : 0 < 5000 * spec.q)
    rw [div_lt_one h5q]
    exact_mod_cast (by have := spec.hq; omega : 1 < 5000 * spec.q)
  calc ∑ t : Fin spec.P, piTildeReal spec piCoins t
      ≤ ∑ t : Fin spec.P, (piHatReal spec piCoins t + 2 * tauMin spec.q spec.P) :=
        Finset.sum_le_sum fun t _ => (piTilde_bounds spec piCoins t).2.2
    _ = (∑ t : Fin spec.P, piHatReal spec piCoins t) +
          ∑ _t : Fin spec.P, (2 * tauMin spec.q spec.P) := Finset.sum_add_distrib
    _ < 1 + 1 := by linarith
    _ = 2 := by norm_num

/-! ### Mid-band Markov bound (`GoodMid`) -/

/-- Whether query `ys` falls in band `Mid_j`. -/
@[expose] def inMidBand (spec : InstanceSpec) (piHat : Fin spec.P → ℕ)
    (j : Fin (paramR spec.q)) (ys : List Bool × ℕ) : Bool :=
  isActiveOfHat spec piHat j ys &&
    decide (2 ^ (ellNatOfHat spec piHat j (spec.tagOf ys) - paramB spec.q) ≤ #(spool spec ys)) &&
    decide (#(spool spec ys) < 2 ^ (ellNatOfHat spec piHat j (spec.tagOf ys) + paramB spec.q))

/-- Pooled probability mass in band `Mid_j`. -/
@[expose] noncomputable def pMid (spec : InstanceSpec) (piHat : Fin spec.P → ℕ)
    (j : Fin (paramR spec.q)) : ℝ :=
  (#{p : Fin spec.q × BitString spec.m | inMidBand spec piHat j (spec.Q p.1 p.2) = true} : ℝ) /
    ((spec.q : ℝ) * (2 : ℝ) ^ spec.m)

/-- Good band event `E_mid(j)`: `q · p_mid(j) ≤ 1 / 200`. -/
@[expose] def GoodMid (spec : InstanceSpec) (piHat : Fin spec.P → ℕ)
    (j : Fin (paramR spec.q)) : Prop :=
  (spec.q : ℝ) * pMid spec piHat j ≤ 1 / 200

private lemma ellNatOfHat_add_le_sub_of_lt (spec : InstanceSpec) (piHat : Fin spec.P → ℕ)
    {j₁ j₂ : Fin (paramR spec.q)} (hj : j₁ < j₂) {ys : List Bool × ℕ}
    (ha₁ : isActiveOfHat spec piHat j₁ ys = true)
    (ha₂ : isActiveOfHat spec piHat j₂ ys = true) :
    ellNatOfHat spec piHat j₂ (spec.tagOf ys) + paramB spec.q ≤
      ellNatOfHat spec piHat j₁ (spec.tagOf ys) - paramB spec.q := by
  simp only [isActiveOfHat, Bool.and_eq_true, decide_eq_true_eq] at ha₁ ha₂
  have h1 := ha₁.2
  have h2 := ha₂.2
  have hjle : j₁.val + 1 ≤ j₂.val := hj
  have hdiff : ellOfHat spec piHat j₂ (spec.tagOf ys) + 2 * (paramB spec.q : ℤ) ≤
      ellOfHat spec piHat j₁ (spec.tagOf ys) := by
    dsimp only [ellOfHat]
    have hmul : (2 * (j₁.val : ℤ) + 1) * (paramB spec.q : ℤ) + 2 * (paramB spec.q : ℤ) ≤
        (2 * (j₂.val : ℤ) + 1) * (paramB spec.q : ℤ) := by
      have : (0 : ℤ) ≤ paramB spec.q := Int.natCast_nonneg _
      have hjz : (j₁.val : ℤ) + 1 ≤ j₂.val := Int.ofNat_le.mpr hjle
      nlinarith
    omega
  dsimp only [ellNatOfHat]
  omega

theorem inMidBand_disjoint (spec : InstanceSpec) (piHat : Fin spec.P → ℕ)
    {j₁ j₂ : Fin (paramR spec.q)} (hne : j₁ ≠ j₂) (ys : List Bool × ℕ) :
    ¬ (inMidBand spec piHat j₁ ys = true ∧ inMidBand spec piHat j₂ ys = true) := by
  rintro ⟨hm₁, hm₂⟩
  simp only [inMidBand, Bool.and_eq_true, decide_eq_true_eq] at hm₁ hm₂
  rcases lt_or_gt_of_ne hne with h | h
  · have hlexp := ellNatOfHat_add_le_sub_of_lt spec piHat h hm₁.1.1 hm₂.1.1
    have hpow := Nat.pow_le_pow_right Nat.two_pos hlexp
    omega
  · have hlexp := ellNatOfHat_add_le_sub_of_lt spec piHat h hm₂.1.1 hm₁.1.1
    have hpow := Nat.pow_le_pow_right Nat.two_pos hlexp
    omega

theorem sum_pMid_le_one (spec : InstanceSpec) (piHat : Fin spec.P → ℕ) :
    ∑ j : Fin (paramR spec.q), pMid spec piHat j ≤ 1 := by
  have hden : (0 : ℝ) < (spec.q : ℝ) * (2 : ℝ) ^ spec.m := by
    have := spec.hq; positivity
  have hcard : ∑ j : Fin (paramR spec.q),
      #{p : Fin spec.q × BitString spec.m | inMidBand spec piHat j (spec.Q p.1 p.2) = true} ≤
      spec.q * 2 ^ spec.m := by
    rw [← Finset.card_biUnion (s := (Finset.univ : Finset (Fin (paramR spec.q))))
      (t := fun j : Fin (paramR spec.q) =>
        Finset.univ.filter fun p : Fin spec.q × BitString spec.m =>
          inMidBand spec piHat j (spec.Q p.1 p.2) = true)]
    · exact (Finset.card_le_univ _).trans_eq (by simp)
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact inMidBand_disjoint spec piHat hne _ ⟨hp₁, hp₂⟩
  simp only [pMid, ← Finset.sum_div, div_le_one hden]
  exact_mod_cast hcard

/-- **`Pr_{jCoin}[¬ GoodMid j] ≤ 41 / 1000`** for any fixed histogram `piHat`. -/
theorem dens_filter_not_goodMid_le (spec : InstanceSpec) (piHat : Fin spec.P → ℕ)
    [DecidablePred fun w : BitString (paramKj spec.q) =>
      ¬ GoodMid spec piHat (modIdx (paramR_pos spec.hq) w)] :
    (Finset.dens {w : BitString (paramKj spec.q) |
        ¬ GoodMid spec piHat (modIdx (paramR_pos spec.hq) w)} : ℝ) ≤ 41 / 1000 := by
  classical
  have hR := paramR_pos spec.hq
  have hRpos : (0 : ℝ) < paramR spec.q := Nat.cast_pos.mpr hR
  have hqpos : (0 : ℝ) < spec.q := Nat.cast_pos.mpr spec.hq
  let g : Fin (paramR spec.q) → ℝ := fun j => if ¬ GoodMid spec piHat j then 1 else 0
  have hg0 (j : Fin (paramR spec.q)) : 0 ≤ g j := by dsimp only [g]; split_ifs <;> norm_num
  have hmod := modIdx_expect_le (K := paramKj spec.q) hR g hg0
  have hsum_ind : ∑ j : Fin (paramR spec.q), g j ≤ 200 * (spec.q : ℝ) := by
    have hpt (j : Fin (paramR spec.q)) : g j ≤ 200 * ((spec.q : ℝ) * pMid spec piHat j) := by
      have hp0 : 0 ≤ (spec.q : ℝ) * pMid spec piHat j :=
        mul_nonneg hqpos.le (by dsimp only [pMid]; positivity)
      by_cases h : GoodMid spec piHat j
      · simp only [g, h, not_true_eq_false, ↓reduceIte]; linarith
      · simp only [g, h, not_false_eq_true, ↓reduceIte]; dsimp only [GoodMid] at h; linarith
    calc ∑ j : Fin (paramR spec.q), g j
        ≤ ∑ j : Fin (paramR spec.q), 200 * ((spec.q : ℝ) * pMid spec piHat j) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = 200 * (spec.q : ℝ) * ∑ j : Fin (paramR spec.q), pMid spec piHat j := by
          simp_rw [← Finset.mul_sum]; ring
      _ ≤ 200 * (spec.q : ℝ) * 1 := by gcongr; exact sum_pMid_le_one spec piHat
      _ = 200 * (spec.q : ℝ) := by ring
  have hdiv : (∑ j : Fin (paramR spec.q), g j) / (paramR spec.q : ℝ) ≤ 1 / 25 := by
    rw [div_le_iff₀ hRpos]
    calc ∑ j : Fin (paramR spec.q), g j ≤ 200 * (spec.q : ℝ) := hsum_ind
      _ = (1 / 25 : ℝ) * ((5000 * spec.q : ℕ) : ℝ) := by push_cast; ring
  have hRpow : (paramR spec.q : ℝ) / (2 : ℝ) ^ paramKj spec.q ≤ 1 / 1000 := by
    have hnat : 1000 * paramR spec.q ≤ 2 ^ paramKj spec.q := by
      calc 1000 * paramR spec.q ≤ 2 ^ 40 * 2 ^ Nat.clog 2 (paramR spec.q) :=
            Nat.mul_le_mul (by norm_num) (Nat.le_pow_clog Nat.one_lt_two (paramR spec.q))
        _ = 2 ^ (Nat.clog 2 (paramR spec.q) + 40) := by rw [pow_add]; ring
        _ = 2 ^ paramKj spec.q := rfl
    rw [div_le_iff₀ (by positivity)]
    have hcast : (1000 : ℝ) * (paramR spec.q : ℝ) ≤ (2 : ℝ) ^ paramKj spec.q := by
      exact_mod_cast hnat
    linarith
  have havg_pos : 0 ≤ (∑ j : Fin (paramR spec.q), g j) / (paramR spec.q : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun j _ => hg0 j) hRpos.le
  have hdens : (Finset.dens {w : BitString (paramKj spec.q) |
      ¬ GoodMid spec piHat (modIdx hR w)} : ℝ) =
      (∑ w : BitString (paramKj spec.q), g (modIdx hR w)) / (2 : ℝ) ^ paramKj spec.q := by
    rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast]
    simp only [g, Finset.card_filter, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum]
    congr 1; refine Finset.sum_congr rfl fun w _ => ?_; split_ifs <;> simp
  rw [hdens]; nlinarith

/-- Combined good event `Pr[GoodPi ∧ GoodMid] ≥ 958 / 1000`. -/
theorem dens_filter_goodPi_and_goodMid_ge (spec : InstanceSpec)
    [DecidablePred fun p :
        (Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P) ×
          BitString (paramKj spec.q) =>
        GoodPi spec p.1 ∧ GoodMid spec (piHatNum spec p.1) (modIdx (paramR_pos spec.hq) p.2)] :
    (958 / 1000 : ℝ) ≤
      (Finset.dens {p :
          (Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P) ×
            BitString (paramKj spec.q) |
          GoodPi spec p.1 ∧ GoodMid spec (piHatNum spec p.1) (modIdx (paramR_pos spec.hq) p.2)} :
        ℝ) := by
  classical
  let Ω₁ := Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P
  let Ω₂ := BitString (paramKj spec.q)
  let G₁ : Finset Ω₁ := Finset.univ.filter fun piCoins => GoodPi spec piCoins
  have hG₁ : (999 / 1000 : ℝ) ≤ (G₁.card : ℝ) / (Fintype.card Ω₁ : ℝ) := by
    have hc := dens_compl_eq_one_sub (fun piCoins : Ω₁ => GoodPi spec piCoins)
    have hnot := dens_filter_not_goodPi_le spec
    rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast,
      NNRat.cast_natCast] at hc
    simpa [G₁] using hc ▸ by linarith
  have hG₂ (piCoins : Ω₁) : (959 / 1000 : ℝ) ≤
      (#{w : Ω₂ | GoodMid spec (piHatNum spec piCoins) (modIdx (paramR_pos spec.hq) w)} : ℝ) /
        (Fintype.card Ω₂ : ℝ) := by
    have hc := dens_compl_eq_one_sub
      (fun w : Ω₂ => GoodMid spec (piHatNum spec piCoins) (modIdx (paramR_pos spec.hq) w))
    have hnot := dens_filter_not_goodMid_le spec (piHatNum spec piCoins)
    rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast,
      NNRat.cast_natCast] at hc
    linarith
  have hprod : (#{p : Ω₁ × Ω₂ |
      GoodPi spec p.1 ∧ GoodMid spec (piHatNum spec p.1) (modIdx (paramR_pos spec.hq) p.2)} : ℝ) =
      ∑ piCoins ∈ G₁,
        (#{w : Ω₂ | GoodMid spec (piHatNum spec piCoins) (modIdx (paramR_pos spec.hq) w)} : ℝ) := by
    have hnat : #{p : Ω₁ × Ω₂ | GoodPi spec p.1 ∧
        GoodMid spec (piHatNum spec p.1) (modIdx (paramR_pos spec.hq) p.2)} =
        ∑ piCoins ∈ G₁,
          #{w : Ω₂ | GoodMid spec (piHatNum spec piCoins) (modIdx (paramR_pos spec.hq) w)} := by
      rw [← Finset.card_sigma]
      refine Finset.card_equiv
        { toFun := fun p => ⟨p.1, p.2⟩
          invFun := fun s => (s.1, s.2)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl } fun p => ?_
      simp [G₁, Finset.mem_sigma, Finset.mem_filter]
    exact_mod_cast hnat
  rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
    Fintype.card_prod, Nat.cast_mul, hprod]
  have hcard1 : (0 : ℝ) < Fintype.card Ω₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hcard2 : (0 : ℝ) < Fintype.card Ω₂ := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_ge : ∑ _piCoins ∈ G₁, (959 / 1000 : ℝ) * (Fintype.card Ω₂ : ℝ) ≤
      ∑ piCoins ∈ G₁, (#{w : Ω₂ | GoodMid spec (piHatNum spec piCoins)
        (modIdx (paramR_pos spec.hq) w)} : ℝ) :=
    Finset.sum_le_sum fun piCoins _ => (le_div_iff₀ hcard2).1 (hG₂ piCoins)
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum_ge
  have hdiv1 : (999 / 1000 : ℝ) * (Fintype.card Ω₁ : ℝ) ≤ G₁.card := (le_div_iff₀ hcard1).1 hG₁
  rw [le_div_iff₀ (mul_pos hcard1 hcard2)]
  nlinarith

/-! ### Heavy sets `H_j(t)` and bad-light `BadLight_j` bounds -/

/-- Image of the query generator `Q`. -/
@[expose] def queryRange (spec : InstanceSpec) : Finset (List Bool × ℕ) :=
  Finset.univ.image fun p : Fin spec.q × BitString spec.m => spec.Q p.1 p.2

/-- Heavy set `H_j(t)` of non-trivial queries in tag `t` with `#(S_pool) ≥ max(1, 2^(ℓ_j - B))`. -/
@[expose] def heavySet (spec : InstanceSpec) (piHat : Fin spec.P → ℕ)
    (j : Fin (paramR spec.q)) (t : Fin spec.P) : Finset (List Bool × ℕ) :=
  (queryRange spec).filter fun ys =>
    spec.isNonTrivial ys = true ∧ spec.tagOf ys = t ∧
      max 1 (2 ^ (ellNatOfHat spec piHat j t - paramB spec.q)) ≤ #(spool spec ys)

lemma piPoolCount_eq_sum_card_spool (spec : InstanceSpec) (t : Fin spec.P) :
    piPoolCount spec t = ∑ ys ∈ (queryRange spec).filter (fun ys =>
      spec.isNonTrivial ys = true ∧ spec.tagOf ys = t), #(spool spec ys) := by
  classical
  have h1 : piPoolCount spec t = ∑ ys ∈ queryRange spec,
      #{p ∈ (Finset.univ : Finset (Fin spec.q × BitString spec.m)) | spec.Q p.1 p.2 = ys ∧
        spec.isNonTrivial (spec.Q p.1 p.2) = true ∧ spec.tagOf (spec.Q p.1 p.2) = t} := by
    rw [piPoolCount, Finset.card_eq_sum_card_fiberwise
      (f := fun p : Fin spec.q × BitString spec.m => spec.Q p.1 p.2)
      (s := (Finset.univ : Finset (Fin spec.q × BitString spec.m)).filter fun p =>
        spec.isNonTrivial (spec.Q p.1 p.2) = true ∧ spec.tagOf (spec.Q p.1 p.2) = t)
      (t := queryRange spec) (fun p _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))]
    refine Finset.sum_congr rfl fun ys _ => congrArg Finset.card ?_
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [h1]
  conv_rhs => rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun ys _ => ?_
  split_ifs with hnt
  · congr 1; ext p; simp only [spool, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hp, _⟩ => hp, fun hp => ⟨hp, hp ▸ hnt.1, hp ▸ hnt.2⟩⟩
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ ⟨hp, h1', h2'⟩ => ?_)
    exact hnt ⟨hp ▸ h1', hp ▸ h2'⟩

private lemma piPoolCount_lt_two_mul_succ_quot {spec : InstanceSpec} {piCoins}
    (hpi : GoodPi spec piCoins) (t : Fin spec.P) :
    let D_q := 5000 * spec.P * paramNpi spec.q spec.P
    piPoolCount spec t < 2 * (piTildeNum spec piCoins t * 2 ^ spec.m / D_q + 1) := by
  dsimp only
  have hq0 : (0 : ℝ) < spec.q := Nat.cast_pos.mpr spec.hq
  have h2m0 : (0 : ℝ) < (2 : ℝ) ^ spec.m := by positivity
  have hP0 : (0 : ℝ) < spec.P := Nat.cast_pos.mpr spec.hP
  have hN0 : (0 : ℝ) < paramNpi spec.q spec.P := Nat.cast_pos.mpr (paramNpi_pos spec.hq spec.hP)
  have hDq : 0 < 5000 * spec.P * paramNpi spec.q spec.P := by
    have := spec.hP; have := paramNpi_pos spec.hq spec.hP; positivity
  have hpi_real := piReal_le_two_mul_piTildeReal hpi t
  rw [piReal, div_le_iff₀ (mul_pos hq0 h2m0)] at hpi_real
  have hpool_le : (piPoolCount spec t : ℝ) ≤
      2 * ((piTildeNum spec piCoins t : ℝ) * (2 : ℝ) ^ spec.m /
        ((5000 * spec.P * paramNpi spec.q spec.P : ℕ) : ℝ)) := by
    calc (piPoolCount spec t : ℝ)
        ≤ 2 * piTildeReal spec piCoins t * ((spec.q : ℝ) * (2 : ℝ) ^ spec.m) := hpi_real
      _ = 2 * ((piTildeNum spec piCoins t : ℝ) * (2 : ℝ) ^ spec.m /
            ((5000 * spec.P * paramNpi spec.q spec.P : ℕ) : ℝ)) := by
          dsimp only [piTildeReal, piTildeRealOfHat, piTildeNum]
          push_cast; field_simp
  have hKlt : (piTildeNum spec piCoins t : ℝ) * (2 : ℝ) ^ spec.m /
      ((5000 * spec.P * paramNpi spec.q spec.P : ℕ) : ℝ) <
      ((piTildeNum spec piCoins t * 2 ^ spec.m /
        (5000 * spec.P * paramNpi spec.q spec.P) : ℕ) : ℝ) + 1 := by
    have hlt := Nat.lt_mul_div_succ (piTildeNum spec piCoins t * 2 ^ spec.m) hDq
    have hlt' : (piTildeNum spec piCoins t : ℝ) * (2 : ℝ) ^ spec.m <
        ((5000 * spec.P * paramNpi spec.q spec.P : ℕ) : ℝ) *
          (((piTildeNum spec piCoins t * 2 ^ spec.m /
            (5000 * spec.P * paramNpi spec.q spec.P) : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    rw [div_lt_iff₀ (by exact_mod_cast hDq)]
    linarith
  have hreal : (piPoolCount spec t : ℝ) <
      ((2 * (piTildeNum spec piCoins t * 2 ^ spec.m /
        (5000 * spec.P * paramNpi spec.q spec.P) + 1) : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast hreal

theorem card_heavySet_lt {spec : InstanceSpec} {piCoins} (hpi : GoodPi spec piCoins)
    (j : Fin (paramR spec.q)) (t : Fin spec.P) :
    #(heavySet spec (piHatNum spec piCoins) j t) <
      2 ^ (spec.bWeight t + 2 * paramR spec.q * paramB spec.q + 4) := by
  let piHat := piHatNum spec piCoins
  let M := max 1 (2 ^ (ellNatOfHat spec piHat j t - paramB spec.q))
  have hsum : #(heavySet spec piHat j t) * M ≤ piPoolCount spec t := by
    rw [piPoolCount_eq_sum_card_spool]
    calc #(heavySet spec piHat j t) * M
        = ∑ _ys ∈ heavySet spec piHat j t, M := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ ys ∈ heavySet spec piHat j t, #(spool spec ys) :=
          Finset.sum_le_sum fun ys hys => (Finset.mem_filter.mp hys).2.2.2
      _ ≤ ∑ ys ∈ (queryRange spec).filter (fun ys =>
            spec.isNonTrivial ys = true ∧ spec.tagOf ys = t), #(spool spec ys) :=
          Finset.sum_le_sum_of_subset fun ys hys => by
            simp only [heavySet, Finset.mem_filter] at hys ⊢; exact ⟨hys.1, hys.2.1, hys.2.2.1⟩
  have hpool_lt_nat := piPoolCount_lt_two_mul_succ_quot hpi t
  dsimp only at hpool_lt_nat
  let K := piTildeNum spec piCoins t * 2 ^ spec.m / (5000 * spec.P * paramNpi spec.q spec.P)
  have hR_bound : 2 * j.val + 2 ≤ 2 * paramR spec.q := by have := j.isLt; omega
  have hpool_lt_M : piPoolCount spec t <
      M * 2 ^ (spec.bWeight t + 2 * paramR spec.q * paramB spec.q + 4) := by
    rcases Nat.eq_zero_or_pos K with hK0 | hKpos
    · have h1 : 1 ≤ M := le_max_left _ _
      have h16 : 2 < 2 ^ 4 := by norm_num
      have hpow4 : 2 < 2 ^ (spec.bWeight t + 2 * paramR spec.q * paramB spec.q + 4) :=
        lt_of_lt_of_le h16 (Nat.pow_le_pow_right Nat.two_pos (by omega))
      calc piPoolCount spec t < 2 * (0 + 1) := by simpa [K, hK0] using hpool_lt_nat
        _ < 1 * 2 ^ (spec.bWeight t + 2 * paramR spec.q * paramB spec.q + 4) := by omega
        _ ≤ M * 2 ^ (spec.bWeight t + 2 * paramR spec.q * paramB spec.q + 4) :=
            Nat.mul_le_mul_right _ h1
    · have hK_lt_pow : K < 2 ^ (logTermOfHat spec piHat t + 1) := by
        simpa [K, logTermOfHat, piHat, piTildeNum] using Nat.lt_pow_succ_log_self Nat.one_lt_two K
      have h2K1 : 2 * (K + 1) ≤ 2 ^ (logTermOfHat spec piHat t + 2) := by
        calc 2 * (K + 1) ≤ 2 * 2 ^ (logTermOfHat spec piHat t + 1) :=
              Nat.mul_le_mul_left 2 hK_lt_pow
          _ = 2 ^ (logTermOfHat spec piHat t + 2) := by rw [← pow_succ']
      have hlog_le : logTermOfHat spec piHat t + 2 ≤
          (ellNatOfHat spec piHat j t - paramB spec.q) +
            (spec.bWeight t + (2 * j.val + 2) * paramB spec.q + 4) := by
        have hell_le : ellOfHat spec piHat j t ≤ (ellNatOfHat spec piHat j t : ℤ) := by
          dsimp only [ellNatOfHat]; exact Int.self_le_toNat _
        have hB : 24 ≤ paramB spec.q := paramB_ge spec.q
        have hsum_z : (logTermOfHat spec piHat t + 2 : ℤ) = ellOfHat spec piHat j t +
            (spec.bWeight t : ℤ) + ((2 * (j.val : ℤ) + 1) * (paramB spec.q : ℤ)) + 4 := by
          dsimp only [ellOfHat]; ring
        have hsub_z : ((ellNatOfHat spec piHat j t : ℤ) - paramB spec.q) ≤
            ((ellNatOfHat spec piHat j t - paramB spec.q : ℕ) : ℤ) := by omega
        have hjB : ((2 * (j.val : ℤ) + 1) * (paramB spec.q : ℤ)) + paramB spec.q =
            ((2 * j.val + 2) * paramB spec.q : ℕ) := by push_cast; ring
        have htot_z : (logTermOfHat spec piHat t + 2 : ℤ) ≤
            ((ellNatOfHat spec piHat j t - paramB spec.q : ℕ) : ℤ) +
              (spec.bWeight t + (2 * j.val + 2) * paramB spec.q + 4 : ℕ) := by
          push_cast; linarith
        exact_mod_cast htot_z
      have hM_ge : 2 ^ (ellNatOfHat spec piHat j t - paramB spec.q) ≤ M := le_max_right _ _
      have hpow_tot : 2 ^ (logTermOfHat spec piHat t + 2) ≤
          M * 2 ^ (spec.bWeight t + 2 * paramR spec.q * paramB spec.q + 4) := by
        calc 2 ^ (logTermOfHat spec piHat t + 2)
            ≤ 2 ^ ((ellNatOfHat spec piHat j t - paramB spec.q) +
                (spec.bWeight t + (2 * j.val + 2) * paramB spec.q + 4)) :=
              Nat.pow_le_pow_right Nat.two_pos hlog_le
          _ = 2 ^ (ellNatOfHat spec piHat j t - paramB spec.q) *
                2 ^ (spec.bWeight t + (2 * j.val + 2) * paramB spec.q + 4) := pow_add _ _ _
          _ ≤ M * 2 ^ (spec.bWeight t + 2 * paramR spec.q * paramB spec.q + 4) := by
              refine Nat.mul_le_mul hM_ge (Nat.pow_le_pow_right Nat.two_pos ?_)
              have := Nat.mul_le_mul_right (paramB spec.q) hR_bound
              omega
      exact lt_of_lt_of_le (show piPoolCount spec t < 2 * (K + 1) from hpool_lt_nat)
        (h2K1.trans hpow_tot)
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hsum (hpool_lt_M.trans_eq (Nat.mul_comm _ _)))

/-- Predicate for queries in `BadLight_j`: active, light (`|S_pool| < 2^(ℓ_j - B)`), and answered
`true` by `Ostar`. -/
@[expose] def isBadLight (spec : InstanceSpec) (piHat : Fin spec.P → ℕ)
    (j : Fin (paramR spec.q)) (Ostar : List Bool × ℕ → Bool) (ys : List Bool × ℕ) : Bool :=
  isActiveOfHat spec piHat j ys &&
    decide (#(spool spec ys) < 2 ^ (ellNatOfHat spec piHat j (spec.tagOf ys) - paramB spec.q)) &&
    Ostar ys

/-- Pooled probability `p_BL(j)` of landing in `BadLight_j`. -/
@[expose] noncomputable def pBL (spec : InstanceSpec) (piHat : Fin spec.P → ℕ)
    (j : Fin (paramR spec.q)) (Ostar : List Bool × ℕ → Bool) : ℝ :=
  (#{p : Fin spec.q × BitString spec.m |
    isBadLight spec piHat j Ostar (spec.Q p.1 p.2) = true} : ℝ) /
    ((spec.q : ℝ) * (2 : ℝ) ^ spec.m)

private lemma card_badLight_eq_sum (spec : InstanceSpec) (piHat : Fin spec.P → ℕ)
    (j : Fin (paramR spec.q)) (Ostar : List Bool × ℕ → Bool) :
    #{p : Fin spec.q × BitString spec.m | isBadLight spec piHat j Ostar (spec.Q p.1 p.2) = true} =
      ∑ t : Fin spec.P, ∑ ys ∈ (queryRange spec).filter (fun ys =>
        isBadLight spec piHat j Ostar ys = true ∧ spec.tagOf ys = t), #(spool spec ys) := by
  classical
  have h1 : #{p : Fin spec.q × BitString spec.m |
      isBadLight spec piHat j Ostar (spec.Q p.1 p.2) = true} =
      ∑ ys ∈ queryRange spec, #{p : Fin spec.q × BitString spec.m | spec.Q p.1 p.2 = ys ∧
        isBadLight spec piHat j Ostar (spec.Q p.1 p.2) = true} := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin spec.q × BitString spec.m =>
      spec.Q p.1 p.2) (t := queryRange spec)
      (fun p _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))]
    refine Finset.sum_congr rfl fun ys _ => congrArg Finset.card ?_
    ext p; simp [and_comm]
  have h2 : ∑ ys ∈ queryRange spec, #{p : Fin spec.q × BitString spec.m | spec.Q p.1 p.2 = ys ∧
      isBadLight spec piHat j Ostar (spec.Q p.1 p.2) = true} =
      ∑ ys ∈ (queryRange spec).filter (fun ys => isBadLight spec piHat j Ostar ys = true),
        #(spool spec ys) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ys _ => ?_
    split_ifs with hbl
    · congr 1; ext p; simp only [spool, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hbl⟩⟩
    · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ ⟨hp, hbad⟩ =>
        hbl (hp ▸ hbad))
  rw [h1, h2]
  calc ∑ ys ∈ (queryRange spec).filter (fun ys => isBadLight spec piHat j Ostar ys = true),
        #(spool spec ys)
      = ∑ ys ∈ (queryRange spec).filter (fun ys => isBadLight spec piHat j Ostar ys = true),
          ∑ t : Fin spec.P, if spec.tagOf ys = t then #(spool spec ys) else 0 :=
        Finset.sum_congr rfl fun ys _ => by simp
    _ = ∑ t : Fin spec.P, ∑ ys ∈ (queryRange spec).filter (fun ys =>
          isBadLight spec piHat j Ostar ys = true),
          if spec.tagOf ys = t then #(spool spec ys) else 0 := Finset.sum_comm
    _ = ∑ t : Fin spec.P, ∑ ys ∈ (queryRange spec).filter (fun ys =>
          isBadLight spec piHat j Ostar ys = true ∧ spec.tagOf ys = t), #(spool spec ys) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_filter, Finset.filter_filter]

private lemma badLight_tag_le (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (j : Fin (paramR spec.q)) (Ostar : List Bool × ℕ → Bool) (t : Fin spec.P)
    (hcnt : #((queryRange spec).filter fun ys =>
      isBadLight spec (piHatNum spec piCoins) j Ostar ys = true ∧ spec.tagOf ys = t) <
      2 ^ (spec.bWeight t + 1)) :
    ((∑ ys ∈ (queryRange spec).filter (fun ys =>
        isBadLight spec (piHatNum spec piCoins) j Ostar ys = true ∧ spec.tagOf ys = t),
        #(spool spec ys) : ℕ) : ℝ) ≤
      piTildeReal spec piCoins t * ((spec.q : ℝ) * (2 : ℝ) ^ spec.m) /
        (2 * (2 : ℝ) ^ (2 * paramB spec.q)) := by
  let piHat := piHatNum spec piCoins
  let D_q := 5000 * spec.P * paramNpi spec.q spec.P
  have hDq : 0 < D_q := by have := spec.hP; have := paramNpi_pos spec.hq spec.hP; positivity
  by_cases hell : ellOfHat spec piHat j t ≤ (paramB spec.q : ℤ)
  · have hempty : (queryRange spec).filter (fun ys =>
        isBadLight spec piHat j Ostar ys = true ∧ spec.tagOf ys = t) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ys hys ⟨hbl, htag⟩
      simp only [isBadLight, isActiveOfHat, Bool.and_eq_true, decide_eq_true_eq, htag] at hbl
      have hsub0 : ellNatOfHat spec piHat j t - paramB spec.q = 0 := by
        dsimp only [ellNatOfHat]; omega
      have hsp : #(spool spec ys) = 0 := Nat.lt_one_iff.mp (by simpa [hsub0] using hbl.1.2)
      obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hys
      exact (Finset.card_ne_zero.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩) hsp
    rw [hempty, Finset.sum_empty, Nat.cast_zero]
    have : 0 ≤ piTildeReal spec piCoins t := by
      dsimp only [piTildeReal, piTildeRealOfHat]; positivity
    positivity
  · have hB24 := paramB_ge spec.q
    have hlog27 : 27 ≤ logTermOfHat spec piHat t := by
      have hBz : (24 : ℤ) ≤ (paramB spec.q : ℤ) := Int.ofNat_le.mpr hB24
      have hjz : (0 : ℤ) ≤ (j.val : ℤ) := Int.natCast_nonneg _
      have hjB : (24 : ℤ) ≤ (2 * (j.val : ℤ) + 1) * (paramB spec.q : ℤ) := by nlinarith
      dsimp only [ellOfHat] at hell; omega
    have hpow_le_K : (2 : ℝ) ^ logTermOfHat spec piHat t ≤
        piTildeReal spec piCoins t * ((spec.q : ℝ) * (2 : ℝ) ^ spec.m) := by
      have hK1 : 2 ^ logTermOfHat spec piHat t ≤ piTildeNum spec piCoins t * 2 ^ spec.m / D_q :=
        Nat.pow_log_le_self 2 fun h0 => by
          dsimp only [logTermOfHat] at hlog27
          rw [show piTildeNumOfHat spec.q spec.P piHat t * 2 ^ spec.m /
            (5000 * spec.P * paramNpi spec.q spec.P) = 0 from h0, Nat.log_zero_right] at hlog27
          omega
      have hK2 : (2 : ℝ) ^ logTermOfHat spec piHat t * (D_q : ℝ) ≤
          (piTildeNum spec piCoins t : ℝ) * (2 : ℝ) ^ spec.m := by
        exact_mod_cast (Nat.mul_le_mul_right D_q hK1).trans (Nat.div_mul_le_self _ D_q)
      have hrew : piTildeReal spec piCoins t * ((spec.q : ℝ) * (2 : ℝ) ^ spec.m) =
          (piTildeNum spec piCoins t : ℝ) * (2 : ℝ) ^ spec.m / (D_q : ℝ) := by
        have hq0 : (spec.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr spec.hq.ne'
        have hP0 : (spec.P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr spec.hP.ne'
        have hN0 : (paramNpi spec.q spec.P : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (paramNpi_pos spec.hq spec.hP).ne'
        dsimp only [piTildeReal, piTildeRealOfHat, piTildeNum, piHat, D_q]
        push_cast; field_simp
      rw [hrew, le_div_iff₀ (by exact_mod_cast hDq)]
      exact hK2
    have hnat_le : (∑ ys ∈ (queryRange spec).filter (fun ys =>
        isBadLight spec piHat j Ostar ys = true ∧ spec.tagOf ys = t), #(spool spec ys)) ≤
        2 ^ (spec.bWeight t + 1) * 2 ^ (ellNatOfHat spec piHat j t - paramB spec.q) :=
      (Finset.sum_le_sum (g := fun _ => 2 ^ (ellNatOfHat spec piHat j t - paramB spec.q))
        fun ys hys => by
          simp only [Finset.mem_filter, isBadLight, Bool.and_eq_true, decide_eq_true_eq] at hys
          rw [hys.2.2] at hys; exact hys.2.1.1.2.le).trans <| by
        rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hcnt.le
    have hexp_eq : (spec.bWeight t + 1) + (ellNatOfHat spec piHat j t - paramB spec.q) +
        (1 + 2 * paramB spec.q) ≤ logTermOfHat spec piHat t := by
      have hell_z : (ellNatOfHat spec piHat j t : ℤ) = ellOfHat spec piHat j t := by
        dsimp only [ellNatOfHat]; exact Int.toNat_of_nonneg (by omega)
      have hjB : (paramB spec.q : ℤ) ≤ (2 * (j.val : ℤ) + 1) * (paramB spec.q : ℤ) := by
        have hjz : (0 : ℤ) ≤ j.val := Int.natCast_nonneg _
        have hBz : (0 : ℤ) ≤ paramB spec.q := Int.natCast_nonneg _
        nlinarith
      have hsum_z : (logTermOfHat spec piHat t : ℤ) = (ellNatOfHat spec piHat j t : ℤ) +
          (spec.bWeight t : ℤ) + (2 * (j.val : ℤ) + 1) * (paramB spec.q : ℤ) + 2 := by
        rw [hell_z]; dsimp only [ellOfHat]; ring
      have hdiff_z : ((ellNatOfHat spec piHat j t - paramB spec.q : ℕ) : ℤ) =
          (ellNatOfHat spec piHat j t : ℤ) - paramB spec.q := by omega
      exact_mod_cast (by push_cast; rw [hdiff_z]; linarith :
        ((spec.bWeight t + 1 + (ellNatOfHat spec piHat j t - paramB spec.q) +
          (1 + 2 * paramB spec.q) : ℕ) : ℤ) ≤ (logTermOfHat spec piHat t : ℤ))
    have hpow_nat : 2 ^ (spec.bWeight t + 1) * 2 ^ (ellNatOfHat spec piHat j t - paramB spec.q) *
        (2 * 2 ^ (2 * paramB spec.q)) ≤ 2 ^ logTermOfHat spec piHat t := by
      calc _ = 2 ^ ((spec.bWeight t + 1) + (ellNatOfHat spec piHat j t - paramB spec.q) +
              (1 + 2 * paramB spec.q)) := by rw [pow_add, pow_add, pow_add, pow_one]; ring
        _ ≤ 2 ^ logTermOfHat spec piHat t := Nat.pow_le_pow_right Nat.two_pos hexp_eq
    have hpow_real : ((∑ ys ∈ (queryRange spec).filter (fun ys =>
        isBadLight spec piHat j Ostar ys = true ∧ spec.tagOf ys = t), #(spool spec ys) : ℕ) : ℝ) *
        (2 * (2 : ℝ) ^ (2 * paramB spec.q)) ≤ (2 : ℝ) ^ logTermOfHat spec piHat t := by
      exact_mod_cast (Nat.mul_le_mul_right _ hnat_le).trans hpow_nat
    rw [le_div_iff₀ (by positivity)]
    exact hpow_real.trans hpow_le_K

/-- **`q · p_BL(j) < 1 / 10^14`** given the per-tag counting bound
`#{ys ∈ queryRange | isBadLight ys ∧ tagOf ys = t} < 2^(bWeight t + 1)`. -/
theorem q_mul_pBL_lt {spec : InstanceSpec}
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P)
    (j : Fin (paramR spec.q)) (Ostar : List Bool × ℕ → Bool)
    (hcnt : ∀ t : Fin spec.P,
      #((queryRange spec).filter fun ys =>
        isBadLight spec (piHatNum spec piCoins) j Ostar ys = true ∧ spec.tagOf ys = t) <
        2 ^ (spec.bWeight t + 1)) :
    (spec.q : ℝ) * pBL spec (piHatNum spec piCoins) j Ostar < 1 / 10 ^ 14 := by
  have hq0 : (0 : ℝ) < spec.q := Nat.cast_pos.mpr spec.hq
  have h2m0 : (0 : ℝ) < (2 : ℝ) ^ spec.m := by positivity
  have hsum_all := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) =>
    badLight_tag_le spec piCoins j Ostar t (hcnt t)
  have hsum_pi := sum_piTildeReal_lt_two spec piCoins
  have hpBL_le : pBL spec (piHatNum spec piCoins) j Ostar < (2 : ℝ)⁻¹ ^ (2 * paramB spec.q) := by
    have hdiv_all : pBL spec (piHatNum spec piCoins) j Ostar ≤
        (∑ t : Fin spec.P, piTildeReal spec piCoins t) / (2 * (2 : ℝ) ^ (2 * paramB spec.q)) := by
      rw [pBL, card_badLight_eq_sum, Nat.cast_sum, div_le_iff₀ (mul_pos hq0 h2m0)]
      calc (∑ t : Fin spec.P, ((∑ ys ∈ _, #(spool spec ys) : ℕ) : ℝ))
          ≤ ∑ t : Fin spec.P, piTildeReal spec piCoins t * ((spec.q : ℝ) * (2 : ℝ) ^ spec.m) /
              (2 * (2 : ℝ) ^ (2 * paramB spec.q)) := hsum_all
        _ = ((∑ t : Fin spec.P, piTildeReal spec piCoins t) /
              (2 * (2 : ℝ) ^ (2 * paramB spec.q))) * ((spec.q : ℝ) * (2 : ℝ) ^ spec.m) := by
            simp_rw [div_eq_mul_inv, mul_assoc, ← Finset.sum_mul]; ring
    have hlt2 : (∑ t : Fin spec.P, piTildeReal spec piCoins t) /
          (2 * (2 : ℝ) ^ (2 * paramB spec.q)) <
        2 / (2 * (2 : ℝ) ^ (2 * paramB spec.q)) :=
      div_lt_div_of_pos_right hsum_pi (by positivity)
    have h2eq : 2 / (2 * (2 : ℝ) ^ (2 * paramB spec.q)) = (2 : ℝ)⁻¹ ^ (2 * paramB spec.q) := by
      rw [inv_pow]; field_simp
    exact lt_of_le_of_lt hdiv_all (hlt2.trans_eq h2eq)
  have hqB : (spec.q : ℝ) * (2 : ℝ)⁻¹ ^ (2 * paramB spec.q) ≤ (2 : ℝ)⁻¹ ^ 48 := by
    have hq_le : spec.q ≤ 2 ^ (2 * paramB spec.q - 48) := by
      have h1 := Nat.le_pow_clog Nat.one_lt_two spec.q
      have h2 : Nat.clog 2 spec.q ≤ 2 * paramB spec.q - 48 := by simp only [paramB]; omega
      exact h1.trans (Nat.pow_le_pow_right Nat.two_pos h2)
    have hpow48 : (2 : ℝ) ^ 48 * (spec.q : ℝ) ≤ (2 : ℝ) ^ (2 * paramB spec.q) := by
      have hB : 48 ≤ 2 * paramB spec.q := by simp only [paramB]; omega
      have hnat : 2 ^ 48 * spec.q ≤ 2 ^ (2 * paramB spec.q) := by
        calc 2 ^ 48 * spec.q ≤ 2 ^ 48 * 2 ^ (2 * paramB spec.q - 48) := Nat.mul_le_mul_left _ hq_le
          _ = 2 ^ (48 + (2 * paramB spec.q - 48)) := (pow_add 2 _ _).symm
          _ = 2 ^ (2 * paramB spec.q) := by congr 1; omega
      exact_mod_cast hnat
    have hmul_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * paramB spec.q) := by positivity
    calc (spec.q : ℝ) * (2 : ℝ)⁻¹ ^ (2 * paramB spec.q)
        = ((2 : ℝ) ^ 48 * (spec.q : ℝ)) *
            ((2 : ℝ) ^ (2 * paramB spec.q))⁻¹ * ((2 : ℝ) ^ 48)⁻¹ := by
          rw [inv_pow]; field_simp
      _ ≤ (2 : ℝ) ^ (2 * paramB spec.q) *
            ((2 : ℝ) ^ (2 * paramB spec.q))⁻¹ * ((2 : ℝ) ^ 48)⁻¹ := by
          gcongr
      _ = (2 : ℝ)⁻¹ ^ 48 := by rw [inv_pow]; field_simp
  have h14 : ((2 : ℝ)⁻¹ ^ 48) < 1 / 10 ^ 14 := by norm_num
  have hlt1 := mul_lt_mul_of_pos_left hpBL_le hq0
  linarith

end Cslib.Complexity.PrivateCoinCollapse
