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
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing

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
  exact Finset.sum_congr rfl fun ω _ => by
    by_cases h : P ω <;> simp [PMF.uniformOfFintype_apply, Set.mem_ofPred_eq, h]

/-- Complement density identity on a nonempty finite type: `Pr[P] = 1 - Pr[¬ P]`. -/
lemma dens_compl_eq_one_sub {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) [DecidablePred P] [DecidablePred fun ω => ¬ P ω] :
    (Finset.dens {ω : Ω | P ω} : ℝ) = 1 - (Finset.dens {ω : Ω | ¬ P ω} : ℝ) := by
  have h := toOuterMeasure_toReal_add_compl (PMF.uniformOfFintype Ω) {ω : Ω | P ω}
  rw [Set.compl_ofPred] at h
  rw [dens_eq_toOuterMeasure_uniformOfFintype, dens_eq_toOuterMeasure_uniformOfFintype]
  linarith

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
  rw [piReal, div_le_one (mul_pos (Nat.cast_pos.mpr spec.hq) (by positivity))]
  exact_mod_cast (by
    simpa [piPoolCount] using
      Finset.card_filter_le (Finset.univ : Finset (Fin spec.q × BitString spec.m)) _ :
    piPoolCount spec t ≤ spec.q * 2 ^ spec.m)

private lemma piTrial_mean_bounds (spec : InstanceSpec) (t : Fin spec.P) :
    let g : PiTrialCoins spec.q spec.m spec.P → ℝ := fun c =>
      if spec.isNonTrivial (spec.Q (modIdx spec.hq c.idx) c.rand) = true ∧
          spec.tagOf (spec.Q (modIdx spec.hq c.idx) c.rand) = t then 1 else 0
    let μ := (∑ c : PiTrialCoins spec.q spec.m spec.P, g c) /
      (Fintype.card (PiTrialCoins spec.q spec.m spec.P) : ℝ)
    |μ - piReal spec t| ≤ tauMin spec.q spec.P / 4 := by
  dsimp only
  let f : Fin spec.q → BitString spec.m → ℝ := fun i r =>
    if spec.isNonTrivial (spec.Q i r) = true ∧ spec.tagOf (spec.Q i r) = t then 1 else 0
  have hf0 (i) (r) : 0 ≤ f i r := by dsimp only [f]; split_ifs <;> norm_num
  have hμ : (∑ c : PiTrialCoins spec.q spec.m spec.P, f (modIdx spec.hq c.idx) c.rand) /
      (Fintype.card (PiTrialCoins spec.q spec.m spec.P) : ℝ) =
      (∑ r : BitString spec.m, (∑ v : BitString (paramKi spec.q spec.P), f (modIdx spec.hq v) r) /
        (2 : ℝ) ^ paramKi spec.q spec.P) / (2 : ℝ) ^ spec.m := by
    let e : PiTrialCoins spec.q spec.m spec.P ≃
        BitString (paramKi spec.q spec.P) × BitString spec.m :=
      ⟨fun c => (c.idx, c.rand), fun (i, r) => ⟨i, r⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    rw [Fintype.sum_equiv e (fun c => f (modIdx spec.hq c.idx) c.rand)
      (fun p => f (modIdx spec.hq p.1) p.2) (fun _ => rfl), card_piTrialCoins]
    push_cast
    sum_ring [Fintype.sum_prod_type, pow_add, div_eq_mul_inv, mul_inv]
  have hpi_eq : piReal spec t =
      (∑ r : BitString spec.m, (∑ i : Fin spec.q, f i r) / (spec.q : ℝ)) / (2 : ℝ) ^ spec.m := by
    rw [piReal, piPoolCount, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    sum_ring [f, Fintype.sum_prod_type, div_eq_mul_inv, mul_inv]
  have hup : (∑ c : PiTrialCoins spec.q spec.m spec.P, f (modIdx spec.hq c.idx) c.rand) /
      (Fintype.card (PiTrialCoins spec.q spec.m spec.P) : ℝ) ≤
      (1 + (spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P) * piReal spec t := by
    rw [hμ, hpi_eq]
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ =>
      modIdx_expect_le (K := paramKi spec.q spec.P) spec.hq (fun i => f i r) (fun i => hf0 i r))
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ spec.m)).trans_eq (by sum_ring [div_eq_mul_inv])
  have hlo : (1 - (spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P) * piReal spec t ≤
      (∑ c : PiTrialCoins spec.q spec.m spec.P, f (modIdx spec.hq c.idx) c.rand) /
        (Fintype.card (PiTrialCoins spec.q spec.m spec.P) : ℝ) := by
    rw [hμ, hpi_eq]
    refine (le_of_eq (by sum_ring [div_eq_mul_inv])).trans (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun r _ =>
        modIdx_expect_ge (K := paramKi spec.q spec.P) spec.hq (fun i => f i r) (fun i => hf0 i r))
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ spec.m))
  have hpow : 40000 * spec.q * spec.q * spec.P ≤ 2 ^ paramKi spec.q spec.P := by
    have := Nat.le_pow_clog Nat.one_lt_two spec.q
    have : spec.P ≤ 2 ^ Nat.clog 2 (spec.P + 1) :=
      (Nat.le_succ _).trans (Nat.le_pow_clog Nat.one_lt_two _)
    have : 40000 ≤ 2 ^ 40 := by norm_num
    refine (show 40000 * spec.q * spec.q * spec.P ≤ 2 ^ 40 * 2 ^ Nat.clog 2 spec.q *
        2 ^ Nat.clog 2 spec.q * 2 ^ Nat.clog 2 (spec.P + 1) by gcongr).trans_eq ?_
    dsimp only [paramKi]
    rw [two_mul, pow_add, pow_add, pow_add]
    ring
  have hqdiv : (spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P ≤ tauMin spec.q spec.P / 4 := by
    have hD : (0 : ℝ) < ((10000 * spec.q * spec.P : ℕ) : ℝ) * 4 :=
      mul_pos (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by norm_num) spec.hq) spec.hP))
        (by norm_num)
    rw [tauMin, div_div, div_le_div_iff₀ (by positivity) hD]
    cast_linarith [hpow]
  have hpi0 : 0 ≤ piReal spec t := div_nonneg (Nat.cast_nonneg _) (by positivity)
  rw [abs_sub_le_iff]
  constructor <;> nlinarith only [hup, hlo, hqdiv, piReal_le_one spec t, hpi0,
    show (0 : ℝ) ≤ (spec.q : ℝ) / (2 : ℝ) ^ paramKi spec.q spec.P by positivity]

private lemma dens_filter_badPi_tag_le (spec : InstanceSpec) (t : Fin spec.P) :
    (Finset.dens {piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P |
        tauMin spec.q spec.P / 2 < |piHatReal spec piCoins t - piReal spec t|} : ℝ) ≤
      2 * ((2000 * spec.P : ℕ) : ℝ)⁻¹ ^ 4 := by
  classical
  have hN : 0 < paramNpi spec.q spec.P := paramNpi_pos spec.hq spec.hP
  let g : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P → ℝ := fun _ c =>
    if spec.isNonTrivial (spec.Q (modIdx spec.hq c.idx) c.rand) = true ∧
        spec.tagOf (spec.Q (modIdx spec.hq c.idx) c.rand) = t then 1 else 0
  have havg (piCoins) :
      (∑ k : Fin (paramNpi spec.q spec.P), g k (piCoins k)) / (paramNpi spec.q spec.P : ℝ) =
        piHatReal spec piCoins t := by
    simp [g, piHatReal, piHatNum, Finset.sum_boole]
  let μ := (∑ ω : PiTrialCoins spec.q spec.m spec.P, g ⟨0, hN⟩ ω) /
    (Fintype.card (PiTrialCoins spec.q spec.m spec.P) : ℝ)
  have hmb : |μ - piReal spec t| ≤ tauMin spec.q spec.P / 4 := piTrial_mean_bounds spec t
  have hτ : 0 ≤ tauMin spec.q spec.P / 4 :=
    div_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (by norm_num)
  have hg0 : ∀ k c, 0 ≤ g k c := fun _ _ => by
    dsimp only [g]
    split_ifs <;> norm_num
  have hg1 : ∀ k c, g k c ≤ 1 := fun _ _ => by
    dsimp only [g]
    split_ifs <;> norm_num
  have hle := hoeffding_pi_uniform_le hN g one_pos hg0 hg1 hτ
  have hge := hoeffding_pi_uniform_ge hN g one_pos hg0 hg1 hτ
  have hmean : (∑ k : Fin (paramNpi spec.q spec.P),
      (∑ ω : PiTrialCoins spec.q spec.m spec.P, g k ω) /
        (Fintype.card (PiTrialCoins spec.q spec.m spec.P) : ℝ)) /
        (paramNpi spec.q spec.P : ℝ) = μ := by
    simp only [g, μ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero (R := ℝ).mpr hN.ne')]
  dsimp only at hle hge
  rw [PMF.pi_uniformOfFintype, hmean] at hle hge
  simp_rw [havg] at hle hge
  have hexp :
      Real.exp (-2 * (paramNpi spec.q spec.P : ℝ) * (tauMin spec.q spec.P / 4) ^ 2 / 1 ^ 2) ≤
      ((2000 * spec.P : ℕ) : ℝ)⁻¹ ^ 4 := by
    have : (spec.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr spec.hq.ne'
    have : (spec.P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr spec.hP.ne'
    rw [show -2 * (paramNpi spec.q spec.P : ℝ) * (tauMin spec.q spec.P / 4) ^ 2 / 1 ^ 2 =
        -(4 * ((max 1 (Nat.clog 2 (2000 * spec.P)) : ℕ) : ℝ)) by
      simp only [paramNpi, tauMin]
      push_cast
      field_simp
      ring]
    exact exp_neg_four_log_le (Nat.mul_pos (by norm_num) spec.hP) (by
      gcongr
      exact_mod_cast le_max_right 1 (Nat.clog 2 (2000 * spec.P)))
  rw [dens_eq_toOuterMeasure_uniformOfFintype]
  have hto := toOuterMeasure_toReal_le_add (PMF.uniformOfFintype _)
    (E := {piCoins | tauMin spec.q spec.P / 2 < |piHatReal spec piCoins t - piReal spec t|})
    (s := {piCoins | piHatReal spec piCoins t ≤ μ - tauMin spec.q spec.P / 4})
    (t := {piCoins | μ + tauMin spec.q spec.P / 4 ≤ piHatReal spec piCoins t}) fun piCoins hlt => by
      simp only [Set.mem_ofPred_eq] at hlt ⊢
      rcases lt_abs.mp hlt with h | h
      · exact Or.inr (by linarith [(abs_sub_le_iff.1 hmb).1])
      · exact Or.inl (by linarith [(abs_sub_le_iff.1 hmb).2])
  linarith [hle.trans hexp, hge.trans hexp]

/-- **`Pr[¬ GoodPi] ≤ 1 / 1000`**. -/
theorem dens_filter_not_goodPi_le (spec : InstanceSpec)
    [DecidablePred fun piCoins : Fin (paramNpi spec.q spec.P) →
      PiTrialCoins spec.q spec.m spec.P => ¬ GoodPi spec piCoins] :
    (Finset.dens {piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P |
        ¬ GoodPi spec piCoins} : ℝ) ≤ 1 / 1000 := by
  classical
  rw [dens_eq_toOuterMeasure_uniformOfFintype]
  refine (toOuterMeasure_toReal_le_card_mul (PMF.uniformOfFintype _) Finset.univ
    (fun t : Fin spec.P =>
      {piCoins | tauMin spec.q spec.P / 2 < |piHatReal spec piCoins t - piReal spec t|})
    (E := {piCoins | ¬ GoodPi spec piCoins})
    (fun piCoins hnot => by
      simp only [Set.mem_ofPred_eq, GoodPi, not_forall, not_le] at hnot
      obtain ⟨t, ht⟩ := hnot
      exact ⟨t, Finset.mem_univ t, ht⟩)
    (fun t _ => by
      rw [← dens_eq_toOuterMeasure_uniformOfFintype]
      exact dens_filter_badPi_tag_le spec t)).trans ?_
  have hP1 : (1 : ℝ) ≤ spec.P := Nat.one_le_cast.mpr spec.hP
  simp only [Finset.card_univ, Fintype.card_fin, inv_pow, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
  rw [← div_eq_mul_inv, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [one_le_pow₀ hP1 (n := 3)]

private lemma piTildeReal_eq_max (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P) (t : Fin spec.P) :
    piTildeReal spec piCoins t = max (piHatReal spec piCoins t) (2 * tauMin spec.q spec.P) := by
  have : (0 : ℝ) < spec.q := Nat.cast_pos.mpr spec.hq
  have : (0 : ℝ) < spec.P := Nat.cast_pos.mpr spec.hP
  have : (0 : ℝ) < paramNpi spec.q spec.P := Nat.cast_pos.mpr (paramNpi_pos spec.hq spec.hP)
  simp only [piTildeReal, piTildeRealOfHat, piTildeNumOfHat, piHatReal, tauMin, Nat.cast_max]
  rw [div_eq_mul_inv, max_mul_of_nonneg _ _ (by positivity)]
  congr 1
  · push_cast
    field_simp
  · push_cast
    field_simp
    ring

theorem piReal_le_two_mul_piTildeReal {spec : InstanceSpec} {piCoins} (hpi : GoodPi spec piCoins)
    (t : Fin spec.P) :
    piReal spec t ≤ 2 * piTildeReal spec piCoins t := by
  have hτ : 0 ≤ tauMin spec.q spec.P := div_nonneg zero_le_one (Nat.cast_nonneg _)
  rw [piTildeReal_eq_max]
  linarith [le_max_left (piHatReal spec piCoins t) (2 * tauMin spec.q spec.P),
    le_max_right (piHatReal spec piCoins t) (2 * tauMin spec.q spec.P),
    (abs_sub_le_iff.1 (hpi t)).2]

theorem sum_piTildeReal_lt_two (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P) :
    ∑ t : Fin spec.P, piTildeReal spec piCoins t < 2 := by
  have hsum_hat : ∑ t : Fin spec.P, piHatReal spec piCoins t ≤ 1 := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun k : Fin (paramNpi spec.q spec.P) =>
        spec.tagOf (spec.Q (modIdx spec.hq (piCoins k).idx) (piCoins k).rand))
      (s := Finset.univ.filter fun k =>
        spec.isNonTrivial (spec.Q (modIdx spec.hq (piCoins k).idx) (piCoins k).rand) = true)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.filter_filter] at hfib
    simp only [piHatReal, ← Finset.sum_div]
    rw [div_le_one (Nat.cast_pos.mpr (paramNpi_pos spec.hq spec.hP))]
    exact_mod_cast hfib ▸ (Finset.card_filter_le _ _).trans_eq (by simp)
  have hsum_tau : ∑ _t : Fin spec.P, (2 * tauMin spec.q spec.P) < 1 := by
    have : (1 : ℝ) ≤ spec.q := Nat.one_le_cast.mpr spec.hq
    have : (0 : ℝ) < spec.P := Nat.cast_pos.mpr spec.hP
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, tauMin]
    push_cast
    rw [mul_one_div, mul_div_assoc', div_lt_one (by positivity)]
    nlinarith
  have hle : ∑ t : Fin spec.P, piTildeReal spec piCoins t ≤
      (∑ t : Fin spec.P, piHatReal spec piCoins t) +
        ∑ _t : Fin spec.P, (2 * tauMin spec.q spec.P) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [piTildeReal_eq_max]
    exact max_le
      (le_add_of_nonneg_right (mul_nonneg zero_le_two (div_nonneg zero_le_one (Nat.cast_nonneg _))))
      (le_add_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  linarith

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

theorem inMidBand_disjoint (spec : InstanceSpec) (piHat : Fin spec.P → ℕ)
    {j₁ j₂ : Fin (paramR spec.q)} (hne : j₁ ≠ j₂) (ys : List Bool × ℕ) :
    ¬ (inMidBand spec piHat j₁ ys = true ∧ inMidBand spec piHat j₂ ys = true) := by
  rintro ⟨hm₁, hm₂⟩
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact this hne.symm hm₂ hm₁ ((lt_or_gt_of_ne hne).resolve_left hlt)
  simp only [inMidBand, isActiveOfHat, Bool.and_eq_true, decide_eq_true_eq] at hm₁ hm₂
  have hjz : (j₁.val : ℤ) + 1 ≤ j₂.val := Int.ofNat_le.mpr hlt
  have hmul : (2 * (j₁.val : ℤ) + 1) * paramB spec.q + 2 * paramB spec.q ≤
      (2 * (j₂.val : ℤ) + 1) * paramB spec.q := by
    nlinarith only [hjz, Int.natCast_nonneg (paramB spec.q)]
  have hlexp : ellNatOfHat spec piHat j₂ (spec.tagOf ys) + paramB spec.q ≤
      ellNatOfHat spec piHat j₁ (spec.tagOf ys) - paramB spec.q := by
    dsimp only [ellNatOfHat, ellOfHat] at hm₁ hm₂ ⊢
    omega
  have := Nat.pow_le_pow_right Nat.two_pos hlexp
  omega

theorem sum_pMid_le_one (spec : InstanceSpec) (piHat : Fin spec.P → ℕ) :
    ∑ j : Fin (paramR spec.q), pMid spec piHat j ≤ 1 := by
  simp only [pMid, ← Finset.sum_div]
  rw [div_le_one (mul_pos (Nat.cast_pos.mpr spec.hq) (by positivity))]
  have hcard : ∑ j : Fin (paramR spec.q),
      #{p : Fin spec.q × BitString spec.m | inMidBand spec piHat j (spec.Q p.1 p.2) = true} ≤
      spec.q * 2 ^ spec.m := by
    rw [← Finset.card_biUnion (s := (Finset.univ : Finset (Fin (paramR spec.q))))
      (t := fun j => Finset.univ.filter fun p : Fin spec.q × BitString spec.m =>
        inMidBand spec piHat j (spec.Q p.1 p.2) = true)
      fun j₁ _ j₂ _ hne => Finset.disjoint_left.mpr fun p hp₁ hp₂ =>
        inMidBand_disjoint spec piHat hne _
          ⟨(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2⟩]
    exact (Finset.card_le_univ _).trans_eq (by simp)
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
  let g : Fin (paramR spec.q) → ℝ := fun j => if ¬ GoodMid spec piHat j then 1 else 0
  have hg0 (j) : 0 ≤ g j := by dsimp only [g]; split_ifs <;> norm_num
  have hmod := modIdx_expect_le (K := paramKj spec.q) hR g hg0
  have hdiv : (∑ j : Fin (paramR spec.q), g j) / (paramR spec.q : ℝ) ≤ 1 / 25 := by
    have hsum : ∑ j : Fin (paramR spec.q), g j ≤
        200 * (spec.q : ℝ) * ∑ j : Fin (paramR spec.q), pMid spec piHat j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases h : GoodMid spec piHat j
      · simp only [g, h, not_true_eq_false, ↓reduceIte]
        dsimp only [pMid]
        positivity
      · simp only [g, h, not_false_eq_true, ↓reduceIte]
        dsimp only [GoodMid] at h
        linarith
    rw [div_le_iff₀ hRpos, show (paramR spec.q : ℝ) = 5000 * spec.q by simp [paramR]]
    nlinarith [sum_pMid_le_one spec piHat]
  have hRpow : (paramR spec.q : ℝ) / (2 : ℝ) ^ paramKj spec.q ≤ 1 / 1000 := by
    have hnat : 1000 * paramR spec.q ≤ 2 ^ paramKj spec.q := by
      simpa [paramKj, pow_add, mul_comm] using Nat.mul_le_mul (show 1000 ≤ 2 ^ 40 by norm_num)
        (Nat.le_pow_clog Nat.one_lt_two (paramR spec.q))
    rw [div_le_iff₀ (by positivity)]
    cast_linarith [hnat]
  have hdens : (Finset.dens {w : BitString (paramKj spec.q) |
      ¬ GoodMid spec piHat (modIdx hR w)} : ℝ) =
      (∑ w : BitString (paramKj spec.q), g (modIdx hR w)) / (2 : ℝ) ^ paramKj spec.q := by
    rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast]
    simp only [g, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      BitString.card, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
  rw [hdens]
  nlinarith [div_nonneg (Finset.sum_nonneg (s := Finset.univ) fun j _ => hg0 j) hRpos.le]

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
  have hcard1 : (0 : ℝ) < Fintype.card Ω₁ := Nat.cast_pos.mpr Fintype.card_pos
  have hcard2 : (0 : ℝ) < Fintype.card Ω₂ := Nat.cast_pos.mpr Fintype.card_pos
  have hG₁ : (999 / 1000 : ℝ) * Fintype.card Ω₁ ≤ G₁.card := by
    have hc := dens_compl_eq_one_sub (fun piCoins : Ω₁ => GoodPi spec piCoins)
    rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast] at hc
    exact (le_div_iff₀ hcard1).1 (by linarith [dens_filter_not_goodPi_le spec])
  have hG₂ (piCoins : Ω₁) : (959 / 1000 : ℝ) * Fintype.card Ω₂ ≤
      #{w : Ω₂ | GoodMid spec (piHatNum spec piCoins) (modIdx (paramR_pos spec.hq) w)} := by
    have hc := dens_compl_eq_one_sub
      (fun w : Ω₂ => GoodMid spec (piHatNum spec piCoins) (modIdx (paramR_pos spec.hq) w))
    rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast] at hc
    exact (le_div_iff₀ hcard2).1
      (by linarith [dens_filter_not_goodMid_le spec (piHatNum spec piCoins)])
  have hprod : #{p : Ω₁ × Ω₂ | GoodPi spec p.1 ∧
      GoodMid spec (piHatNum spec p.1) (modIdx (paramR_pos spec.hq) p.2)} =
      ∑ piCoins ∈ G₁,
        #{w : Ω₂ | GoodMid spec (piHatNum spec piCoins) (modIdx (paramR_pos spec.hq) w)} := by
    simp only [G₁, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_filter]
    exact Finset.sum_congr rfl fun piCoins _ => by by_cases h : GoodPi spec piCoins <;> simp [h]
  rw [Finset.dens_eq_card_div_card, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
    Fintype.card_prod, Nat.cast_mul, hprod, Nat.cast_sum, le_div_iff₀ (mul_pos hcard1 hcard2)]
  have hsum := Finset.sum_le_sum fun piCoins (_ : piCoins ∈ G₁) => hG₂ piCoins
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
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

private lemma card_query_eq_sum_spool (spec : InstanceSpec) (P : List Bool × ℕ → Prop)
    [DecidablePred P] :
    #{p : Fin spec.q × BitString spec.m | P (spec.Q p.1 p.2)} =
      ∑ ys ∈ (queryRange spec).filter P, #(spool spec ys) := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun p : Fin spec.q × BitString spec.m => spec.Q p.1 p.2)
    (t := (queryRange spec).filter P) fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        (Finset.mem_filter.mp hp).2⟩]
  refine Finset.sum_congr rfl fun ys hys => congrArg Finset.card ?_
  ext p
  simp only [spool, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ (Finset.mem_filter.mp hys).2, h⟩⟩

/-- Fiber decomposition of `piPoolCount` by query spools in tag `t`. -/
lemma piPoolCount_eq_sum_card_spool (spec : InstanceSpec) (t : Fin spec.P) :
    piPoolCount spec t = ∑ ys ∈ (queryRange spec).filter (fun ys =>
      spec.isNonTrivial ys = true ∧ spec.tagOf ys = t), #(spool spec ys) :=
  card_query_eq_sum_spool spec fun ys => spec.isNonTrivial ys = true ∧ spec.tagOf ys = t

private lemma piTildeReal_mul_poolSize (spec : InstanceSpec)
    (piCoins : Fin (paramNpi spec.q spec.P) → PiTrialCoins spec.q spec.m spec.P) (t : Fin spec.P) :
    piTildeReal spec piCoins t * ((spec.q : ℝ) * (2 : ℝ) ^ spec.m) =
      ((piTildeNum spec piCoins t * 2 ^ spec.m : ℕ) : ℝ) /
        ((5000 * spec.P * paramNpi spec.q spec.P : ℕ) : ℝ) := by
  have : (spec.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr spec.hq.ne'
  have : (spec.P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr spec.hP.ne'
  have : (paramNpi spec.q spec.P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (paramNpi_pos spec.hq spec.hP).ne'
  dsimp only [piTildeReal, piTildeRealOfHat, piTildeNum]
  push_cast
  field_simp

theorem card_heavySet_lt {spec : InstanceSpec} {piCoins} (hpi : GoodPi spec piCoins)
    (j : Fin (paramR spec.q)) (t : Fin spec.P) :
    #(heavySet spec (piHatNum spec piCoins) j t) <
      2 ^ (spec.bWeight t + 2 * paramR spec.q * paramB spec.q + 4) := by
  let piHat := piHatNum spec piCoins
  let M := max 1 (2 ^ (ellNatOfHat spec piHat j t - paramB spec.q))
  let D_q := 5000 * spec.P * paramNpi spec.q spec.P
  let K := piTildeNum spec piCoins t * 2 ^ spec.m / D_q
  have hsum : #(heavySet spec piHat j t) * M ≤ piPoolCount spec t := by
    rw [piPoolCount_eq_sum_card_spool]
    refine (Finset.card_nsmul_le_sum _ _ M fun ys hys => by
      dsimp only [heavySet] at hys
      obtain ⟨_, _, _, hle⟩ := Finset.mem_filter.mp hys
      exact hle).trans (Finset.sum_le_sum_of_subset fun ys hys => by
        dsimp only [heavySet] at hys
        obtain ⟨hr, hnt, htag, _⟩ := Finset.mem_filter.mp hys
        exact Finset.mem_filter.mpr ⟨hr, hnt, htag⟩)
  have hpool_lt : piPoolCount spec t < 2 * (K + 1) := by
    have hDq : 0 < D_q := by
      have := spec.hP
      have := paramNpi_pos spec.hq spec.hP
      positivity
    have hreal := piReal_le_two_mul_piTildeReal hpi t
    rw [piReal, div_le_iff₀ (mul_pos (Nat.cast_pos.mpr spec.hq) (by positivity)), mul_assoc,
      piTildeReal_mul_poolSize, mul_div_assoc', le_div_iff₀ (Nat.cast_pos.mpr hDq)] at hreal
    have hmul : piPoolCount spec t * D_q ≤ 2 * (piTildeNum spec piCoins t * 2 ^ spec.m) := by
      dsimp only [D_q]
      refine Nat.cast_le (α := ℝ).mp ?_
      push_cast at hreal ⊢
      exact hreal
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hmul (by
      have := Nat.lt_mul_div_succ (piTildeNum spec piCoins t * 2 ^ spec.m) hDq
      dsimp only [K]
      nlinarith))
  have hlog_le : logTermOfHat spec piHat t + 2 ≤
      (ellNatOfHat spec piHat j t - paramB spec.q) +
        (spec.bWeight t + 2 * paramR spec.q * paramB spec.q + 4) := by
    have hjR : ((2 * j.val + 1) * paramB spec.q : ℤ) + paramB spec.q ≤
        ((2 * paramR spec.q * paramB spec.q : ℕ) : ℤ) := by
      have hj2 : 2 * j.val + 2 ≤ 2 * paramR spec.q := by
        have := j.isLt
        omega
      have hcast := Int.ofNat_le.mpr (Nat.mul_le_mul_right (paramB spec.q) hj2)
      push_cast at hcast ⊢
      linarith
    have hell := Int.self_le_toNat (ellOfHat spec piHat j t)
    dsimp only [ellNatOfHat, ellOfHat] at hell ⊢
    omega
  have hpow_tot : 2 * (K + 1) ≤
      2 ^ (spec.bWeight t + 2 * paramR spec.q * paramB spec.q + 4) * M :=
    calc 2 * (K + 1)
        ≤ 2 * 2 ^ (logTermOfHat spec piHat t + 1) := Nat.mul_le_mul_left 2
          (by
            simpa [K, D_q, logTermOfHat, piHat, piTildeNum] using
              Nat.lt_pow_succ_log_self Nat.one_lt_two K)
      _ = 2 ^ (logTermOfHat spec piHat t + 2) := (pow_succ' 2 _).symm
      _ ≤ 2 ^ ((ellNatOfHat spec piHat j t - paramB spec.q) +
            (spec.bWeight t + 2 * paramR spec.q * paramB spec.q + 4)) :=
          Nat.pow_le_pow_right Nat.two_pos hlog_le
      _ = 2 ^ (spec.bWeight t + 2 * paramR spec.q * paramB spec.q + 4) *
            2 ^ (ellNatOfHat spec piHat j t - paramB spec.q) := by rw [pow_add, mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (le_max_right _ _)
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hsum (lt_of_lt_of_le hpool_lt hpow_tot))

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
  by_cases hell : ellOfHat spec piHat j t ≤ (paramB spec.q : ℤ)
  · have hzero : ∑ ys ∈ (queryRange spec).filter (fun ys =>
        isBadLight spec piHat j Ostar ys = true ∧ spec.tagOf ys = t), #(spool spec ys) = 0 :=
      Finset.sum_eq_zero fun ys hys => by
        obtain ⟨_, hbl, htag⟩ := Finset.mem_filter.mp hys
        simp only [isBadLight, Bool.and_eq_true, decide_eq_true_eq, htag] at hbl
        obtain ⟨⟨_, hlt⟩, _⟩ := hbl
        rw [ellNatOfHat, Nat.sub_eq_zero_of_le (Int.toNat_le.mpr hell), pow_zero] at hlt
        omega
    rw [hzero, Nat.cast_zero]
    dsimp only [piTildeReal, piTildeRealOfHat]
    positivity
  · have hDq : 0 < D_q :=
      Nat.mul_pos (Nat.mul_pos (by norm_num) spec.hP) (paramNpi_pos spec.hq spec.hP)
    have hK_pos : 0 < piTildeNum spec piCoins t * 2 ^ spec.m / D_q :=
      Nat.pos_of_ne_zero fun h0 => by
        have hlog0 : logTermOfHat spec piHat t = 0 := by
          dsimp only [logTermOfHat, piHat]
          rw [show piTildeNumOfHat spec.q spec.P (piHatNum spec piCoins) t * 2 ^ spec.m /
              (5000 * spec.P * paramNpi spec.q spec.P) = 0 from h0, Nat.log_zero_right]
        have hB : (24 : ℤ) ≤ paramB spec.q := Int.ofNat_le.mpr (paramB_ge spec.q)
        have : (24 : ℤ) ≤ (2 * (j.val : ℤ) + 1) * paramB spec.q := by
          nlinarith only [hB, Int.natCast_nonneg j.val]
        dsimp only [ellOfHat] at hell
        omega
    have hpow_le_K : (2 : ℝ) ^ logTermOfHat spec piHat t ≤
        piTildeReal spec piCoins t * ((spec.q : ℝ) * (2 : ℝ) ^ spec.m) := by
      rw [piTildeReal_mul_poolSize, le_div_iff₀ (Nat.cast_pos.mpr hDq)]
      exact_mod_cast (Nat.mul_le_mul_right D_q (Nat.pow_log_le_self 2 hK_pos.ne')).trans
        (Nat.div_mul_le_self _ D_q)
    have hsum_le : (∑ ys ∈ (queryRange spec).filter (fun ys =>
        isBadLight spec piHat j Ostar ys = true ∧ spec.tagOf ys = t), #(spool spec ys)) ≤
        2 ^ (spec.bWeight t + 1) * 2 ^ (ellNatOfHat spec piHat j t - paramB spec.q) :=
      (Finset.sum_le_card_nsmul _ _ _ fun ys hys => by
        obtain ⟨_, hbl, htag⟩ := Finset.mem_filter.mp hys
        simp only [isBadLight, Bool.and_eq_true, decide_eq_true_eq, htag] at hbl
        obtain ⟨⟨_, hlt⟩, _⟩ := hbl
        exact hlt.le).trans (Nat.mul_le_mul_right _ hcnt.le)
    have hexp : (spec.bWeight t + 1) + (ellNatOfHat spec piHat j t - paramB spec.q) +
        (1 + 2 * paramB spec.q) ≤ logTermOfHat spec piHat t := by
      have : (paramB spec.q : ℤ) ≤ (2 * (j.val : ℤ) + 1) * paramB spec.q := by nlinarith
      have hell_z : (ellNatOfHat spec piHat j t : ℤ) = ellOfHat spec piHat j t :=
        Int.toNat_of_nonneg (by omega)
      dsimp only [ellOfHat] at hell hell_z
      omega
    have hpow_eq : 2 ^ (spec.bWeight t + 1) * 2 ^ (ellNatOfHat spec piHat j t - paramB spec.q) *
        (2 * 2 ^ (2 * paramB spec.q)) =
        2 ^ ((spec.bWeight t + 1) + (ellNatOfHat spec piHat j t - paramB spec.q) +
          (1 + 2 * paramB spec.q)) := by
      rw [pow_add, pow_add, pow_add, pow_one]
      ring
    rw [le_div_iff₀ (by positivity)]
    refine (?_ : _ ≤ (2 : ℝ) ^ logTermOfHat spec piHat t).trans hpow_le_K
    exact_mod_cast (Nat.mul_le_mul_right (2 * 2 ^ (2 * paramB spec.q)) hsum_le).trans
      (hpow_eq.trans_le (Nat.pow_le_pow_right Nat.two_pos hexp))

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
  have hpBL_le : pBL spec (piHatNum spec piCoins) j Ostar < (2 : ℝ)⁻¹ ^ (2 * paramB spec.q) := by
    have hdiv_all : pBL spec (piHatNum spec piCoins) j Ostar ≤
        (∑ t : Fin spec.P, piTildeReal spec piCoins t) / (2 * (2 : ℝ) ^ (2 * paramB spec.q)) := by
      rw [pBL, card_query_eq_sum_spool spec (fun ys =>
          isBadLight spec (piHatNum spec piCoins) j Ostar ys = true),
        ← Finset.sum_fiberwise_of_maps_to (g := spec.tagOf) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _),
        Nat.cast_sum, div_le_iff₀ (by positivity)]
      simp_rw [Finset.filter_filter]
      exact (Finset.sum_le_sum fun t _ => badLight_tag_le spec piCoins j Ostar t (hcnt t)).trans_eq
        (by sum_ring [div_eq_mul_inv])
    refine hdiv_all.trans_lt ((div_lt_div_of_pos_right (sum_piTildeReal_lt_two spec piCoins)
      (by positivity)).trans_eq ?_)
    rw [inv_pow]
    field_simp
  have hqB : (spec.q : ℝ) * (2 : ℝ)⁻¹ ^ (2 * paramB spec.q) ≤ (2 : ℝ)⁻¹ ^ 48 := by
    have hnat : spec.q * 2 ^ 48 ≤ 2 ^ (2 * paramB spec.q) := by
      calc spec.q * 2 ^ 48 ≤ 2 ^ (4 * Nat.clog 2 spec.q) * 2 ^ 48 :=
            Nat.mul_le_mul_right _ ((Nat.le_pow_clog Nat.one_lt_two spec.q).trans
              (Nat.pow_le_pow_right Nat.two_pos (by omega)))
        _ = 2 ^ (2 * paramB spec.q) := by
          rw [← pow_add]
          congr 1
          dsimp only [paramB]
          omega
    rw [inv_pow, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    exact_mod_cast hnat
  have h14 : ((2 : ℝ)⁻¹ ^ 48) < 1 / 10 ^ 14 := by norm_num
  linarith [mul_lt_mul_of_pos_left hpBL_le hq0]

end Cslib.Complexity.PrivateCoinCollapse
