/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import CslibFrontier.Probability.FDivergence
public import CslibFrontier.Probability.HockeyStick
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rényi moments and Rényi divergence for discrete distributions

For nonnegative weight functions `p, q : X → ℝ≥0∞` and order `α : ℝ`, the *Rényi moment*
`renyiMoment α p q = ∑' x, p x * (p x / q x) ^ (α - 1)` is the power-ratio moment
`E_{x ~ p}[(p x / q x) ^ (α - 1)]` (equivalently `exp ((α - 1) D_α(p ‖ q))` for probability
distributions when `1 < α`). Writing the summand as `p x * (p x / q x) ^ (α - 1)` rather than
`q x * (p x / q x) ^ α` ensures that for `1 < α`, any off-support atom (`p x ≠ 0` and `q x = 0`)
contributes `p x * ⊤ = ⊤` instead of vanishing under `0 * ⊤ = 0`.

For discrete probability distributions `p, q : PMF X` and `1 < α`, `PMF.renyiDiv α p q : ℝ≥0∞` is
the Rényi divergence `D_α(p ‖ q) = log (renyiMoment α p q) / (α - 1)` in natural logarithms
[Renyi1961, §3, eq. (3.3), p. 554; Mironov2017, Definition 3] (where [Renyi1961] states the finite
positive-reference formula in `log₂`), taking the value `⊤` when `renyiMoment α p q = ⊤` (matching
`InformationTheory.klDiv`). `InformationTheory.klDiv` is a separate definition in
Mathlib; this module covers finite orders `1 < α` and supplies
neither an `α → 1` limit theorem nor an `α = ∞` max-divergence endpoint. For `1 < α`,
`renyiMoment α p q` coincides with the Csiszár `f`-divergence `efDiv (fun t => t ^ α) ⊤ p q`
(`renyiMoment_eq_efDiv`), routing both nonnegativity (`1 ≤ renyiMoment α p q`,
[Mironov2017, Appendix A]) and the data-processing inequality under Markov kernels
(`renyiMoment_bind_le`, `renyiDiv_bind_le`, [Mironov2017, Section III]) through
`CslibFrontier.Probability.FDivergence` without `[Fintype]` or `[MeasurableSpace]` hypotheses.

## Main definitions

* `Cslib.Probability.renyiMoment`: power-ratio moment `∑' x, p x * (p x / q x) ^ (α - 1)` on
  `X → ℝ≥0∞`.
* `Cslib.Probability.PMF.renyiDiv`: extended `ℝ≥0∞`-valued Rényi divergence `D_α(p ‖ q)` on
  `PMF X`.

## Main results

* `Cslib.Probability.renyiMoment_comp_of_injective`,
  `Cslib.Probability.renyiMoment_mul_prod`: reindexing and conditional product factorization of
  `renyiMoment`.
* `Cslib.Probability.PMF.renyiMoment_eq_efDiv`: identification of `renyiMoment α` (`1 < α`) as
  `efDiv (fun t => t ^ α) ⊤`.
* `Cslib.Probability.PMF.one_le_renyiMoment`, `Cslib.Probability.PMF.renyiDiv_self`,
  `Cslib.Probability.PMF.renyiDiv_eq_zero_iff`: `1 ≤ renyiMoment α p q` for `1 < α`,
  `D_α(p ‖ p) = 0`, and definiteness `D_α(p ‖ q) = 0 ↔ p = q`.
* `Cslib.Probability.PMF.renyiDiv_le_ofReal_iff`,
  `Cslib.Probability.PMF.renyiDiv_le_of_renyiMoment_le_ofReal`,
  `Cslib.Probability.PMF.renyiDiv_le_of_apply_le`: finite-bound characterization,
  moment-to-divergence bridge, and pointwise ratio bound.
* `Cslib.Probability.PMF.renyiDiv_mono`: monotonicity of `renyiDiv α p q` in `α` for `1 < α`.
* `Cslib.Probability.PMF.renyiMoment_bind_le`, `Cslib.Probability.PMF.renyiDiv_bind_le`,
  `Cslib.Probability.PMF.renyiDiv_map_le`, `Cslib.Probability.PMF.renyiDiv_map_of_injective`,
  `Cslib.Probability.PMF.renyiDiv_pi_of_eq_of_ne`: data-processing / post-processing inequalities,
  invariance under injective maps, and single-coordinate product invariance.
* `Cslib.Probability.PMF.renyiDiv_bind_pair_le`: adaptive two-stage sequential composition
  [Mironov2017, Proposition 1].
* `Cslib.Probability.PMF.renyiDiv_le_mul_renyiDiv_add`: triangle-like inequality for Rényi
  divergence [BunSteinke2016, Lemma 5.2, eq. (5)].
* `Cslib.Probability.PMF.hockeyStick_le_of_renyiDiv_le_sharp`,
  `Cslib.Probability.PMF.hockeyStick_le_of_renyiDiv_le_sharp_eps`,
  `Cslib.Probability.PMF.hockeyStick_le_of_renyiDiv_le`: distribution-level sharp and Markov
  conversions from Rényi divergence to `hockeyStick` divergence (steps toward
  [CanonneKamathSteinke2020, Proposition 12; Mironov2017, Proposition 3]).

## References

* [M. Bun and T. Steinke, *Concentrated Differential Privacy: Simplifications, Extensions, and
  Lower Bounds*][BunSteinke2016]
* [C. L. Canonne, G. Kamath, and T. Steinke, *The Discrete Gaussian for Differential
  Privacy*][CanonneKamathSteinke2020]
* [I. Mironov, *Rényi differential privacy*][Mironov2017]
* [A. Rényi, *On measures of entropy and information*][Renyi1961]
-/

public section

open scoped ENNReal

namespace Cslib.Probability

section Moment

variable {X Y : Type*}

/-- The order-`α` Rényi power-ratio moment `∑' x, p x * (p x / q x) ^ (α - 1)` of nonnegative
weight functions `p, q : X → ℝ≥0∞` (allowing sub-probability weights as well as `PMF`s). -/
@[expose] noncomputable def renyiMoment (α : ℝ) (p q : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x, p x * (p x / q x) ^ (α - 1)

/-- Markov's inequality from `renyiMoment` to truncated excess: for `1 ≤ α` and any mass functions
`p, q : X → ℝ≥0∞`,
`∑' x, (p x - exp ε' · q x) ≤ exp (-(α - 1) ε') · renyiMoment α p q`. -/
theorem tsum_tsub_le_renyiMoment {α : ℝ} (hα : 1 ≤ α) (ε' : ℝ) (p q : X → ℝ≥0∞) :
    ∑' x, (p x - ENNReal.ofReal (Real.exp ε') * q x) ≤
      ENNReal.ofReal (Real.exp (-((α - 1) * ε'))) * renyiMoment α p q :=
  tsum_tsub_le_mul_rpow_tsum (sub_nonneg.mpr hα) ε' p q

/-- Reindexing `renyiMoment` along an injective map `f : X → Y` when `p` vanishes outside
`Set.range f`. -/
theorem renyiMoment_comp_of_injective {f : X → Y} (hf : Function.Injective f) (α : ℝ)
    {p q : Y → ℝ≥0∞} (hp : ∀ y, y ∉ Set.range f → p y = 0) :
    renyiMoment α p q = renyiMoment α (p ∘ f) (q ∘ f) := by
  rw [renyiMoment, renyiMoment, ← hf.tsum_eq fun y hy => by_contra fun hnot =>
    hy (by simp [hp y hnot])]
  rfl

/-- Conditional product factorization of `renyiMoment` on `X × Y`: for `1 ≤ α` and finite
denominator weights `q₁`, `q₂`, the Rényi moment of `(x, y) ↦ p₁ x * p₂ x y` against
`(x, y) ↦ q₁ x * q₂ x y` factors through the conditional moments `renyiMoment α (p₂ x) (q₂ x)`. -/
theorem renyiMoment_mul_prod {α : ℝ} (hα : 1 ≤ α) {p₁ q₁ : X → ℝ≥0∞} {p₂ q₂ : X → Y → ℝ≥0∞}
    (hq₁ : ∀ x, q₁ x ≠ ⊤) (hq₂ : ∀ x y, q₂ x y ≠ ⊤) :
    renyiMoment α (fun z : X × Y => p₁ z.1 * p₂ z.1 z.2)
        (fun z : X × Y => q₁ z.1 * q₂ z.1 z.2) =
      ∑' x, p₁ x * (p₁ x / q₁ x) ^ (α - 1) * renyiMoment α (p₂ x) (q₂ x) := by
  rw [renyiMoment]
  refine (tsum_prod (f := fun x y =>
    p₁ x * p₂ x y * ((p₁ x * p₂ x y) / (q₁ x * q₂ x y)) ^ (α - 1))).trans ?_
  refine tsum_congr fun x => ?_
  rw [renyiMoment, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [ENNReal.mul_div_mul_comm (Or.inr (hq₂ x y)) (Or.inl (hq₁ x)),
    ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hα)]
  ring

end Moment

namespace PMF

variable {X Y : Type*}

private lemma mul_div_rpow_sub_one {a b α : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (a / b) ^ (α - 1) = b * (a / b) ^ α := by
  rw [Real.rpow_sub_one (div_pos ha hb).ne']
  field_simp [hb.ne']

/-- For `1 < α`, `renyiMoment α p q` is the Csiszár `f`-divergence for `t ↦ t ^ α` with recession
slope `⊤`. -/
theorem renyiMoment_eq_efDiv {α : ℝ} (hα : 1 < α) (p q : PMF X) :
    renyiMoment α p q = efDiv (fun t => t ^ α) ⊤ p q := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have ht : 0 < α - 1 := sub_pos.mpr hα
  rw [renyiMoment, efDiv_eq_tsum]
  refine tsum_congr fun x => ?_
  rcases eq_or_ne (q x) 0 with hqx | hqx
  · rcases eq_or_ne (p x) 0 with hpx | hpx
    · simp [hqx, hpx]
    · rw [hqx, ENNReal.div_zero hpx, ENNReal.top_rpow_of_pos ht, ENNReal.mul_top hpx,
        efDivTerm_zero_right, ENNReal.top_mul hpx]
  · rw [efDivTerm_of_ne_zero _ _ hqx]
    rcases eq_or_ne (p x) 0 with hpx | hpx
    · simp [hpx, Real.zero_rpow hα0.ne']
    · have halg := mul_div_rpow_sub_one (α := α)
        (ENNReal.toReal_pos hpx (p.apply_ne_top x)) (ENNReal.toReal_pos hqx (q.apply_ne_top x))
      have hp_top := p.apply_ne_top x
      have hq_top := q.apply_ne_top x
      have hrpow_top : (p x / q x) ^ (α - 1) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg ht.le (ENNReal.div_ne_top hp_top hqx)
      ennreal_to_real using halg

/-- The Rényi divergence `D_α(p ‖ q) = log (renyiMoment α p q) / (α - 1)` of discrete
distributions `p, q : PMF X` for orders `1 < α`, valued in `ℝ≥0∞` (equal to `⊤` when
`renyiMoment α p q = ⊤`) [Renyi1961, §3, eq. (3.3), p. 554; Mironov2017, Definition 3].

This finite-order formula applies to `1 < α`: at `α = 1`, `renyiMoment 1 p q = 1` and division by
`α - 1 = 0` evaluates to `0`, whereas `InformationTheory.klDiv` in
Mathlib is a separate Kullback–Leibler definition (no `α → 1`
limit theorem or `α = ∞` max-divergence endpoint is proved here). -/
noncomputable def renyiDiv (α : ℝ) (p q : PMF X) : ℝ≥0∞ :=
  open Classical in
  if renyiMoment α p q = ⊤ then ⊤
  else ENNReal.ofReal (Real.log (renyiMoment α p q).toReal / (α - 1))

/-- `renyiDiv α p q` is infinite if and only if `renyiMoment α p q` is infinite. -/
@[simp] theorem renyiDiv_eq_top_iff (α : ℝ) (p q : PMF X) :
    renyiDiv α p q = ⊤ ↔ renyiMoment α p q = ⊤ := by
  classical
  simp [renyiDiv]

/-- Value of `renyiDiv α p q` when `renyiMoment α p q ≠ ⊤`. -/
theorem renyiDiv_of_ne_top {α : ℝ} {p q : PMF X} (h : renyiMoment α p q ≠ ⊤) :
    renyiDiv α p q = ENNReal.ofReal (Real.log (renyiMoment α p q).toReal / (α - 1)) := by
  classical
  simp [renyiDiv, h]

/-- **Nonnegativity of Rényi divergence** (moment form) [Mironov2017, Appendix A]: for `1 < α`
and any `p, q : PMF X`, `1 ≤ renyiMoment α p q`. -/
theorem one_le_renyiMoment {α : ℝ} (hα : 1 < α) (p q : PMF X) :
    1 ≤ renyiMoment α p q := by
  rw [renyiMoment_eq_efDiv hα]
  simpa only [Real.one_rpow, ENNReal.ofReal_one] using
    efDiv_ge_ofReal_one (isFDivGen_rpow hα.le) p q

/-- A distribution has zero Rényi divergence from itself. -/
@[simp] theorem renyiDiv_self (α : ℝ) (p : PMF X) : renyiDiv α p p = 0 := by
  have hmom : renyiMoment α p p = 1 := by
    rw [renyiMoment, ← p.tsum_coe]
    refine tsum_congr fun x => ?_
    by_cases hx0 : p x = 0 <;> simp [hx0, ENNReal.div_self, p.apply_ne_top x]
  simp [renyiDiv, hmom]

/-- Finite-bound characterization of Rényi divergence: for `1 < α` and `0 ≤ ε`,
`renyiDiv α p q ≤ ofReal ε` holds iff `renyiMoment α p q ≤ ofReal (exp ((α - 1) * ε))`. -/
theorem renyiDiv_le_ofReal_iff {α ε : ℝ} (hα : 1 < α) (p q : PMF X) (hε : 0 ≤ ε) :
    renyiDiv α p q ≤ ENNReal.ofReal ε ↔
      renyiMoment α p q ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε)) := by
  have ht : 0 < α - 1 := sub_pos.mpr hα
  have h1 : 1 ≤ renyiMoment α p q := one_le_renyiMoment hα p q
  classical
  dsimp only [renyiDiv]
  split_ifs with htop
  · simp [htop]
  · have hM1 : 1 ≤ (renyiMoment α p q).toReal := by ennreal_to_real using h1
    have hM0 : 0 < (renyiMoment α p q).toReal := zero_lt_one.trans_le hM1
    rw [ENNReal.ofReal_le_ofReal_iff hε, div_le_iff₀ ht, mul_comm ε (α - 1),
      Real.log_le_iff_le_exp hM0, ← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
      ENNReal.ofReal_toReal htop]

/-- **Moment-to-divergence bridge**: if `1 < α` and `renyiMoment α p q ≤ ENNReal.ofReal M`,
then `renyiDiv α p q ≤ ENNReal.ofReal (Real.log M / (α - 1))`. The lower bound `1 ≤ M` follows
automatically from `one_le_renyiMoment`. -/
theorem renyiDiv_le_of_renyiMoment_le_ofReal {α M : ℝ} (hα : 1 < α) {p q : PMF X}
    (hmom : renyiMoment α p q ≤ ENNReal.ofReal M) :
    renyiDiv α p q ≤ ENNReal.ofReal (Real.log M / (α - 1)) := by
  have hM1 : 1 ≤ M := by
    by_contra hlt
    exact ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (not_le.mp hlt)).not_ge
      (ENNReal.ofReal_one.symm ▸ (one_le_renyiMoment hα p q).trans hmom)
  rw [renyiDiv_le_ofReal_iff hα p q (div_nonneg (Real.log_nonneg hM1) (sub_pos.mpr hα).le),
    mul_div_cancel₀ _ (sub_pos.mpr hα).ne', Real.exp_log (zero_lt_one.trans_le hM1)]
  exact hmom

private lemma apply_eq_zero_of_renyiMoment_ne_top {α : ℝ} (hα : 1 < α) {p q : PMF X}
    (hmom : renyiMoment α p q ≠ ⊤) {x : X} (hq : q x = 0) : p x = 0 := by
  by_contra hp
  have htop : p x * (p x / q x) ^ (α - 1) = ⊤ := by
    rw [hq, ENNReal.div_zero hp, ENNReal.top_rpow_of_pos (sub_pos.mpr hα), ENNReal.mul_top hp]
  exact hmom (top_unique (htop ▸ le_tsum (f := fun x => p x * (p x / q x) ^ (α - 1)) x))

/-- Definiteness of Rényi divergence: for `1 < α`, `renyiDiv α p q = 0` iff `p = q`. -/
theorem renyiDiv_eq_zero_iff {α : ℝ} (hα : 1 < α) (p q : PMF X) :
    renyiDiv α p q = 0 ↔ p = q := by
  refine ⟨fun h => ?_, by rintro rfl; exact renyiDiv_self α p⟩
  have hmom_le : renyiMoment α p q ≤ 1 := by
    simpa only [ENNReal.ofReal_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one] using
      (renyiDiv_le_ofReal_iff hα p q le_rfl).mp (h.trans ENNReal.ofReal_zero.symm).le
  have hmom : renyiMoment α p q = 1 := le_antisymm hmom_le (one_le_renyiMoment hα p q)
  have hα0 : 0 < α := zero_lt_one.trans hα
  let f : ℝ → ℝ := fun t => t ^ α - α * t + (α - 1)
  have hf_nn : ∀ t, 0 ≤ t → 0 ≤ f t := fun t ht => by
    have ham := Real.geom_mean_le_arith_mean2_weighted (div_pos zero_lt_one hα0).le
      (sub_pos.mpr ((div_lt_one hα0).mpr hα)).le (Real.rpow_nonneg ht α) zero_le_one
      (by ring : 1 / α + (1 - 1 / α) = 1)
    rw [← Real.rpow_mul ht, mul_one_div_cancel hα0.ne', Real.rpow_one, Real.one_rpow,
      mul_one, mul_one] at ham
    nlinarith [mul_le_mul_of_nonneg_left ham hα0.le,
      show α * (1 / α * t ^ α + (1 - 1 / α)) = t ^ α + (α - 1) by field_simp]
  have hf1 : f 1 = 0 := by simp [f]
  have hf_sc : StrictConvexOn ℝ (Set.Ici 0) f := by
    convert ((strictConvexOn_rpow hα).sub_concaveOn
      ((concaveOn_id (convex_Ici 0)).smul hα0.le)).add_convexOn
      (convexOn_const (α - 1) (convex_Ici 0)) using 1
    funext x
    simp [f]
  have hterm (x : X) :
      efDivTerm f ⊤ (p x) (q x) + ENNReal.ofReal α * p x =
        efDivTerm (fun t => t ^ α) ⊤ (p x) (q x) + ENNReal.ofReal (α - 1) * q x := by
    rcases eq_or_ne (q x) 0 with hqx | hqx
    · have hpx : p x = 0 :=
        apply_eq_zero_of_renyiMoment_ne_top hα (hmom ▸ ENNReal.one_ne_top) hqx
      simp [hqx, hpx]
    · rw [efDivTerm_of_ne_zero _ _ hqx, efDivTerm_of_ne_zero _ _ hqx]
      have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
      have hf_pt := hf_nn ((p x).toReal / (q x).toReal) (div_nonneg ENNReal.toReal_nonneg hq_pos.le)
      have hreal : (q x).toReal * f ((p x).toReal / (q x).toReal) + α * (p x).toReal =
          (q x).toReal * ((p x).toReal / (q x).toReal) ^ α + (α - 1) * (q x).toReal := by
        dsimp [f]; field_simp [hq_pos.ne']; ring
      ennreal_to_real using hreal
  have hef_eq : efDiv f ⊤ p q + ENNReal.ofReal α = ENNReal.ofReal α := by
    calc efDiv f ⊤ p q + ENNReal.ofReal α
        = (∑' x, efDivTerm f ⊤ (p x) (q x)) + ENNReal.ofReal α * ∑' x, p x := by
          rw [efDiv_eq_tsum, p.tsum_coe, mul_one]
      _ = ∑' x, (efDivTerm f ⊤ (p x) (q x) + ENNReal.ofReal α * p x) := by
          rw [← ENNReal.tsum_mul_left, ← tsum_add]
      _ = ∑' x, (efDivTerm (fun t => t ^ α) ⊤ (p x) (q x) + ENNReal.ofReal (α - 1) * q x) :=
          tsum_congr hterm
      _ = efDiv (fun t => t ^ α) ⊤ p q + ENNReal.ofReal (α - 1) := by
          rw [tsum_add, ENNReal.tsum_mul_left, q.tsum_coe, mul_one, efDiv_eq_tsum]
      _ = ENNReal.ofReal α := by
          rw [← renyiMoment_eq_efDiv hα, hmom, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (sub_pos.mpr hα).le]
          congr 1; ring
  have hef0 : efDiv f ⊤ p q = 0 :=
    (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (hef_eq.trans (zero_add _).symm)
  exact (efDiv_eq_zero_iff_of_strictConvexOn hf_sc hf_nn hf1 p q).mp hef0

/-- Monotonicity of Rényi divergence in order `α`: for `1 < α ≤ β`,
`renyiDiv α p q ≤ renyiDiv β p q`. -/
theorem renyiDiv_mono {α β : ℝ} (hα : 1 < α) (hαβ : α ≤ β) (p q : PMF X) :
    renyiDiv α p q ≤ renyiDiv β p q := by
  rcases hαβ.eq_or_lt with rfl | hlt
  · exact le_rfl
  rcases eq_or_ne (renyiDiv β p q) ⊤ with htop | htop
  · simp [htop]
  have hβ : 1 < β := hα.trans hlt
  set ε := (renyiDiv β p q).toReal
  have hmomβ : renyiMoment β p q ≤ ENNReal.ofReal (Real.exp ((β - 1) * ε)) :=
    (renyiDiv_le_ofReal_iff hβ p q ENNReal.toReal_nonneg).mp (ENNReal.ofReal_toReal htop).ge
  rw [← ENNReal.ofReal_toReal htop, renyiDiv_le_ofReal_iff hα p q ENNReal.toReal_nonneg]
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  set r := (β - 1) / (α - 1)
  have hr : 1 < r := (one_lt_div hα1).mpr (sub_lt_sub_right hlt 1)
  have hr0 : 0 < r := zero_lt_one.trans hr
  let u : X → ℝ≥0∞ := fun x => p x * (p x / q x) ^ (α - 1)
  have hmomβ_top : renyiMoment β p q ≠ ⊤ := (renyiDiv_eq_top_iff β p q).not.mp htop
  have hu_top : renyiMoment α p q ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hmomβ_top⟩) ?_
    rw [renyiMoment, ← p.tsum_coe, renyiMoment, ← tsum_add]
    refine tsum_le_tsum fun x => ?_
    rcases le_total (p x / q x) 1 with hz | hz
    · exact le_add_of_le_left (mul_le_of_le_one_right' (ENNReal.rpow_le_one hz hα1.le))
    · exact le_add_of_le_right
        (mul_le_mul_right (ENNReal.rpow_le_rpow_of_exponent_le hz (sub_le_sub_right hlt.le 1)) _)
  have hterm (x : X) : efDivTerm (fun t => t ^ r) ⊤ (u x) (p x) ≤ p x * (p x / q x) ^ (β - 1) := by
    rcases eq_or_ne (p x) 0 with hpx | hpx
    · simp [u, hpx]
    have hqx : q x ≠ 0 := fun h => hpx (apply_eq_zero_of_renyiMoment_ne_top hβ hmomβ_top h)
    have hr_top : (p x / q x) ^ (α - 1) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hα1.le (ENNReal.div_ne_top (p.apply_ne_top x) hqx)
    have hpowβ_top : (p x / q x) ^ (β - 1) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hβ1.le (ENNReal.div_ne_top (p.apply_ne_top x) hqx)
    have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
    rw [efDivTerm_of_ne_zero _ _ hpx]
    dsimp only [u]
    ennreal_to_real
    rw [mul_div_cancel_left₀ _ hp_pos.ne',
      ← Real.rpow_mul (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      show (α - 1) * r = β - 1 from mul_div_cancel₀ _ hα1.ne']
  have hrpow_le : (renyiMoment α p q).toReal ^ r ≤ Real.exp ((β - 1) * ε) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le]
    refine le_trans ?_ hmomβ
    calc ENNReal.ofReal ((renyiMoment α p q).toReal ^ r)
        = efDivTerm (fun t => t ^ r) ⊤ (∑' x, u x) (∑' x, p x) := by
          rw [p.tsum_coe, efDivTerm_of_ne_zero _ _ one_ne_zero, ENNReal.toReal_one, div_one,
            one_mul]
          rfl
      _ ≤ ∑' x, efDivTerm (fun t => t ^ r) ⊤ (u x) (p x) :=
          efDivTerm_tsum_le (isFDivGen_rpow hr.le) hu_top (p.tsum_coe.trans_ne ENNReal.one_ne_top)
      _ ≤ renyiMoment β p q := tsum_le_tsum hterm
  have hreal_le := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) hrpow_le
    (div_pos zero_lt_one hr0).le
  have hr_inv : 1 / r = (α - 1) / (β - 1) := one_div_div (β - 1) (α - 1)
  rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hr0.ne', Real.rpow_one,
    ← Real.exp_mul, hr_inv, mul_comm (β - 1) ε, mul_assoc, mul_div_cancel₀ _ hβ1.ne',
    mul_comm] at hreal_le
  exact (ENNReal.ofReal_toReal hu_top).symm.trans_le (ENNReal.ofReal_le_ofReal hreal_le)

/-- Pointwise likelihood-ratio bound implies Rényi divergence bound: for `1 < α`, if
`p x ≤ exp ε · q x` for all `x`, then `renyiDiv α p q ≤ ofReal ε`. -/
theorem renyiDiv_le_of_apply_le {α ε : ℝ} (hα : 1 < α) {p q : PMF X}
    (h : ∀ x, p x ≤ ENNReal.ofReal (Real.exp ε) * q x) :
    renyiDiv α p q ≤ ENNReal.ofReal ε := by
  have hexp_ge : 1 ≤ ENNReal.ofReal (Real.exp ε) := by
    calc (1 : ℝ≥0∞) = ∑' x, p x := p.tsum_coe.symm
      _ ≤ ∑' x, ENNReal.ofReal (Real.exp ε) * q x := tsum_le_tsum h
      _ = ENNReal.ofReal (Real.exp ε) := by rw [ENNReal.tsum_mul_left, q.tsum_coe, mul_one]
  have hε : 0 ≤ ε := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at hexp_ge
    exact Real.one_le_exp_iff.mp hexp_ge
  rw [renyiDiv_le_ofReal_iff hα p q hε]
  have ht : 0 < α - 1 := sub_pos.mpr hα
  calc renyiMoment α p q
      ≤ ∑' x, p x * ENNReal.ofReal (Real.exp ((α - 1) * ε)) := by
        refine tsum_le_tsum fun x => ?_
        rcases eq_or_ne (q x) 0 with hqx | hqx
        · have hpx : p x = 0 := le_antisymm (by simpa [hqx] using h x) zero_le
          simp [hpx]
        · have hdiv : p x / q x ≤ ENNReal.ofReal (Real.exp ε) :=
            ENNReal.div_le_of_le_mul (h x)
          calc p x * (p x / q x) ^ (α - 1)
              ≤ p x * (ENNReal.ofReal (Real.exp ε)) ^ (α - 1) := by gcongr
            _ = p x * ENNReal.ofReal (Real.exp ((α - 1) * ε)) := by
                rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le ht.le, ← Real.exp_mul,
                  mul_comm ε (α - 1)]
    _ = ENNReal.ofReal (Real.exp ((α - 1) * ε)) := by
        rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

/-- **Data-processing inequality** for `renyiMoment` [Mironov2017, Section III]: for `1 ≤ α`,
applying a Markov kernel `K : X → PMF Y` cannot increase `renyiMoment α`. -/
theorem renyiMoment_bind_le {α : ℝ} (hα : 1 ≤ α) (p q : PMF X) (K : X → PMF Y) :
    renyiMoment α (p.bind K) (q.bind K) ≤ renyiMoment α p q := by
  rcases hα.eq_or_lt with rfl | hα_lt
  · simp only [renyiMoment, sub_self, ENNReal.rpow_zero, mul_one, (p.bind K).tsum_coe,
      p.tsum_coe, le_rfl]
  · rw [renyiMoment_eq_efDiv hα_lt, renyiMoment_eq_efDiv hα_lt]
    exact efDiv_bind_le (isFDivGen_rpow hα) p q K

/-- **Data-processing inequality** for Rényi divergence [Mironov2017, Section III]: for `1 < α`,
applying a Markov kernel `K : X → PMF Y` cannot increase `renyiDiv α`. -/
theorem renyiDiv_bind_le {α : ℝ} (hα : 1 < α) (p q : PMF X) (K : X → PMF Y) :
    renyiDiv α (p.bind K) (q.bind K) ≤ renyiDiv α p q := by
  rcases eq_or_ne (renyiDiv α p q) ⊤ with hp | hp
  · simp [hp]
  rw [← ENNReal.ofReal_toReal hp, renyiDiv_le_ofReal_iff hα _ _ ENNReal.toReal_nonneg]
  exact (renyiMoment_bind_le hα.le p q K).trans
    ((renyiDiv_le_ofReal_iff hα p q ENNReal.toReal_nonneg).mp (ENNReal.ofReal_toReal hp).ge)

/-- Deterministic post-processing cannot increase Rényi divergence [Mironov2017, Section III]. -/
theorem renyiDiv_map_le {α : ℝ} (hα : 1 < α) (p q : PMF X) (f : X → Y) :
    renyiDiv α (p.map f) (q.map f) ≤ renyiDiv α p q := by
  rw [← _root_.PMF.bind_pure_comp, ← _root_.PMF.bind_pure_comp]
  exact renyiDiv_bind_le hα p q _

/-- Rényi divergence is invariant under pushforward along injective maps. -/
theorem renyiDiv_map_of_injective (α : ℝ) (p q : PMF X) {f : X → Y}
    (hf : Function.Injective f) :
    renyiDiv α (p.map f) (q.map f) = renyiDiv α p q := by
  have hmom : renyiMoment α (p.map f) (q.map f) = renyiMoment α p q := by
    rw [renyiMoment_comp_of_injective hf α fun y hy => by
      rw [_root_.PMF.apply_eq_zero_iff, _root_.PMF.support_map]
      exact fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩]
    exact tsum_congr fun x => by
      simp only [Function.comp_apply, map_apply_of_injective p hf x, map_apply_of_injective q hf x]
  simp [renyiDiv, hmom]

/-- **Single-coordinate product invariance**: if two finite independent product distributions
`pi p` and `pi q` agree on every coordinate other than `i`, their order-`α` Rényi divergence
equals `renyiDiv α (p i) (q i)`. -/
theorem renyiDiv_pi_of_eq_of_ne {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, Finite (β i)] {α : ℝ} (hα : 1 < α)
    {p q : ∀ i, PMF (β i)} {i : ι} (heq : ∀ j, j ≠ i → p j = q j) :
    renyiDiv α (pi p) (pi q) = renyiDiv α (p i) (q i) := by
  classical
  refine le_antisymm ?_ ?_
  · have hq : q = Function.update p i (q i) := funext fun j => by
      rcases eq_or_ne j i with rfl | hji
      · exact (Function.update_self j (q j) p).symm
      · exact (heq j hji).symm.trans (Function.update_of_ne hji (q i) p).symm
    have hR := pi_bind_update (Function.update p i (q i)) i
    simp only [Function.update_self, Function.update_idem] at hR
    conv_lhs => rw [hq, ← pi_bind_update p i, ← hR]
    exact renyiDiv_bind_le hα (p i) (q i) _
  · simpa only [pi_map_eval] using renyiDiv_map_le hα (pi p) (pi q) (fun v => v i)

/-- **Adaptive sequential composition** for Rényi divergence [Mironov2017, Proposition 1]: if
`K x` and `L x` have Rényi divergence at most `B` for every `x ∈ p.support`, then the joint
distributions `(x, y)` have Rényi divergence at most `renyiDiv α p q + B`. -/
theorem renyiDiv_bind_pair_le {α : ℝ} (hα : 1 < α) (p q : PMF X) {K L : X → PMF Y}
    {B : ℝ≥0∞} (hKL : ∀ x ∈ p.support, renyiDiv α (K x) (L x) ≤ B) :
    renyiDiv α (p.bind fun x => (K x).bind fun y => _root_.PMF.pure (x, y))
      (q.bind fun x => (L x).bind fun y => _root_.PMF.pure (x, y)) ≤
      renyiDiv α p q + B := by
  rcases eq_or_ne (renyiDiv α p q) ⊤ with hp_top | hp_top
  · simp [hp_top]
  rcases eq_or_ne B ⊤ with hB_top | hB_top
  · simp [hB_top]
  set ε₁ : ℝ := (renyiDiv α p q).toReal
  set ε₂ : ℝ := B.toReal
  have hmom₁ : renyiMoment α p q ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε₁)) :=
    (renyiDiv_le_ofReal_iff hα p q ENNReal.toReal_nonneg).mp (ENNReal.ofReal_toReal hp_top).ge
  rw [← ENNReal.ofReal_toReal hp_top, ← ENNReal.ofReal_toReal hB_top,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    renyiDiv_le_ofReal_iff hα _ _ (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  have hPQ (r : PMF X) (M : X → PMF Y) :
      ((r.bind fun x => (M x).bind fun y => _root_.PMF.pure (x, y) : PMF (X × Y)) :
        X × Y → ℝ≥0∞) = fun z => r z.1 * M z.1 z.2 :=
    funext fun ⟨x, y⟩ => bind_pair_apply r M x y
  rw [hPQ p K, hPQ q L, renyiMoment_mul_prod (p₁ := p) (q₁ := q)
    (p₂ := fun x y => K x y) (q₂ := fun x y => L x y) hα.le
    q.apply_ne_top fun x => (L x).apply_ne_top]
  calc ∑' x, p x * (p x / q x) ^ (α - 1) * renyiMoment α (K x) (L x)
      ≤ ∑' x, p x * (p x / q x) ^ (α - 1) * ENNReal.ofReal (Real.exp ((α - 1) * ε₂)) := by
        simp_rw [mul_assoc]
        exact tsum_mul_mono_support p fun x hx => mul_le_mul_right
          ((renyiDiv_le_ofReal_iff hα (K x) (L x) ENNReal.toReal_nonneg).mp
            ((hKL x hx).trans_eq (ENNReal.ofReal_toReal hB_top).symm)) _
    _ = renyiMoment α p q * ENNReal.ofReal (Real.exp ((α - 1) * ε₂)) := by
        rw [ENNReal.tsum_mul_right, renyiMoment]
    _ ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε₁)) *
          ENNReal.ofReal (Real.exp ((α - 1) * ε₂)) := mul_le_mul_left hmom₁ _
    _ = ENNReal.ofReal (Real.exp ((α - 1) * (ε₁ + ε₂))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_add]

private lemma rpow_triangle_factor {α k a b c : ℝ} (hα : 1 < α) (hk : 1 < k)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a * (a / b) ^ (α - 1) =
      (a * (a / c) ^ ((k * α - 1) / (k - 1) - 1)) ^ (1 / ((k * α - 1) / (α * (k - 1)))) *
        (c * (c / b) ^ (k * α - 1)) ^ (1 / ((k * α - 1) / (α - 1))) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hk1 : 0 < k - 1 := sub_pos.mpr hk
  have hkα1 : 0 < k * α - 1 := by nlinarith
  have hpow (x y t : ℝ) (hx : 0 < x) (hy : 0 < y) : x * (x / y) ^ t = x ^ (1 + t) * y ^ (-t) := by
    rw [Real.div_rpow hx.le hy.le, Real.rpow_add hx, Real.rpow_one, Real.rpow_neg hy.le,
      div_eq_mul_inv, mul_assoc]
  rw [hpow a b (α - 1) ha hb, hpow a c _ ha hc, hpow c b _ hc hb,
    Real.mul_rpow (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hc.le _),
    Real.mul_rpow (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hb.le _),
    ← Real.rpow_mul ha.le, ← Real.rpow_mul hc.le, ← Real.rpow_mul hc.le, ← Real.rpow_mul hb.le,
    mul_assoc, ← mul_assoc (c ^ _), ← Real.rpow_add hc]
  have h1 : (1 + ((k * α - 1) / (k - 1) - 1)) * (1 / ((k * α - 1) / (α * (k - 1)))) =
      1 + (α - 1) := by field_simp [hk1.ne', hkα1.ne', hα0.ne']; ring
  have h2 : -((k * α - 1) / (k - 1) - 1) * (1 / ((k * α - 1) / (α * (k - 1)))) +
      (1 + (k * α - 1)) * (1 / ((k * α - 1) / (α - 1))) = 0 := by
    field_simp [hk1.ne', hkα1.ne', hα0.ne']; ring
  have h3 : -(k * α - 1) * (1 / ((k * α - 1) / (α - 1))) = -(α - 1) := by field_simp [hkα1.ne']
  rw [h1, h2, h3, Real.rpow_zero, one_mul]

/-- **Triangle-like inequality for Rényi divergence** [BunSteinke2016, Lemma 5.2, eq. (5)]:
for finite orders `1 < α`, `1 < k`, and distributions `p, q, r : PMF X`,
`D_α(p ‖ q) ≤ (k * α / (k * α - 1)) * D_{(k * α - 1) / (k - 1)}(p ‖ r) + D_{k * α}(r ‖ q)`. -/
theorem renyiDiv_le_mul_renyiDiv_add {α k : ℝ} (hα : 1 < α) (hk : 1 < k) (p q r : PMF X) :
    renyiDiv α p q ≤
      ENNReal.ofReal (k * α / (k * α - 1)) * renyiDiv ((k * α - 1) / (k - 1)) p r +
        renyiDiv (k * α) r q := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hk1 : 0 < k - 1 := sub_pos.mpr hk
  have hkα : 1 < k * α := by nlinarith
  have hkα1 : 0 < k * α - 1 := sub_pos.mpr hkα
  have hβ : 1 < (k * α - 1) / (k - 1) := (one_lt_div hk1).mpr (by nlinarith)
  have hcoeff : 0 < k * α / (k * α - 1) := div_pos (by positivity) hkα1
  rcases eq_or_ne (renyiDiv ((k * α - 1) / (k - 1)) p r) ⊤ with hpr_top | hpr_top
  · simp [hpr_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcoeff).ne']
  rcases eq_or_ne (renyiDiv (k * α) r q) ⊤ with hrq_top | hrq_top
  · simp [hrq_top]
  set pExp : ℝ := (k * α - 1) / (α * (k - 1))
  set qExp : ℝ := (k * α - 1) / (α - 1)
  have hconj : pExp.HolderConjugate qExp := Real.holderConjugate_iff.mpr
    ⟨(one_lt_div (mul_pos hα0 hk1)).mpr (by nlinarith), by
      dsimp only [pExp, qExp]; field_simp [hkα1.ne']; ring⟩
  have hmpr := (renyiDiv_le_ofReal_iff hβ p r ENNReal.toReal_nonneg).mp
    (ENNReal.ofReal_toReal hpr_top).ge
  have hmrq := (renyiDiv_le_ofReal_iff hkα r q ENNReal.toReal_nonneg).mp
    (ENNReal.ofReal_toReal hrq_top).ge
  rw [← ENNReal.ofReal_toReal hpr_top, ← ENNReal.ofReal_toReal hrq_top,
    ← ENNReal.ofReal_mul hcoeff.le,
    ← ENNReal.ofReal_add (mul_nonneg hcoeff.le ENNReal.toReal_nonneg) ENNReal.toReal_nonneg,
    renyiDiv_le_ofReal_iff hα p q
      (add_nonneg (mul_nonneg hcoeff.le ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)]
  let f : X → ℝ≥0∞ := fun x => (p x * (p x / r x) ^ ((k * α - 1) / (k - 1) - 1)) ^ (1 / pExp)
  let g : X → ℝ≥0∞ := fun x => (r x * (r x / q x) ^ (k * α - 1)) ^ (1 / qExp)
  have hpt (x : X) : p x * (p x / q x) ^ (α - 1) = f x * g x := by
    rcases eq_or_ne (p x) 0 with hpx | hpx
    · simp [f, hpx, hconj.pos]
    have hrx : r x ≠ 0 := fun h => hpx (apply_eq_zero_of_renyiMoment_ne_top hβ
      ((renyiDiv_eq_top_iff _ p r).not.mp hpr_top) h)
    have hqx : q x ≠ 0 := fun h => hrx (apply_eq_zero_of_renyiMoment_ne_top hkα
      ((renyiDiv_eq_top_iff _ r q).not.mp hrq_top) h)
    have h1 := ENNReal.rpow_ne_top_of_nonneg hα1.le (ENNReal.div_ne_top (p.apply_ne_top x) hqx)
    have h2 := ENNReal.rpow_ne_top_of_nonneg (sub_pos.mpr hβ).le
      (ENNReal.div_ne_top (p.apply_ne_top x) hrx)
    have h3 := ENNReal.rpow_ne_top_of_nonneg hkα1.le (ENNReal.div_ne_top (r.apply_ne_top x) hqx)
    have hf := ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hconj.pos).le
      (ENNReal.mul_ne_top (p.apply_ne_top x) h2)
    have hg := ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr hconj.symm.pos).le
      (ENNReal.mul_ne_top (r.apply_ne_top x) h3)
    have hreal := rpow_triangle_factor hα hk (ENNReal.toReal_pos hpx (p.apply_ne_top x))
      (ENNReal.toReal_pos hqx (q.apply_ne_top x)) (ENNReal.toReal_pos hrx (r.apply_ne_top x))
    dsimp only [f, g] at hf hg ⊢
    ennreal_to_real using hreal
  have hholder : renyiMoment α p q ≤
      renyiMoment ((k * α - 1) / (k - 1)) p r ^ (1 / pExp) *
        renyiMoment (k * α) r q ^ (1 / qExp) := by
    rw [renyiMoment, tsum_congr hpt, tsum_eq_iSup_sum]
    refine iSup_le fun s => (ENNReal.inner_le_Lp_mul_Lq s f g hconj).trans ?_
    simp_rw [f, g, ← ENNReal.rpow_mul, one_div_mul_cancel hconj.ne_zero,
      one_div_mul_cancel hconj.symm.ne_zero, ENNReal.rpow_one]
    exact mul_le_mul' (ENNReal.rpow_le_rpow (sum_le_tsum s) (by positivity))
      (ENNReal.rpow_le_rpow (sum_le_tsum s) (by positivity))
  refine hholder.trans ((mul_le_mul' (ENNReal.rpow_le_rpow hmpr (by positivity))
    (ENNReal.rpow_le_rpow hmrq (by positivity))).trans_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by positivity),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
    ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  congr 2
  dsimp only [pExp, qExp]
  field_simp [hk1.ne', hkα1.ne', hα0.ne', hα1.ne']
  ring

/-- **Distribution-level sharp Rényi-to-hockey-stick bound** (distribution-level step toward
[CanonneKamathSteinke2020, Proposition 12, eq. (12)]): if `1 < α`, `0 ≤ τ`, and
`renyiDiv α p q ≤ ofReal τ`, then
`hockeyStick (exp ε) p q ≤ ofReal (exp ((α - 1) * (τ - ε)) / (α - 1) * (1 - 1 / α) ^ α)`. -/
theorem hockeyStick_le_of_renyiDiv_le_sharp {α τ : ℝ} (hα : 1 < α) (hτ : 0 ≤ τ) (ε : ℝ)
    {p q : PMF X} (h : renyiDiv α p q ≤ ENNReal.ofReal τ) :
    hockeyStick (ENNReal.ofReal (Real.exp ε)) p q ≤
      ENNReal.ofReal (Real.exp ((α - 1) * (τ - ε)) / (α - 1) * (1 - 1 / α) ^ α) := by
  have ht : 0 < α - 1 := sub_pos.mpr hα
  have hα0 : 0 < α := zero_lt_one.trans hα
  have h1α : 0 < 1 - 1 / α := sub_pos.mpr ((div_lt_one hα0).mpr hα)
  have hmom : renyiMoment α p q ≤ ENNReal.ofReal (Real.exp ((α - 1) * τ)) :=
    (renyiDiv_le_ofReal_iff hα p q hτ).mp h
  calc hockeyStick (ENNReal.ofReal (Real.exp ε)) p q
      ≤ ENNReal.ofReal (Real.exp (-((α - 1) * ε)) / ((α - 1) + 1) *
          ((α - 1) / ((α - 1) + 1)) ^ (α - 1)) * renyiMoment α p q :=
        hockeyStick_le_sharp_mul_rpow_tsum ht.le ε p q
    _ ≤ ENNReal.ofReal (Real.exp (-((α - 1) * ε)) / ((α - 1) + 1) *
          ((α - 1) / ((α - 1) + 1)) ^ (α - 1)) * ENNReal.ofReal (Real.exp ((α - 1) * τ)) :=
        mul_le_mul_right hmom _
    _ = ENNReal.ofReal (Real.exp ((α - 1) * (τ - ε)) / (α - 1) * (1 - 1 / α) ^ α) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (Real.exp_pos _).le (by linarith))
          (Real.rpow_nonneg (div_nonneg ht.le (by linarith)) _))]
        congr 1
        have hratio : (α - 1) / ((α - 1) + 1) = 1 - 1 / α := by field_simp; ring
        have hpow : (1 - 1 / α) ^ α = (1 - 1 / α) ^ (α - 1) * (1 - 1 / α) := by
          simpa only [sub_add_cancel] using Real.rpow_add_one h1α.ne' (α - 1)
        rw [hratio, hpow, show (α - 1) + 1 = α by ring,
          show Real.exp (-((α - 1) * ε)) / α * (1 - 1 / α) ^ (α - 1) *
            Real.exp ((α - 1) * τ) =
            (Real.exp (-((α - 1) * ε)) * Real.exp ((α - 1) * τ)) *
              ((1 / α) * (1 - 1 / α) ^ (α - 1)) by ring,
          ← Real.exp_add, show -((α - 1) * ε) + (α - 1) * τ = (α - 1) * (τ - ε) by ring]
        field_simp

/-- **Distribution-level sharp `ε`-form Rényi-to-hockey-stick bound** (distribution-level step
toward [CanonneKamathSteinke2020, Proposition 12, eq. (13)]): if `1 < α`, `0 ≤ τ`, `0 < δ`, and
`renyiDiv α p q ≤ ofReal τ`, then `hockeyStick (exp ε') p q ≤ ofReal δ` for
`ε' = τ + (log (1 / δ) + (α - 1) * log (1 - 1 / α) - log α) / (α - 1)`. -/
theorem hockeyStick_le_of_renyiDiv_le_sharp_eps {α τ δ : ℝ} (hα : 1 < α) (hτ : 0 ≤ τ)
    (hδ : 0 < δ) {p q : PMF X} (h : renyiDiv α p q ≤ ENNReal.ofReal τ) :
    hockeyStick
        (ENNReal.ofReal
          (Real.exp
            (τ + (Real.log (1 / δ) + (α - 1) * Real.log (1 - 1 / α) - Real.log α) /
              (α - 1)))) p q ≤
      ENNReal.ofReal δ := by
  have ht : 0 < α - 1 := sub_pos.mpr hα
  have hα0 : 0 < α := zero_lt_one.trans hα
  have h1α : 0 < 1 - 1 / α := sub_pos.mpr ((div_lt_one hα0).mpr hα)
  set ε := τ + (Real.log (1 / δ) + (α - 1) * Real.log (1 - 1 / α) - Real.log α) / (α - 1)
  refine (hockeyStick_le_of_renyiDiv_le_sharp hα hτ ε h).trans_eq ?_
  congr 1
  have hlog : Real.log (1 - 1 / α) = Real.log (α - 1) - Real.log α := by
    rw [show (1 : ℝ) - 1 / α = (α - 1) / α by field_simp, Real.log_div ht.ne' hα0.ne']
  rw [Real.rpow_def_of_pos h1α]
  have hdiv : Real.exp ((α - 1) * (τ - ε)) / (α - 1) =
      Real.exp ((α - 1) * (τ - ε) - Real.log (α - 1)) := by
    rw [Real.exp_sub, Real.exp_log ht]
  rw [hdiv, ← Real.exp_add]
  have hexp : (α - 1) * (τ - ε) - Real.log (α - 1) + Real.log (1 - 1 / α) * α = Real.log δ := by
    dsimp [ε]
    rw [one_div, Real.log_inv, mul_sub, mul_add, mul_div_cancel₀ _ ht.ne', hlog]
    ring
  rw [hexp, Real.exp_log hδ]

/-- **Conversion from Rényi divergence to hockey-stick divergence** [Mironov2017, Proposition 3]:
if `1 < α`, `0 ≤ ε`, `0 < δ`, and `renyiDiv α p q ≤ ofReal ε`, then
`hockeyStick (exp (ε + log (1 / δ) / (α - 1))) p q ≤ ofReal δ`. -/
theorem hockeyStick_le_of_renyiDiv_le {α ε δ : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) (hδ : 0 < δ)
    {p q : PMF X} (h : renyiDiv α p q ≤ ENNReal.ofReal ε) :
    hockeyStick (ENNReal.ofReal (Real.exp (ε + Real.log (1 / δ) / (α - 1)))) p q ≤
      ENNReal.ofReal δ := by
  have ht : 0 < α - 1 := sub_pos.mpr hα
  have hα0 : 0 < α := zero_lt_one.trans hα
  have h1α_pos : 0 < 1 - 1 / α := sub_pos.mpr ((div_lt_one hα0).mpr hα)
  have h1α_lt : 1 - 1 / α < 1 := sub_lt_self 1 (div_pos zero_lt_one hα0)
  have hcorr : (α - 1) * Real.log (1 - 1 / α) - Real.log α ≤ 0 := by
    have h1 : Real.log (1 - 1 / α) < 0 := Real.log_neg h1α_pos h1α_lt
    have h2 : 0 < Real.log α := Real.log_pos hα
    nlinarith
  have hle_eps :
      ε + (Real.log (1 / δ) + (α - 1) * Real.log (1 - 1 / α) - Real.log α) / (α - 1) ≤
        ε + Real.log (1 / δ) / (α - 1) := by
    have hdiv : (Real.log (1 / δ) + (α - 1) * Real.log (1 - 1 / α) - Real.log α) / (α - 1) ≤
        Real.log (1 / δ) / (α - 1) :=
      div_le_div_of_nonneg_right (by linarith) ht.le
    linarith
  exact (hockeyStick_anti (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle_eps)) p q).trans
    (hockeyStick_le_of_renyiDiv_le_sharp_eps hα hε hδ h)

end PMF

end Cslib.Probability
