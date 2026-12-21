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
`CslibFrontier.Probability.RelativeEntropy`; this module covers finite orders `1 < α` and supplies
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
* `Cslib.Probability.PMF.one_le_renyiMoment`, `Cslib.Probability.PMF.renyiDiv_self`:
  `1 ≤ renyiMoment α p q` for `1 < α` and `D_α(p ‖ p) = 0`.
* `Cslib.Probability.PMF.renyiDiv_le_ofReal_iff`,
  `Cslib.Probability.PMF.renyiDiv_le_of_renyiMoment_le_ofReal`: finite-bound characterization and
  moment-to-divergence bridge.
* `Cslib.Probability.PMF.renyiMoment_bind_le`, `Cslib.Probability.PMF.renyiDiv_bind_le`,
  `Cslib.Probability.PMF.renyiDiv_map_le`, `Cslib.Probability.PMF.renyiDiv_pi_of_eq_of_ne`:
  data-processing / post-processing inequalities and single-coordinate product invariance.
* `Cslib.Probability.PMF.renyiDiv_bind_pair_le`: adaptive two-stage sequential composition
  [Mironov2017, Proposition 1].
* `Cslib.Probability.PMF.hockeyStick_le_of_renyiDiv_le`: conversion from Rényi divergence to
  `hockeyStick` divergence [Mironov2017, Proposition 3].

## References

* [A. Rényi, *On measures of entropy and information*][Renyi1961]
* [I. Mironov, *Rényi differential privacy*][Mironov2017]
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
`CslibFrontier.Probability.RelativeEntropy` is a separate Kullback–Leibler definition (no `α → 1`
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

/-- **Conversion from Rényi divergence to hockey-stick divergence** [Mironov2017, Proposition 3]:
if `1 < α`, `0 ≤ ε`, `0 < δ`, and `renyiDiv α p q ≤ ofReal ε`, then
`hockeyStick (exp (ε + log (1 / δ) / (α - 1))) p q ≤ ofReal δ`. -/
theorem hockeyStick_le_of_renyiDiv_le {α ε δ : ℝ} (hα : 1 < α) (hε : 0 ≤ ε) (hδ : 0 < δ)
    {p q : PMF X} (h : renyiDiv α p q ≤ ENNReal.ofReal ε) :
    hockeyStick (ENNReal.ofReal (Real.exp (ε + Real.log (1 / δ) / (α - 1)))) p q ≤
      ENNReal.ofReal δ := by
  have ht : 0 < α - 1 := sub_pos.mpr hα
  have hmom : renyiMoment α p q ≤ ENNReal.ofReal (Real.exp ((α - 1) * ε)) :=
    (renyiDiv_le_ofReal_iff hα p q hε).mp h
  calc hockeyStick (ENNReal.ofReal (Real.exp (ε + Real.log (1 / δ) / (α - 1)))) p q
      ≤ ENNReal.ofReal (Real.exp (-((α - 1) * (ε + Real.log (1 / δ) / (α - 1))))) *
          renyiMoment α p q :=
        hockeyStick_le_mul_rpow_tsum ht.le (ε + Real.log (1 / δ) / (α - 1)) p q
    _ ≤ ENNReal.ofReal (Real.exp (-((α - 1) * (ε + Real.log (1 / δ) / (α - 1))))) *
          ENNReal.ofReal (Real.exp ((α - 1) * ε)) := mul_le_mul_right hmom _
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        have hexp : -((α - 1) * (ε + Real.log (1 / δ) / (α - 1))) + (α - 1) * ε = Real.log δ := by
          rw [one_div, Real.log_inv, mul_add, mul_div_cancel₀ _ ht.ne']; ring
        rw [hexp, Real.exp_log hδ]

end PMF

end Cslib.Probability
