/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.FDivergence.Basic
public import CslibFrontier.Probability.FDivergence.Generators
public import CslibFrontier.Probability.FDivergence.Limits
import CslibFrontier.Probability.FDivergence.Perspective
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Csiszár `f`-divergences for discrete probability distributions

Provides two layers over discrete probability distributions `p, q : PMF X` on arbitrary types `X`
(with no `[Fintype X]` or `[MeasurableSpace X]` assumptions):

1. **Generalized nonnegative-generator engine** (`CslibFrontier.Probability.FDivergence.Basic`,
   `CslibFrontier.Probability.FDivergence.Generators`): re-exported via `public import`, providing
   `IsFDivGen`, `efDivTerm`, `efDiv`, canonical generators (`tvGen`, `hockeyStickGen`,
   `chiSquareGen`, `hellingerSqGen`, `jensenShannonGen`), pointwise generator comparisons, and
   identification of total variation distance.
2. **Standard Csiszár `f`-divergence specialization**
   (`CslibFrontier.Probability.FDivergence.Limits` and this module): for any convex generator
   `f : ℝ → ℝ` on `(0, ∞)` with `f 1 = 0` — allowing signed generators (such as `t ↦ t * log t` or
   `t ↦ -log t`) as well as infinite boundary limits `f(0⁺) = +∞` (such as reverse KL
   `t - 1 - log t`, reverse `χ²` `(t - 1)² / t`, and perspective duals `t · f(1/t)` whenever
   `f'(∞) = +∞`). Both boundary limits `fDivZeroLim f` and `fDivRecSlope f` are certified in
   `EReal`, and `stdFDiv f p q : EReal` sums the raw signed perspective terms directly, yielding
   Gibbs nonnegativity (`stdFDiv_nonneg`), affine-shift invariance (`stdFDiv_add_linear`),
   perspective duality (`stdFDiv_perspective`), disjoint-support evaluation (`stdFDiv_of_disjoint`),
   vanishing and strict-convexity-at-`1` definiteness (`stdFDiv_self`, `stdFDiv_eq_zero_iff`),
   joint convexity under mixtures (`stdFDiv_bind_mixture_le`), data processing (`stdFDiv_bind_le`,
   `stdFDiv_map_le`), and pointwise generator monotonicity (`stdFDiv_mono_gen`), matching
   [PolyanskiyWu2025, §7.1–§7.2] and [SasonVerdu2016, §II-B, §III] for discrete distributions.

## Main definitions

* `Cslib.Probability.PMF.stdFDivTerm`: signed `EReal`-valued perspective term with exact boundary
  conventions at `u = 0` (`fDivZeroLim f`) and `v = 0` (`fDivRecSlope f`).
* `Cslib.Probability.PMF.stdFDiv`: standard `EReal`-valued Csiszár `f`-divergence defined from
  the positive and negative parts of `stdFDivTerm f (p x) (q x)`.

## Main results

* `Cslib.Probability.PMF.tendsto_fDivZeroLim`, `Cslib.Probability.PMF.fDivZeroLim_eq_of_tendsto`,
  `Cslib.Probability.PMF.tendsto_fDivRecSlope`,
  `Cslib.Probability.PMF.fDivRecSlope_eq_of_tendsto`,
  `Cslib.Probability.PMF.fDivRecSlope_perspective`: checked boundary limits at `0⁺` and `∞`.
* `Cslib.Probability.PMF.stdFDiv_eq_sum`, `Cslib.Probability.PMF.stdFDiv_eq_coe_efDiv`,
  `Cslib.Probability.PMF.stdFDiv_of_disjoint`: finite-support evaluation, bridge to `efDiv`, and
  disjoint-support formula `stdFDiv f p q = fDivZeroLim f + fDivRecSlope f`.
* `Cslib.Probability.PMF.stdFDiv_nonneg`, `Cslib.Probability.PMF.stdFDiv_add_linear`,
  `Cslib.Probability.PMF.stdFDiv_perspective`, `Cslib.Probability.PMF.stdFDiv_self`,
  `Cslib.Probability.PMF.stdFDiv_eq_zero_iff`: Gibbs' nonnegativity, affine-shift invariance,
  perspective duality `D_{f*}(p ‖ q) = D_f(q ‖ p)`, vanishing, and definiteness under strict
  convexity at `1`.
* `Cslib.Probability.PMF.stdFDiv_bind_mixture_le`,
  `Cslib.Probability.PMF.stdFDiv_bind_mixture_fin_le`: joint convexity under mixtures.
* `Cslib.Probability.PMF.stdFDiv_bind_le`, `Cslib.Probability.PMF.stdFDiv_map_le`:
  Markov-kernel data processing and deterministic post-processing.
* `Cslib.Probability.PMF.stdFDiv_mono_gen`: standard pointwise generator monotonicity
  `f ≤ c · g` on `(0, ∞) ⇒ stdFDiv f ≤ c · stdFDiv g`.

## References

* [I. Csiszár, *Information-Type Measures of Difference of Probability Distributions and Indirect
  Observations*][Csiszar1967]
* [Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*][PolyanskiyWu2025]
* [I. Sason and S. Verdú, *$f$-Divergence Inequalities*][SasonVerdu2016]
-/

public section

open scoped ENNReal

namespace Cslib.Probability.PMF

variable {X Y ι : Type*}

/-! ### Checked boundary limits at `0⁺` and `∞` -/

private theorem coe_ennreal_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ((ENNReal.ofReal x : ℝ≥0∞) : EReal) = (x : EReal) := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left hx]

private theorem rev_secant_anti_Ioo {f : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ioi 0) f)
    {x y : ℝ} (hx : 0 < x) (hy : y < 1) (hxy : x ≤ y) :
    (f y - f 1) / (1 - y) ≤ (f x - f 1) / (1 - x) := by
  have hsec := hconv.secant_mono zero_lt_one hx (hx.trans_le hxy) (by linarith) (by linarith) hxy
  have hneg (z : ℝ) : (f z - f 1) / (1 - z) = -((f z - f 1) / (z - 1)) := by
    rw [← div_neg, neg_sub]
  linarith [hneg x, hneg y]

/-- **Right limit at `0⁺`** [PolyanskiyWu2025, §7.1, Definition 7.1, Remark 7.1;
SasonVerdu2016, §II-B, Definition 3, eq. (33)]: for any convex `f` on `(0, ∞)`,
`(f t : EReal) → fDivZeroLim f` as `t → 0⁺`. -/
theorem tendsto_fDivZeroLim {f : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ioi 0) f) :
    Filter.Tendsto (fun t : ℝ => (f t : EReal)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (fDivZeroLim f)) := by
  set L : EReal := ⨆ t : Set.Ioo (0 : ℝ) 1, (((f t.val - f 1) / (1 - t.val) : ℝ) : EReal)
  have hq : Filter.Tendsto (fun t : ℝ => (((f t - f 1) / (1 - t) : ℝ) : EReal))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) :=
    tendsto_order.mpr ⟨fun a ha => by
      obtain ⟨t₀, ht₀⟩ := lt_iSup_iff.mp ha
      filter_upwards [Ioo_mem_nhdsGT t₀.property.1] with t ht
      exact ht₀.trans_le (EReal.coe_le_coe_iff.mpr
        (rev_secant_anti_Ioo hconv ht.1 t₀.property.2 ht.2.le)),
      fun b hb => by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact (le_iSup (fun s : Set.Ioo (0 : ℝ) 1 => (((f s.val - f 1) / (1 - s.val) : ℝ) : EReal))
        ⟨t, ht⟩).trans_lt hb⟩
  have hmul : Filter.Tendsto
      (fun t : ℝ => ((1 - t : ℝ) : EReal) * (((f t - f 1) / (1 - t) : ℝ) : EReal))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
    have h1 : Filter.Tendsto (fun t : ℝ => ((1 - t : ℝ) : EReal))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : EReal)) := by
      simpa only [sub_zero, EReal.coe_one] using EReal.tendsto_coe.mpr
        (((by fun_prop : Continuous fun t : ℝ => 1 - t).tendsto 0).mono_left nhdsWithin_le_nhds)
    simpa only [one_mul] using
      EReal.Tendsto.mul h1 hq (Or.inl one_ne_zero) (Or.inl one_ne_zero)
        (Or.inl (EReal.coe_ne_bot 1)) (Or.inl (EReal.coe_ne_top 1))
  have hsum : Filter.Tendsto
      (fun t : ℝ => (f 1 : EReal) + ((1 - t : ℝ) : EReal) * (((f t - f 1) / (1 - t) : ℝ) : EReal))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fDivZeroLim f)) :=
    (EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _))
      (Or.inl (EReal.coe_ne_bot _))).tendsto.comp (tendsto_const_nhds.prodMk_nhds hmul)
  refine hsum.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht => ?_)
  rw [← EReal.coe_mul, ← EReal.coe_add, mul_div_cancel₀ _ (sub_pos.mpr ht.2).ne', add_sub_cancel]

/-- Uniqueness characterization of `fDivZeroLim`: if `(f t : EReal) → r` as `t → 0⁺`, then
`fDivZeroLim f = r`. -/
theorem fDivZeroLim_eq_of_tendsto {f : ℝ → ℝ} {r : EReal} (hconv : ConvexOn ℝ (Set.Ioi 0) f)
    (hr : Filter.Tendsto (fun t : ℝ => (f t : EReal)) (nhdsWithin 0 (Set.Ioi 0)) (nhds r)) :
    fDivZeroLim f = r :=
  tendsto_nhds_unique (tendsto_fDivZeroLim hconv) hr

/-- **Asymptotic slope limit** [PolyanskiyWu2025, §7.1, Definition 7.1, eq. (7.2), Remark 7.1;
SasonVerdu2016, §II-B, eq. (35)]: for any convex `f` on `(0, ∞)`,
`((f t / t : ℝ) : EReal) → fDivRecSlope f` as `t → ∞`. Derived from `tendsto_fDivZeroLim` via
perspective duality. -/
theorem tendsto_fDivRecSlope {f : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ioi 0) f) :
    Filter.Tendsto (fun t : ℝ => ((f t / t : ℝ) : EReal)) Filter.atTop
      (nhds (fDivRecSlope f)) := by
  let g : ℝ → ℝ := fun t => f t - f 1
  have hg : IsStdFDivGen g :=
    ⟨(hconv.add (convexOn_const (-f 1) (convex_Ioi 0))).congr fun _ _ => (sub_eq_add_neg _ _).symm,
      sub_self _⟩
  have hlim_g : Filter.Tendsto (fun t : ℝ => ((t⁻¹ * g (1 / t⁻¹) : ℝ) : EReal))
      Filter.atTop (nhds (fDivRecSlope f)) := by
    have h0 := (tendsto_fDivZeroLim hg.perspective.convexOn).comp tendsto_inv_atTop_nhdsGT_zero
    rwa [fDivZeroLim_perspective hg,
      show fDivRecSlope g = fDivRecSlope f by simp only [fDivRecSlope, g, sub_self, sub_zero]] at h0
  have hsum := (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot 0))
    (Or.inr (EReal.coe_ne_top 0))).tendsto.comp (hlim_g.prodMk_nhds
      (EReal.tendsto_coe.mpr ((tendsto_const_nhds (x := f 1)).div_atTop Filter.tendsto_id)))
  rw [EReal.coe_zero, add_zero] at hsum
  refine hsum.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun t ht => ?_)
  dsimp only [Function.comp_def, id_eq, g]
  rw [← EReal.coe_add, one_div, inv_inv]
  congr 1
  field_simp [ht.ne']
  ring

/-- Uniqueness characterization of `fDivRecSlope`: if `((f t / t : ℝ) : EReal) → r` as `t → ∞`,
then `fDivRecSlope f = r`. -/
theorem fDivRecSlope_eq_of_tendsto {f : ℝ → ℝ} {r : EReal} (hconv : ConvexOn ℝ (Set.Ioi 0) f)
    (hr : Filter.Tendsto (fun t : ℝ => ((f t / t : ℝ) : EReal)) Filter.atTop (nhds r)) :
    fDivRecSlope f = r :=
  tendsto_nhds_unique (tendsto_fDivRecSlope hconv) hr

/-- The asymptotic slope of the perspective dual `f*(t) = t * f(1 / t)` equals `fDivZeroLim f`. -/
theorem fDivRecSlope_perspective {f : ℝ → ℝ} (hf : IsStdFDivGen f) :
    fDivRecSlope (fun t => t * f (1 / t)) = fDivZeroLim f := by
  rw [← fDivZeroLim_perspective hf.perspective]
  refine fDivZeroLim_eq_of_tendsto hf.perspective.perspective.convexOn
    ((tendsto_fDivZeroLim hf.convexOn).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [one_div_one_div, ← mul_assoc, mul_one_div_cancel ht.ne', one_mul]

private theorem fDivZeroLim_nonneg {g : ℝ → ℝ} (hg : IsStdFDivGen g)
    (hnn : ∀ t, 0 < t → 0 ≤ g t) : 0 ≤ fDivZeroLim g :=
  ge_of_tendsto (tendsto_fDivZeroLim hg.convexOn)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => EReal.coe_nonneg.mpr (hnn t ht))

private theorem fDivRecSlope_nonneg {g : ℝ → ℝ} (hg : IsStdFDivGen g)
    (hnn : ∀ t, 0 < t → 0 ≤ g t) : 0 ≤ fDivRecSlope g :=
  ge_of_tendsto (tendsto_fDivRecSlope hg.convexOn)
    ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun t ht =>
      EReal.coe_nonneg.mpr (div_nonneg (hnn t ht) ht.le))

/-! ### Nonnegative open-domain bridge -/

/-- Any nonnegative standard generator `g` on `(0, ∞)` is admissible for the internal two-boundary
nonnegative perspective engine with exact boundary limits `g(0⁺)` and `g'(∞)`. -/
private theorem isNonnegOpenFDivGen_of_nonneg {g : ℝ → ℝ} (hg : IsStdFDivGen g)
    (hnn : ∀ t, 0 < t → 0 ≤ g t) :
    IsNonnegOpenFDivGen g (fDivZeroLim g).toENNReal (fDivRecSlope g).toENNReal where
  convexOn := hg.convexOn
  nonneg := hnn
  zeroVal_ge := fun r m hr hm => by
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_add,
      EReal.coe_toENNReal (fDivZeroLim_nonneg hg hnn),
      coe_ennreal_ofReal_of_nonneg (add_nonneg (hnn r hr) (mul_nonneg (le_max_right _ _) hr.le)),
      coe_ennreal_ofReal_of_nonneg (mul_nonneg (le_max_right _ _) hr.le),
      show ((g r + max (-m) 0 * r : ℝ) : EReal) =
        ((g r - m * r : ℝ) : EReal) + ((max m 0 * r : ℝ) : EReal) by
      rw [← EReal.coe_add]
      congr 1
      linear_combination r * (max_zero_sub_eq_self m).symm]
    exact add_le_add_left (le_of_tendsto_of_tendsto
      (by
        simpa only [zero_sub, mul_neg, ← sub_eq_add_neg] using EReal.tendsto_coe.mpr
          (((by fun_prop : Continuous fun t : ℝ => g r + m * (t - r)).tendsto 0).mono_left
            nhdsWithin_le_nhds))
      (tendsto_fDivZeroLim hg.convexOn)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht =>
        EReal.coe_le_coe_iff.mpr (hm t ht))) _
  recTop_le := fun t h ht hh => by
    rcases hh.eq_or_lt with rfl | hh_pos
    · simp
    set s : ℝ := (g (t + h) - g t) / h
    have hs_le : (s : EReal) ≤ fDivRecSlope g := by
      refine le_of_tendsto_of_tendsto
        (by
          simpa only [id_eq, add_zero] using EReal.tendsto_coe.mpr
            ((tendsto_const_nhds (x := s)).add
              ((tendsto_const_nhds (x := g t - s * t)).div_atTop Filter.tendsto_id)))
        (tendsto_fDivRecSlope hg.convexOn)
        ((Filter.eventually_gt_atTop (t + h)).mono fun u hu => EReal.coe_le_coe_iff.mpr ?_)
      have hsec := hg.convexOn.secant_mono (Set.mem_Ioi.mpr ht)
        (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith))
        (by linarith) (by linarith) hu.le
      rw [add_sub_cancel_left, le_div_iff₀ (show 0 < u - t by linarith)] at hsec
      rw [le_div_iff₀ (show 0 < u by linarith), add_mul, div_mul_cancel₀ _ (by linarith)]
      linarith
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_add, EReal.coe_ennreal_mul,
      EReal.coe_toENNReal (fDivRecSlope_nonneg hg hnn),
      coe_ennreal_ofReal_of_nonneg (hnn _ (by linarith)), coe_ennreal_ofReal_of_nonneg (hnn t ht),
      coe_ennreal_ofReal_of_nonneg hh_pos.le,
      show ((g (t + h) : ℝ) : EReal) = (g t : EReal) + (s : EReal) * (h : EReal) by
        rw [← EReal.coe_mul, ← EReal.coe_add, div_mul_cancel₀ _ hh_pos.ne', add_sub_cancel]]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hs_le (EReal.coe_nonneg.mpr hh_pos.le)) _

/-! ### Standard Csiszár `f`-divergence definitions and normal form -/

/-- Signed `EReal`-valued perspective term `v · f(u / v)` for a standard Csiszár `f`-divergence
generator `f`, using the exact boundary conventions [PolyanskiyWu2025, §7.1, Definition 7.1,
Remark 7.1; SasonVerdu2016, §II-B, Definition 3, eqs. (33)–(37)]:
* `0 · f(0 / 0) = 0`,
* `0 · f(u / 0) = u · f'(∞)` (`fDivRecSlope f`) when `u > 0`,
* `v · f(0 / v) = v · f(0⁺)` (`fDivZeroLim f`) when `v > 0`,
* `v · f(u / v)` when `u > 0` and `v > 0`. -/
noncomputable def stdFDivTerm (f : ℝ → ℝ) (u v : ℝ≥0∞) : EReal :=
  open Classical in
  if v = 0 then
    if u = 0 then 0 else (u : EReal) * fDivRecSlope f
  else if u = 0 then
    (v : EReal) * fDivZeroLim f
  else
    (v : EReal) * (f (u.toReal / v.toReal) : EReal)

@[simp]
theorem stdFDivTerm_zero_zero (f : ℝ → ℝ) : stdFDivTerm f 0 0 = 0 := by
  classical
  simp [stdFDivTerm]

theorem stdFDivTerm_zero_right (f : ℝ → ℝ) {u : ℝ≥0∞} (hu : u ≠ 0) :
    stdFDivTerm f u 0 = (u : EReal) * fDivRecSlope f := by
  classical
  simp [stdFDivTerm, hu]

theorem stdFDivTerm_zero_left (f : ℝ → ℝ) {v : ℝ≥0∞} (hv : v ≠ 0) :
    stdFDivTerm f 0 v = (v : EReal) * fDivZeroLim f := by
  classical
  simp [stdFDivTerm, hv]

theorem stdFDivTerm_of_ne_zero (f : ℝ → ℝ) {u v : ℝ≥0∞} (hu : u ≠ 0) (hv : v ≠ 0) :
    stdFDivTerm f u v = (v : EReal) * (f (u.toReal / v.toReal) : EReal) := by
  classical
  simp [stdFDivTerm, hu, hv]

/-- Standard Csiszár `f`-divergence `D_f(p ‖ q) ∈ EReal` of discrete distributions `p, q : PMF X`
for any convex generator `f : ℝ → ℝ` on `(0, ∞)` with `f 1 = 0` [PolyanskiyWu2025, §7.1,
Definition 7.1, eq. (7.2), Remark 7.1; SasonVerdu2016, §II-B, Definition 3, eqs. (33)–(37)].
Defined directly as the positive-part minus negative-part sum of the raw signed perspective terms
`stdFDivTerm f (p x) (q x)`, supporting both signed generators (e.g. `t ↦ t * log t`) and
infinite right limits `f(0⁺) = +∞` (e.g. `t ↦ -log t` or `t ↦ (t - 1)² / t`). -/
noncomputable def stdFDiv (f : ℝ → ℝ) (p q : PMF X) : EReal :=
  ((∑' x, (stdFDivTerm f (p x) (q x)).toENNReal : ℝ≥0∞) : EReal) -
    ((∑' x, (-stdFDivTerm f (p x) (q x)).toENNReal : ℝ≥0∞) : EReal)

private theorem ereal_coe_ennreal_mul_add {w : ℝ≥0∞} (hw0 : w ≠ 0) (hw : w ≠ ⊤)
    (y : ℝ≥0∞) (c : ℝ) :
    (w : EReal) * ((y : EReal) + (c : EReal)) =
      ((y * w : ℝ≥0∞) : EReal) + ((c * w.toReal : ℝ) : EReal) := by
  rcases eq_or_ne y ⊤ with rfl | hy
  · rw [EReal.coe_ennreal_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
      EReal.mul_top_of_pos (EReal.coe_ennreal_pos.mpr (pos_iff_ne_zero.mpr hw0)),
      ENNReal.top_mul hw0, EReal.coe_ennreal_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  · rw [← EReal.coe_ennreal_toReal hw, ← EReal.coe_ennreal_toReal hy,
      ← EReal.coe_ennreal_toReal (ENNReal.mul_ne_top hy hw), ENNReal.toReal_mul,
      ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add]
    congr 1
    ring

private theorem ereal_coe_sub_add_coe_add (a b : ℝ≥0∞) (c : ℝ) :
    ((a : EReal) - (c : EReal)) + ((b : EReal) + (c : EReal)) = ((a + b : ℝ≥0∞) : EReal) := by
  rcases eq_or_ne a ⊤ with rfl | ha <;> rcases eq_or_ne b ⊤ with rfl | hb
  · simp [EReal.top_add_of_ne_bot]
  · rw [← EReal.coe_ennreal_toReal hb, ← EReal.coe_add, EReal.coe_ennreal_top, top_add,
      EReal.coe_ennreal_top, EReal.top_sub_coe, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  · rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_sub, EReal.coe_ennreal_top,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
      add_top, EReal.coe_ennreal_top]
  · rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_ennreal_toReal hb,
      ← EReal.coe_ennreal_toReal (ENNReal.add_ne_top.mpr ⟨ha, hb⟩), ENNReal.toReal_add ha hb,
      ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add]
    congr 1
    ring

private theorem ereal_toENNReal_add_ofReal_neg (y : ℝ≥0∞) (d : ℝ) :
    ((y : EReal) + (d : EReal)).toENNReal + ENNReal.ofReal (-d) =
      y + (-((y : EReal) + (d : EReal))).toENNReal + ENNReal.ofReal d ∧
    (-((y : EReal) + (d : EReal))).toENNReal ≤ ENNReal.ofReal (-d) := by
  rcases eq_or_ne y ⊤ with rfl | hy
  · simp [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  · rw [← EReal.coe_ennreal_toReal hy, ← EReal.coe_add, ← EReal.coe_neg,
      EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
    refine ⟨?_, ENNReal.ofReal_le_ofReal (by linarith [ENNReal.toReal_nonneg (a := y)])⟩
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hy, ENNReal.ofReal_ne_top⟩)
        ENNReal.ofReal_ne_top, ENNReal.toReal_add hy ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', ENNReal.toReal_ofReal',
      ENNReal.toReal_ofReal']
    linarith [max_zero_sub_eq_self (y.toReal + d), max_zero_sub_eq_self d]

private theorem tsum_ofReal_mul_sub_eq (c : ℝ) (p q : PMF X) :
    (∑' x, ENNReal.ofReal (c * ((p x).toReal - (q x).toReal))) =
      (∑' x, ENNReal.ofReal (-(c * ((p x).toReal - (q x).toReal)))) ∧
    (∑' x, ENNReal.ofReal (-(c * ((p x).toReal - (q x).toReal)))) ≠ ⊤ := by
  have hnonneg (k : ℝ) (hk : 0 ≤ k) (r s : PMF X) :
      (∑' x, ENNReal.ofReal (k * ((r x).toReal - (s x).toReal))) =
        (∑' x, ENNReal.ofReal (k * ((s x).toReal - (r x).toReal))) ∧
      (∑' x, ENNReal.ofReal (k * ((s x).toReal - (r x).toReal))) ≠ ⊤ := by
    have hterm (u v : PMF X) (x : X) :
        ENNReal.ofReal (k * ((u x).toReal - (v x).toReal)) = ENNReal.ofReal k * (u x - v x) := by
      rw [ENNReal.ofReal_mul hk, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (u.apply_ne_top x), ENNReal.ofReal_toReal (v.apply_ne_top x)]
    simp_rw [hterm, ENNReal.tsum_mul_left]
    exact ⟨by rw [tsum_tsub_comm r s], ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top (s.tsum_coe.trans_ne ENNReal.one_ne_top)
        (tsum_le_tsum fun _ => tsub_le_self))⟩
  rcases le_or_gt 0 c with hc | hc
  · simpa only [← mul_neg, neg_sub] using hnonneg c hc p q
  · simpa only [neg_mul, neg_neg, ← mul_neg, neg_sub] using hnonneg (-c) (by linarith) q p

/-- Nonnegative normal form `g(t) = f(t) - m * (t - 1)` of a standard generator together with its
boundary limits. -/
private structure NormGen (f : ℝ → ℝ) where
  m : ℝ
  g : ℝ → ℝ
  g0 : ℝ≥0∞
  gInf : ℝ≥0∞
  hf : IsStdFDivGen f
  hm : ∀ t, 0 < t → m * (t - 1) ≤ f t
  hg_def : g = fun t => f t - m * (t - 1)
  hg_add : g = fun t => f t + (-m) * (t - 1)
  hg_std : IsStdFDivGen g
  hg_nn : ∀ t, 0 < t → 0 ≤ g t
  hg0_def : g0 = (fDivZeroLim g).toENNReal
  hgInf_def : gInf = (fDivRecSlope g).toENNReal

private noncomputable def mkNormGen {f : ℝ → ℝ} (hf : IsStdFDivGen f) {m : ℝ}
    (hm : ∀ t, 0 < t → m * (t - 1) ≤ f t) : NormGen f :=
  let g : ℝ → ℝ := fun t => f t - m * (t - 1)
  have hg_add : g = fun t => f t + (-m) * (t - 1) :=
    funext fun t => by simp only [g, neg_mul, ← sub_eq_add_neg]
  { m, g, g0 := (fDivZeroLim g).toENNReal, gInf := (fDivRecSlope g).toENNReal, hf, hm,
    hg_def := rfl, hg_add, hg_std := hg_add ▸ hf.add_linear (-m),
    hg_nn := fun t ht => sub_nonneg.mpr (hm t ht), hg0_def := rfl, hgInf_def := rfl }

private noncomputable def normGen {f : ℝ → ℝ} (hf : IsStdFDivGen f) : NormGen f :=
  mkNormGen hf fun t ht => by simpa [hf.map_one] using subgradient_Ioi hf.convexOn zero_lt_one t ht

private theorem NormGen.fDivZeroLim_eq {f : ℝ → ℝ} (N : NormGen f) :
    fDivZeroLim f = (N.g0 : EReal) - (N.m : EReal) := by
  have h := fDivZeroLim_add_linear f (-N.m)
  rw [← N.hg_add, ← EReal.coe_toENNReal (fDivZeroLim_nonneg N.hg_std N.hg_nn), ← N.hg0_def,
    EReal.coe_neg, sub_eq_add_neg, neg_neg] at h
  rw [h, EReal.add_sub_cancel_right]

private theorem NormGen.fDivRecSlope_eq {f : ℝ → ℝ} (N : NormGen f) :
    fDivRecSlope f = (N.gInf : EReal) + (N.m : EReal) := by
  have h := fDivRecSlope_add_linear f (-N.m)
  rw [← N.hg_add, ← EReal.coe_toENNReal (fDivRecSlope_nonneg N.hg_std N.hg_nn), ← N.hgInf_def,
    EReal.coe_neg] at h
  rw [h, ← sub_eq_add_neg, EReal.sub_add_cancel]

private theorem NormGen.isNonnegOpen {f : ℝ → ℝ} (N : NormGen f) :
    IsNonnegOpenFDivGen N.g N.g0 N.gInf :=
  N.hg0_def ▸ N.hgInf_def ▸ isNonnegOpenFDivGen_of_nonneg N.hg_std N.hg_nn

/-- Supporting-line normal-form identity: for any normal form `N : NormGen f`, `stdFDiv f p q`
equals the `EReal`-coerced nonnegative two-boundary perspective sum of `N.g`. -/
private theorem NormGen.stdFDiv_eq {f : ℝ → ℝ} (N : NormGen f) (p q : PMF X) :
    stdFDiv f p q = ((∑' x, efDivTerm₂ N.g N.g0 N.gInf (p x) (q x) : ℝ≥0∞) : EReal) := by
  set d : X → ℝ := fun x => N.m * ((p x).toReal - (q x).toReal)
  have hterm (x : X) :
      stdFDivTerm f (p x) (q x) =
        (efDivTerm₂ N.g N.g0 N.gInf (p x) (q x) : EReal) + (d x : EReal) := by
    rcases eq_or_ne (q x) 0 with hqx | hqx <;> rcases eq_or_ne (p x) 0 with hpx | hpx
    · simp [hqx, hpx, d, efDivTerm₂_zero_right]
    · rw [hqx, stdFDivTerm_zero_right f hpx, efDivTerm₂_zero_right, N.fDivRecSlope_eq,
        ereal_coe_ennreal_mul_add hpx (p.apply_ne_top x)]
      simp only [d, hqx, ENNReal.toReal_zero, sub_zero]
    · rw [hpx, stdFDivTerm_zero_left f hqx, efDivTerm₂_zero_left _ _ _ hqx, N.fDivZeroLim_eq,
        sub_eq_add_neg, ← EReal.coe_neg, ereal_coe_ennreal_mul_add hqx (q.apply_ne_top x)]
      simp only [d, hpx, ENNReal.toReal_zero, zero_sub, mul_neg, neg_mul]
    · have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
      rw [stdFDivTerm_of_ne_zero f hpx hqx, efDivTerm₂_of_ne_zero N.g N.g0 N.gInf hpx hqx,
        EReal.coe_ennreal_mul, ← EReal.coe_ennreal_toReal (q.apply_ne_top x),
        coe_ennreal_ofReal_of_nonneg (N.hg_nn _ (div_pos (ENNReal.toReal_pos hpx
          (p.apply_ne_top x)) hq_pos)), ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
      congr 1
      rw [N.hg_def]
      dsimp only [d]
      field_simp [hq_pos.ne']
      ring
  obtain ⟨hd_eq, hd_fin⟩ := tsum_ofReal_mul_sub_eq N.m p q
  have hpos_eq : (∑' x, (stdFDivTerm f (p x) (q x)).toENNReal) =
      (∑' x, efDivTerm₂ N.g N.g0 N.gInf (p x) (q x)) +
        (∑' x, (-stdFDivTerm f (p x) (q x)).toENNReal) := by
    refine (ENNReal.add_left_inj hd_fin).mp ?_
    change (∑' x, (stdFDivTerm f (p x) (q x)).toENNReal) + (∑' x, ENNReal.ofReal (-d x)) = _
    conv_rhs => rw [← hd_eq]
    rw [← tsum_add, ← tsum_add, ← tsum_add]
    exact tsum_congr fun x => hterm x ▸ (ereal_toENNReal_add_ofReal_neg _ _).1
  have hneg_fin : (∑' x, (-stdFDivTerm f (p x) (q x)).toENNReal) ≠ ⊤ :=
    ne_top_of_le_ne_top hd_fin (tsum_le_tsum fun x =>
      hterm x ▸ (ereal_toENNReal_add_ofReal_neg _ _).2)
  rw [stdFDiv, hpos_eq, EReal.coe_ennreal_add, ← EReal.coe_ennreal_toReal hneg_fin,
    EReal.add_sub_cancel_right]

private theorem stdFDiv_eq_efDiv₂_of_nonneg {g : ℝ → ℝ} (hg : IsStdFDivGen g)
    (hnn : ∀ t, 0 < t → 0 ≤ g t) (p q : PMF X) :
    stdFDiv g p q =
      ((∑' x, efDivTerm₂ g (fDivZeroLim g).toENNReal (fDivRecSlope g).toENNReal (p x) (q x) :
        ℝ≥0∞) : EReal) := by
  have h := (mkNormGen hg (m := 0) fun t ht => by simpa using hnn t ht).stdFDiv_eq p q
  simpa only [mkNormGen, zero_mul, sub_zero] using h

/-! ### Standard Csiszár `f`-divergence theorems -/

/-- **Finite-support explicit evaluation**: on a finite type `X`, `stdFDiv f p q` equals the
literal `EReal` sum `∑ x : X, stdFDivTerm f (p x) (q x)` of the raw signed perspective terms. -/
theorem stdFDiv_eq_sum [Fintype X] (f : ℝ → ℝ) (p q : PMF X) :
    stdFDiv f p q = ∑ x : X, stdFDivTerm f (p x) (q x) := by
  classical
  have hmul_ne_bot {w : ℝ≥0∞} {z : EReal} (hw : w ≠ ⊤) (hz : z ≠ ⊥) : (w : EReal) * z ≠ ⊥ := by
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    · cases z with
      | bot => exact absurd rfl hz
      | top => simp [EReal.mul_top_of_pos (EReal.coe_ennreal_pos.mpr (pos_iff_ne_zero.mpr hw0))]
      | coe r => simp [← EReal.coe_ennreal_toReal hw, ← EReal.coe_mul]
  let a : X → EReal := fun x => stdFDivTerm f (p x) (q x)
  have hne_bot (x : X) : a x ≠ ⊥ := by
    dsimp only [a]
    rcases eq_or_ne (q x) 0 with hqx | hqx <;> rcases eq_or_ne (p x) 0 with hpx | hpx
    · simp [hqx, hpx]
    · rw [hqx, stdFDivTerm_zero_right f hpx]
      exact hmul_ne_bot (p.apply_ne_top x) (fDivRecSlope_ne_bot f)
    · rw [hpx, stdFDivTerm_zero_left f hqx]
      exact hmul_ne_bot (q.apply_ne_top x) (fDivZeroLim_ne_bot f)
    · rw [stdFDivTerm_of_ne_zero f hpx hqx]
      exact hmul_ne_bot (q.apply_ne_top x) (EReal.coe_ne_bot _)
  have hneg_ne (x : X) : (-a x).toENNReal ≠ ⊤ := by cases hx : a x <;> simp_all [← EReal.coe_neg]
  have hneg_fin : (∑ x : X, (-a x).toENNReal) ≠ ⊤ := ENNReal.sum_ne_top.mpr fun x _ => hneg_ne x
  rw [stdFDiv, tsum_fintype, tsum_fintype]
  change ((∑ x : X, (a x).toENNReal : ℝ≥0∞) : EReal) -
      ((∑ x : X, (-a x).toENNReal : ℝ≥0∞) : EReal) = ∑ x : X, a x
  by_cases htop : ∃ x : X, a x = ⊤
  · obtain ⟨x₀, hx₀⟩ := htop
    rw [ENNReal.sum_eq_top.mpr ⟨x₀, Finset.mem_univ x₀, hx₀ ▸ EReal.toENNReal_top⟩,
      ← Finset.add_sum_erase _ a (Finset.mem_univ x₀), hx₀,
      EReal.top_add_of_ne_bot (Finset.sum_induction _ (· ≠ ⊥)
        (fun _ _ ha hb => EReal.add_ne_bot_iff.mpr ⟨ha, hb⟩) EReal.zero_ne_bot
        fun y _ => hne_bot y),
      EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hneg_fin, EReal.top_sub_coe]
  · push Not at htop
    have hP_ne (x : X) : (a x).toENNReal ≠ ⊤ := by cases hx : a x <;> simp_all
    rw [← EReal.coe_ennreal_toReal (ENNReal.sum_ne_top.mpr fun x _ => hP_ne x),
      ← EReal.coe_ennreal_toReal hneg_fin, ← EReal.coe_sub,
      ENNReal.toReal_sum fun x _ => hP_ne x, ENNReal.toReal_sum fun x _ => hneg_ne x,
      ← Finset.sum_sub_distrib]
    refine (map_sum (AddMonoidHom.mk ⟨((↑) : ℝ → EReal), EReal.coe_zero⟩
      fun _ _ => EReal.coe_add _ _) _ _).trans (Finset.sum_congr rfl fun x _ => ?_)
    cases hx : a x with
    | bot => exact absurd hx (hne_bot x)
    | top => exact absurd hx (htop x)
    | coe r =>
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
        ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
      congr 1
      linarith [max_zero_sub_eq_self r]

/-- Bridge to the generalized nonnegative engine `efDiv`: when a standard generator `f` is
nonnegative on `[0, ∞)` and right-continuous at `0`, `stdFDiv f p q` agrees with
`(efDiv f (fDivRecSlope f).toENNReal p q : EReal)`. -/
theorem stdFDiv_eq_coe_efDiv {f : ℝ → ℝ} (hf : IsStdFDivGen f)
    (hnn : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hcont0 : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 0))) (p q : PMF X) :
    stdFDiv f p q = (efDiv f (fDivRecSlope f).toENNReal p q : EReal) := by
  have h0_enn : (fDivZeroLim f).toENNReal = ENNReal.ofReal (f 0) := by
    rw [fDivZeroLim_eq_of_tendsto hf.convexOn (EReal.tendsto_coe.mpr hcont0),
      EReal.real_coe_toENNReal]
  rw [stdFDiv_eq_efDiv₂_of_nonneg hf (fun t ht => hnn t ht.le) p q, h0_enn, efDiv_eq_tsum]
  congr 1
  refine tsum_congr fun x => ?_
  rcases eq_or_ne (q x) 0 with hqx | hqx
  · simp [hqx, efDivTerm₂_zero_right]
  · rcases eq_or_ne (p x) 0 with hpx | hpx
    · simp [hpx, efDivTerm_of_ne_zero _ _ hqx, efDivTerm₂_zero_left _ _ _ hqx, mul_comm]
    · rw [efDivTerm_of_ne_zero _ _ hqx, efDivTerm₂_of_ne_zero _ _ _ hpx hqx]

/-- **Gibbs' inequality (nonnegativity)** [PolyanskiyWu2025, §7.2, Theorem 7.5(a);
SasonVerdu2016, §II-B, Proposition 1]: for every convex generator `f` on `(0, ∞)` with `f 1 = 0`
(including signed generators taking negative values, such as `t ↦ t * log t` or `t ↦ -log t`),
`0 ≤ stdFDiv f p q`. -/
theorem stdFDiv_nonneg {f : ℝ → ℝ} (hf : IsStdFDivGen f) (p q : PMF X) :
    0 ≤ stdFDiv f p q := by
  rw [(normGen hf).stdFDiv_eq p q]
  exact EReal.coe_ennreal_nonneg _

/-- **Affine-shift invariance** [PolyanskiyWu2025, §7.1, Proposition 7.2(6);
SasonVerdu2016, §II-B, Remark 1, eqs. (38)–(39)]: adding `c * (t - 1)` to a standard generator `f`
leaves `stdFDiv f p q` unchanged for all `p, q : PMF X`. -/
theorem stdFDiv_add_linear {f : ℝ → ℝ} (hf : IsStdFDivGen f) (c : ℝ) (p q : PMF X) :
    stdFDiv (fun t => f t + c * (t - 1)) p q = stdFDiv f p q := by
  let N := normGen hf
  let N' := mkNormGen (hf.add_linear c) (m := N.m + c) fun t ht => by linarith [N.hm t ht]
  have hfun : N'.g = N.g := funext fun t => by simp only [N', N, mkNormGen, normGen]; ring
  rw [N'.stdFDiv_eq p q, N.stdFDiv_eq p q, N'.hg0_def, N'.hgInf_def, N.hg0_def, N.hgInf_def, hfun]

/-- **Perspective duality** [PolyanskiyWu2025, §7.1, Remark 7.3;
SasonVerdu2016, §II-B, eq. (34)]: for any standard generator `f`, the perspective dual
`f*(t) = t * f(1 / t)` satisfies `stdFDiv f* p q = stdFDiv f q p`. -/
theorem stdFDiv_perspective {f : ℝ → ℝ} (hf : IsStdFDivGen f) (p q : PMF X) :
    stdFDiv (fun t => t * f (1 / t)) p q = stdFDiv f q p := by
  have hpt (x : X) : stdFDivTerm (fun t => t * f (1 / t)) (p x) (q x) =
      stdFDivTerm f (q x) (p x) := by
    rcases eq_or_ne (q x) 0 with hqx | hqx <;> rcases eq_or_ne (p x) 0 with hpx | hpx
    · simp [hqx, hpx]
    · rw [hqx, stdFDivTerm_zero_right _ hpx, stdFDivTerm_zero_left _ hpx,
        fDivRecSlope_perspective hf]
    · rw [hpx, stdFDivTerm_zero_left _ hqx, stdFDivTerm_zero_right _ hqx,
        fDivZeroLim_perspective hf]
    · rw [stdFDivTerm_of_ne_zero _ hpx hqx, stdFDivTerm_of_ne_zero _ hqx hpx,
        ← EReal.coe_ennreal_toReal (p.apply_ne_top x),
        ← EReal.coe_ennreal_toReal (q.apply_ne_top x), ← EReal.coe_mul, ← EReal.coe_mul,
        one_div_div, ← mul_assoc, mul_div_cancel₀ _ (ENNReal.toReal_pos hqx (q.apply_ne_top x)).ne']
  simp only [stdFDiv, hpt]

/-- **Disjoint-support evaluation** [PolyanskiyWu2025, §7.1, Proposition 7.2(3), eq. (7.12);
SasonVerdu2016, §II-B, eq. (37)]: when `p` and `q` have disjoint supports,
`stdFDiv f p q = fDivZeroLim f + fDivRecSlope f` for every standard generator `f` (including
signed generators and generators with `f(0⁺) = +∞` or `f'(∞) = +∞`). -/
theorem stdFDiv_of_disjoint {f : ℝ → ℝ} (hf : IsStdFDivGen f)
    {p q : PMF X} (hd : Disjoint p.support q.support) :
    stdFDiv f p q = fDivZeroLim f + fDivRecSlope f := by
  let N := normGen hf
  have hpt (x : X) : efDivTerm₂ N.g N.g0 N.gInf (p x) (q x) = N.g0 * q x + N.gInf * p x := by
    rcases eq_or_ne (q x) 0 with hqx | hqx
    · simp [hqx, efDivTerm₂_zero_right]
    · have hpx : p x = 0 :=
        (_root_.PMF.apply_eq_zero_iff p x).mpr fun hp =>
          Set.disjoint_left.mp hd hp ((_root_.PMF.mem_support_iff q x).mpr hqx)
      simp [efDivTerm₂_zero_left _ _ _ hqx, hpx]
  rw [N.stdFDiv_eq p q, tsum_congr hpt, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
    q.tsum_coe, p.tsum_coe, mul_one, mul_one, N.fDivZeroLim_eq, N.fDivRecSlope_eq,
    ereal_coe_sub_add_coe_add]

/-- Any standard generator assigns divergence `0` to identical distributions
[PolyanskiyWu2025, §7.1, Proposition 7.2(2); §7.2, Theorem 7.5(a)]. -/
theorem stdFDiv_self {f : ℝ → ℝ} (hf : IsStdFDivGen f) (p : PMF X) :
    stdFDiv f p p = 0 := by
  have hpt (x : X) : stdFDivTerm f (p x) (p x) = 0 := by
    rcases eq_or_ne (p x) 0 with hx | hx
    · simp [hx]
    · rw [stdFDivTerm_of_ne_zero f hx hx,
        div_self (ENNReal.toReal_pos hx (p.apply_ne_top x)).ne', hf.map_one, EReal.coe_zero,
        mul_zero]
  simp [stdFDiv, hpt]

/-- One-sided definiteness helper: a nonnegative standard generator strictly positive on `(0, 1)`
forces `p = q` whenever `stdFDiv g p q = 0`. Applied directly for the left-positive branch and via
perspective duality for the right-positive branch of `stdFDiv_eq_zero_iff`. -/
private theorem eq_of_stdFDiv_nonneg_eq_zero_of_pos_Ioo {g : ℝ → ℝ} (hg : IsStdFDivGen g)
    (hnn : ∀ t, 0 < t → 0 ≤ g t) (hleft : ∀ s, 0 < s → s < 1 → 0 < g s) {p q : PMF X}
    (h : stdFDiv g p q = 0) : p = q := by
  set g0 : ℝ≥0∞ := (fDivZeroLim g).toENNReal
  rw [stdFDiv_eq_efDiv₂_of_nonneg hg hnn p q, ← EReal.coe_ennreal_zero,
    EReal.coe_ennreal_eq_coe_ennreal_iff] at h
  have hterm := tsum_eq_zero_iff.mp h
  have hg0_ne0 : g0 ≠ 0 :=
    (EReal.coe_ennreal_pos.mp ((EReal.coe_pos.mpr (mul_pos two_pos
      (hleft (1 / 2) (by norm_num) (by norm_num)))).trans_le (by
        rw [EReal.coe_toENNReal (fDivZeroLim_nonneg hg hnn), fDivZeroLim, hg.map_one,
          EReal.coe_zero, zero_add, show 2 * g (1 / 2) = (g (1 / 2) - 0) / (1 - 1 / 2) by ring]
        exact le_iSup (fun t : Set.Ioo (0 : ℝ) 1 => (((g t.val - 0) / (1 - t.val) : ℝ) : EReal))
          ⟨1 / 2, by norm_num, by norm_num⟩))).ne'
  refine (eq_of_le fun x => ?_).symm
  rcases eq_or_ne (q x) 0 with hqx | hqx
  · simp [hqx]
  · rcases eq_or_ne (p x) 0 with hpx | hpx
    · exact absurd ((mul_eq_zero.mp (by
        simpa only [hpx, efDivTerm₂_zero_left _ _ _ hqx] using hterm x)).resolve_left hg0_ne0) hqx
    · have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
      have hge1 : 1 ≤ (p x).toReal / (q x).toReal := by
        by_contra hlt
        exact (hleft _ (div_pos (ENNReal.toReal_pos hpx (p.apply_ne_top x)) hq_pos)
          (not_le.mp hlt)).not_ge (ENNReal.ofReal_eq_zero.mp ((mul_eq_zero.mp (by
            simpa only [efDivTerm₂_of_ne_zero _ _ _ hpx hqx] using hterm x)).resolve_left hqx))
      ennreal_to_real using (one_le_div hq_pos).mp hge1

/-- **Definiteness under strict convexity at `1`** [PolyanskiyWu2025, §7.2, Theorem 7.5(a),
p. 120 fn. 2; SasonVerdu2016, §II-B, Proposition 1]: if `f` is a standard generator (possibly
signed and possibly with `f(0⁺) = +∞`) that is strictly convex at `1` on `(0, ∞)`, then
`stdFDiv f p q = 0 ↔ p = q`. -/
theorem stdFDiv_eq_zero_iff {f : ℝ → ℝ} (hf : IsStdFDivGen f)
    (hstrict : ∀ s t a b : ℝ, 0 < s → 0 < t → s ≠ t → 0 < a → 0 < b → a + b = 1 →
      a * s + b * t = 1 → f 1 < a * f s + b * f t)
    (p q : PMF X) : stdFDiv f p q = 0 ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ stdFDiv_self hf p⟩
  let N := normGen hf
  have hside : (∀ s, 0 < s → s < 1 → 0 < N.g s) ∨ (∀ t, 1 < t → 0 < N.g t) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨s₀, hs₀_pos, hs₀_lt, hgs₀⟩, ⟨t₀, ht₀_gt, hgt₀⟩⟩ := hnot
    have hden : 0 < t₀ - s₀ := by linarith
    set a := (t₀ - 1) / (t₀ - s₀)
    set b := (1 - s₀) / (t₀ - s₀)
    have hab : a + b = 1 := by rw [← add_div, sub_add_sub_cancel, div_self hden.ne']
    have hcomb : a * s₀ + b * t₀ = 1 := by
      dsimp only [a, b]
      field_simp [hden.ne']
      ring
    have hlt := hstrict s₀ t₀ a b hs₀_pos (by linarith) (by linarith)
      (div_pos (by linarith) hden) (div_pos (by linarith) hden) hab hcomb
    have hs_eq : f s₀ - N.m * (s₀ - 1) = 0 := by
      simpa only [N.hg_def] using le_antisymm hgs₀ (N.hg_nn s₀ hs₀_pos)
    have ht_eq : f t₀ - N.m * (t₀ - 1) = 0 := by
      simpa only [N.hg_def] using le_antisymm hgt₀ (N.hg_nn t₀ (by linarith))
    linarith [hf.map_one, show a * f s₀ + b * f t₀ = 0 by
      linear_combination a * hs_eq + b * ht_eq + N.m * hcomb - N.m * hab]
  have h_g : stdFDiv N.g p q = 0 := by rwa [N.hg_add, stdFDiv_add_linear hf (-N.m)]
  rcases hside with hleft | hright
  · exact eq_of_stdFDiv_nonneg_eq_zero_of_pos_Ioo N.hg_std N.hg_nn hleft h_g
  · exact (eq_of_stdFDiv_nonneg_eq_zero_of_pos_Ioo N.hg_std.perspective
      (fun t ht => mul_nonneg ht.le (N.hg_nn _ (one_div_pos.mpr ht)))
      (fun s hs0 hs1 => mul_pos hs0 (hright _ (one_lt_one_div hs0 hs1)))
      (by rwa [stdFDiv_perspective N.hg_std])).symm

/-- **Joint convexity under mixtures** for standard Csiszár `f`-divergences
[PolyanskiyWu2025, §7.2, Theorem 7.5(b)–(c)]: for any mixing distribution `μ : PMF ι` and families
`p, q : ι → PMF X`,
`stdFDiv f (μ.bind p) (μ.bind q) ≤ ((∑' i, μ i * (stdFDiv f (p i) (q i)).toENNReal : ℝ≥0∞) : EReal)`
(see `stdFDiv_bind_mixture_fin_le` for the finite-mixture form
`∑ i, (μ i : EReal) * stdFDiv f (p i) (q i)`). -/
theorem stdFDiv_bind_mixture_le {f : ℝ → ℝ} (hf : IsStdFDivGen f) (μ : PMF ι)
    (p q : ι → PMF X) :
    stdFDiv f (μ.bind p) (μ.bind q) ≤
      ((∑' i, μ i * (stdFDiv f (p i) (q i)).toENNReal : ℝ≥0∞) : EReal) := by
  let N := normGen hf
  rw [N.stdFDiv_eq (μ.bind p) (μ.bind q)]
  simp_rw [N.stdFDiv_eq (p _) (q _), EReal.toENNReal_coe]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (efDiv₂_bind_mixture_le N.isNonnegOpen μ p q)

/-- **Finite-mixture joint convexity** for standard Csiszár `f`-divergences
[PolyanskiyWu2025, §7.2, Theorem 7.5(b)–(c)]: on a finite index type `ι`,
`stdFDiv f (μ.bind p) (μ.bind q) ≤ ∑ i : ι, (μ i : EReal) * stdFDiv f (p i) (q i)`. -/
theorem stdFDiv_bind_mixture_fin_le [Fintype ι] {f : ℝ → ℝ} (hf : IsStdFDivGen f) (μ : PMF ι)
    (p q : ι → PMF X) :
    stdFDiv f (μ.bind p) (μ.bind q) ≤ ∑ i : ι, (μ i : EReal) * stdFDiv f (p i) (q i) := by
  have h := stdFDiv_bind_mixture_le hf μ p q
  rw [tsum_fintype] at h
  refine h.trans_eq ((map_sum (AddMonoidHom.mk ⟨((↑) : ℝ≥0∞ → EReal), EReal.coe_ennreal_zero⟩
    EReal.coe_ennreal_add) _ _).trans (Finset.sum_congr rfl fun i _ => by
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [EReal.coe_ennreal_mul, EReal.coe_toENNReal (stdFDiv_nonneg hf (p i) (q i))]))

/-- **Markov-kernel data processing inequality** for standard Csiszár `f`-divergences
[PolyanskiyWu2025, §7.2, Theorem 7.4; Csiszar1967]: applying a shared Markov kernel `K : X → PMF Y`
cannot increase `stdFDiv f`. -/
theorem stdFDiv_bind_le {f : ℝ → ℝ} (hf : IsStdFDivGen f) (p q : PMF X) (K : X → PMF Y) :
    stdFDiv f (p.bind K) (q.bind K) ≤ stdFDiv f p q := by
  let N := normGen hf
  rw [N.stdFDiv_eq (p.bind K) (q.bind K), N.stdFDiv_eq p q]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (efDiv₂_bind_le N.isNonnegOpen p q K)

/-- **Deterministic post-processing** for standard Csiszár `f`-divergences [PolyanskiyWu2025,
§7.2, Theorem 7.4]: applying a deterministic map `g : X → Y` cannot increase `stdFDiv f`. -/
theorem stdFDiv_map_le {f : ℝ → ℝ} (hf : IsStdFDivGen f) (p q : PMF X) (g : X → Y) :
    stdFDiv f (p.map g) (q.map g) ≤ stdFDiv f p q := by
  simpa only [_root_.PMF.bind_pure_comp] using stdFDiv_bind_le hf p q (_root_.PMF.pure ∘ g)

/-- **Pointwise generator monotonicity** for standard Csiszár `f`-divergences [SasonVerdu2016,
§III, eq. (84)]: if `0 ≤ c` and `f t ≤ c * g t` for all `t > 0`, then
`stdFDiv f p q ≤ (c : EReal) * stdFDiv g p q`. Holds for arbitrary signed convex generators with
possibly infinite `f(0⁺)` or `g(0⁺)`. -/
theorem stdFDiv_mono_gen {f g : ℝ → ℝ} (hf : IsStdFDivGen f) (hg : IsStdFDivGen g) {c : ℝ}
    (hc : 0 ≤ c) (hfg : ∀ t, 0 < t → f t ≤ c * g t) (p q : PMF X) :
    stdFDiv f p q ≤ (c : EReal) * stdFDiv g p q := by
  let N := normGen hf
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hm0 : N.m = 0 := by
      linarith [(N.hm 2 (by norm_num)).trans (hfg 2 (by norm_num)),
        (N.hm (1 / 2) (by norm_num)).trans (hfg (1 / 2) (by norm_num))]
    have hg0 : ∀ t, 0 < t → N.g t = 0 := fun t ht =>
      le_antisymm (by simpa [N.hg_def, hm0] using hfg t ht) (N.hg_nn t ht)
    have h0 : N.g0 = 0 := N.hg0_def ▸ EReal.toENNReal_of_nonpos (by
      rw [fDivZeroLim, N.hg_std.map_one, EReal.coe_zero, zero_add]
      exact iSup_le fun t => by simp [hg0 t.val t.property.1])
    have hinf : N.gInf = 0 := N.hgInf_def ▸ EReal.toENNReal_of_nonpos (by
      rw [fDivRecSlope, N.hg_std.map_one]
      exact iSup_le fun t => by simp [hg0 t.val (zero_lt_one.trans t.property)])
    have hle := efDiv₂_mono_gen (f := N.g) (g := fun _ => 0) (zeroF := N.g0) (zeroG := 0)
      (recF := N.gInf) (recG := 0) (c := 0) le_rfl (fun t ht => by simp [hg0 t ht])
      (by simp [h0]) (by simp [hinf]) p q
    simp only [ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero] at hle
    rw [N.stdFDiv_eq, hle, EReal.coe_ennreal_zero, EReal.coe_zero, zero_mul]
  · let Ng := mkNormGen hg (m := N.m / c) fun t ht => by
      rw [div_mul_eq_mul_div, div_le_iff₀ hc_pos]
      linarith [(N.hm t ht).trans (hfg t ht)]
    have hfg' : ∀ t, 0 < t → N.g t ≤ c * Ng.g t := fun t ht => by
      rw [N.hg_def, Ng.hg_def]
      dsimp only [Ng, mkNormGen]
      nlinarith [hfg t ht, mul_div_cancel₀ N.m hc_pos.ne']
    have hscale {ι' : Type} (u v : ι' → ℝ) (hu : 0 ≤ ⨆ i, (u i : EReal))
        (hv : 0 ≤ ⨆ i, (v i : EReal)) (huv : ∀ i, u i ≤ c * v i) :
        (⨆ i, (u i : EReal)).toENNReal ≤ ENNReal.ofReal c * (⨆ i, (v i : EReal)).toENNReal := by
      rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_mul,
        coe_ennreal_ofReal_of_nonneg hc_pos.le, EReal.coe_toENNReal hu, EReal.coe_toENNReal hv]
      exact iSup_le fun i => (EReal.coe_le_coe_iff.mpr (huv i)).trans
        (EReal.coe_mul c (v i) ▸ mul_le_mul_of_nonneg_left (le_iSup (fun j => (v j : EReal)) i)
          (EReal.coe_nonneg.mpr hc_pos.le))
    have h0_le : N.g0 ≤ ENNReal.ofReal c * Ng.g0 := by
      rw [N.hg0_def, Ng.hg0_def, fDivZeroLim, fDivZeroLim, N.hg_std.map_one, Ng.hg_std.map_one,
        EReal.coe_zero, zero_add, zero_add]
      refine hscale _ _
        (by simpa [fDivZeroLim, N.hg_std.map_one] using fDivZeroLim_nonneg N.hg_std N.hg_nn)
        (by simpa [fDivZeroLim, Ng.hg_std.map_one] using fDivZeroLim_nonneg Ng.hg_std Ng.hg_nn)
        fun t => ?_
      rw [sub_zero, sub_zero, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hfg' t.val t.property.1) (sub_pos.mpr t.property.2).le
    have hinf_le : N.gInf ≤ ENNReal.ofReal c * Ng.gInf := by
      rw [N.hgInf_def, Ng.hgInf_def, fDivRecSlope, fDivRecSlope, N.hg_std.map_one,
        Ng.hg_std.map_one]
      refine hscale _ _
        (by simpa [fDivRecSlope, N.hg_std.map_one] using fDivRecSlope_nonneg N.hg_std N.hg_nn)
        (by simpa [fDivRecSlope, Ng.hg_std.map_one] using fDivRecSlope_nonneg Ng.hg_std Ng.hg_nn)
        fun t => ?_
      rw [sub_zero, sub_zero, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hfg' t.val (zero_lt_one.trans t.property))
        (sub_pos.mpr t.property).le
    rw [N.stdFDiv_eq p q, Ng.stdFDiv_eq p q, ← coe_ennreal_ofReal_of_nonneg hc_pos.le,
      ← EReal.coe_ennreal_mul, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact efDiv₂_mono_gen hc_pos.le hfg' h0_le hinf_le p q

end Cslib.Probability.PMF
