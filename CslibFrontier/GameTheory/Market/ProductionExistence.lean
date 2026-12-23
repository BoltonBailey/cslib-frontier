/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.GaleNikaidoDebreu
public import CslibFrontier.GameTheory.Market.Production
import CslibFrontier.GameTheory.Market.Existence

/-!
# Arrow–Debreu equilibrium existence for private-ownership production economies

This module formalizes **Arrow–Debreu's First Existence Theorem** ([ArrowDebreu1954]; primary PDF
unverified, `manual/sources.md` marks internal theorem and page locators unverified) for
private-ownership production economies `ProductionEconomy I J G`.

## Proof route and hypothesis mapping

Following the cube-truncation excess-demand route (rather than the abstract-economy / social
equilibrium route), `ProductionEconomy.exists_isCompetitiveEquilibrium` combines compactness of
attainable allocations with Berge's maximum theorem (`Cslib.Berge`) and the set-valued
Gale–Nikaido–Debreu theorem (`exists_excessDemand_le_zero_of_upperHemicontinuousOn`):

* **Production sets (`I.a–I.c`) and consumption lower bounds (`II`):** closed, convex production
  sets containing `0` (`I.a`), no free production (`aggregateProduction ∩ ℝ_+^G = {0}`, `I.b`),
  irreversibility (`aggregateProduction ∩ (-aggregateProduction) = {0}`, `I.c`), and consumption
  sets bounded below (`II`) imply boundedness of every attainable production set
  (`isBounded_attainableProduction`) and every attainable consumption set
  (`isBounded_attainableConsumption`).
* **Closedness and convexity of `X_i` and `Y_j`:** intersecting with a strictly enclosing symmetric
  cube `Set.Icc (-B) B` yields nonempty compact convex truncated sets `XT_i` and `YT_j`, continuous
  nonnegative truncated firm profit functions `piT_j`, and upper hemicontinuous truncated supply
  `ST_j`.
* **Endowment interiority (`IV.a`) and profit shares (`IV.b`):** choosing `x₀ i ∈ X_i` with
  `∀ g, x₀ i g < endowment i g` ensures the Slater condition `expenditure p (x₀ i) < mT_i(p)` on
  `priceSimplex G` (since `0 ≤ piT_j(p)` and `0 ≤ share i j`), giving lower hemicontinuity and
  nonemptiness of truncated budget sets without a `max 0 ·` profit truncation.
* **Preferences (`III.a–III.c`):** continuity (`III.a`) and strict improvement convex preferences
  (`III.c`: `u_i y < u_i x → 0 < t < 1 → u_i y < u_i (t x + (1 - t) y)`) yield quasiconcavity on
  `X_i` (using continuity near `0`), convex upper hemicontinuous truncated demand `DT_i` (via the
  shared truncated-demand API in `Existence.lean` and UHC closure lemmas in `Berge.lean`), and
  truncation removal. Together with nonsaturation (`III.b`), `III.c` and convexity of `X_i` imply
  `IsLocallyNonsatiatedOn X_i u_i`, yielding Walras's law and complementary slackness.

## Main definitions

* `Cslib.GameTheory.Market.ProductionEconomy.aggregateProduction`: aggregate production set
  `Y = ∑ j, Y_j`.
* `Cslib.GameTheory.Market.ProductionEconomy.attainableConsumption`: set of feasible consumption
  bundles for consumer `i`.
* `Cslib.GameTheory.Market.ProductionEconomy.attainableProduction`: set of feasible production plans
  for firm `j`.

## Main results

* `Cslib.GameTheory.Market.ProductionEconomy.isBounded_attainableProduction`: boundedness of
  attainable production under closed convex production sets containing `0`, no free production,
  irreversibility, and lower-bounded consumption sets ([ArrowDebreu1954]; primary PDF unverified).
* `Cslib.GameTheory.Market.ProductionEconomy.isBounded_attainableConsumption`: boundedness of
  attainable consumption under the same hypotheses ([ArrowDebreu1954]; primary PDF unverified).
* `Cslib.GameTheory.Market.ProductionEconomy.exists_isCompetitiveEquilibrium`: **Arrow–Debreu
  First Existence Theorem** ([ArrowDebreu1954]; primary PDF unverified).

## References

* [K. J. Arrow and G. Debreu,
  *Existence of an Equilibrium for a Competitive Economy*][ArrowDebreu1954]
  (primary PDF unverified; `manual/sources.md` marks internal locators unverified)
-/

public section

namespace Cslib.GameTheory.Market

open Finset Set Filter Topology

namespace ProductionEconomy

private lemma exists_abs_le_of_isBounded {G : Type*} [Finite G] {s : Set (G → ℝ)}
    (hs : Bornology.IsBounded s) : ∃ B : ℝ, 0 < B ∧ ∀ b ∈ s, ∀ g, |b g| < B := by
  let _ := Fintype.ofFinite G
  obtain ⟨M, hM⟩ := hs.subset_closedBall (0 : G → ℝ)
  exact ⟨max 0 M + 1, by positivity, fun b hb g => ((Real.norm_eq_abs (b g) ▸
    norm_le_pi_norm b g).trans (by simpa using hM hb)).trans_lt (by linarith [le_max_right 0 M])⟩

section Attainability

variable {I J G : Type*} [Fintype I] [Fintype J]

/-- Aggregate net production set `Y = ∑ j, E.productionSet j` ([ArrowDebreu1954]; primary PDF
unverified). -/
def aggregateProduction (E : ProductionEconomy I J G) : Set (G → ℝ) :=
  {v | ∃ y : J → G → ℝ, (∀ j, y j ∈ E.productionSet j) ∧ v = totalProduction y}

@[simp] theorem mem_aggregateProduction {E : ProductionEconomy I J G} {v : G → ℝ} :
    v ∈ E.aggregateProduction ↔
      ∃ y : J → G → ℝ, (∀ j, y j ∈ E.productionSet j) ∧ v = totalProduction y :=
  Iff.rfl

/-- Consumption bundles attainable for consumer `i` in some feasible allocation `(x, y)`
([ArrowDebreu1954]; primary PDF unverified). -/
def attainableConsumption (E : ProductionEconomy I J G) (i : I) : Set (G → ℝ) :=
  {b | ∃ (x : I → G → ℝ) (y : J → G → ℝ), E.IsFeasibleAllocation x y ∧ x i = b}

@[simp] theorem mem_attainableConsumption {E : ProductionEconomy I J G} {i : I} {b : G → ℝ} :
    b ∈ E.attainableConsumption i ↔
      ∃ (x : I → G → ℝ) (y : J → G → ℝ), E.IsFeasibleAllocation x y ∧ x i = b :=
  Iff.rfl

/-- Production plans attainable for firm `j` in some feasible allocation `(x, y)`
([ArrowDebreu1954]; primary PDF unverified). -/
def attainableProduction (E : ProductionEconomy I J G) (j : J) : Set (G → ℝ) :=
  {b | ∃ (x : I → G → ℝ) (y : J → G → ℝ), E.IsFeasibleAllocation x y ∧ y j = b}

@[simp] theorem mem_attainableProduction {E : ProductionEconomy I J G} {j : J} {b : G → ℝ} :
    b ∈ E.attainableProduction j ↔
      ∃ (x : I → G → ℝ) (y : J → G → ℝ), E.IsFeasibleAllocation x y ∧ y j = b :=
  Iff.rfl

/-- Boundedness of attainable production plans under Arrow–Debreu production and consumption-bound
assumptions ([ArrowDebreu1954]; primary PDF unverified). -/
theorem isBounded_attainableProduction [Finite G] (E : ProductionEconomy I J G)
    (hY_closed : ∀ j, IsClosed (E.productionSet j))
    (hY_conv : ∀ j, Convex ℝ (E.productionSet j))
    (hY_zero : ∀ j, (0 : G → ℝ) ∈ E.productionSet j)
    (hY_noFree : ∀ v ∈ E.aggregateProduction, (∀ g, 0 ≤ v g) → v = 0)
    (hY_irrev : ∀ v ∈ E.aggregateProduction, (-v) ∈ E.aggregateProduction → v = 0)
    (hX_bddBelow : ∀ i, ∃ lb : G → ℝ, ∀ x ∈ E.consumptionSet i, ∀ g, lb g ≤ x g)
    (j₀ : J) : Bornology.IsBounded (E.attainableProduction j₀) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  by_contra h_unbdd
  simp only [Metric.isBounded_iff_subset_closedBall (0 : G → ℝ), not_exists, Set.not_subset,
    mem_attainableProduction, Metric.mem_closedBall, dist_zero_right, not_le] at h_unbdd
  have hseq (n : ℕ) : ∃ (x : I → G → ℝ) (y : J → G → ℝ),
      (∀ i, x i ∈ E.consumptionSet i) ∧ (∀ j, y j ∈ E.productionSet j) ∧
      (∀ g, ∑ i, x i g ≤ E.totalSupply y g) ∧ (n : ℝ) + 1 < ‖y j₀‖ := by
    obtain ⟨_, ⟨x, y, ⟨hx, hy, hcl⟩, rfl⟩, hfar⟩ := h_unbdd ((n : ℝ) + 1)
    exact ⟨x, y, hx, hy, hcl, hfar⟩
  choose x y hx_mem hy_mem hclear hnorm using hseq
  choose lb hlb using hX_bddBelow
  let μ (n : ℕ) : ℝ := ‖y n‖
  have hμ_gt (n : ℕ) : (n : ℝ) + 1 < μ n := (hnorm n).trans_le (norm_le_pi_norm (y n) j₀)
  have hμ_pos (n : ℕ) : 0 < μ n := lt_trans (by positivity) (hμ_gt n)
  let w (n : ℕ) : J → G → ℝ := (μ n)⁻¹ • y n
  obtain ⟨w₀, hw₀_sphere, φ, hφ, hw₀_lim⟩ :=
    (isCompact_sphere (0 : J → G → ℝ) 1).isSeqCompact (x := w) fun n => by
      simp [w, μ, norm_smul, inv_mul_cancel₀ (hμ_pos n).ne']
  have hw₀_memY (j : J) : w₀ j ∈ E.productionSet j :=
    (hY_closed j).mem_of_tendsto ((continuous_apply j).continuousAt.tendsto.comp hw₀_lim) <|
      Eventually.of_forall fun k => by
        have h1 : 1 ≤ μ (φ k) := by linarith [hμ_gt (φ k), Nat.cast_nonneg (α := ℝ) (φ k)]
        simpa [w] using hY_conv j (hy_mem (φ k) j) (hY_zero j)
          (inv_pos.mpr (hμ_pos _)).le (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)) (by ring)
  have h_totProd_zero : totalProduction w₀ = 0 :=
    hY_noFree _ ⟨w₀, hw₀_memY, rfl⟩ fun g => by
      have hμ_tend : Tendsto (fun k => μ (φ k)) atTop atTop := tendsto_atTop_mono
        (fun k => ((Nat.cast_le.2 (hφ.id_le k)).trans (by linarith)).trans (hμ_gt (φ k)).le)
        tendsto_natCast_atTop_atTop
      rw [totalProduction_eq_sum]
      refine le_of_tendsto_of_tendsto
        ((tendsto_const_nhds (x := (∑ i : I, lb i g) - E.totalEndowment g)).div_atTop hμ_tend)
        ((continuous_finsetSum Finset.univ fun j _ =>
          (continuous_apply g).comp (continuous_apply j)).continuousAt.tendsto.comp hw₀_lim)
        (Eventually.of_forall fun k => ?_)
      have hsum_lb := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hlb i _ (hx_mem (φ k) i) g
      have hclear_g : ∑ i, x (φ k) i g ≤ E.totalEndowment g + ∑ j, y (φ k) j g :=
        totalProduction_eq_sum (y (φ k)) g ▸ E.totalSupply_eq (y (φ k)) g ▸ hclear (φ k) g
      exact (div_le_div_of_nonneg_right (by linarith) (hμ_pos _).le).trans_eq
        (by simp only [Function.comp_apply, w, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
          div_eq_inv_mul])
  have hw₀_zero : w₀ = 0 := funext fun j' => hY_irrev (w₀ j')
    ⟨Pi.single j' (w₀ j'), fun j => (eq_or_ne j j').elim
        (fun h => by simpa [h] using hw₀_memY j') (fun h => by simpa [h] using hY_zero j),
      funext fun k => by simp [totalProduction_eq_sum, Pi.single_apply, ite_apply]⟩
    ⟨Function.update w₀ j' 0, fun j => (eq_or_ne j j').elim
        (fun h => by simpa [h] using hY_zero j') (fun h => by simpa [h] using hw₀_memY j),
      funext fun k => by
        have h0 := congr_fun h_totProd_zero k
        rw [totalProduction_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j')] at h0 ⊢
        simp only [Function.update_self, Pi.zero_apply, zero_add] at h0 ⊢
        rw [Finset.sum_congr rfl fun j hj =>
          by rw [Function.update_of_ne (Finset.mem_erase.1 hj).1]]
        linarith [Pi.neg_apply (w₀ j') k]⟩
  simp [hw₀_zero] at hw₀_sphere

/-- Boundedness of attainable consumption bundles under Arrow–Debreu production and
consumption-bound assumptions ([ArrowDebreu1954]; primary PDF unverified). -/
theorem isBounded_attainableConsumption [Finite G] (E : ProductionEconomy I J G)
    (hY_closed : ∀ j, IsClosed (E.productionSet j))
    (hY_conv : ∀ j, Convex ℝ (E.productionSet j))
    (hY_zero : ∀ j, (0 : G → ℝ) ∈ E.productionSet j)
    (hY_noFree : ∀ v ∈ E.aggregateProduction, (∀ g, 0 ≤ v g) → v = 0)
    (hY_irrev : ∀ v ∈ E.aggregateProduction, (-v) ∈ E.aggregateProduction → v = 0)
    (hX_bddBelow : ∀ i, ∃ lb : G → ℝ, ∀ x ∈ E.consumptionSet i, ∀ g, lb g ≤ x g)
    (i₀ : I) : Bornology.IsBounded (E.attainableConsumption i₀) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  choose M _ hM using fun j => exists_abs_le_of_isBounded
    (E.isBounded_attainableProduction hY_closed hY_conv hY_zero hY_noFree hY_irrev hX_bddBelow j)
  choose lb hlb using hX_bddBelow
  refine Bornology.forall_isBounded_image_eval_iff.mp fun g => (isCompact_Icc (a := lb i₀ g)
    (b := E.totalEndowment g + (∑ j : J, M j) -
      ∑ i ∈ Finset.univ.erase i₀, lb i g)).isBounded.subset ?_
  rintro _ ⟨_, ⟨x, y, hfeas, rfl⟩, rfl⟩
  have ⟨hx_mem, _, hclear⟩ := hfeas
  refine ⟨hlb i₀ _ (hx_mem i₀) g, ?_⟩
  have hsum_lb := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ.erase i₀) => hlb i _ (hx_mem i) g
  have hprod_le : totalProduction y g ≤ ∑ j : J, M j := totalProduction_eq_sum y g ▸
    Finset.sum_le_sum fun j _ => (le_abs_self _).trans (hM j _ ⟨x, y, hfeas, rfl⟩ g).le
  linarith [Finset.add_sum_erase Finset.univ (fun i => x i g) (Finset.mem_univ i₀),
    E.totalSupply_eq y g ▸ hclear g]

end Attainability

section PreferenceAndTruncationHelpers

/-- Under convexity of `X` and continuity of `u` on `X`, strict-improvement convex preferences
(`Arrow–Debreu III.c`; [ArrowDebreu1954], primary PDF unverified) imply quasiconcavity of `u` on
`X`. -/
private lemma quasiconcaveOn_of_continuousOn_of_convexPref {E : Type*} [TopologicalSpace E]
    [AddCommMonoid E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {X : Set E} {u : E → ℝ} (hX_conv : Convex ℝ X) (hu_cont : ContinuousOn u X)
    (hu_conv : ∀ ⦃x y : E⦄, x ∈ X → y ∈ X → u y < u x →
      ∀ ⦃t : ℝ⦄, 0 < t → t < 1 → u y < u (t • x + (1 - t) • y)) :
    QuasiconcaveOn ℝ X u := by
  intro c x hx y hy a b ha hb hab
  wlog hxy : u y ≤ u x generalizing x y a b
  · simpa only [add_comm (a • x) (b • y)] using
      this hy hx hb ha (add_comm a b ▸ hab) (le_of_not_ge hxy)
  refine ⟨hX_conv hx.1 hy.1 ha hb hab, ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa [show b = 1 by linarith] using hy.2
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simpa [show a = 1 by linarith] using hx.2
  obtain rfl : b = 1 - a := by linarith
  rcases lt_or_eq_of_le hxy with hgt | heq
  · exact le_trans hy.2 (hu_conv hx.1 hy.1 hgt ha_pos (sub_pos.mp hb_pos)).le
  · by_contra! hz_lt
    set z : E := a • x + (1 - a) • y
    have hzX : z ∈ X := hX_conv hx.1 hy.1 ha hb hab
    have hzx : u z < u x := lt_of_lt_of_le hz_lt hx.2
    set γ : ℝ → E := fun s => s • x + (1 - s) • z
    have hγ_mem : MapsTo γ (Icc (0 : ℝ) 1) X := fun s hs =>
      hX_conv hx.1 hzX hs.1 (sub_nonneg.mpr hs.2) (by ring)
    have hγ_u : ContinuousWithinAt (u ∘ γ) (Icc (0 : ℝ) 1) 0 :=
      ((show γ 0 = z by simp [γ]) ▸ hu_cont z hzX).comp (by fun_prop) hγ_mem
    obtain ⟨s, ⟨hs_pos, hs_lt⟩, huγs_lt⟩ := (Eventually.and (Ioo_mem_nhdsGT zero_lt_one) <|
      Filter.Eventually.filter_mono (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT zero_lt_one))
        (hγ_u (isOpen_Iio.mem_nhds (by simpa [γ] using hzx)))).exists
    set p : ℝ := s + (1 - s) * a
    have hp_gt : a < p := by nlinarith
    have hp_pos : 0 < p := lt_trans ha_pos hp_gt
    have hz_comb : (1 - a / p) • y + (1 - (1 - a / p)) • γ s = z := by
      have hγs : γ s = p • x + (1 - p) • y := by
        simp only [γ, z, p, smul_add, smul_smul, ← add_assoc, ← add_smul]
        rw [show (1 - s) * (1 - a) = 1 - (s + (1 - s) * a) by ring]
      rw [sub_sub_cancel, hγs, smul_add, smul_smul, smul_smul, ← add_assoc,
        add_comm ((1 - a / p) • y), add_assoc, ← add_smul, div_mul_cancel₀ a hp_pos.ne',
        show 1 - a / p + a / p * (1 - p) = 1 - a by nlinarith [div_mul_cancel₀ a hp_pos.ne']]
    exact lt_irrefl _ ((hz_comb ▸ hu_conv hy.1 (hγ_mem ⟨hs_pos.le, hs_lt.le⟩)
      (heq ▸ huγs_lt) (sub_pos.mpr ((div_lt_one hp_pos).mpr hp_gt))
      (sub_lt_self 1 (div_pos ha_pos hp_pos))).trans (hu_conv hx.1 hzX hzx hs_pos hs_lt))

/-- Under convexity of `X`, nonsaturation and strict improvement convex preferences imply
`IsLocallyNonsatiatedOn X u` ([ArrowDebreu1954]; primary PDF unverified). -/
private lemma isLocallyNonsatiatedOn_of_nonsatiated_of_convexPref {G : Type*} [Finite G]
    {X : Set (G → ℝ)} {u : (G → ℝ) → ℝ} (hX_conv : Convex ℝ X)
    (hu_nonsat : ∀ x ∈ X, ∃ x' ∈ X, u x < u x')
    (hu_conv : ∀ ⦃x y : G → ℝ⦄, x ∈ X → y ∈ X → u y < u x →
      ∀ ⦃t : ℝ⦄, 0 < t → t < 1 → u y < u (t • x + (1 - t) • y)) :
    IsLocallyNonsatiatedOn X u := by
  let _ : Fintype G := Fintype.ofFinite G
  intro b hb ε hε
  obtain ⟨b', hb'_mem, hlt⟩ := hu_nonsat b hb
  let t : ℝ := min (1 / 2) (ε / (2 * (‖b' - b‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨t • b' + (1 - t) • b, hX_conv hb'_mem hb ht_pos.le (sub_nonneg.mpr ht_lt.le) (by ring),
    fun g => ?_, hu_conv hb'_mem hb hlt ht_pos ht_lt⟩
  rw [show (t • b' + (1 - t) • b) g - b g = t * (b' g - b g) by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring, abs_mul, abs_of_pos ht_pos]
  have hle : |b' g - b g| ≤ ‖b' - b‖ := by simpa [Pi.sub_apply] using norm_le_pi_norm (b' - b) g
  have hprod : t * (2 * (‖b' - b‖ + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  nlinarith [norm_nonneg (b' - b)]

/-- Moving a small step from an interior point `v` of `Set.Icc (-B) B` toward any `w` stays
inside `Set.Icc (-B) B`. -/
private lemma exists_convex_comb_mem_Icc_of_abs_lt {G : Type*} [Finite G]
    {B : ℝ} {v w : G → ℝ} (hv : ∀ g, |v g| < B) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t • w + (1 - t) • v ∈ Icc (fun _ : G => -B) (fun _ : G => B) := by
  have hcont : Continuous fun t : ℝ => t • w + (1 - t) • v := by fun_prop
  obtain ⟨t, ⟨ht_pos, ht_lt⟩, hcomb⟩ := (Eventually.and (Ioo_mem_nhdsGT zero_lt_one) <|
    Filter.eventually_all.mpr fun g => nhdsWithin_le_nhds <|
      ((continuous_apply g).comp hcont).abs.continuousAt.tendsto
        (isOpen_Iio.mem_nhds (by simpa using hv g))).exists
  exact ⟨t, ht_pos, ht_lt, fun g => (neg_lt_of_abs_lt (hcomb g)).le,
    fun g => (lt_of_abs_lt (hcomb g)).le⟩

end PreferenceAndTruncationHelpers

section Existence

open Cslib.Berge

private lemma continuous_productionExcessDemand {I J G : Type*} [Fintype I] [Fintype J]
    (E : ProductionEconomy I J G) :
    Continuous fun xy : (I → G → ℝ) × (J → G → ℝ) => E.excessDemand xy.1 xy.2 := by
  refine continuous_pi fun g => ?_
  simp_rw [E.excessDemand_eq, E.totalSupply_eq, totalProduction_eq_sum]
  fun_prop

/-- Aggregate excess-demand correspondence generated by truncated consumer demands `DT` and
truncated firm supplies `ST`. -/
private def truncatedExcessDemand {I J G : Type*} [Fintype I] [Fintype J]
    (E : ProductionEconomy I J G) (DT : I → (G → ℝ) → Set (G → ℝ))
    (ST : J → (G → ℝ) → Set (G → ℝ)) (p : G → ℝ) : Set (G → ℝ) :=
  (fun xy : (I → G → ℝ) × (J → G → ℝ) => E.excessDemand xy.1 xy.2) ''
    ((univ.pi fun i => DT i p) ×ˢ (univ.pi fun j => ST j p))

/-- Truncation removal for firm `j`: a truncated profit maximizer strictly inside `[-B, B]^G`
maximizes profit on the full convex production set `E.productionSet j`. -/
private lemma mem_supplySet_of_mem_truncatedSupply {I J G : Type*} [Fintype I] [Fintype G]
    (E : ProductionEconomy I J G) {B : ℝ} {p yj : G → ℝ} {j : J}
    (hY_conv : Convex ℝ (E.productionSet j))
    (hy_sup : yj ∈ argmaxSet
      (fun _ => E.productionSet j ∩ Icc (fun _ : G => -B) (fun _ : G => B)) expenditure p)
    (hy_lt : ∀ g, |yj g| < B) : yj ∈ E.supplySet p j := by
  obtain ⟨⟨hy_Y, _⟩, hy_max⟩ := hy_sup
  refine E.mem_supplySet.mpr ⟨hy_Y, fun y' hy' => ?_⟩
  by_contra! hlt
  obtain ⟨t, ht_pos, ht_lt, hcomb_C⟩ := exists_convex_comb_mem_Icc_of_abs_lt (w := y') hy_lt
  have hle := hy_max _ ⟨hY_conv hy' hy_Y ht_pos.le (sub_nonneg.mpr ht_lt.le) (by ring), hcomb_C⟩
  rw [expenditure_add, expenditure_smul_right, expenditure_smul_right] at hle
  nlinarith

/-- Truncation removal for consumer `i`: a truncated utility maximizer strictly inside
`[-B, B]^G` maximizes utility on the full convex consumption set `E.consumptionSet i` under
strict-improvement convex preferences (`III.c`). -/
private lemma mem_demandSet_of_mem_truncatedDemand {I J G : Type*} [Fintype I] [Fintype J]
    [Fintype G] (E : ProductionEconomy I J G) {B : ℝ} {m : (G → ℝ) → ℝ}
    {p : G → ℝ} {y : J → G → ℝ} {x : G → ℝ} {i : I}
    (hX_conv : Convex ℝ (E.consumptionSet i))
    (hu_conv : ∀ ⦃a b : G → ℝ⦄, a ∈ E.consumptionSet i → b ∈ E.consumptionSet i →
      E.utility i b < E.utility i a →
      ∀ ⦃t : ℝ⦄, 0 < t → t < 1 → E.utility i b < E.utility i (t • a + (1 - t) • b))
    (hx_dem : x ∈ truncatedDemand
      (E.consumptionSet i ∩ Icc (fun _ : G => -B) (fun _ : G => B)) m (E.utility i) p)
    (hm_eq : m p = E.income p y i) (hx_lt : ∀ g, |x g| < B) :
    x ∈ E.demandSet p y i := by
  obtain ⟨⟨⟨hx_X, _⟩, hx_exp⟩, hx_max⟩ := hx_dem
  have hx_bud : E.IsBudgetFeasible p y i x := ⟨hx_X, hm_eq ▸ hx_exp⟩
  refine E.mem_demandSet.mpr (Market.mem_demandSetOn.mpr ⟨hx_bud, fun x' hx' => ?_⟩)
  by_contra! hlt
  obtain ⟨t, ht_pos, ht_lt, hcomb_C⟩ := exists_convex_comb_mem_Icc_of_abs_lt (w := x') hx_lt
  exact lt_irrefl _ ((hu_conv hx'.1 hx_X hlt ht_pos ht_lt).trans_le
    (hx_max _ ⟨⟨hX_conv hx'.1 hx_X ht_pos.le (sub_nonneg.mpr ht_lt.le) (by ring), hcomb_C⟩,
      hm_eq ▸ expenditure_convex_comb_le hx'.2 hx_bud.2 ht_pos.le
        (sub_nonneg.mpr ht_lt.le) (by ring)⟩))

private lemma convex_argmaxSet_expenditure {G : Type*} [Fintype G] {K : Set (G → ℝ)}
    (hK_conv : Convex ℝ K) (p : G → ℝ) :
    Convex ℝ (argmaxSet (fun _ => K) expenditure p) :=
  fun _ hy₁ _ hy₂ _ _ ha hb hab => ⟨hK_conv hy₁.1 hy₂.1 ha hb hab, fun z hz => by
    rw [expenditure_add, expenditure_smul_right, expenditure_smul_right,
      ← one_mul (expenditure p z), ← hab, add_mul]
    nlinarith [hy₁.2 z hz, hy₂.2 z hz]⟩

private lemma expenditure_lt_of_forall_lt {G : Type*} [Fintype G] {x ω p : G → ℝ}
    (hp : p ∈ priceSimplex G) (hlt : ∀ g, x g < ω g) : expenditure p x < expenditure p ω := by
  obtain ⟨g₀, hpg₀⟩ := exists_pos_of_mem_priceSimplex hp
  rw [← sub_pos, ← expenditure_sub, expenditure_eq_sum]
  exact Finset.sum_pos' (fun g _ => mul_nonneg (hp.1 g) (sub_nonneg.mpr (hlt g).le))
    ⟨g₀, Finset.mem_univ g₀, mul_pos hpg₀ (sub_pos.mpr (hlt g₀))⟩

private lemma truncatedExcessDemand_convex {I J G : Type*} [Fintype I] [Fintype J]
    (E : ProductionEconomy I J G) {DT : I → (G → ℝ) → Set (G → ℝ)}
    {ST : J → (G → ℝ) → Set (G → ℝ)} (hDT_conv : ∀ i p, Convex ℝ (DT i p))
    (hST_conv : ∀ j p, Convex ℝ (ST j p)) (p : G → ℝ) :
    Convex ℝ (E.truncatedExcessDemand DT ST p) := by
  rintro _ ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, rfl⟩ _ ⟨⟨x₂, y₂⟩, ⟨hx₂, hy₂⟩, rfl⟩ a b ha hb hab
  refine ⟨(a • x₁ + b • x₂, a • y₁ + b • y₂),
    ⟨fun i _ => hDT_conv i p (hx₁ i trivial) (hx₂ i trivial) ha hb hab,
     fun j _ => hST_conv j p (hy₁ j trivial) (hy₂ j trivial) ha hb hab⟩, funext fun g => ?_⟩
  simp only [E.excessDemand_eq, E.totalSupply_eq, totalProduction_eq_sum, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  conv_lhs => rw [← one_mul (E.totalEndowment g), ← hab]
  ring

private lemma truncatedExcessDemand_uhc {I J G : Type*} [Fintype I] [Fintype J] [Fintype G]
    (E : ProductionEconomy I J G) {DT : I → (G → ℝ) → Set (G → ℝ)}
    {ST : J → (G → ℝ) → Set (G → ℝ)}
    (hDT_comp : ∀ i p, IsCompact (DT i p)) (hST_comp : ∀ j p, IsCompact (ST j p))
    (hDT_uhc : ∀ i, UpperHemicontinuousOn (DT i) (priceSimplex G))
    (hST_uhc : ∀ j, UpperHemicontinuousOn (ST j) (priceSimplex G)) :
    UpperHemicontinuousOn (E.truncatedExcessDemand DT ST) (priceSimplex G) :=
  upperHemicontinuousOn_image (upperHemicontinuousOn_prod
    (fun p _ => isCompact_univ_pi fun i => hDT_comp i p)
    (fun p _ => isCompact_univ_pi fun j => hST_comp j p)
    (upperHemicontinuousOn_pi (fun i p _ => hDT_comp i p) hDT_uhc)
    (upperHemicontinuousOn_pi (fun j p _ => hST_comp j p) hST_uhc))
    E.continuous_productionExcessDemand

/-- **Arrow–Debreu First Existence Theorem** ([ArrowDebreu1954]; primary PDF unverified):
every private-ownership production economy `ProductionEconomy I J G` with closed convex production
sets containing `0`, no free production, irreversibility, closed convex consumption sets bounded
below, continuous nonsatiated utilities with strict-improvement convex preferences, and endowments
strictly above some feasible consumption bundle for every consumer admits a competitive equilibrium
`(x, y, p)` with `p ∈ priceSimplex G`. -/
theorem exists_isCompetitiveEquilibrium {I J G : Type*} [Fintype I] [Fintype J] [Fintype G]
    [Nonempty G] (E : ProductionEconomy I J G)
    (hY_closed : ∀ j, IsClosed (E.productionSet j))
    (hY_conv : ∀ j, Convex ℝ (E.productionSet j))
    (hY_zero : ∀ j, (0 : G → ℝ) ∈ E.productionSet j)
    (hY_noFree : ∀ v ∈ E.aggregateProduction, (∀ g, 0 ≤ v g) → v = 0)
    (hY_irrev : ∀ v ∈ E.aggregateProduction, (-v) ∈ E.aggregateProduction → v = 0)
    (hX_closed : ∀ i, IsClosed (E.consumptionSet i))
    (hX_conv : ∀ i, Convex ℝ (E.consumptionSet i))
    (hX_bddBelow : ∀ i, ∃ lb : G → ℝ, ∀ x ∈ E.consumptionSet i, ∀ g, lb g ≤ x g)
    (hu_cont : ∀ i, ContinuousOn (E.utility i) (E.consumptionSet i))
    (hu_nonsat : ∀ i, ∀ x ∈ E.consumptionSet i,
      ∃ x' ∈ E.consumptionSet i, E.utility i x < E.utility i x')
    (hu_conv : ∀ i, ∀ ⦃x y : G → ℝ⦄, x ∈ E.consumptionSet i → y ∈ E.consumptionSet i →
      E.utility i y < E.utility i x →
      ∀ ⦃t : ℝ⦄, 0 < t → t < 1 → E.utility i y < E.utility i (t • x + (1 - t) • y))
    (h_interior : ∀ i, ∃ x₀ ∈ E.consumptionSet i, ∀ g, x₀ g < E.endowment i g) :
    ∃ (x : I → G → ℝ) (y : J → G → ℝ) (p : G → ℝ),
      p ∈ priceSimplex G ∧ E.IsCompetitiveEquilibrium x y p := by
  choose x₀ hx₀_mem hx₀_lt using h_interior
  have hfeas₀ : E.IsFeasibleAllocation x₀ 0 := ⟨hx₀_mem, hY_zero, fun g => by
    simpa [E.totalSupply_eq, E.totalEndowment_eq_sum, totalProduction_eq_sum] using
      Finset.sum_le_sum fun i _ => (hx₀_lt i g).le⟩
  obtain ⟨B, hB_pos, hB⟩ := exists_abs_le_of_isBounded
    ((Bornology.isBounded_iUnion.mpr <| E.isBounded_attainableConsumption hY_closed hY_conv
        hY_zero hY_noFree hY_irrev hX_bddBelow).union
      (Bornology.isBounded_iUnion.mpr <| E.isBounded_attainableProduction hY_closed hY_conv
        hY_zero hY_noFree hY_irrev hX_bddBelow))
  let C : Set (G → ℝ) := Icc (fun _ => -B) (fun _ => B)
  have hmemC {b : G → ℝ} (hb : ∀ g, |b g| < B) : b ∈ C :=
    ⟨fun g => (neg_lt_of_abs_lt (hb g)).le, fun g => (lt_of_abs_lt (hb g)).le⟩
  have hB_X i {b} (hb : b ∈ E.attainableConsumption i) := hB b (.inl (mem_iUnion.mpr ⟨i, hb⟩))
  have hB_Y j {b} (hb : b ∈ E.attainableProduction j) := hB b (.inr (mem_iUnion.mpr ⟨j, hb⟩))
  let XT i := E.consumptionSet i ∩ C
  let YT j := E.productionSet j ∩ C
  have hx₀_XT i : x₀ i ∈ XT i := ⟨hx₀_mem i, hmemC (hB_X i ⟨x₀, 0, hfeas₀, rfl⟩)⟩
  have hXT_comp i : IsCompact (XT i) := isCompact_Icc.inter_left (hX_closed i)
  have hXT_conv i : Convex ℝ (XT i) := (hX_conv i).inter (convex_Icc _ _)
  have hYT_comp j : IsCompact (YT j) := isCompact_Icc.inter_left (hY_closed j)
  have hYT_zero j : (0 : G → ℝ) ∈ YT j := ⟨hY_zero j, hmemC fun _ => by simpa⟩
  let ST j := argmaxSet (fun _ : G → ℝ => YT j) expenditure
  let mT i p := expenditure p (E.endowment i) +
    ∑ j : J, E.share i j * maxValue (fun _ => YT j) expenditure p
  have hmT_cont i : ContinuousOn (mT i) (priceSimplex G) :=
    (continuous_expenditure_left _).continuousOn.add <| continuousOn_finsetSum _ fun j _ =>
      continuousOn_const.mul <| continuousOn_maxValue (fun _ _ => ⟨0, hYT_zero j⟩)
        (fun _ _ => hYT_comp j) .const .const continuous_expenditure.continuousOn
  have hexp j p : ContinuousOn (expenditure p) (YT j) :=
    (continuous_expenditure_right p).continuousOn
  have hx₀_strict i p (hp : p ∈ priceSimplex G) : expenditure p (x₀ i) < mT i p :=
    (expenditure_lt_of_forall_lt hp (hx₀_lt i)).trans_le <| le_add_of_nonneg_right <|
      Finset.sum_nonneg fun j _ => mul_nonneg (E.share_nonneg i j) <| expenditure_zero_right p ▸
        le_maxValue_of_mem (Γ := fun _ => YT j) (hYT_comp j) (hexp j p) (hYT_zero j)
  let DT i := truncatedDemand (XT i) (mT i) (E.utility i)
  have hDT_comp i :=
    truncatedDemand_isCompact Set.inter_subset_left (hXT_comp i) (hu_cont i) (mT i)
  have hST_comp j p : IsCompact (ST j p) := argmaxSet_isCompact (hYT_comp j) (hexp j p)
  have hmT_eq {p} {y : J → G → ℝ} (hy : ∀ j, y j ∈ ST j p) (i : I) : mT i p = E.income p y i := by
    simp [mT, E.income_eq, fun j => (maxValue_eq_of_mem_argmaxSet (hy j)).symm]
  obtain ⟨p, hp_simplex, _, ⟨⟨x, y⟩, ⟨hx_dem, hy_sup⟩, rfl⟩, hclear⟩ :=
    exists_excessDemand_le_zero_of_upperHemicontinuousOn (Z := E.truncatedExcessDemand DT ST)
      (fun p hp => ((univ_pi_nonempty_iff.mpr fun i =>
          truncatedDemand_nonempty Set.inter_subset_left (hXT_comp i) (hu_cont i)
            ⟨x₀ i, hx₀_XT i, (hx₀_strict i p hp).le⟩).prod
        (univ_pi_nonempty_iff.mpr fun j => argmaxSet_nonempty (Γ := fun _ => YT j)
          ⟨0, hYT_zero j⟩ (hYT_comp j) (hexp j p))).image _)
      (fun p _ => ((isCompact_univ_pi (hDT_comp · p)).prod
        (isCompact_univ_pi (hST_comp · p))).image E.continuous_productionExcessDemand)
      (fun p _ => E.truncatedExcessDemand_convex
        (fun i => truncatedDemand_convex Set.inter_subset_left (hXT_conv i)
          (quasiconcaveOn_of_continuousOn_of_convexPref (hX_conv i) (hu_cont i) (hu_conv i)) (mT i))
        (fun j => convex_argmaxSet_expenditure ((hY_conv j).inter (convex_Icc _ _))) p)
      (E.truncatedExcessDemand_uhc hDT_comp hST_comp
        (fun i => truncatedDemand_upperHemicontinuousOn Set.inter_subset_left (hXT_comp i)
          (hXT_conv i) (hu_cont i) (hmT_cont i) (hx₀_XT i) (hx₀_strict i))
        (fun j => upperHemicontinuousOn_argmaxSet (fun _ _ => ⟨0, hYT_zero j⟩)
          (fun _ _ => hYT_comp j) .const .const continuous_expenditure.continuousOn))
      (fun p _ _ ⟨⟨x, y⟩, ⟨hx, hy⟩, hEq⟩ => hEq ▸ E.expenditure_excessDemand_le_zero fun i =>
        (fun ⟨⟨⟨hX, _⟩, hexp⟩, _⟩ => ⟨hX, hmT_eq (hy · trivial) i ▸ hexp⟩) (hx i trivial))
  have hfeas : E.IsFeasibleAllocation x y :=
    ⟨fun i => (fun ⟨⟨⟨h, _⟩, _⟩, _⟩ => h) (hx_dem i trivial),
     fun j => (fun ⟨⟨h, _⟩, _⟩ => h) (hy_sup j trivial),
     fun g => sub_nonpos.mp (E.excessDemand_eq x y g ▸ hclear g)⟩
  exact ⟨x, y, p, hp_simplex, .of_locallyNonsatiated
    (fun i => isLocallyNonsatiatedOn_of_nonsatiated_of_convexPref (hX_conv i) (hu_nonsat i)
      (hu_conv i)) hp_simplex.1
    (fun j => E.mem_supplySet_of_mem_truncatedSupply (hY_conv j) (hy_sup j trivial)
      (hB_Y j ⟨x, y, hfeas, rfl⟩))
    (fun i => E.mem_demandSet_of_mem_truncatedDemand (hX_conv i) (hu_conv i) (hx_dem i trivial)
      (hmT_eq (hy_sup · trivial) i) (hB_X i ⟨x, y, hfeas, rfl⟩)) hclear⟩

end Existence

end ProductionEconomy

end Cslib.GameTheory.Market
