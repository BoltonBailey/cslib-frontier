/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Taxation
public import Mathlib.Analysis.Convex.Basic
import CslibFrontier.Foundations.MeasureTheory.Integral.DyadicThresholds
import CslibFrontier.GameTheory.Mechanism.Bayesian
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The Saks–Yu theorem: weak monotonicity suffices on convex domains

This module proves the sufficiency half of [Nisan2007], Theorem 9.29 (§9.5.2, p. 227), originally
due to Saks and Yu (2005): for a finite outcome space `Ω` and convex valuation domains
`V : ι → Set (Ω → ℝ)`, every weakly monotone social choice function `f : (ι → Ω → ℝ) → Ω`
(`IsWeaklyMonotoneOn f V`) is dominant-strategy implementable (`IsImplementableOn f V`) and hence
cyclically monotone (`IsCyclicallyMonotoneOn f V`). Combined with the necessity half in
`CslibFrontier.GameTheory.Mechanism.Taxation`, this yields the full equivalence
`isImplementableOn_iff_isWeaklyMonotoneOn` on convex domains.

## Proof outline

Fixing an agent `i` and others' reports `b₋ᵢ` in `V`, let `g v = f (Function.update b i v)` on the
convex domain `D = V i`. For any `u, w ∈ D`, weak monotonicity makes the directional integrand
`t ↦ (w - u) (g ((1 - t) • u + t • w))` monotone on `[0, 1]`, hence interval-integrable; define the
segment line integral `L u w = ∫ t in 0..1, (w - u) (g ((1 - t) • u + t • w))`.

1. **Zero triangle circulation (`triCirc_eq_zero`):** on any triangle `conv {u, v, w} ⊆ D`
   (equipping `Ω → ℝ` with the sup-norm via `Fintype.ofFinite Ω`), if the boundary circulation were
   nonzero,
   subdividing into four half-size congruent subtriangles via midpoints (whose interior edges cancel
   by segment reversal) would produce a nested sequence of triangles `Δₙ` with nonzero circulation
   and diameter `2⁻ⁿ → 0`, converging to a limit point `p*`. Because `Ω` is finite, the descending
   images `g '' Δₙ` stabilize at some `N`, forcing `p*` to lie in the closure of every region
   `g⁻¹(a) ∩ Δₙ`. Passing monotonicity to the limit shows that every `p ∈ Δ_N` maximizes
   `q ↦ (p - p*) (g q)` over `Δ_N`. Along each edge of `Δ_N`, one-dimensional incentive
   compatibility (`SingleParameter.IsTruthfulOn.payment_eq`) then evaluates the segment integral as
   the difference of the potential `Ψ(p) = (p - p*) (g p)`, making the circulation around `Δ_N`
   vanish — a contradiction.
2. **Path-independent potential and prices:** zero triangle circulation gives
   `L v₀ w - L v₀ u = L u w`, and monotonicity along `[u, w]` gives `L u w ≥ (w - u) (g u)`. Thus
   `pay v = v (g v) - L v₀ v` is DSIC on `D`, depends only on `g v`, and yields outcome prices via
   `Mechanism.isImplementableOn_iff_exists_prices`.

No running-time or computability claim is made in this module.

## Main results

* `Mechanism.IsWeaklyMonotoneOn.isImplementableOn`: **Saks–Yu theorem** ([Nisan2007], Theorem 9.29,
  sufficiency half, §9.5.2, p. 227): on convex domains over finitely many outcomes, weak
  monotonicity implies DSIC implementability.
* `Mechanism.IsWeaklyMonotoneOn.isCyclicallyMonotoneOn`: on convex domains over finitely many
  outcomes, weak monotonicity implies cyclic monotonicity.
* `Mechanism.isImplementableOn_iff_isWeaklyMonotoneOn`: full characterization of DSIC
  implementability on convex domains over finitely many outcomes ([Nisan2007], Theorem 9.29,
  p. 227).
* `Mechanism.isImplementable_iff_isWeaklyMonotone`: unrestricted-domain specialization.

## References

* [N. Nisan, *Introduction to Mechanism Design (for Computer Scientists)*][Nisan2007]
-/

open MeasureTheory Set Filter Topology

public section

namespace Cslib.GameTheory.Mechanism

/-! ### Segment line integrals and Goursat bisection on `Ω → ℝ` -/

private noncomputable def triDiam {Ω : Type*} [Fintype Ω] (a b c : Ω → ℝ) : ℝ :=
  max (dist a b) (max (dist b c) (dist c a))

private theorem dist_mem_tri_le {Ω : Type*} [Fintype Ω] {a b c p : Ω → ℝ}
    (hp : p ∈ convexHull ℝ ({a, b, c} : Set (Ω → ℝ))) :
    dist p a ≤ triDiam a b c :=
  convexHull_min (by
    rintro x (rfl | rfl | rfl)
    · exact Metric.mem_closedBall_self (dist_nonneg.trans (le_max_left _ _))
    · rw [Metric.mem_closedBall, dist_comm]; exact le_max_left _ _
    · rw [Metric.mem_closedBall]; exact (le_max_right _ _).trans (le_max_right _ _))
    (convex_closedBall a _) hp

private theorem dist_eq_half {Ω : Type*} [Fintype Ω] {x y u v : Ω → ℝ}
    (h : x - y = (2 : ℝ)⁻¹ • (u - v)) : dist x y = dist u v / 2 := by
  rw [dist_eq_norm, h, norm_smul, Real.norm_of_nonneg (by positivity), dist_eq_norm,
    inv_mul_eq_div]

private noncomputable def valSegInt {Ω : Type*} (g : (Ω → ℝ) → Ω) (u w : Ω → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (w - u) (g ((1 - t) • u + t • w))

private noncomputable def triCirc {Ω : Type*} (g : (Ω → ℝ) → Ω) (a b c : Ω → ℝ) : ℝ :=
  valSegInt g a b + valSegInt g b c + valSegInt g c a

private theorem valSegInt_symm {Ω : Type*} (g : (Ω → ℝ) → Ω) (u w : Ω → ℝ) :
    valSegInt g w u = -valSegInt g u w := by
  have hsub : ∀ t : ℝ, (u - w) (g ((1 - t) • w + t • u)) =
      -(w - u) (g ((1 - (1 - t)) • u + (1 - t) • w)) := fun t => by
    rw [show (1 - t) • w + t • u = (1 - (1 - t)) • u + (1 - t) • w by module]
    simp only [Pi.sub_apply]; ring
  simp only [valSegInt, hsub, intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_comp_sub_left (fun s => (w - u) (g ((1 - s) • u + s • w))) 1]
  simp only [sub_self, sub_zero]

private theorem monotoneOn_seg {Ω : Type*} {D : Set (Ω → ℝ)} {g : (Ω → ℝ) → Ω}
    (hD : Convex ℝ D)
    (hwmon : ∀ u ∈ D, ∀ w ∈ D, w (g u) - w (g w) ≤ u (g u) - u (g w))
    {u w : Ω → ℝ} (hu : u ∈ D) (hw : w ∈ D) :
    MonotoneOn (fun t : ℝ => (w - u) (g ((1 - t) • u + t • w))) (Icc (0 : ℝ) 1) := by
  intro s hs t ht hst
  rcases hst.lt_or_eq with hlt | rfl
  · have hm := hwmon _ (hD hu hw (sub_nonneg.2 ht.2) ht.1 (by ring))
      _ (hD hu hw (sub_nonneg.2 hs.2) hs.1 (by ring))
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hm ⊢
    nlinarith
  · exact le_rfl

private theorem valSegInt_ge_left {Ω : Type*} {D : Set (Ω → ℝ)} {g : (Ω → ℝ) → Ω}
    (hD : Convex ℝ D)
    (hwmon : ∀ u ∈ D, ∀ w ∈ D, w (g u) - w (g w) ≤ u (g u) - u (g w))
    {u w : Ω → ℝ} (hu : u ∈ D) (hw : w ∈ D) :
    w (g u) - u (g u) ≤ valSegInt g u w := by
  simpa only [valSegInt, sub_zero, one_mul, one_smul, zero_smul, add_zero, Pi.sub_apply] using
    ((monotoneOn_seg hD hwmon hu hw).intervalIntegral_bounds zero_le_one).1

private theorem valSegInt_mid {Ω : Type*} {D : Set (Ω → ℝ)} {g : (Ω → ℝ) → Ω}
    (hD : Convex ℝ D)
    (hwmon : ∀ u ∈ D, ∀ w ∈ D, w (g u) - w (g w) ≤ u (g u) - u (g w))
    {u w : Ω → ℝ} (hu : u ∈ D) (hw : w ∈ D) :
    valSegInt g u (midpoint ℝ u w) + valSegInt g (midpoint ℝ u w) w = valSegInt g u w := by
  set φ : ℝ → ℝ := fun t => (w - u) (g ((1 - t) • u + t • w))
  have hφ := monotoneOn_seg hD hwmon hu hw
  have hint : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → IntervalIntegrable φ volume a b :=
    fun a b ha hb => (hφ.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hhalf (p q : Ω → ℝ) (c : ℝ)
      (hpt : ∀ t : ℝ, (1 - t) • p + t • q = (1 - (2⁻¹ * t + c)) • u + (2⁻¹ * t + c) • w)
      (hdir : q - p = (2 : ℝ)⁻¹ • (w - u)) :
      valSegInt g p q = ∫ s in c..(2⁻¹ + c), φ s := by
    have heq : ∀ t : ℝ, (q - p) (g ((1 - t) • p + t • q)) = 2⁻¹ * φ (2⁻¹ * t + c) := fun t => by
      rw [hpt, hdir]; rfl
    simp only [valSegInt, heq, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_mul_add φ (by norm_num : (2⁻¹ : ℝ) ≠ 0)]
    simp [smul_eq_mul]
  rw [hhalf u (midpoint ℝ u w) 0 (fun t => by rw [midpoint_eq_smul_add, invOf_eq_inv]; module)
        (by rw [midpoint_eq_smul_add, invOf_eq_inv]; module),
      hhalf (midpoint ℝ u w) w 2⁻¹ (fun t => by rw [midpoint_eq_smul_add, invOf_eq_inv]; module)
        (by rw [midpoint_eq_smul_add, invOf_eq_inv]; module)]
  have h0 : (2⁻¹ : ℝ) + 0 = 2⁻¹ := add_zero _
  have h1 : (2⁻¹ : ℝ) + 2⁻¹ = 1 := by norm_num
  rw [h0, h1, intervalIntegral.integral_add_adjacent_intervals
    (hint 0 2⁻¹ (by norm_num) (by norm_num)) (hint 2⁻¹ 1 (by norm_num) (by norm_num))]
  rfl

private theorem triCirc_subdiv {Ω : Type*} {D : Set (Ω → ℝ)} {g : (Ω → ℝ) → Ω}
    (hD : Convex ℝ D)
    (hwmon : ∀ u ∈ D, ∀ w ∈ D, w (g u) - w (g w) ≤ u (g u) - u (g w))
    {a b c : Ω → ℝ} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) :
    triCirc g a b c =
      triCirc g a (midpoint ℝ a b) (midpoint ℝ c a) +
      triCirc g (midpoint ℝ a b) b (midpoint ℝ b c) +
      triCirc g (midpoint ℝ c a) (midpoint ℝ b c) c +
      triCirc g (midpoint ℝ b c) (midpoint ℝ c a) (midpoint ℝ a b) := by
  simp only [triCirc]
  linarith [valSegInt_mid hD hwmon ha hb, valSegInt_mid hD hwmon hb hc,
    valSegInt_mid hD hwmon hc ha,
    valSegInt_symm g (midpoint ℝ a b) (midpoint ℝ c a),
    valSegInt_symm g (midpoint ℝ b c) (midpoint ℝ a b),
    valSegInt_symm g (midpoint ℝ c a) (midpoint ℝ b c)]

/-- **Zero triangle circulation** for a weakly monotone outcome rule `g : (Ω → ℝ) → Ω` over a
finite outcome space `Ω` and convex domain `D`: the boundary line integral around any triangle in
`D` vanishes by Goursat bisection. -/
private theorem triCirc_eq_zero {Ω : Type*} [Finite Ω] {D : Set (Ω → ℝ)}
    {g : (Ω → ℝ) → Ω} (hD : Convex ℝ D)
    (hwmon : ∀ u ∈ D, ∀ w ∈ D, w (g u) - w (g w) ≤ u (g u) - u (g w))
    {u v w : Ω → ℝ} (hu : u ∈ D) (hv : v ∈ D) (hw : w ∈ D) :
    triCirc g u v w = 0 := by
  classical
  have := Fintype.ofFinite Ω
  by_contra hne
  let Tri := {t : (Ω → ℝ) × (Ω → ℝ) × (Ω → ℝ) //
    convexHull ℝ ({t.1, t.2.1, t.2.2} : Set (Ω → ℝ)) ⊆ D ∧ triCirc g t.1 t.2.1 t.2.2 ≠ 0}
  have hmax : ∀ x y : ℝ, max (x / 2) (y / 2) = max x y / 2 := fun x y => by
    simp only [div_eq_mul_inv, max_mul_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2⁻¹)]
  have hstep : ∀ s : Tri, ∃ s' : Tri,
      convexHull ℝ ({s'.val.1, s'.val.2.1, s'.val.2.2} : Set (Ω → ℝ)) ⊆
        convexHull ℝ ({s.val.1, s.val.2.1, s.val.2.2} : Set (Ω → ℝ)) ∧
      triDiam s'.val.1 s'.val.2.1 s'.val.2.2 = triDiam s.val.1 s.val.2.1 s.val.2.2 / 2 := by
    rintro ⟨⟨a, b, c⟩, hsub, hcirc⟩
    set T := convexHull ℝ ({a, b, c} : Set (Ω → ℝ))
    have ha : a ∈ T := subset_convexHull ℝ _ (by simp)
    have hb : b ∈ T := subset_convexHull ℝ _ (by simp)
    have hc : c ∈ T := subset_convexHull ℝ _ (by simp)
    have hma : midpoint ℝ a b ∈ T := (convex_convexHull ℝ _).midpoint_mem ha hb
    have hmb : midpoint ℝ b c ∈ T := (convex_convexHull ℝ _).midpoint_mem hb hc
    have hmc : midpoint ℝ c a ∈ T := (convex_convexHull ℝ _).midpoint_mem hc ha
    have hgo : ∀ {x y z}, x ∈ T → y ∈ T → z ∈ T → triCirc g x y z ≠ 0 →
        triDiam x y z = triDiam a b c / 2 →
        ∃ s' : Tri, convexHull ℝ ({s'.val.1, s'.val.2.1, s'.val.2.2} : Set (Ω → ℝ)) ⊆ T ∧
          triDiam s'.val.1 s'.val.2.1 s'.val.2.2 = triDiam a b c / 2 :=
      fun {x y z} hx hy hz hne hd =>
      have hmk := convexHull_min (by rintro _ (rfl | rfl | rfl) <;> assumption)
        (convex_convexHull ℝ _)
      ⟨⟨(x, y, z), hmk.trans hsub, hne⟩, hmk, hd⟩
    have hdL (p q : Ω → ℝ) : dist p (midpoint ℝ p q) = dist p q / 2 :=
      dist_eq_half (by rw [midpoint_eq_smul_add, invOf_eq_inv]; module)
    have hdR (p q : Ω → ℝ) : dist (midpoint ℝ p q) q = dist p q / 2 :=
      dist_eq_half (by rw [midpoint_eq_smul_add, invOf_eq_inv]; module)
    have hdM (p q r : Ω → ℝ) : dist (midpoint ℝ p q) (midpoint ℝ r p) = dist q r / 2 :=
      dist_eq_half (by rw [midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv]; module)
    by_cases h1 : triCirc g a (midpoint ℝ a b) (midpoint ℝ c a) ≠ 0
    · exact hgo ha hma hmc h1 (by simp only [triDiam, hdL, hdM, hdR, hmax])
    · by_cases h2 : triCirc g (midpoint ℝ a b) b (midpoint ℝ b c) ≠ 0
      · exact hgo hma hb hmb h2 (by simp only [triDiam, hdR, hdL, hdM, hmax])
      · by_cases h3 : triCirc g (midpoint ℝ c a) (midpoint ℝ b c) c ≠ 0
        · exact hgo hmc hmb hc h3 (by simp only [triDiam, hdM, hdR, hdL, hmax])
        · refine hgo hmb hmc hma (fun h4 => hcirc ?_) ?_
          · have hsum := triCirc_subdiv hD hwmon (hsub ha) (hsub hb) (hsub hc)
            push Not at h1 h2 h3
            dsimp only
            linarith
          · rw [triDiam, dist_comm (midpoint ℝ b c) (midpoint ℝ c a),
              dist_comm (midpoint ℝ c a) (midpoint ℝ a b),
              dist_comm (midpoint ℝ a b) (midpoint ℝ b c), hdM, hdM, hdM, hmax, hmax, triDiam]
  let init : Tri := ⟨(u, v, w), convexHull_min (by rintro _ (rfl | rfl | rfl) <;> assumption) hD,
    hne⟩
  let seq : ℕ → Tri := Nat.rec init fun _ s => (hstep s).choose
  let T : ℕ → Set (Ω → ℝ) := fun n =>
    convexHull ℝ ({(seq n).val.1, (seq n).val.2.1, (seq n).val.2.2} : Set (Ω → ℝ))
  have hstep_sub : ∀ n, T (n + 1) ⊆ T n := fun n => (hstep (seq n)).choose_spec.1
  set D₀ : ℝ := triDiam (seq 0).val.1 (seq 0).val.2.1 (seq 0).val.2.2
  have hdiam : ∀ n,
      triDiam (seq n).val.1 (seq n).val.2.1 (seq n).val.2.2 = D₀ * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [D₀]
    | succ n ih => rw [(hstep (seq n)).choose_spec.2, ih, pow_succ]; ring
  have hsub_le : ∀ {m n}, m ≤ n → T n ⊆ T m := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | step _ ih => exact (hstep_sub _).trans ih
  have hcauchy : CauchySeq fun n => (seq n).val.1 := by
    refine cauchySeq_of_le_geometric (1 / 2) D₀ (by norm_num) fun n => ?_
    rw [dist_comm, ← hdiam n]
    exact dist_mem_tri_le (hstep_sub n (subset_convexHull ℝ _ (by simp)))
  obtain ⟨pStar, hpStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have htend : ∀ (k : ℕ) (q : ℕ → Ω → ℝ), (∀ n, q n ∈ T (n + k)) →
      Tendsto q atTop (nhds pStar) := by
    intro k q hq
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_triangle _ (seq (n + k)).val.1 _).trans
        (add_le_add (hdiam (n + k) ▸ dist_mem_tri_le (hq n)) le_rfl)) ?_
    simpa only [mul_zero, add_zero, Function.comp_def] using
      (((tendsto_const_nhds (x := D₀)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (1 / 2 : ℝ) < 1))).add (tendsto_iff_dist_tendsto_zero.1 hpStar)).comp
        (tendsto_add_atTop_nat k)
  let S : ℕ → Finset Ω := fun n => (g '' T n).toFinset
  obtain ⟨_, ⟨N, rfl⟩, hN_min⟩ :=
    wellFounded_lt.has_min (Set.range fun n => (S n).card) ⟨_, 0, rfl⟩
  have hS_eq : ∀ n, N ≤ n → S n = S N := fun n hn =>
    Finset.eq_of_subset_of_card_le (Set.toFinset_subset_toFinset.2 (Set.image_mono (hsub_le hn)))
      (le_of_not_gt fun hlt => hN_min _ ⟨n, rfl⟩ hlt)
  have hsubgrad : ∀ p ∈ T N, ∀ q ∈ T N, (p - pStar) (g q) ≤ (p - pStar) (g p) := by
    intro p hp q hq
    have hq_mem : ∀ n, g q ∈ g '' T (n + N) := fun n =>
      Set.mem_toFinset.1 (show g q ∈ S (n + N) from
        (hS_eq (n + N) (Nat.le_add_left N n)).symm ▸ Set.mem_toFinset.2 ⟨q, hq, rfl⟩)
    choose r hr_in hr_eq using hq_mem
    have hcont : Tendsto (fun n => (p - r n) (g p) - (p - r n) (g q)) atTop
        (nhds ((p - pStar) (g p) - (p - pStar) (g q))) :=
      ((show Continuous fun x : Ω → ℝ => (p - x) (g p) - (p - x) (g q) by fun_prop).tendsto
        pStar).comp (htend N r hr_in)
    have hlim := ge_of_tendsto (b := 0) hcont <| Eventually.of_forall fun n => by
      have hm := hwmon p ((seq N).property.1 hp) (r n) ((seq (n + N)).property.1 (hr_in n))
      rw [hr_eq n] at hm
      simp only [Pi.sub_apply]
      linarith
    linarith
  have hedge : ∀ p ∈ T N, ∀ q ∈ T N,
      valSegInt g p q = (q - pStar) (g q) - (p - pStar) (g p) := by
    intro p hp q hq
    let X : ℝ → ℝ := fun t => (q - p) (g ((1 - t) • p + t • q))
    let P : ℝ → ℝ := fun t => -(p - pStar) (g ((1 - t) • p + t • q))
    have hT : SingleParameter.IsTruthfulOn X P (Icc 0 1) := fun t ht s hs => by
      have hsub := hsubgrad _ ((convex_convexHull ℝ _) hp hq (sub_nonneg.2 ht.2) ht.1 (by ring))
        _ ((convex_convexHull ℝ _) hp hq (sub_nonneg.2 hs.2) hs.1 (by ring))
      simp only [X, P, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsub ⊢
      linarith
    have hpay := hT.payment_eq (v := 1) ⟨zero_le_one, le_rfl⟩
    simp only [valSegInt, X, P, sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add,
      one_mul, Pi.sub_apply] at hpay ⊢
    linarith
  have haN : (seq N).val.1 ∈ T N := subset_convexHull ℝ _ (by simp)
  have hbN : (seq N).val.2.1 ∈ T N := subset_convexHull ℝ _ (by simp)
  have hcN : (seq N).val.2.2 ∈ T N := subset_convexHull ℝ _ (by simp)
  exact (seq N).property.2 <| by
    rw [triCirc, hedge _ haN _ hbN, hedge _ hbN _ hcN, hedge _ hcN _ haN]
    ring

/-! ### Saks–Yu theorem (Nisan 2007, Theorem 9.29, sufficiency half) -/

variable {ι Ω : Type*}

/-- **Saks–Yu theorem** ([Nisan2007], Theorem 9.29, sufficiency half, §9.5.2, p. 227): for a
finite outcome space `Ω` and convex valuation domains `V : ι → Set (Ω → ℝ)`, every weakly monotone
social choice function `f` on `V` is dominant-strategy implementable on `V`. -/
theorem IsWeaklyMonotoneOn.isImplementableOn [DecidableEq ι] [Finite Ω]
    {f : (ι → Ω → ℝ) → Ω} {V : ι → Set (Ω → ℝ)}
    (hf : IsWeaklyMonotoneOn f V) (hV : ∀ i, Convex ℝ (V i)) :
    IsImplementableOn f V := by
  classical
  rw [isImplementableOn_iff_exists_prices]
  intro i b hb
  by_cases hne : (V i).Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    let g : (Ω → ℝ) → Ω := fun v => f (Function.update b i v)
    have hwmon : ∀ u ∈ V i, ∀ w ∈ V i, w (g u) - w (g w) ≤ u (g u) - u (g w) :=
      fun u hu w hw => hf i b u w hb hu hw
    let pay : (Ω → ℝ) → ℝ := fun v => v (g v) - valSegInt g v₀ v
    have hdsic : ∀ w ∈ V i, ∀ u ∈ V i, w (g u) - pay u ≤ w (g w) - pay w := fun w hw u hu => by
      have htri := triCirc_eq_zero (hV i) hwmon hv₀ hu hw
      dsimp only [triCirc, pay] at htri ⊢
      linarith [valSegInt_symm g v₀ w, valSegInt_ge_left (hV i) hwmon hu hw]
    let p : Ω → ℝ := fun a =>
      if h : ∃ v ∈ V i, g v = a then pay h.choose else 0
    have hp : ∀ v ∈ V i, p (g v) = pay v := fun v hv => by
      have hex : ∃ w ∈ V i, g w = g v := ⟨v, hv, rfl⟩
      obtain ⟨hw, hout⟩ := hex.choose_spec
      simp only [p, hex, ↓reduceDIte]
      linarith [hout ▸ hdsic v hv hex.choose hw, hout ▸ hdsic hex.choose hw v hv]
    refine ⟨p, ?_⟩
    rintro w hw _ ⟨u, hu, rfl⟩
    rw [hp u hu, hp w hw]
    exact hdsic w hw u hu
  · exact ⟨0, fun v hv => absurd ⟨v, hv⟩ hne⟩

/-- **Saks–Yu cyclic-monotonicity corollary** ([Nisan2007], Theorem 9.29, §9.5.2, p. 227): on
convex domains over finitely many outcomes, weak monotonicity (2-cycles) implies cyclic
monotonicity (arbitrary finite cycles). -/
theorem IsWeaklyMonotoneOn.isCyclicallyMonotoneOn [DecidableEq ι] [Finite Ω]
    {f : (ι → Ω → ℝ) → Ω} {V : ι → Set (Ω → ℝ)}
    (hf : IsWeaklyMonotoneOn f V) (hV : ∀ i, Convex ℝ (V i)) :
    IsCyclicallyMonotoneOn f V :=
  isImplementableOn_iff_isCyclicallyMonotoneOn.1 (hf.isImplementableOn hV)

/-- **Theorem 9.29 (characterization of DSIC implementability by WMON on convex domains)**
([Nisan2007], §9.5.2, p. 227): for a finite outcome space `Ω` and convex valuation domains
`V : ι → Set (Ω → ℝ)`, a social choice function `f` is DSIC-implementable on `V` if and only if it
satisfies weak monotonicity (`IsWeaklyMonotoneOn f V`). -/
theorem isImplementableOn_iff_isWeaklyMonotoneOn [DecidableEq ι] [Finite Ω]
    {f : (ι → Ω → ℝ) → Ω} {V : ι → Set (Ω → ℝ)} (hV : ∀ i, Convex ℝ (V i)) :
    IsImplementableOn f V ↔ IsWeaklyMonotoneOn f V :=
  ⟨IsImplementableOn.isWeaklyMonotoneOn, fun hf => hf.isImplementableOn hV⟩

/-- On unrestricted domains `ℝ^Ω` with finitely many outcomes, a social choice function is
DSIC-implementable if and only if it is weakly monotone ([Nisan2007], Theorem 9.29, p. 227). -/
theorem isImplementable_iff_isWeaklyMonotone [DecidableEq ι] [Finite Ω]
    {f : (ι → Ω → ℝ) → Ω} :
    IsImplementable f ↔ IsWeaklyMonotone f := by
  rw [← isImplementableOn_univ_iff, ← isWeaklyMonotoneOn_univ_iff]
  exact isImplementableOn_iff_isWeaklyMonotoneOn fun _ => convex_univ

end Cslib.GameTheory.Mechanism
