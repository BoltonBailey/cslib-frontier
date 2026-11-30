/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Taxation
public import Mathlib.Analysis.Convex.Basic
import CslibFrontier.GameTheory.Mechanism.Bayesian
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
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

1. **Zero triangle circulation (`triCirc_eq_zero`):** pulling `g` back to any two-dimensional
   simplex `conv {u, v, w} ⊆ D` yields a finite-range monotone vector field `h : ℝ × ℝ → ℝ × ℝ` on
   the standard unit triangle `T = {(s, t) | 0 ≤ s, 0 ≤ t, s + t ≤ 1}`. If its boundary
   circulation were nonzero, subdividing into four half-size congruent subtriangles (whose interior
   edges cancel by segment reversal) would produce a nested sequence of triangles `Δₙ` with
   nonzero circulation and diameter `2⁻ⁿ → 0`, converging to a limit point `p*`. Because `h '' T`
   is finite, the descending images `h '' Δₙ` stabilize at some `N`, forcing `p*` to lie in the
   closure of every region `h⁻¹(a) ∩ Δₙ`. Passing monotonicity to the limit shows that every
   `p ∈ Δ_N` maximizes `q ↦ ⟨p - p*, h q⟩` over `Δ_N`. Along each edge of `Δ_N`, one-dimensional
   incentive compatibility (`SingleParameter.IsTruthfulOn.payment_eq`) then evaluates the segment
   integral as the difference of the potential `Ψ(p) = ⟨p - p*, h p⟩`, making the circulation
   around `Δ_N` vanish — a contradiction.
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

/-! ### Planar monotone vector fields and Goursat bisection -/

private def dot2 (p q : ℝ × ℝ) : ℝ := p.1 * q.1 + p.2 * q.2

private def segPt (p q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)

private noncomputable def midPt (p q : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 + q.1) / 2, (p.2 + q.2) / 2)

private def inTri (a b c p : ℝ × ℝ) : Prop :=
  ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 ∧
    p = ((1 - u - v) * a.1 + u * b.1 + v * c.1, (1 - u - v) * a.2 + u * b.2 + v * c.2)

private theorem inTri_left (a b c : ℝ × ℝ) : inTri a b c a :=
  ⟨0, 0, le_rfl, le_rfl, by norm_num, by ext <;> ring⟩

private theorem inTri_mid (a b c : ℝ × ℝ) : inTri a b c b :=
  ⟨1, 0, zero_le_one, le_rfl, by norm_num, by ext <;> ring⟩

private theorem inTri_right (a b c : ℝ × ℝ) : inTri a b c c :=
  ⟨0, 1, le_rfl, zero_le_one, by norm_num, by ext <;> ring⟩

private theorem inTri_segPt {a b c p q : ℝ × ℝ} (hp : inTri a b c p) (hq : inTri a b c q)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : inTri a b c (segPt p q t) := by
  obtain ⟨u₁, v₁, hu₁, hv₁, huv₁, rfl⟩ := hp
  obtain ⟨u₂, v₂, hu₂, hv₂, huv₂, rfl⟩ := hq
  refine ⟨(1 - t) * u₁ + t * u₂, (1 - t) * v₁ + t * v₂,
    by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2], ?_⟩
  ext <;> dsimp only [segPt] <;> ring

private theorem inTri_midPt {a b c p q : ℝ × ℝ} (hp : inTri a b c p) (hq : inTri a b c q) :
    inTri a b c (midPt p q) := by
  have h : midPt p q = segPt p q (1 / 2) := by ext <;> dsimp only [midPt, segPt] <;> ring
  rw [h]
  exact inTri_segPt hp hq ⟨by norm_num, by norm_num⟩

private theorem inTri_mono {a b c a' b' c' p : ℝ × ℝ}
    (ha : inTri a b c a') (hb : inTri a b c b') (hc : inTri a b c c')
    (hp : inTri a' b' c' p) : inTri a b c p := by
  obtain ⟨ua, va, hua, hva, huva, rfl⟩ := ha
  obtain ⟨ub, vb, hub, hvb, huvb, rfl⟩ := hb
  obtain ⟨uc, vc, huc, hvc, huvc, rfl⟩ := hc
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hp
  have hw : 0 ≤ 1 - u - v := by linarith
  refine ⟨(1 - u - v) * ua + u * ub + v * uc, (1 - u - v) * va + u * vb + v * vc,
    by nlinarith, by nlinarith, by nlinarith, ?_⟩
  ext <;> dsimp only <;> ring

private noncomputable def triDiam (a b c : ℝ × ℝ) : ℝ :=
  max (dist a b) (max (dist b c) (dist c a))

private theorem triDiam_nonneg (a b c : ℝ × ℝ) : 0 ≤ triDiam a b c :=
  dist_nonneg.trans (le_max_left _ _)

private theorem dist_inTri_left_le {a b c p : ℝ × ℝ} (hp : inTri a b c p) :
    dist p a ≤ triDiam a b c := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hp
  have hba : dist b a ≤ triDiam a b c := by rw [dist_comm]; exact le_max_left _ _
  have hca : dist c a ≤ triDiam a b c := (le_max_right _ _).trans (le_max_right _ _)
  have hcoord : ∀ {xa xb xc : ℝ}, |xb - xa| ≤ triDiam a b c → |xc - xa| ≤ triDiam a b c →
      dist ((1 - u - v) * xa + u * xb + v * xc) xa ≤ triDiam a b c := fun {xa xb xc} hxb hxc => by
    have hdiff : (1 - u - v) * xa + u * xb + v * xc - xa =
        u * (xb - xa) + v * (xc - xa) := by ring
    rw [Real.dist_eq, hdiff]
    calc |u * (xb - xa) + v * (xc - xa)|
        ≤ |u * (xb - xa)| + |v * (xc - xa)| := abs_add_le _ _
      _ = u * |xb - xa| + v * |xc - xa| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
      _ ≤ (u + v) * triDiam a b c := by nlinarith
      _ ≤ triDiam a b c := by nlinarith [triDiam_nonneg a b c]
  rw [Prod.dist_eq, max_le_iff]
  exact ⟨hcoord
      ((by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _ : |b.1 - a.1| ≤ dist b a).trans
        hba)
      ((by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _ : |c.1 - a.1| ≤ dist c a).trans
        hca),
    hcoord
      ((by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _ : |b.2 - a.2| ≤ dist b a).trans
        hba)
      ((by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _ : |c.2 - a.2| ≤ dist c a).trans
        hca)⟩

private theorem max_div_two (x y : ℝ) : max (x / 2) (y / 2) = max x y / 2 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
  · rw [max_eq_left h, max_eq_left (by linarith)]

private theorem dist_half_eq {x y u v : ℝ × ℝ}
    (h1 : x.1 - y.1 = (u.1 - v.1) / 2) (h2 : x.2 - y.2 = (u.2 - v.2) / 2) :
    dist x y = dist u v / 2 := by
  simp only [Prod.dist_eq, Real.dist_eq, h1, h2, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), max_div_two]

private theorem dist_midPt_left (p q : ℝ × ℝ) : dist p (midPt p q) = dist p q / 2 :=
  dist_half_eq (by dsimp [midPt]; ring) (by dsimp [midPt]; ring)

private theorem dist_midPt_right (p q : ℝ × ℝ) : dist (midPt p q) q = dist p q / 2 :=
  dist_half_eq (by dsimp [midPt]; ring) (by dsimp [midPt]; ring)

private theorem dist_midPt_midPt (p q r : ℝ × ℝ) :
    dist (midPt p q) (midPt r p) = dist q r / 2 :=
  dist_half_eq (by dsimp [midPt]; ring) (by dsimp [midPt]; ring)

private theorem triDiam_sub_eq (a b c : ℝ × ℝ) :
    triDiam a (midPt a b) (midPt c a) = triDiam a b c / 2 ∧
    triDiam (midPt a b) b (midPt b c) = triDiam a b c / 2 ∧
    triDiam (midPt c a) (midPt b c) c = triDiam a b c / 2 ∧
    triDiam (midPt b c) (midPt c a) (midPt a b) = triDiam a b c / 2 := by
  have h1 := dist_midPt_left a b
  have h2 := dist_midPt_midPt a b c
  have h3 := dist_midPt_right c a
  have h4 := dist_midPt_right a b
  have h5 := dist_midPt_left b c
  have h6 := dist_midPt_midPt b c a
  have h7 := dist_midPt_midPt c a b
  have h8 := dist_midPt_right b c
  have h9 := dist_midPt_left c a
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [triDiam, h1, h2, h3, max_div_two]
  · simp only [triDiam, h4, h5, h6, max_div_two]
  · simp only [triDiam, h7, h8, h9, max_div_two]
  · simp only [triDiam, dist_comm (midPt b c) (midPt c a), dist_comm (midPt c a) (midPt a b),
      dist_comm (midPt a b) (midPt b c), h7, h2, h6, max_div_two]

private noncomputable def segInt (h : ℝ × ℝ → ℝ × ℝ) (p q : ℝ × ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, dot2 (q.1 - p.1, q.2 - p.2) (h (segPt p q t))

private noncomputable def triCirc (h : ℝ × ℝ → ℝ × ℝ) (a b c : ℝ × ℝ) : ℝ :=
  segInt h a b + segInt h b c + segInt h c a

private theorem segInt_symm (h : ℝ × ℝ → ℝ × ℝ) (p q : ℝ × ℝ) :
    segInt h q p = -segInt h p q := by
  have hsub : ∀ t : ℝ, dot2 (p.1 - q.1, p.2 - q.2) (h (segPt q p t)) =
      -dot2 (q.1 - p.1, q.2 - p.2) (h (segPt p q (1 - t))) := fun t => by
    have hpt : segPt q p t = segPt p q (1 - t) := by ext <;> dsimp only [segPt] <;> ring
    rw [hpt]; dsimp only [dot2]; ring
  simp only [segInt, hsub, intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_comp_sub_left
    (fun s => dot2 (q.1 - p.1, q.2 - p.2) (h (segPt p q s))) 1]
  simp only [sub_self, sub_zero]

private theorem monotoneOn_seg_integrand {T : Set (ℝ × ℝ)} {h : ℝ × ℝ → ℝ × ℝ}
    (hmono : ∀ p ∈ T, ∀ q ∈ T,
      0 ≤ dot2 (p.1 - q.1, p.2 - q.2) ((h p).1 - (h q).1, (h p).2 - (h q).2))
    {p q : ℝ × ℝ} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, segPt p q t ∈ T) :
    MonotoneOn (fun t => dot2 (q.1 - p.1, q.2 - p.2) (h (segPt p q t))) (Icc (0 : ℝ) 1) := by
  intro s hs t ht hst
  rcases hst.lt_or_eq with hlt | rfl
  · have hm := hmono _ (hseg t ht) _ (hseg s hs)
    have hdiff1 : (segPt p q t).1 - (segPt p q s).1 = (t - s) * (q.1 - p.1) := by
      dsimp only [segPt]; ring
    have hdiff2 : (segPt p q t).2 - (segPt p q s).2 = (t - s) * (q.2 - p.2) := by
      dsimp only [segPt]; ring
    have hfac : dot2 ((segPt p q t).1 - (segPt p q s).1, (segPt p q t).2 - (segPt p q s).2)
        ((h (segPt p q t)).1 - (h (segPt p q s)).1, (h (segPt p q t)).2 - (h (segPt p q s)).2) =
        (t - s) * (dot2 (q.1 - p.1, q.2 - p.2) (h (segPt p q t)) -
          dot2 (q.1 - p.1, q.2 - p.2) (h (segPt p q s))) := by
      rw [hdiff1, hdiff2]; dsimp only [dot2]; ring
    rw [hfac] at hm
    nlinarith
  · exact le_rfl

private theorem segInt_mid {T : Set (ℝ × ℝ)} {h : ℝ × ℝ → ℝ × ℝ}
    (hmono : ∀ p ∈ T, ∀ q ∈ T,
      0 ≤ dot2 (p.1 - q.1, p.2 - q.2) ((h p).1 - (h q).1, (h p).2 - (h q).2))
    {p q : ℝ × ℝ} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, segPt p q t ∈ T) :
    segInt h p (midPt p q) + segInt h (midPt p q) q = segInt h p q := by
  set φ : ℝ → ℝ := fun t => dot2 (q.1 - p.1, q.2 - p.2) (h (segPt p q t))
  have hφ : MonotoneOn φ (Icc (0 : ℝ) 1) := monotoneOn_seg_integrand hmono hseg
  have hint1 : IntervalIntegrable φ volume 0 (1 / 2) :=
    (hφ.mono fun t ht => by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
      exact ⟨ht.1, ht.2.trans (by norm_num)⟩).intervalIntegrable
  have hint2 : IntervalIntegrable φ volume (1 / 2) 1 :=
    (hφ.mono fun t ht => by
      rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
      exact ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1, ht.2⟩).intervalIntegrable
  have hleft : segInt h p (midPt p q) = ∫ s in (0 : ℝ)..(1 / 2), φ s := by
    have heq : ∀ t : ℝ, dot2 ((midPt p q).1 - p.1, (midPt p q).2 - p.2)
        (h (segPt p (midPt p q) t)) = (1 / 2 : ℝ) * φ ((1 / 2 : ℝ) * t) := fun t => by
      have hpt : segPt p (midPt p q) t = segPt p q ((1 / 2 : ℝ) * t) := by
        ext <;> dsimp only [segPt, midPt] <;> ring
      rw [hpt]; dsimp only [φ, dot2, midPt]; ring
    simp only [segInt, heq, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_mul_left φ (a := (0 : ℝ)) (b := 1) (c := (1 / 2 : ℝ))
      (by norm_num)]
    simp only [smul_eq_mul, mul_zero, mul_one, ← mul_assoc]
    norm_num
  have hright : segInt h (midPt p q) q = ∫ s in (1 / 2 : ℝ)..1, φ s := by
    have heq : ∀ t : ℝ, dot2 (q.1 - (midPt p q).1, q.2 - (midPt p q).2)
        (h (segPt (midPt p q) q t)) = (1 / 2 : ℝ) * φ ((1 / 2 : ℝ) * t + 1 / 2) := fun t => by
      have hpt : segPt (midPt p q) q t = segPt p q ((1 / 2 : ℝ) * t + 1 / 2) := by
        ext <;> dsimp only [segPt, midPt] <;> ring
      rw [hpt]; dsimp only [φ, dot2, midPt]; ring
    simp only [segInt, heq, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_mul_add φ (a := (0 : ℝ)) (b := 1) (c := (1 / 2 : ℝ))
      (d := (1 / 2 : ℝ)) (by norm_num)]
    have h0 : (1 / 2 : ℝ) * 0 + 1 / 2 = 1 / 2 := by norm_num
    have h1 : (1 / 2 : ℝ) * 1 + 1 / 2 = 1 := by norm_num
    rw [h0, h1, smul_eq_mul, ← mul_assoc]
    norm_num
  rw [hleft, hright, intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  rfl

private theorem triCirc_subdiv {T : Set (ℝ × ℝ)} {h : ℝ × ℝ → ℝ × ℝ}
    (hmono : ∀ p ∈ T, ∀ q ∈ T,
      0 ≤ dot2 (p.1 - q.1, p.2 - q.2) ((h p).1 - (h q).1, (h p).2 - (h q).2))
    {a b c : ℝ × ℝ} (hsub : ∀ p, inTri a b c p → p ∈ T) :
    triCirc h a b c =
      triCirc h a (midPt a b) (midPt c a) +
      triCirc h (midPt a b) b (midPt b c) +
      triCirc h (midPt c a) (midPt b c) c +
      triCirc h (midPt b c) (midPt c a) (midPt a b) := by
  have hab := segInt_mid hmono (p := a) (q := b) fun t ht =>
    hsub _ (inTri_segPt (inTri_left a b c) (inTri_mid a b c) ht)
  have hbc := segInt_mid hmono (p := b) (q := c) fun t ht =>
    hsub _ (inTri_segPt (inTri_mid a b c) (inTri_right a b c) ht)
  have hca := segInt_mid hmono (p := c) (q := a) fun t ht =>
    hsub _ (inTri_segPt (inTri_right a b c) (inTri_left a b c) ht)
  have h1 := segInt_symm h (midPt a b) (midPt c a)
  have h2 := segInt_symm h (midPt b c) (midPt a b)
  have h3 := segInt_symm h (midPt c a) (midPt b c)
  simp only [triCirc]
  linarith

private structure BisectTri (h : ℝ × ℝ → ℝ × ℝ) where
  a : ℝ × ℝ
  b : ℝ × ℝ
  c : ℝ × ℝ
  sub : ∀ p, inTri a b c p → inTri (0, 0) (1, 0) (0, 1) p
  circ_ne : triCirc h a b c ≠ 0

private noncomputable def bisectStep {h : ℝ × ℝ → ℝ × ℝ}
    (hmono : ∀ p, inTri (0, 0) (1, 0) (0, 1) p → ∀ q, inTri (0, 0) (1, 0) (0, 1) q →
      0 ≤ dot2 (p.1 - q.1, p.2 - q.2) ((h p).1 - (h q).1, (h p).2 - (h q).2))
    (s : BisectTri h) : BisectTri h := by
  classical
  have hma : inTri s.a s.b s.c (midPt s.a s.b) :=
    inTri_midPt (inTri_left s.a s.b s.c) (inTri_mid s.a s.b s.c)
  have hmb : inTri s.a s.b s.c (midPt s.b s.c) :=
    inTri_midPt (inTri_mid s.a s.b s.c) (inTri_right s.a s.b s.c)
  have hmc : inTri s.a s.b s.c (midPt s.c s.a) :=
    inTri_midPt (inTri_right s.a s.b s.c) (inTri_left s.a s.b s.c)
  exact
    if h1 : triCirc h s.a (midPt s.a s.b) (midPt s.c s.a) ≠ 0 then
      ⟨s.a, midPt s.a s.b, midPt s.c s.a,
        fun p hp => s.sub p (inTri_mono (inTri_left _ _ _) hma hmc hp), h1⟩
    else if h2 : triCirc h (midPt s.a s.b) s.b (midPt s.b s.c) ≠ 0 then
      ⟨midPt s.a s.b, s.b, midPt s.b s.c,
        fun p hp => s.sub p (inTri_mono hma (inTri_mid _ _ _) hmb hp), h2⟩
    else if h3 : triCirc h (midPt s.c s.a) (midPt s.b s.c) s.c ≠ 0 then
      ⟨midPt s.c s.a, midPt s.b s.c, s.c,
        fun p hp => s.sub p (inTri_mono hmc hmb (inTri_right _ _ _) hp), h3⟩
    else
      ⟨midPt s.b s.c, midPt s.c s.a, midPt s.a s.b,
        fun p hp => s.sub p (inTri_mono hmb hmc hma hp), fun h4 => by
          have hsum := triCirc_subdiv (T := {p | inTri (0, 0) (1, 0) (0, 1) p})
            (fun p hp q hq => hmono p hp q hq) s.sub
          push Not at h1 h2 h3
          exact s.circ_ne (by linarith)⟩

private theorem bisectStep_inTri {h : ℝ × ℝ → ℝ × ℝ}
    (hmono : ∀ p, inTri (0, 0) (1, 0) (0, 1) p → ∀ q, inTri (0, 0) (1, 0) (0, 1) q →
      0 ≤ dot2 (p.1 - q.1, p.2 - q.2) ((h p).1 - (h q).1, (h p).2 - (h q).2))
    (s : BisectTri h) {p : ℝ × ℝ}
    (hp : inTri (bisectStep hmono s).a (bisectStep hmono s).b (bisectStep hmono s).c p) :
    inTri s.a s.b s.c p := by
  have hma : inTri s.a s.b s.c (midPt s.a s.b) :=
    inTri_midPt (inTri_left s.a s.b s.c) (inTri_mid s.a s.b s.c)
  have hmb : inTri s.a s.b s.c (midPt s.b s.c) :=
    inTri_midPt (inTri_mid s.a s.b s.c) (inTri_right s.a s.b s.c)
  have hmc : inTri s.a s.b s.c (midPt s.c s.a) :=
    inTri_midPt (inTri_right s.a s.b s.c) (inTri_left s.a s.b s.c)
  unfold bisectStep at hp
  split_ifs at hp
  · exact inTri_mono (inTri_left _ _ _) hma hmc hp
  · exact inTri_mono hma (inTri_mid _ _ _) hmb hp
  · exact inTri_mono hmc hmb (inTri_right _ _ _) hp
  · exact inTri_mono hmb hmc hma hp

private theorem bisectStep_diam {h : ℝ × ℝ → ℝ × ℝ}
    (hmono : ∀ p, inTri (0, 0) (1, 0) (0, 1) p → ∀ q, inTri (0, 0) (1, 0) (0, 1) q →
      0 ≤ dot2 (p.1 - q.1, p.2 - q.2) ((h p).1 - (h q).1, (h p).2 - (h q).2))
    (s : BisectTri h) :
    triDiam (bisectStep hmono s).a (bisectStep hmono s).b (bisectStep hmono s).c =
      triDiam s.a s.b s.c / 2 := by
  obtain ⟨hd1, hd2, hd3, hd4⟩ := triDiam_sub_eq s.a s.b s.c
  unfold bisectStep
  split_ifs
  · exact hd1
  · exact hd2
  · exact hd3
  · exact hd4

/-- **Zero circulation for finite-range planar monotone vector fields**: if `h : ℝ × ℝ → ℝ × ℝ` has
finite image and is monotone on the unit triangle `T = inTri (0, 0) (1, 0) (0, 1)`, then its
boundary line integral `triCirc h (0, 0) (1, 0) (0, 1)` vanishes. -/
private theorem triCirc_eq_zero {h : ℝ × ℝ → ℝ × ℝ}
    (hmono : ∀ p, inTri (0, 0) (1, 0) (0, 1) p → ∀ q, inTri (0, 0) (1, 0) (0, 1) q →
      0 ≤ dot2 (p.1 - q.1, p.2 - q.2) ((h p).1 - (h q).1, (h p).2 - (h q).2))
    (hfin : (h '' {p | inTri (0, 0) (1, 0) (0, 1) p}).Finite) :
    triCirc h (0, 0) (1, 0) (0, 1) = 0 := by
  by_contra hne
  let seq : ℕ → BisectTri h :=
    Nat.rec ⟨(0, 0), (1, 0), (0, 1), fun _ hp => hp, hne⟩ fun _ s => bisectStep hmono s
  set D₀ : ℝ := triDiam (seq 0).a (seq 0).b (seq 0).c
  have hdiam : ∀ n, triDiam (seq n).a (seq n).b (seq n).c = D₀ * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [D₀]
    | succ n ih => rw [bisectStep_diam hmono (seq n), ih, pow_succ]; ring
  have hsub_le : ∀ {m n}, m ≤ n → ∀ p,
      inTri (seq n).a (seq n).b (seq n).c p → inTri (seq m).a (seq m).b (seq m).c p := by
    intro m n hmn
    induction hmn with
    | refl => exact fun _ hp => hp
    | step _ ih => exact fun p hp => ih p (bisectStep_inTri hmono (seq _) hp)
  have hcauchy : CauchySeq fun n => (seq n).a := by
    refine cauchySeq_of_le_geometric (1 / 2) D₀ (by norm_num) fun n => ?_
    rw [dist_comm, ← hdiam n]
    exact dist_inTri_left_le (bisectStep_inTri hmono (seq n) (inTri_left _ _ _))
  obtain ⟨pStar, hpStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have htend_inTri : ∀ q : ℕ → ℝ × ℝ,
      (∀ n, inTri (seq n).a (seq n).b (seq n).c (q n)) →
      Tendsto q atTop (nhds pStar) := by
    intro q hq
    rw [Metric.tendsto_atTop] at hpStar ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hpStar (ε / 2) (by linarith)
    have hpow : Tendsto (fun n : ℕ => D₀ * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul D₀
    rw [Metric.tendsto_atTop] at hpow
    obtain ⟨N₂, hN₂⟩ := hpow (ε / 2) (by linarith)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 : dist (q n) (seq n).a ≤ D₀ * (1 / 2 : ℝ) ^ n :=
      hdiam n ▸ dist_inTri_left_le (hq n)
    have h2 : D₀ * (1 / 2 : ℝ) ^ n < ε / 2 := by
      have := hN₂ n (le_trans (le_max_right _ _) hn)
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (triDiam_nonneg _ _ _) (by positivity))] at this
      exact this
    have h3 : dist (seq n).a pStar < ε / 2 := hN₁ n (le_trans (le_max_left _ _) hn)
    exact (dist_triangle (q n) (seq n).a pStar).trans_lt (by linarith)
  let S : ℕ → Set (ℝ × ℝ) := fun n => h '' {p | inTri (seq n).a (seq n).b (seq n).c p}
  have hS_fin : ∀ n, (S n).Finite := fun n =>
    hfin.subset (Set.image_mono fun p hp => (seq n).sub p hp)
  have hS_anti : ∀ {m n}, m ≤ n → S n ⊆ S m := fun hmn =>
    Set.image_mono fun p hp => hsub_le hmn p hp
  have hmin_exists : ∃ N, ∀ n, (hS_fin N).toFinset.card ≤ (hS_fin n).toFinset.card := by
    have hne_cards : (Set.range fun n => (hS_fin n).toFinset.card).Nonempty := ⟨_, 0, rfl⟩
    obtain ⟨N, hN⟩ := Nat.sInf_mem hne_cards
    dsimp only at hN
    refine ⟨N, fun n => ?_⟩
    rw [hN]
    exact Nat.sInf_le ⟨n, rfl⟩
  obtain ⟨N, hN_min⟩ := hmin_exists
  have hS_eq : ∀ n, N ≤ n → S n = S N := fun n hn => by
    have hsub : (hS_fin n).toFinset ⊆ (hS_fin N).toFinset := by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx ⊢
      exact hS_anti hn hx
    have hcard : (hS_fin n).toFinset.card = (hS_fin N).toFinset.card :=
      le_antisymm (Finset.card_le_card hsub) (hN_min n)
    have hfeq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    ext x
    rw [← Set.Finite.mem_toFinset (hS_fin n), hfeq, Set.Finite.mem_toFinset (hS_fin N)]
  set aN := (seq N).a
  set bN := (seq N).b
  set cN := (seq N).c
  have hsubgrad : ∀ p, inTri aN bN cN p → ∀ q, inTri aN bN cN q →
      dot2 (p.1 - pStar.1, p.2 - pStar.2) (h q) ≤
        dot2 (p.1 - pStar.1, p.2 - pStar.2) (h p) := by
    intro p hp q hq
    have hq_mem : ∀ n, h q ∈ S (N + n) := fun n => by
      rw [hS_eq (N + n) (Nat.le_add_right N n)]
      exact ⟨q, hq, rfl⟩
    choose r hr_in hr_eq using fun n => hq_mem n
    have hr_tend : Tendsto r atTop (nhds pStar) := by
      let rFull : ℕ → ℝ × ℝ := fun k => if hk : N ≤ k then r (k - N) else (seq k).a
      have hrFull_in : ∀ k, inTri (seq k).a (seq k).b (seq k).c (rFull k) := fun k => by
        dsimp only [rFull]
        split_ifs with hk
        · have hm : inTri (seq (N + (k - N))).a (seq (N + (k - N))).b
              (seq (N + (k - N))).c (r (k - N)) := hr_in (k - N)
          simpa only [Nat.add_sub_cancel' hk] using hm
        · exact inTri_left _ _ _
      have ht := (htend_inTri rFull hrFull_in).comp (tendsto_add_atTop_nat N)
      refine ht.congr fun n => ?_
      dsimp only [Function.comp_apply, rFull]
      rw [dite_eq_left (Nat.le_add_left N n), Nat.add_sub_cancel]
    have hineq : ∀ n, 0 ≤ dot2 (p.1 - (r n).1, p.2 - (r n).2)
        ((h p).1 - (h q).1, (h p).2 - (h q).2) := fun n => by
      rw [← hr_eq n]
      exact hmono p ((seq N).sub p hp) (r n) ((seq (N + n)).sub (r n) (hr_in n))
    have hcont : Tendsto (fun n => dot2 (p.1 - (r n).1, p.2 - (r n).2)
        ((h p).1 - (h q).1, (h p).2 - (h q).2)) atTop
        (nhds (dot2 (p.1 - pStar.1, p.2 - pStar.2) ((h p).1 - (h q).1, (h p).2 - (h q).2))) := by
      have h1 : Tendsto (fun n => (r n).1) atTop (nhds pStar.1) :=
        continuous_fst.continuousAt.tendsto.comp hr_tend
      have h2 : Tendsto (fun n => (r n).2) atTop (nhds pStar.2) :=
        continuous_snd.continuousAt.tendsto.comp hr_tend
      exact ((tendsto_const_nhds.sub h1).mul tendsto_const_nhds).add
        ((tendsto_const_nhds.sub h2).mul tendsto_const_nhds)
    have hlim := ge_of_tendsto hcont (Eventually.of_forall hineq)
    dsimp only [dot2] at hlim ⊢
    linarith
  have hedge : ∀ p, inTri aN bN cN p → ∀ q, inTri aN bN cN q →
      segInt h p q =
        dot2 (q.1 - pStar.1, q.2 - pStar.2) (h q) -
          dot2 (p.1 - pStar.1, p.2 - pStar.2) (h p) := by
    intro p hp q hq
    let X : ℝ → ℝ := fun t => dot2 (q.1 - p.1, q.2 - p.2) (h (segPt p q t))
    let P : ℝ → ℝ := fun t => -dot2 (p.1 - pStar.1, p.2 - pStar.2) (h (segPt p q t))
    have hT : SingleParameter.IsTruthfulOn X P (Icc 0 1) := fun t ht s hs => by
      have hsub := hsubgrad _ (inTri_segPt hp hq ht) _ (inTri_segPt hp hq hs)
      have hL : t * X s - P s =
          dot2 ((segPt p q t).1 - pStar.1, (segPt p q t).2 - pStar.2) (h (segPt p q s)) := by
        dsimp only [X, P, dot2, segPt]; ring
      have hR : t * X t - P t =
          dot2 ((segPt p q t).1 - pStar.1, (segPt p q t).2 - pStar.2) (h (segPt p q t)) := by
        dsimp only [X, P, dot2, segPt]; ring
      linarith
    have hpay := hT.payment_eq (v := 1) ⟨zero_le_one, le_rfl⟩
    have h0 : segPt p q 0 = p := by ext <;> dsimp only [segPt] <;> ring
    have h1 : segPt p q 1 = q := by ext <;> dsimp only [segPt] <;> ring
    have hXP1 : 1 * X 1 - P 1 = dot2 (q.1 - pStar.1, q.2 - pStar.2) (h q) := by
      dsimp only [X, P]; rw [h1]; dsimp only [dot2]; ring
    have hP0 : -P 0 = dot2 (p.1 - pStar.1, p.2 - pStar.2) (h p) := by
      dsimp only [P]; rw [h0]; ring
    change ∫ t in (0 : ℝ)..1, X t = _
    linarith
  have hzero : triCirc h aN bN cN = 0 := by
    simp only [triCirc,
      hedge aN (inTri_left aN bN cN) bN (inTri_mid aN bN cN),
      hedge bN (inTri_mid aN bN cN) cN (inTri_right aN bN cN),
      hedge cN (inTri_right aN bN cN) aN (inTri_left aN bN cN)]
    ring
  exact (seq N).circ_ne hzero

/-! ### Saks–Yu theorem (Nisan 2007, Theorem 9.29, sufficiency half) -/

private noncomputable def valSegInt {Ω : Type*} (g : (Ω → ℝ) → Ω) (u w : Ω → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (w (g ((1 - t) • u + t • w)) - u (g ((1 - t) • u + t • w)))

private theorem valSegInt_symm {Ω : Type*} (g : (Ω → ℝ) → Ω) (u w : Ω → ℝ) :
    valSegInt g w u = -valSegInt g u w := by
  have hsub : ∀ t : ℝ,
      w (g ((1 - t) • w + t • u)) - u (g ((1 - t) • w + t • u)) =
        w (g ((1 - (1 - t)) • u + (1 - t) • w)) - u (g ((1 - (1 - t)) • u + (1 - t) • w)) := by
    intro t
    have hpt : (1 - t) • w + t • u = (1 - (1 - t)) • u + (1 - t) • w := by
      ext ω; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hpt]
  have hneg : ∀ t : ℝ,
      u (g ((1 - t) • w + t • u)) - w (g ((1 - t) • w + t • u)) =
        -(w (g ((1 - (1 - t)) • u + (1 - t) • w)) - u (g ((1 - (1 - t)) • u + (1 - t) • w))) :=
    fun t => by linarith [hsub t]
  simp only [valSegInt, hneg, intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_comp_sub_left
    (fun s => w (g ((1 - s) • u + s • w)) - u (g ((1 - s) • u + s • w))) 1]
  simp only [sub_self, sub_zero]

private theorem valSegInt_ge_left {Ω : Type*} {D : Set (Ω → ℝ)} {g : (Ω → ℝ) → Ω}
    (hD : Convex ℝ D)
    (hwmon : ∀ u ∈ D, ∀ w ∈ D, w (g u) - w (g w) ≤ u (g u) - u (g w))
    {u w : Ω → ℝ} (hu : u ∈ D) (hw : w ∈ D) :
    w (g u) - u (g u) ≤ valSegInt g u w := by
  let φ : ℝ → ℝ := fun t => w (g ((1 - t) • u + t • w)) - u (g ((1 - t) • u + t • w))
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u + t • w ∈ D := fun t ht =>
    hD hu hw (sub_nonneg.2 ht.2) ht.1 (by ring)
  have hmono : MonotoneOn φ (Icc (0 : ℝ) 1) := by
    intro s hs t ht hst
    rcases hst.lt_or_eq with hlt | rfl
    · have hm := hwmon _ (hmem t ht) _ (hmem s hs)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm
      dsimp only [φ]
      nlinarith
    · exact le_rfl
  have h0 : φ 0 = w (g u) - u (g u) := by
    simp only [φ, sub_zero, one_smul, zero_smul, add_zero]
  have hint : IntervalIntegrable φ volume 0 1 := by
    have hmono' : MonotoneOn φ (uIcc (0 : ℝ) 1) := by rwa [uIcc_of_le zero_le_one]
    exact hmono'.intervalIntegrable
  have hle := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (c := φ 0)) hint fun t ht => hmono ⟨le_rfl, zero_le_one⟩ ht ht.1
  simpa only [valSegInt, φ, intervalIntegral.integral_const, sub_zero, one_smul, h0] using hle

private theorem valSegInt_tri_eq_zero {Ω : Type*} [Finite Ω] {D : Set (Ω → ℝ)}
    {g : (Ω → ℝ) → Ω} (hD : Convex ℝ D)
    (hwmon : ∀ u ∈ D, ∀ w ∈ D, w (g u) - w (g w) ≤ u (g u) - u (g w))
    {u v w : Ω → ℝ} (hu : u ∈ D) (hv : v ∈ D) (hw : w ∈ D) :
    valSegInt g u v + valSegInt g v w + valSegInt g w u = 0 := by
  let z : ℝ × ℝ → Ω → ℝ := fun p ω => (1 - p.1 - p.2) * u ω + p.1 * v ω + p.2 * w ω
  have hz_mem : ∀ p, inTri (0, 0) (1, 0) (0, 1) p → z p ∈ D := by
    rintro p ⟨s, t, hs, ht, hst, rfl⟩
    have hp1 : (1 - s - t) * (0 : ℝ) + s * 1 + t * 0 = s := by ring
    have hp2 : (1 - s - t) * (0 : ℝ) + s * 0 + t * 1 = t := by ring
    have hz_eq : z ((1 - s - t) * 0 + s * 1 + t * 0, (1 - s - t) * 0 + s * 0 + t * 1) =
        (1 - s - t) • u + s • v + t • w := by
      ext ω; simp only [z, hp1, hp2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hz_eq]
    by_cases hsum : s + t = 0
    · have hs0 : s = 0 := by linarith
      have ht0 : t = 0 := by linarith
      simpa only [hs0, ht0, sub_zero, one_smul, zero_smul, add_zero] using hu
    · have hpos : 0 < s + t := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
      have hvw : (s / (s + t)) • v + (t / (s + t)) • w ∈ D :=
        hD hv hw (div_nonneg hs hpos.le) (div_nonneg ht hpos.le)
          (by rw [← add_div, div_self hpos.ne'])
      have hcomb : (1 - (s + t)) • u + (s + t) • ((s / (s + t)) • v + (t / (s + t)) • w) =
          (1 - s - t) • u + s • v + t • w := by
        ext ω
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : (s + t) * (s / (s + t)) = s := mul_div_cancel₀ s hpos.ne'
        have h2 : (s + t) * (t / (s + t)) = t := mul_div_cancel₀ t hpos.ne'
        calc (1 - (s + t)) * u ω + (s + t) * (s / (s + t) * v ω + t / (s + t) * w ω)
            = (1 - s - t) * u ω + ((s + t) * (s / (s + t))) * v ω +
                ((s + t) * (t / (s + t))) * w ω := by ring
          _ = (1 - s - t) * u ω + s * v ω + t * w ω := by rw [h1, h2]
      rw [← hcomb]
      exact hD hu hvw (by linarith) hpos.le (by ring)
  let F : Ω → ℝ × ℝ := fun ω => (v ω - u ω, w ω - u ω)
  let h : ℝ × ℝ → ℝ × ℝ := fun p => F (g (z p))
  have hmono : ∀ p, inTri (0, 0) (1, 0) (0, 1) p → ∀ q, inTri (0, 0) (1, 0) (0, 1) q →
      0 ≤ dot2 (p.1 - q.1, p.2 - q.2) ((h p).1 - (h q).1, (h p).2 - (h q).2) := by
    intro p hp q hq
    have hm := hwmon _ (hz_mem p hp) _ (hz_mem q hq)
    dsimp only [z] at hm
    dsimp only [dot2, h, F]
    linarith
  have hfin : (h '' {p | inTri (0, 0) (1, 0) (0, 1) p}).Finite :=
    (Set.finite_range F).subset fun _ ⟨p, _, hp⟩ => ⟨g (z p), hp⟩
  have hcirc := triCirc_eq_zero hmono hfin
  have hedge : ∀ (p q : ℝ × ℝ) (x y : Ω → ℝ),
      z p = x → z q = y → segInt h p q = valSegInt g x y := by
    intro p q x y hzp hzq
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hz : z (segPt p q t) = (1 - t) • x + t • y := by
      rw [← hzp, ← hzq]
      ext ω; simp only [z, segPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hdot : dot2 (q.1 - p.1, q.2 - p.2) (F (g (z (segPt p q t)))) =
        y (g ((1 - t) • x + t • y)) - x (g ((1 - t) • x + t • y)) := by
      rw [← hz, ← hzp, ← hzq]; dsimp only [dot2, F, z]; ring
    exact hdot
  have hz0 : z (0, 0) = u := by ext ω; simp only [z]; ring
  have hz1 : z (1, 0) = v := by ext ω; simp only [z]; ring
  have hz2 : z (0, 1) = w := by ext ω; simp only [z]; ring
  rw [triCirc, hedge _ _ u v hz0 hz1, hedge _ _ v w hz1 hz2, hedge _ _ w u hz2 hz0] at hcirc
  exact hcirc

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
    have hdsic : ∀ w ∈ V i, ∀ u ∈ V i, w (g u) - pay u ≤ w (g w) - pay w := by
      intro w hw u hu
      have htri := valSegInt_tri_eq_zero (hV i) hwmon hv₀ hu hw
      have hsymm := valSegInt_symm g v₀ w
      have hge := valSegInt_ge_left (hV i) hwmon hu hw
      dsimp only [pay]
      linarith
    let p : Ω → ℝ := fun a =>
      if h : ∃ v ∈ V i, g v = a then pay h.choose else 0
    have hp : ∀ v ∈ V i, p (g v) = pay v := fun v hv => by
      have hex : ∃ w ∈ V i, g w = g v := ⟨v, hv, rfl⟩
      simp only [p, hex, ↓reduceDIte]
      obtain ⟨hw, hout⟩ := hex.choose_spec
      have h1 := hdsic v hv hex.choose hw
      have h2 := hdsic hex.choose hw v hv
      rw [hout] at h1 h2
      linarith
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
