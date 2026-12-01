/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.PigouBound
public import Mathlib.Topology.ContinuousOn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Union-of-paths networks and Pigou bound tightness for inhomogeneous classes

In `CslibFrontier.GameTheory.Congestion.PigouBound`, the lower-bound tightness theorem
(`NonatomicCongestionGame.exists_lt_cost_of_lt_pigouBound`, corresponding to
[Roughgarden2007Routing], Proposition 18.19, p. 473) assumes that the latency class `C` contains
every nonnegative constant function so that a two-link Pigou network can place the constant latency
`c(r)` on the upper link.

Roughgarden ([Roughgarden2003], Section 4.3, Lemma 4.8 and Theorem 4.9, pp. 16–17;
[Roughgarden2007Routing], Section 18.4.1, p. 473, and Exercise 18.5, p. 485) showed that the same
worst-case price of anarchy `α(C)` persists without constant functions whenever `C` is
**inhomogeneous** (`IsInhomogeneous C`, meaning some `c₀ ∈ C` satisfies `0 < c₀ 0`). Given any
`c ∈ C` and `0 ≤ y < r`, the single-commodity **union-of-paths network**
`NonatomicCongestionGame.unionOfPaths q n p c c₀ r` places `q` copies of `c` in series on path `0`
and simulates the constant `c(r)` edge using `n` pairwise edge-disjoint parallel paths of `p`
copies of `c₀` in series. Setting `p = ⌈q · c(r) / c₀(0)⌉` makes routing all demand `r` on path `0`
a Wardrop equilibrium (`q · c(r) ≤ p · c₀(0)`), while taking `q` and `n` large drives
`(p / q) · c₀((r - y) / n) → c(r)` using right upper semicontinuity of `c₀` at `0`.

The general two-latency theorem `NonatomicCongestionGame.exists_unionOfPaths_lt_cost` also serves
capacity-bounded queueing classes (`CslibFrontier.GameTheory.Congestion.Queueing`, where `c = c₀`
is an M/M/1 or M/G/1 delay function) without requiring global continuity on `[0, ∞)`.

## Main definitions

* `Cslib.GameTheory.IsInhomogeneous`: a latency class `C` contains some `c₀ ∈ C` with `0 < c₀ 0`.
* `Cslib.GameTheory.NonatomicCongestionGame.unionOfPaths`: single-commodity union of one `q`-edge
  `c`-path and `n` disjoint `p`-edge `c₀`-paths.

## Main results

* `Cslib.GameTheory.NonatomicCongestionGame.unionOfPaths_pathLatency`: path latencies in
  `unionOfPaths`.
* `Cslib.GameTheory.NonatomicCongestionGame.exists_unionOfPaths_lt_cost` ([Roughgarden2003],
  Lemma 4.8, p. 17): union-of-paths lower bound for any pair `(c, c₀)` with `c₀` positive on
  `[0, r]` and right upper semicontinuous at `0`.
* `Cslib.GameTheory.NonatomicCongestionGame.exists_lt_cost_of_lt_pigouBound_of_inhomogeneous`
  ([Roughgarden2007Routing], Exercise 18.5, p. 485; [Roughgarden2003], Theorem 4.9, p. 17): for any
  inhomogeneous class `C` of nonnegative, nondecreasing, continuous latencies on `[0, ∞)`, every
  `β` strictly below `pigouBound C` is exceeded by a single-commodity `unionOfPaths` network with
  latencies `c, c₀ ∈ C`.
* `Cslib.GameTheory.NonatomicCongestionGame.pigouBound_le_ofReal_iff_of_inhomogeneous`
  ([Roughgarden2007Routing], Exercise 18.5, p. 485; [Roughgarden2003], Theorem 4.9, p. 17): exact
  `iff` characterization of the worst-case price of anarchy for inhomogeneous latency classes.

## References

* [Roughgarden2003]
* [Roughgarden2007Routing]
-/

public section

namespace Cslib.GameTheory

open Set
open scoped ENNReal

/-- A class `C` of latency functions is **inhomogeneous** if it contains at least one function
`c₀ ∈ C` with `0 < c₀ 0` ([Roughgarden2007Routing], Exercise 18.5, p. 485). -/
@[expose] def IsInhomogeneous (C : Set (ℝ → ℝ)) : Prop :=
  ∃ c₀ ∈ C, 0 < c₀ 0

namespace NonatomicCongestionGame

/-- Single-commodity **union-of-paths network** ([Roughgarden2003], Section 4.3, p. 16;
[Roughgarden2007Routing], Exercise 18.5, p. 485): path `0` consists of `q` edges in series with
latency `c`, and each of the `n` parallel alternative paths `1, ..., n` consists of `p` edges in
series with latency `c₀`, all pairwise edge-disjoint, with total demand rate `r`. -/
@[expose] def unionOfPaths (q n p : ℕ) (c c₀ : ℝ → ℝ) (r : ℝ) :
    NonatomicCongestionGame Unit (Fin (n + 1)) (Fin q ⊕ Fin n × Fin p) where
  commodity _ := ()
  resources x :=
    Fin.cases (Finset.univ.image Sum.inl)
      (fun k => Finset.univ.image fun j : Fin p => Sum.inr (k, j)) x
  rate _ := r
  latency e := Sum.elim (fun _ => c) (fun _ => c₀) e

/-- Path latencies in `unionOfPaths`: all `n + 1` paths are edge-disjoint, so path `0` has latency
`q * c (f 0)` and each alternative path `k.succ` has latency `p * c₀ (f k.succ)`. -/
theorem unionOfPaths_pathLatency (q n p : ℕ) (c c₀ : ℝ → ℝ) (r : ℝ) (f : Fin (n + 1) → ℝ) :
    (unionOfPaths q n p c c₀ r).pathLatency f 0 = q * c (f 0) ∧
      ∀ k : Fin n, (unionOfPaths q n p c c₀ r).pathLatency f k.succ = p * c₀ (f k.succ) := by
  have hef_inl (j : Fin q) : (unionOfPaths q n p c c₀ r).edgeFlow f (Sum.inl j) = f 0 := by
    have hfilt : (Finset.univ.filter fun x : Fin (n + 1) =>
        Sum.inl j ∈ (unionOfPaths q n p c c₀ r).resources x) = {0} := by
      refine Finset.ext fun x => ?_
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_singleton]
      refine Fin.cases ?_ (fun k => ?_) x <;> simp [unionOfPaths]
    simp only [edgeFlow, hfilt, Finset.sum_singleton]
  have hef_inr (k : Fin n) (j : Fin p) :
      (unionOfPaths q n p c c₀ r).edgeFlow f (Sum.inr (k, j)) = f k.succ := by
    have hfilt : (Finset.univ.filter fun x : Fin (n + 1) =>
        Sum.inr (k, j) ∈ (unionOfPaths q n p c c₀ r).resources x) = {k.succ} := by
      refine Finset.ext fun x => ?_
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_singleton]
      refine Fin.cases ?_ (fun m => ?_) x
      · simp [unionOfPaths, Ne.symm (Fin.succ_ne_zero k)]
      · simp [unionOfPaths]
    simp only [edgeFlow, hfilt, Finset.sum_singleton]
  refine ⟨?_, fun k => ?_⟩
  · change ∑ e ∈ Finset.univ.image Sum.inl,
      (unionOfPaths q n p c c₀ r).latency e ((unionOfPaths q n p c c₀ r).edgeFlow f e) = _
    rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
    simp_rw [hef_inl]
    simp [unionOfPaths]
  · change ∑ e ∈ Finset.univ.image (fun j : Fin p => Sum.inr (k, j)),
      (unionOfPaths q n p c c₀ r).latency e ((unionOfPaths q n p c c₀ r).edgeFlow f e) = _
    rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2)]
    simp_rw [hef_inr]
    simp [unionOfPaths]

/-- Routing all traffic `r ≥ 0` on path `0` is a Wardrop equilibrium of `unionOfPaths q n p c c₀ r`
whenever `q * c r ≤ p * c₀ 0`. -/
private theorem unionOfPaths_isWardrop_allZero {q n p : ℕ} {c c₀ : ℝ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hlat : (q : ℝ) * c r ≤ (p : ℝ) * c₀ 0) :
    (unionOfPaths q n p c c₀ r).IsWardrop (Fin.cases r (fun _ => 0)) := by
  let f : Fin (n + 1) → ℝ := Fin.cases r (fun _ => 0)
  have hfeas : (unionOfPaths q n p c c₀ r).IsFeasible f := by
    refine ⟨fun x => Fin.cases hr (fun _ => le_rfl) x, fun _ => ?_⟩
    simp [unionOfPaths, Fin.sum_univ_succ, f]
  refine ⟨hfeas, fun x y _ hpos => ?_⟩
  have hx0 : x = 0 := by
    revert hpos
    refine Fin.cases (fun _ => rfl) (fun k hpos => ?_) x
    simp only [Fin.cases_succ] at hpos
    exact absurd hpos (lt_irrefl 0)
  subst hx0
  obtain ⟨hl0, hlS⟩ := unionOfPaths_pathLatency q n p c c₀ r f
  rw [hl0]
  refine Fin.cases (by rw [hl0]) (fun k => ?_) y
  rw [hlS k]
  simpa [f] using hlat

/-- Routing `y` on path `0` and `(r - y) / n` on each of the `n > 0` parallel paths is feasible in
`unionOfPaths q n p c c₀ r` when `0 ≤ y ≤ r`. -/
private theorem unionOfPaths_isFeasible_split {q n p : ℕ} {c c₀ : ℝ → ℝ} {r y : ℝ}
    (hn : 0 < n) (hy : 0 ≤ y) (hyr : y ≤ r) :
    (unionOfPaths q n p c c₀ r).IsFeasible (Fin.cases y (fun _ => (r - y) / (n : ℝ))) := by
  refine ⟨fun u => Fin.cases hy (fun _ => div_nonneg (sub_nonneg.2 hyr) (Nat.cast_nonneg n)) u,
    fun _ => ?_⟩
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [unionOfPaths, Finset.filter_true, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hnR]
  ring

/-- **Two-latency union-of-paths lower bound** ([Roughgarden2003], Lemma 4.8, p. 17;
[Roughgarden2007Routing], Exercise 18.5, p. 485): for any pair of latencies `(c, c₀)` with
`0 < c r`, `0 ≤ c y`, `c₀` strictly positive on `[0, r]`, and `c₀` right upper semicontinuous at
`0`, every `β` strictly below `r * c r / (y * c y + (r - y) * c r)` is exceeded by `cost f / cost g`
in a single-commodity `unionOfPaths q n p c c₀ r` network. -/
theorem exists_unionOfPaths_lt_cost {c c₀ : ℝ → ℝ} {r y β : ℝ}
    (hr : 0 < r) (hy : 0 ≤ y) (hyr : y < r)
    (hcr : 0 < c r) (hcy : 0 ≤ c y)
    (hc₀0 : 0 < c₀ 0) (hc₀_pos : ∀ z, 0 ≤ z → z ≤ r → 0 < c₀ z)
    (hcont : ∀ ε > 0, ∃ δ > 0, ∀ z, 0 ≤ z → z < δ → c₀ z < c₀ 0 + ε)
    (hβ : β < r * c r / (y * c y + (r - y) * c r)) :
    ∃ (q n p : ℕ) (f g : Fin (n + 1) → ℝ),
      (unionOfPaths q n p c c₀ r).IsWardrop f ∧
      (unionOfPaths q n p c c₀ r).IsFeasible g ∧
      0 < (unionOfPaths q n p c c₀ r).cost g ∧
      β * (unionOfPaths q n p c c₀ r).cost g < (unionOfPaths q n p c c₀ r).cost f := by
  have hry_pos : 0 < r - y := sub_pos.2 hyr
  have hD_pos : 0 < y * c y + (r - y) * c r := by positivity
  by_cases hβ0 : β ≤ 0
  · obtain ⟨p, hp⟩ := exists_nat_gt (c r / c₀ 0)
    have hlat : ((1 : ℕ) : ℝ) * c r ≤ (p : ℝ) * c₀ 0 := by
      have h1 := (div_lt_iff₀ hc₀0).1 hp
      simp only [Nat.cast_one, one_mul]
      linarith
    let f : Fin (1 + 1) → ℝ := Fin.cases r (fun _ => 0)
    have hw := unionOfPaths_isWardrop_allZero (q := 1) (n := 1) (p := p) (c := c) (c₀ := c₀)
      hr.le hlat
    have hcost_f : (unionOfPaths 1 1 p c c₀ r).cost f = r * c r := by
      obtain ⟨hl0, hlS⟩ := unionOfPaths_pathLatency 1 1 p c c₀ r f
      simp [cost, Fin.sum_univ_succ, hl0, hlS, f]
    have hcf_pos : 0 < (unionOfPaths 1 1 p c c₀ r).cost f := by rw [hcost_f]; positivity
    refine ⟨1, 1, p, f, f, hw, hw.1, hcf_pos, ?_⟩
    have hneg : β * (unionOfPaths 1 1 p c c₀ r).cost f ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hβ0 hcf_pos.le
    linarith
  · push Not at hβ0
    have hβD : β * (y * c y + (r - y) * c r) < r * c r := (lt_div_iff₀ hD_pos).1 hβ
    set gap := r * c r - β * (y * c y + (r - y) * c r)
    have hgap : 0 < gap := sub_pos.2 hβD
    set ε := gap / (2 * β * (r - y))
    have hε : 0 < ε := by positivity
    set ratio := c r / c₀ 0
    have hratio_pos : 0 < ratio := div_pos hcr hc₀0
    set ε₂ := ε / (2 * c₀ 0)
    have hε₂ : 0 < ε₂ := by positivity
    obtain ⟨q, hq_gt⟩ := exists_nat_gt (1 / ε₂)
    have hq_pos : 0 < q := by
      by_contra hq0
      have hq' : q = 0 := Nat.eq_zero_of_not_pos hq0
      subst hq'
      have : (0 : ℝ) < 1 / ε₂ := by positivity
      linarith
    have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq_pos
    have h1q : 1 / (q : ℝ) < ε₂ :=
      (div_lt_iff₀ hqR).2 (by linarith [(div_lt_iff₀ hε₂).1 hq_gt])
    set p : ℕ := Nat.ceil ((q : ℝ) * ratio)
    have hp_ge : (q : ℝ) * ratio ≤ (p : ℝ) := Nat.le_ceil _
    have hp_lt : (p : ℝ) < (q : ℝ) * ratio + 1 := Nat.ceil_lt_add_one (by positivity)
    have hlat : (q : ℝ) * c r ≤ (p : ℝ) * c₀ 0 := by
      have h1 : (q : ℝ) * (c r / c₀ 0) * c₀ 0 ≤ (p : ℝ) * c₀ 0 :=
        mul_le_mul_of_nonneg_right hp_ge hc₀0.le
      rwa [mul_assoc, div_mul_cancel₀ _ hc₀0.ne'] at h1
    have hpq_lt : (p : ℝ) / q < ratio + ε₂ := by
      rw [div_lt_iff₀ hqR]
      have : 1 < (q : ℝ) * ε₂ := by linarith [(div_lt_iff₀ hqR).1 h1q]
      linarith
    set ε₁ := ε / (2 * (ratio + ε₂))
    have hε₁ : 0 < ε₁ := by positivity
    obtain ⟨δ, hδ, hδ_bound⟩ := hcont ε₁ hε₁
    obtain ⟨n, hn_gt⟩ := exists_nat_gt ((r - y) / δ)
    have hn_pos : 0 < n := by
      by_contra hn0
      have hn' : n = 0 := Nat.eq_zero_of_not_pos hn0
      subst hn'
      have : (0 : ℝ) < (r - y) / δ := by positivity
      linarith
    have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
    have hz_lt : (r - y) / n < δ :=
      (div_lt_iff₀ hnR).2 (by linarith [(div_lt_iff₀ hδ).1 hn_gt])
    have hz_nonneg : 0 ≤ (r - y) / n := by positivity
    have hz_le_r : (r - y) / n ≤ r := by
      have h1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn_pos
      have h2 : (r - y) / n ≤ r - y := div_le_self hry_pos.le h1
      linarith
    have hc₀z_lt : c₀ ((r - y) / n) < c₀ 0 + ε₁ := hδ_bound _ hz_nonneg hz_lt
    have hc₀z_pos : 0 < c₀ ((r - y) / n) := hc₀_pos _ hz_nonneg hz_le_r
    let f : Fin (n + 1) → ℝ := Fin.cases r (fun _ => 0)
    let g : Fin (n + 1) → ℝ := Fin.cases y (fun _ => (r - y) / n)
    have hw := unionOfPaths_isWardrop_allZero (q := q) (n := n) (p := p) (c := c) (c₀ := c₀)
      hr.le hlat
    have hg := unionOfPaths_isFeasible_split (q := q) (n := n) (p := p) (c := c) (c₀ := c₀)
      hn_pos hy hyr.le
    obtain ⟨hlf0, hlfS⟩ := unionOfPaths_pathLatency q n p c c₀ r f
    obtain ⟨hlg0, hlgS⟩ := unionOfPaths_pathLatency q n p c c₀ r g
    have hcost_f : (unionOfPaths q n p c c₀ r).cost f = q * (r * c r) := by
      simp only [cost, Fin.sum_univ_succ, hlf0, hlfS, Fin.cases_zero, Fin.cases_succ, f, zero_mul,
        Finset.sum_const_zero, add_zero]
      ring
    have hcost_g : (unionOfPaths q n p c c₀ r).cost g =
        q * (y * c y + (r - y) * ((p : ℝ) / q) * c₀ ((r - y) / n)) := by
      simp only [cost, Fin.sum_univ_succ, hlg0, hlgS, Fin.cases_zero, Fin.cases_succ, g,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hqR.ne', hnR.ne']
    have hprod_lt : ((p : ℝ) / q) * c₀ ((r - y) / n) < c r + ε := by
      have hpq_nonneg : 0 ≤ (p : ℝ) / q := by positivity
      have h1 : ((p : ℝ) / q) * c₀ ((r - y) / n) ≤ ((p : ℝ) / q) * (c₀ 0 + ε₁) :=
        mul_le_mul_of_nonneg_left hc₀z_lt.le hpq_nonneg
      have h2 : ((p : ℝ) / q) * (c₀ 0 + ε₁) < (ratio + ε₂) * (c₀ 0 + ε₁) :=
        mul_lt_mul_of_pos_right hpq_lt (by positivity)
      have h3 : (ratio + ε₂) * (c₀ 0 + ε₁) = c r + ε := by
        simp only [ratio, ε₁, ε₂]
        have hcε₂ : c r / c₀ 0 + ε / (2 * c₀ 0) ≠ 0 := by positivity
        field_simp [hc₀0.ne', hcε₂]
        ring
      linarith
    have hp_pos : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) hp_ge
    have hcg_pos : 0 < (unionOfPaths q n p c c₀ r).cost g := by
      rw [hcost_g]
      positivity
    refine ⟨q, n, p, f, g, hw, hg, hcg_pos, ?_⟩
    rw [hcost_g, hcost_f]
    have hstep1 : y * c y + (r - y) * ((p : ℝ) / q) * c₀ ((r - y) / n) <
        y * c y + (r - y) * (c r + ε) := by
      have := mul_lt_mul_of_pos_left hprod_lt hry_pos
      linarith
    have hstep2 : β * (y * c y + (r - y) * (c r + ε)) = r * c r - gap / 2 := by
      simp only [ε, gap]
      field_simp [hβ0.ne', hry_pos.ne']
      ring
    have hstep3 : β * (y * c y + (r - y) * ((p : ℝ) / q) * c₀ ((r - y) / n)) < r * c r := by
      have := mul_lt_mul_of_pos_left hstep1 hβ0
      linarith
    nlinarith

/-- **Tightness of the Pigou bound for inhomogeneous latency classes** ([Roughgarden2007Routing],
Exercise 18.5, p. 485; [Roughgarden2003], Theorem 4.9, p. 17): if `C` is an inhomogeneous class of
nonnegative, nondecreasing, continuous latency functions on `[0, ∞)`, then every `β` strictly
below `pigouBound C` is exceeded by the price of anarchy of a single-commodity `unionOfPaths`
network with latencies `c, c₀ ∈ C` (without requiring constant functions in `C`). -/
theorem exists_lt_cost_of_lt_pigouBound_of_inhomogeneous {C : Set (ℝ → ℝ)}
    (hC : ∀ c ∈ C, ∀ x, 0 ≤ x → 0 ≤ c x)
    (hCm : ∀ c ∈ C, MonotoneOn c (Ici 0))
    (hCc : ∀ c ∈ C, ContinuousOn c (Ici 0))
    (hinhom : IsInhomogeneous C)
    {β : ℝ} (hβ : ENNReal.ofReal β < pigouBound C) :
    ∃ (q n p : ℕ) (c c₀ : ℝ → ℝ) (r : ℝ) (f g : Fin (n + 1) → ℝ),
      c ∈ C ∧ c₀ ∈ C ∧
      (unionOfPaths q n p c c₀ r).IsWardrop f ∧
      (unionOfPaths q n p c c₀ r).IsFeasible g ∧
      0 < (unionOfPaths q n p c c₀ r).cost g ∧
      β * (unionOfPaths q n p c c₀ r).cost g < (unionOfPaths q n p c c₀ r).cost f := by
  obtain ⟨c₀, hc₀, hc₀0⟩ := hinhom
  rcases lt_or_ge β 1 with hβ1 | hβ1
  · let f : Fin (0 + 1) → ℝ := Fin.cases 1 (fun _ => 0)
    have hf : (unionOfPaths 1 0 0 c₀ c₀ 1).IsWardrop f := by
      refine ⟨⟨fun u => Fin.cases zero_le_one (fun k => k.elim0) u, fun _ => ?_⟩,
        fun u v _ _ => ?_⟩
      · simp [unionOfPaths, f]
      · rw [Fin.eq_zero u, Fin.eq_zero v]
    have hcost_f : (unionOfPaths 1 0 0 c₀ c₀ 1).cost f = c₀ 1 := by
      obtain ⟨hl0, _⟩ := unionOfPaths_pathLatency 1 0 0 c₀ c₀ 1 f
      simp [cost, hl0, f]
    have hc₀1 : 0 < c₀ 1 := lt_of_lt_of_le hc₀0 (hCm c₀ hc₀ le_rfl zero_le_one zero_le_one)
    refine ⟨1, 0, 0, c₀, c₀, 1, f, f, hc₀, hc₀, hf, hf.1, hcost_f.symm ▸ hc₀1, ?_⟩
    rw [hcost_f]
    nlinarith
  · obtain ⟨c, hc, r, y, hr, hy, hlt⟩ := lt_pigouBound_iff.1 hβ
    rw [pigouRatio, ENNReal.ofReal_lt_ofReal_iff'] at hlt
    obtain ⟨hlt, hpos⟩ := hlt
    have hcr0 : 0 ≤ c r := hC c hc r hr
    have hcy0 : 0 ≤ c y := hC c hc y hy
    set D : ℝ := y * c y + (r - y) * c r
    have hN0 : 0 ≤ r * c r := mul_nonneg hr hcr0
    have hD : 0 < D := by
      rcases lt_or_ge 0 D with h | h
      · exact h
      · exact absurd (div_nonpos_of_nonneg_of_nonpos hN0 h) (not_le.2 hpos)
    have hβD_lt : β * D < r * c r := (lt_div_iff₀ hD).1 hlt
    have hN_pos : 0 < r * c r := lt_of_le_of_lt (mul_nonneg (by linarith) hD.le) hβD_lt
    have hr_pos : 0 < r := pos_of_mul_pos_left hN_pos hcr0
    have hcr_pos : 0 < c r := pos_of_mul_pos_right hN_pos hr
    have hyr : y < r := by
      by_contra hry
      have hle : c r ≤ c y := hCm c hc hr hy (not_lt.1 hry)
      have hD_ge : r * c r ≤ D := by
        dsimp only [D]
        nlinarith [mul_nonneg hy (sub_nonneg.2 hle)]
      nlinarith
    have hcont : ∀ ε > 0, ∃ δ > 0, ∀ z, 0 ≤ z → z < δ → c₀ z < c₀ 0 + ε := by
      intro ε hε
      obtain ⟨δ, hδ, hdist⟩ := Metric.continuousWithinAt_iff.1 (hCc c₀ hc₀ 0 le_rfl) ε hε
      refine ⟨δ, hδ, fun z hz hzd => ?_⟩
      have h1 : dist z 0 < δ := by simpa [Real.dist_eq, abs_of_nonneg hz] using hzd
      have h2 := hdist hz h1
      rw [Real.dist_eq, abs_lt] at h2
      linarith
    obtain ⟨q, n, p, f, g, hw, hg, hcg, hgt⟩ :=
      exists_unionOfPaths_lt_cost hr_pos hy hyr hcr_pos hcy0 hc₀0
        (fun z hz _ => lt_of_lt_of_le hc₀0 (hCm c₀ hc₀ le_rfl hz hz)) hcont hlt
    exact ⟨q, n, p, c, c₀, r, f, g, hc, hc₀, hw, hg, hcg, hgt⟩

/-- **The Pigou bound is the exact worst-case price of anarchy for every inhomogeneous class**
([Roughgarden2007Routing], Exercise 18.5, p. 485; [Roughgarden2003], Theorem 4.9, p. 17): for an
inhomogeneous class `C` of nonnegative, nondecreasing, continuous latencies on `[0, ∞)`,
`pigouBound C ≤ ENNReal.ofReal β` if and only if every nonatomic congestion game with latencies
in `C` has price of anarchy at most `β`. -/
theorem pigouBound_le_ofReal_iff_of_inhomogeneous {C : Set (ℝ → ℝ)}
    (hC : ∀ c ∈ C, ∀ x, 0 ≤ x → 0 ≤ c x)
    (hCm : ∀ c ∈ C, MonotoneOn c (Ici 0))
    (hCc : ∀ c ∈ C, ContinuousOn c (Ici 0))
    (hinhom : IsInhomogeneous C) {β : ℝ} :
    pigouBound C ≤ ENNReal.ofReal β ↔
      ∀ (K P E : Type) [Fintype P] [Finite E] [DecidableEq K] [DecidableEq E]
        (G : NonatomicCongestionGame K P E) (f g : P → ℝ), (∀ e, G.latency e ∈ C) →
          G.IsWardrop f → G.IsFeasible g → G.cost f ≤ β * G.cost g := by
  refine ⟨fun h K P E _ _ _ _ G f g hG hf hg => ?_, fun h => by_contra fun hlt => ?_⟩
  · obtain ⟨c₀, hc₀, hc₀0⟩ := hinhom
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal β :=
      (one_le_pigouBound hc₀ zero_le_one <| by
        have := lt_of_lt_of_le hc₀0 (hCm c₀ hc₀ le_rfl zero_le_one zero_le_one)
        linarith).trans h
    have hβ : 0 ≤ β := by
      by_contra hneg
      rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hneg)] at h1
      exact absurd h1 (by norm_num)
    exact (hf.cost_le_toReal_pigouBound_mul (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h) hG
      (fun e => hC _ (hG e)) (fun e => hCm _ (hG e)) hg).trans <|
      mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hβ h)
        (G.cost_nonneg (fun e => hC _ (hG e)) hg.1)
  · obtain ⟨q, n, p, c, c₀, r, f, g, hc, hc₀, hf, hg, -, hlt'⟩ :=
      exists_lt_cost_of_lt_pigouBound_of_inhomogeneous hC hCm hCc hinhom (not_le.1 hlt)
    exact (not_le.2 hlt') (h Unit (Fin (n + 1)) (Fin q ⊕ Fin n × Fin p)
      (unionOfPaths q n p c c₀ r) f g (fun e => by cases e <;> simpa [unionOfPaths]) hf hg)

end NonatomicCongestionGame

end Cslib.GameTheory
