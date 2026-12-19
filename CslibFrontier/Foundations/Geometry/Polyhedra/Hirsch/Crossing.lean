/-
Copyright (c) 2026 OpenAI, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Asymptotics
public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Blocking
import CslibFrontier.Tactic.LinarithCast

/-!
# From finite-scale crossing seeds to `CapLemma`

Defines the finite-scale crossing interface `Cslib.Polyhedra.Hirsch.FiniteScale` (via `Episodes`,
`Spans`, `Segments`, `CrossingBound`, and `CrossingSeed`) and proves the reduction step
`Cslib.Polyhedra.Hirsch.cap_of_crossing : FiniteScale → CapLemma`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Episodes`: ordered disjoint subintervals inside `(0, 1)`.
* `Cslib.Polyhedra.Hirsch.Spans`, `Cslib.Polyhedra.Hirsch.Segments`,
  `Cslib.Polyhedra.Hirsch.CrossingBound`: piecewise-linear chains in spacetime spanning a time
  interval.
* `Cslib.Polyhedra.Hirsch.CrossingSeed`, `Cslib.Polyhedra.Hirsch.FiniteScale`: finite-scale
  blocking-system crossing lower bounds across arbitrary episode grids.
* `Cslib.Polyhedra.Hirsch.grid`: uniform `scale`-interval episode grid inside `(0, 1)`.

## Main results

* `Cslib.Polyhedra.Hirsch.grid_spanned`: any pair of times in `[-1/scale, 1 + 1/scale]` separated
  by at least `8 / scale` spans some episode of `grid scale`.
* `Cslib.Polyhedra.Hirsch.cappedSeed_of_grid`: capping and rationalizing a `CrossingSeed` over
  `grid scale` yields a `CappedSeed`.
* `Cslib.Polyhedra.Hirsch.cap_of_crossing`: reduction from `FiniteScale` to `CapLemma`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Crossing` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set Module Filter

namespace Cslib.Polyhedra.Hirsch

/-- A sequence of `count` disjoint open-ended intervals `(left i, right i)` strictly ordered inside
`(0, 1)`. -/
structure Episodes (count : ℕ) where
  /-- Left endpoints of the episodes. -/
  left : Fin count → ℝ
  /-- Right endpoints of the episodes. -/
  right : Fin count → ℝ
  /-- Every left endpoint is strictly positive. -/
  positive : ∀ idx, 0 < left idx
  /-- Every episode has positive width. -/
  width : ∀ idx, left idx < right idx
  /-- Every right endpoint is strictly less than `1`. -/
  interior : ∀ idx, right idx < 1
  /-- Episodes appear in strictly increasing disjoint order. -/
  ordered : ∀ {first last}, first < last → right first < left last

/-- The closed interval between `first` and `last` contains `[left, right]`. -/
def Spans (first last left right : ℝ) : Prop :=
  min first last ≤ left ∧ right ≤ max first last

/-- Every consecutive segment of the polygonal chain `pts` stays inside `region`. -/
def Segments {Space : Type*} [AddCommGroup Space] [Module ℝ Space] (region : Set Space)
    {len : ℕ} (pts : Fin (len + 1) → Space) : Prop :=
  ∀ idx : Fin len, segment ℝ (pts idx.castSucc) (pts idx.succ) ⊆ region

/-- Every polygonal chain in `region` whose endpoints' time coordinates span `[left, right]` has
at least `cost` segments. -/
def CrossingBound {Coord : Type*} (region : Set (Timed Coord)) (left right : ℝ) (cost : ℕ) :
    Prop :=
  ∀ len (pts : Fin (len + 1) → Timed Coord), Segments region pts →
    Spans (pts 0).1 (pts (Fin.last len)).1 left right → cost ≤ len

/-- A finite-scale blocking system realizing dimension, row-count, global crossing, and per-episode
crossing lower bounds over `episodes`. -/
def CrossingSeed (degree scale mult : ℕ) (eta gamma : ℝ) (episodes : Episodes scale) : Prop :=
  ∃ (Coord Row : Type) (_ : Fintype Coord) (_ : Fintype Row) (block : Blocking Coord Row),
    (Fintype.card Coord + 1 : ℕ) ≤ (scale : ℝ) ^ eta ∧
    (Fintype.card Row + 3 : ℕ) ≤ mult * (scale : ℝ) ^ (1 + eta) ∧
    let region := block.thin (⌊(scale : ℝ) ^ gamma⌋₊ + 1)
    CrossingBound region 0 1 (mult * scale ^ degree) ∧
    ∀ idx, CrossingBound region (episodes.left idx) (episodes.right idx)
      (mult * scale ^ (degree - 1) + 1)

/-- Finite-scale crossing interface of [OpenAI2026Hirsch] (`#9001`): existence of `CrossingSeed`s
for every `degree ≥ 2`, `0 < eta < 1`, sufficiently large scale `base ^ height`, `mult ≥ 1`, and
arbitrary `episodes`. -/
def FiniteScale : Prop :=
  ∀ degree : ℕ, 2 ≤ degree → ∀ eta : ℝ, 0 < eta → eta < 1 →
    ∃ base : ℕ, 2 ≤ base ∧ ∃ gamma : ℝ, 0 < gamma ∧
      ∀ᶠ height : ℕ in atTop, ∀ mult : ℕ, 1 ≤ mult → ∀ episodes : Episodes (base ^ height),
        CrossingSeed degree (base ^ height) mult eta gamma episodes

/-- Uniform episode grid of `scale` separated disjoint subintervals
`[(i + 1/4)/scale, (i + 3/4)/scale]` inside `(0, 1)`. -/
def grid (scale : ℕ) : Episodes scale where
  left idx := (idx.val + 1 / 4) / scale
  right idx := (idx.val + 3 / 4) / scale
  positive idx := by
    have : 0 < scale := idx.pos
    positivity
  width idx := by
    have : 0 < scale := idx.pos
    gcongr
    norm_num
  interior idx := by
    have : 0 < scale := idx.pos
    apply (div_lt_one (by positivity)).mpr
    cast_linarith [idx.isLt]
  ordered := by
    intro first last hh
    have : 0 < scale := first.pos
    apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
    cast_linarith [Fin.lt_def.mp hh]

/-- Any pair of times in `[-1/scale, 1 + 1/scale]` separated by at least `8 / scale` spans at
least one episode of `grid scale`. -/
theorem grid_spanned {scale : ℕ} (hs : 0 < scale) {first last : ℝ}
    (hf : first ∈ Icc (-(1 / (scale : ℝ))) (1 + 1 / scale))
    (hl : last ∈ Icc (-(1 / (scale : ℝ))) (1 + 1 / scale))
    (hgap : 8 / (scale : ℝ) ≤ |first - last|) :
    ∃ idx, Spans first last ((grid scale).left idx) ((grid scale).right idx) := by
  have hp : (0 : ℝ) < scale := by positivity
  let lo := min first last * scale
  let hi := max first last * scale
  have hlow : -1 ≤ lo := by
    apply (div_le_iff₀ hp).mp
    simpa only [neg_div] using le_min hf.1 hl.1
  have hhigh : hi ≤ scale + 1 := by
    apply (le_div_iff₀ hp).mp
    simpa [add_div, hp.ne'] using max_le hf.2 hl.2
  have hdiff : 8 ≤ hi - lo := by
    have he : hi - lo = |first - last| * scale := by
      unfold hi lo
      rw [← sub_mul, max_sub_min_eq_abs, abs_sub_comm]
    rw [he]
    exact (div_le_iff₀ hp).mp hgap
  let idx := ⌊lo + 1⌋₊
  have hle : (idx : ℝ) ≤ lo + 1 := Nat.floor_le (by linarith)
  have hlt : lo + 1 < (idx : ℝ) + 1 := Nat.lt_floor_add_one _
  have hv : idx < scale := Nat.cast_lt.mp (show (idx : ℝ) < scale by linarith)
  refine ⟨⟨idx, hv⟩, (le_div_iff₀ hp).mpr ?_, (div_le_iff₀ hp).mpr ?_⟩
  · change lo ≤ idx + 1 / 4
    linarith
  · change (idx : ℝ) + 3 / 4 ≤ hi
    linarith

private theorem objective_gap_le_one {poly : RationalHPolytope} (obj : poly.Objective)
    (first last : poly.V) : obj.gap first last ≤ 1 := by
  apply (div_le_one (sub_pos.mpr obj.positive)).mpr
  have hf := obj.bounds _ first.property.1
  have hl := obj.bounds _ last.property.1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Capping and rationalizing a `(degree + 1)`-crossing seed over `grid scale` yields a
`CappedSeed` of degree `degree` at scale `scale ≥ 8`. -/
theorem cappedSeed_of_grid {degree scale mult : ℕ} {eta gamma : ℝ}
    (hd : 1 ≤ degree) (hs : 8 ≤ scale) (hg : 0 ≤ gamma)
    (seed : CrossingSeed (degree + 1) scale mult eta gamma (grid scale)) :
    CappedSeed degree scale mult eta gamma := by
  classical
  rcases seed with ⟨Coord, Row, _, _, block, hdim, hfac, _, hcross⟩
  have hge : (8 : ℝ) ≤ scale := by exact_mod_cast hs
  have hp : (0 : ℝ) < scale := by linarith
  let moves := ⌊(scale : ℝ) ^ gamma⌋₊
  have hm : 1 ≤ moves :=
    Nat.le_floor (by simpa using Real.one_le_rpow (by linarith : (1 : ℝ) ≤ scale) hg)
  obtain ⟨roof, vec, hv⟩ := block.strict_witnesses (margin := 1 / (scale : ℝ)) (by positivity)
  let sys := block.capped (1 / (scale : ℝ)) roof
  have hc : sys.Cost (sys.lowDim moves) (LinearMap.fst ℝ ℝ (Vec Coord))
      (8 / scale) (mult * scale ^ degree) := by
    intro len pts ⟨hpts, ha⟩ hgap
    have hseg : Segments (block.thin (moves + 1)) pts := fun idx pt hpt => by
      obtain ⟨rows, hr, hl, hu⟩ := ha idx
      exact block.thin_of_capped
        ((sys.isPolytopeFace_locus rows).2.segment_subset ⟨hpts _, hl⟩ ⟨hpts _, hu⟩ hpt) hr
    obtain ⟨idx, hi⟩ := grid_spanned (show 0 < scale by omega)
      (block.mem_capped.mp (hpts 0)).2.1 (block.mem_capped.mp (hpts (Fin.last len))).2.1 hgap
    have hb := hcross idx len pts hseg hi
    simp only [Nat.add_sub_cancel] at hb
    omega
  obtain ⟨poly, objective, reg, hpd, hpf, hcost⟩ := rationalize
    (data := Data.ofSystem sys) (obj := LinearMap.fst ℝ ℝ (Vec Coord))
    (block.compact_capped (1 / (scale : ℝ)) roof)
    (hv 0 (by simp)) (hv 1 (by simp)) (by norm_num [LinearMap.fst_apply]) hm hc
  refine ⟨poly, objective, reg, hpd ▸ by simpa [Nat.add_comm] using hdim,
    (Nat.cast_le.mpr hpf).trans (by simpa using hfac), fun first last => ?_⟩
  have hu : objective.gap first last ≤ 1 := objective_gap_le_one objective first last
  refine ⟨fun he => hcost first last (he.symm ▸ (div_le_one hp).mpr hge), ?_⟩
  by_cases hsep : 8 / (scale : ℝ) ≤ objective.gap first last
  · have hb := hcost first last hsep
    have he : max 0 ((scale : ℝ) * objective.gap first last - 8) ≤ scale :=
      max_le hp.le (by nlinarith)
    calc
      _ ≤ mult * (scale : ℝ) ^ (degree - 1) * scale := mul_le_mul_of_nonneg_left he (by positivity)
      _ = (mult * scale ^ degree : ℕ) := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd, Nat.cast_mul, Nat.cast_pow]
      _ ≤ _ := Nat.cast_le.mpr hb
  · have hh := (lt_div_iff₀ hp).mp (lt_of_not_ge hsep)
    rw [max_eq_left (show (scale : ℝ) * objective.gap first last - 8 ≤ 0 by linarith)]
    simp

/-- Conditional reduction step toward [OpenAI2026Hirsch]: `FiniteScale` implies `CapLemma`. -/
theorem cap_of_crossing (seed : FiniteScale) : CapLemma := by
  intro degree hd eta he he'
  obtain ⟨base, hb, gamma, hg, hs⟩ := seed (degree + 1) (by omega) eta he he'
  refine ⟨base, hb, gamma, hg, ?_⟩
  filter_upwards [hs, eventually_ge_atTop 3] with height hh hheight mult hm
  have hscale : 8 ≤ base ^ height := calc
    8 = 2 ^ 3 := rfl
    _ ≤ base ^ height := by
      gcongr
      omega
  exact cappedSeed_of_grid (by omega) hscale hg.le (hh mult hm _)

end Cslib.Polyhedra.Hirsch
