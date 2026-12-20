/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Pebbling.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Set.Card
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Foundations.Relation.TopologicalOrder
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv

/-!
# Hopcroft–Paul–Valiant universal `O_d(n / log₂ n)` black-pebbling upper bound

Every finite directed acyclic graph `G` with `m` edges and maximum in-degree at most `d` can be
black-pebbled (in Nordström's no-sliding convention ([Nordstrom2013, Definition 2.10];
[Nordstrom2015Survey, Definition 1.1])) using at most `hpvEdgeBound (2 * d + 10) m` pebbles (`m + 1`
for `m < 256`, and `⌊(2 * d + 10) * m / log₂ m⌋₊` for `256 ≤ m`). Consequently, every vertex of a
finite DAG on `n ≥ 2` vertices with maximum in-degree at most `d ≥ 1` has black pebbling price at
most `d * (2 * d + 10) * n / log₂ n` (and at most `28 * n / log₂ n` for fan-in `2`).

The proof follows [HopcroftPaulValiant1977] (journal theorem numbering not inspected directly),
adapted to Nordström's no-sliding `BlackStep` model ([Nordstrom2015Survey, Proposition 2.5]):
for `m > 2 ^ (2 * d + 9)`, a topological prefix split partitions `V = V₁ ⊔ V₂` with `m₁ ≤ m / 2`,
`m₂ ≤ (m - 1) / 2`, and boundary size `|U| ≤ m - m₁ - m₂`, and either pebbles and freezes `U`
when `|U| ≤ ⌊2 * m / log₂ m⌋₊` or re-pebbles the predecessors of each `V₂`-move on demand.

## Scope

This module proves the combinatorial finite-DAG black-pebbling upper bound (`O_d(n / log₂ n)`,
with explicit constants `2 * d + 10` for arbitrary in-degree bound `d` and `28` at `d = 2`) in
Nordström's no-sliding model, advancing #3573 (part of #2995). The straight-line program
(`Program.dag`) / Turing-machine simulation `DTIME(t) ⊆ DSPACE(t / log t)` via
`CslibFrontier.Computability.Pebbling.Descending` and the matching `Ω(n / log₂ n)`
Paul–Tarjan–Celoni (1977) lower bound are outside this module's scope (tracked in #3573 and #2995).

## Main definitions

* `Cslib.Pebbling.hpvEdgeBound`: the explicit all-`m` pebble budget `B_c(m)`.

## Main results

* `Cslib.Pebbling.blackPebblable_hopcroftPaulValiant_edges`: every vertex of a finite DAG with `m`
  edges and maximum in-degree `≤ d` is black-pebblable with `hpvEdgeBound (2 * d + 10) m` pebbles.
* `Cslib.Pebbling.blackPebblingPrice_hopcroftPaulValiant`: for `1 ≤ d` and `2 ≤ n`, the black
  pebbling price of every vertex is finite and satisfies `≤ d * (2 * d + 10) * n / log₂ n`.
* `Cslib.Pebbling.blackPebblingPrice_hopcroftPaulValiant_fanInTwo`: specialization `d = 2` giving
  finiteness and `≤ 28 * n / log₂ n`.

## References

* [J. Hopcroft, W. Paul, L. Valiant, *On time versus space*][HopcroftPaulValiant1977]: universal
  `O_d(n / log n)` black-pebbling upper bound (journal text not inspected).
* [J. Nordström, *Pebble games, proof complexity, and time-space trade-offs*][Nordstrom2013],
  Definition 2.10.
* [J. Nordström, *New wine into old wineskins*][Nordstrom2015Survey], Definition 1.1 and
  Proposition 2.5.
-/

public section

namespace Cslib.Pebbling

open Cslib.ForMathlib.Relation.Acyclic (exists_topological_list)

/-! ## The explicit all-`m` pebble budget -/

/-- The Hopcroft–Paul–Valiant universal edge-count pebble budget `B_c(m)`:
`m + 1` for `m < 256`, and `⌊c * m / log₂ m⌋₊` for `256 ≤ m`. -/
noncomputable def hpvEdgeBound (c m : ℕ) : ℕ :=
  if m < 256 then m + 1 else Nat.floor ((c : ℝ) * m / Real.logb 2 m)

@[simp] theorem hpvEdgeBound_of_lt {c m : ℕ} (hm : m < 256) :
    hpvEdgeBound c m = m + 1 := by
  simp only [hpvEdgeBound, hm, ↓reduceIte]

theorem hpvEdgeBound_of_le {c m : ℕ} (hm : 256 ≤ m) :
    hpvEdgeBound c m = Nat.floor ((c : ℝ) * m / Real.logb 2 m) := by
  simp only [hpvEdgeBound, Nat.not_lt.2 hm, ↓reduceIte]

theorem hpvEdgeBound_le_mul_div_logb {c m : ℕ} (hm : 256 ≤ m) :
    (hpvEdgeBound c m : ℝ) ≤ (c : ℝ) * m / Real.logb 2 m := by
  rw [hpvEdgeBound_of_le hm]
  have hm1 : (1 : ℝ) < m := by cast_linarith
  have hlog : 0 < Real.logb 2 m := Real.logb_pos one_lt_two hm1
  exact Nat.floor_le (by positivity)

/-! ## Analytic inequalities for `x / log₂ x` -/

private lemma div_log_eq_div_logb_mul {x : ℝ} :
    x / Real.logb 2 x = Real.log 2 * (x / Real.log x) := by
  rw [Real.logb, div_div_eq_mul_div, mul_comm, mul_div_assoc]

private lemma hasDerivWithinAt_div_log {a x : ℝ} (ha : 1 < a) (hx : x ∈ interior (Set.Ici a)) :
    HasDerivWithinAt (fun y : ℝ => y / Real.log y)
      ((Real.log x - 1) / Real.log x ^ 2) (interior (Set.Ici a)) x := by
  rw [interior_Ici] at hx
  have hx_gt : a < x := Set.mem_Ioi.1 hx
  have hx0 : x ≠ 0 := by linarith
  have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
  have h := (hasDerivAt_id x).div (Real.hasDerivAt_log hx0) hlogx
  have hsimp : (1 * Real.log x - x * x⁻¹) / Real.log x ^ 2 =
      (Real.log x - 1) / Real.log x ^ 2 := by
    rw [one_mul, mul_inv_cancel₀ hx0]
  exact (hsimp ▸ h).hasDerivWithinAt

private lemma div_logb_two_monoOn :
    MonotoneOn (fun x : ℝ => x / Real.logb 2 x) (Set.Ici 4) :=
  (Real.div_logb_monoOn one_lt_two).mono fun _ hx =>
    Real.exp_one_lt_three.le.trans (by linarith [Set.mem_Ici.1 hx])

private lemma div_logb_two_concaveOn :
    ConcaveOn ℝ (Set.Ici 8) (fun x : ℝ => x / Real.logb 2 x) := by
  have hconv : Convex ℝ (Set.Ici (8 : ℝ)) := convex_Ici 8
  have hcont : ContinuousOn (fun x : ℝ => x / Real.log x) (Set.Ici 8) :=
    continuousOn_id.div (Real.continuousOn_log.mono fun x hx => by
      have := Set.mem_Ici.1 hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith)
      fun x hx => (Real.log_pos (by linarith [Set.mem_Ici.1 hx])).ne'
  let f' : ℝ → ℝ := fun x => (Real.log x - 1) / Real.log x ^ 2
  let f'' : ℝ → ℝ := fun x => x⁻¹ * Real.log x * (2 - Real.log x) / (Real.log x ^ 2) ^ 2
  have hf' : ∀ x ∈ interior (Set.Ici (8 : ℝ)),
      HasDerivWithinAt (fun y : ℝ => y / Real.log y) (f' x) (interior (Set.Ici 8)) x :=
    fun x hx => hasDerivWithinAt_div_log (by norm_num) hx
  have hf'' : ∀ x ∈ interior (Set.Ici (8 : ℝ)),
      HasDerivWithinAt f' (f'' x) (interior (Set.Ici 8)) x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx8 : 8 < x := hx
    have hx0 : x ≠ 0 := by linarith
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have h1 : HasDerivAt (fun y => Real.log y - 1) x⁻¹ x :=
      (Real.hasDerivAt_log hx0).sub_const 1
    have h2 : HasDerivAt (fun y => Real.log y ^ 2) (2 * Real.log x ^ 1 * x⁻¹) x :=
      (Real.hasDerivAt_log hx0).pow 2
    have hq := h1.div h2 (pow_ne_zero 2 hlogx)
    have hsimp : (x⁻¹ * Real.log x ^ 2 - (Real.log x - 1) * (2 * Real.log x ^ 1 * x⁻¹)) /
        (Real.log x ^ 2) ^ 2 = f'' x := by
      simp only [pow_one]
      ring
    exact (hsimp ▸ hq).hasDerivWithinAt
  have hf''0 : ∀ x ∈ interior (Set.Ici (8 : ℝ)), f'' x ≤ 0 := by
    intro x hx
    rw [interior_Ici] at hx
    have hx8 : 8 < x := hx
    have hlogx : 2 < Real.log x := by real_log [hx8, Real.log_two_gt_d9]
    have hnum : x⁻¹ * Real.log x * (2 - Real.log x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (inv_nonneg.2 (by linarith)) (by linarith)) (by linarith)
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)
  have hg : ConcaveOn ℝ (Set.Ici 8) (fun x : ℝ => x / Real.log x) :=
    concaveOn_of_hasDerivWithinAt2_nonpos hconv hcont hf' hf'' hf''0
  have hsmul := hg.smul (Real.log_pos one_lt_two).le
  simpa only [smul_eq_mul, ← div_log_eq_div_logb_mul] using hsmul

private lemma div_logb_two_mid_le {x y : ℝ} (hx : 8 ≤ x) (hy : 8 ≤ y) :
    x / Real.logb 2 x + y / Real.logb 2 y ≤
      2 * (((x + y) / 2) / Real.logb 2 ((x + y) / 2)) := by
  have h := div_logb_two_concaveOn.2 (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hy)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have heq : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = (x + y) / 2 := by ring
  rw [heq] at h
  linarith

private lemma logb_two_one_sub_two_div_ge {L : ℝ} (hL : 11 ≤ L) :
    -4 / L ≤ Real.logb 2 (1 - 2 / L) := by
  have hL0 : 0 < L := by linarith
  have h1u : 0 < 1 - 2 / L := by
    rw [sub_pos, div_lt_one hL0]
    linarith
  have hlog_ge : -(11 / 9 : ℝ) * (2 / L) ≤ Real.log (1 - 2 / L) := by
    have hbase := Real.one_sub_inv_le_log_of_pos h1u
    have h911 : (9 / 11 : ℝ) ≤ 1 - 2 / L := by
      have : 2 / L ≤ 2 / 11 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
      linarith
    have hinv : (1 - 2 / L)⁻¹ ≤ 11 / 9 := by
      rw [inv_le_comm₀ h1u (by norm_num)]
      linarith
    have hstep : -(11 / 9 : ℝ) * (2 / L) ≤ 1 - (1 - 2 / L)⁻¹ := by
      have hpos : 0 ≤ 2 / L := by positivity
      have hmul : (1 - 2 / L)⁻¹ * (2 / L) ≤ (11 / 9 : ℝ) * (2 / L) :=
        mul_le_mul_of_nonneg_right hinv hpos
      have hL2 : L - 2 ≠ 0 := by linarith
      have hsub : 1 - 2 / L = (L - 2) / L := by
        field_simp [hL0.ne']
      have hid : 1 - (1 - 2 / L)⁻¹ = -((1 - 2 / L)⁻¹ * (2 / L)) := by
        rw [hsub]
        field_simp [hL0.ne', hL2]
        ring
      linarith
    exact hstep.trans hbase
  have hlog2 : (11 / 18 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.logb]
  have hneg : -(11 / 9 : ℝ) * (2 / L) ≤ 0 := by
    have : 0 ≤ 2 / L := by positivity
    nlinarith
  have hdiv1 : (-(11 / 9 : ℝ) * (2 / L)) / (11 / 18 : ℝ) ≤
      (-(11 / 9 : ℝ) * (2 / L)) / Real.log 2 := by
    rw [div_le_div_iff₀ (by norm_num) hlog2_pos]
    nlinarith
  have hdiv2 : (-(11 / 9 : ℝ) * (2 / L)) / Real.log 2 ≤ Real.log (1 - 2 / L) / Real.log 2 :=
    div_le_div_of_nonneg_right hlog_ge hlog2_pos.le
  have hcalc : (-(11 / 9 : ℝ) * (2 / L)) / (11 / 18 : ℝ) = -4 / L := by
    field_simp [hL0.ne']
    ring
  linarith

private lemma pow_three_lt_two_pow : ∀ k : ℕ, 11 ≤ k → (k + 1) ^ 3 < 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1 + 1) ^ 3 ≤ 2 * (k + 1) ^ 3 := by
      zify
      have hk1 : (11 : ℤ) ≤ k := by exact_mod_cast hk
      have hk2 : (121 : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith
      have hk3 : (1331 : ℤ) ≤ (k : ℤ) ^ 3 := by nlinarith
      have hk3_ge : 6 * (k : ℤ) + 6 ≤ (k : ℤ) ^ 3 := by
        have hmul : (0 : ℤ) ≤ (k : ℤ) * ((k : ℤ) ^ 2 - 6) - 6 := by nlinarith
        linarith
      have hdiff : 2 * ((k : ℤ) + 1) ^ 3 - ((k : ℤ) + 1 + 1) ^ 3 =
          (k : ℤ) ^ 3 - 6 * (k : ℤ) - 6 := by ring
      linarith
    calc
      (k + 1 + 1) ^ 3 ≤ 2 * (k + 1) ^ 3 := hstep
      _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = 2 ^ (k + 1) := by ring

private lemma rpow_three_lt_of_eleven_le_logb {m : ℕ} (hL : 11 ≤ Real.logb 2 m) :
    Real.logb 2 m ^ 3 < (m : ℝ) := by
  set L : ℝ := Real.logb 2 m
  set k : ℕ := Nat.floor L
  have hk11 : 11 ≤ k := Nat.le_floor hL
  have hm0 : (0 : ℝ) < m := by
    by_contra hm_le
    have hm_zero : m = 0 :=
      Nat.cast_eq_zero.1 (le_antisymm (not_lt.1 hm_le) (Nat.cast_nonneg m))
    simp only [L, hm_zero, Nat.cast_zero, Real.logb_zero] at hL
    linarith
  have hLk : L < (k : ℝ) + 1 := Nat.lt_floor_add_one L
  have hkL : (k : ℝ) ≤ L := Nat.floor_le (by linarith)
  have hL0 : 0 ≤ L := by linarith
  have hL3 : L ^ 3 < ((k + 1 : ℕ) : ℝ) ^ 3 := by
    push_cast
    exact pow_lt_pow_left₀ hLk hL0 (by norm_num)
  have h2k : ((k + 1 : ℕ) : ℝ) ^ 3 < (2 : ℝ) ^ k := by
    exact_mod_cast pow_three_lt_two_pow k hk11
  have h2L : (2 : ℝ) ^ k ≤ (m : ℝ) := by real_log [L, Real.logb, hkL]
  linarith

private lemma hpvEdgeBound_ge_succ_of_le_pow {c m : ℕ} (hc : 10 ≤ c) (hm : m ≤ 2 ^ (c - 1)) :
    m + 1 ≤ hpvEdgeBound c m := by
  by_cases hm256 : m < 256
  · rw [hpvEdgeBound_of_lt hm256]
  · have hm_ge : 256 ≤ m := Nat.not_lt.1 hm256
    rw [hpvEdgeBound_of_le hm_ge]
    refine Nat.le_floor ?_
    have hm1 : (1 : ℝ) < m := by cast_linarith
    have hlog_pos : 0 < Real.logb 2 m := Real.logb_pos one_lt_two hm1
    rw [le_div_iff₀ hlog_pos]
    by_cases hcm : c - 1 ≤ m
    · have hlog_le : Real.logb 2 m ≤ (c : ℝ) - 1 := by
        real_log [Real.logb, show (m : ℝ) ≤ (2 : ℝ) ^ (c - 1) by exact_mod_cast hm,
          show ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]]
      have hcm_r : (c : ℝ) - 1 ≤ m := by cast_linarith [show c ≤ m + 1 by omega]
      cast_nlinarith
    · have hm_lt : m < c - 1 := Nat.not_le.1 hcm
      have hsq : m ^ 2 < 2 ^ (c - 1) :=
        (Nat.pow_lt_pow_left hm_lt (by norm_num)).trans_le (Nat.sq_le_two_pow (by omega))
      have hlog_lt : 2 * Real.logb 2 m < (c : ℝ) := by
        real_log [Real.logb, show (m : ℝ) ^ 2 < (2 : ℝ) ^ (c - 1) by exact_mod_cast hsq,
          show ((c - 1 : ℕ) : ℝ) ≤ c by exact_mod_cast Nat.sub_le c 1]
      cast_nlinarith

private lemma eleven_lt_logb_two {m : ℕ} (hm : 2048 < m) :
    11 < Real.logb 2 m := by
  real_log [Real.logb, show (2048 : ℝ) < m by exact_mod_cast hm]

private lemma lt_2048_of_pow_lt {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ^ (2 * d + 9) < m) :
    2048 < m := by
  have : 2 ^ 11 ≤ 2 ^ (2 * d + 9) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private lemma mul_half_div_logb_sub_one_le {c m : ℕ} (hm : 2048 < m) :
    (c : ℝ) * ((m : ℝ) / 2) / (Real.logb 2 m - 1) ≤
      (9 / 16 : ℝ) * ((c : ℝ) * m / Real.logb 2 m) := by
  set L : ℝ := Real.logb 2 m
  have hL11 : 11 < L := eleven_lt_logb_two hm
  have hL0 : 0 < L := by linarith
  have hL1_pos : 0 < L - 1 := by linarith
  have h89 : (8 / 9 : ℝ) * L < L - 1 := by linarith
  rw [div_le_iff₀ hL1_pos]
  have hmul := mul_le_mul_of_nonneg_left h89.le
    (by positivity : 0 ≤ (9 / 16 : ℝ) * ((c : ℝ) * m / L))
  have heq1 : (9 / 16 : ℝ) * ((c : ℝ) * m / L) * ((8 / 9 : ℝ) * L) =
      (c : ℝ) * ((m : ℝ) / 2) := by
    field_simp [hL0.ne']
    ring
  linarith

private lemma hpvEdgeBound_half_le {c m k : ℕ} (hc : 12 ≤ c) (hm : 2048 < m)
    (hk : k ≤ m / 2) :
    (hpvEdgeBound c k : ℝ) ≤
      (c : ℝ) * ((m : ℝ) / 2) / (Real.logb 2 m - 1) := by
  have hm2_ge : (1024 : ℝ) ≤ (m : ℝ) / 2 := by cast_linarith
  have hlog2 : Real.logb 2 ((m : ℝ) / 2) = Real.logb 2 m - 1 := by
    rw [Real.logb_div (by cast_linarith) (by norm_num), Real.logb_self_eq_one one_lt_two]
  have hL_gt11 : 11 < Real.logb 2 m := eleven_lt_logb_two hm
  have hm2_mono : (1024 : ℝ) / 10 ≤ ((m : ℝ) / 2) / (Real.logb 2 m - 1) := by
    have h1024 : Real.logb 2 1024 = 10 := by real_log [Real.logb]
    rw [← h1024, ← hlog2]
    exact div_logb_two_monoOn (Set.mem_Ici.2 (by norm_num))
      (Set.mem_Ici.2 (by linarith)) hm2_ge
  by_cases hk256 : k < 256
  · rw [hpvEdgeBound_of_lt hk256]
    have hmul : 256 ≤ (c : ℝ) * (((m : ℝ) / 2) / (Real.logb 2 m - 1)) := by cast_nlinarith
    have heq : (c : ℝ) * (((m : ℝ) / 2) / (Real.logb 2 m - 1)) =
        (c : ℝ) * ((m : ℝ) / 2) / (Real.logb 2 m - 1) := by ring
    cast_linarith
  · have hk_ge : 256 ≤ k := Nat.not_lt.1 hk256
    have hk_le_half : (k : ℝ) ≤ (m : ℝ) / 2 := by
      have hdiv := Nat.div_mul_le_self m 2
      cast_linarith
    have hmono := div_logb_two_monoOn (Set.mem_Ici.2 (by cast_linarith))
      (Set.mem_Ici.2 (by linarith)) hk_le_half
    dsimp only at hmono
    rw [hlog2] at hmono
    have hc0 : (0 : ℝ) ≤ c := by positivity
    calc
      (hpvEdgeBound c k : ℝ) ≤ (c : ℝ) * ((k : ℝ) / Real.logb 2 k) := by
        simpa only [mul_div_assoc] using hpvEdgeBound_le_mul_div_logb hk_ge
      _ ≤ (c : ℝ) * (((m : ℝ) / 2) / (Real.logb 2 m - 1)) :=
        mul_le_mul_of_nonneg_left hmono hc0
      _ = (c : ℝ) * ((m : ℝ) / 2) / (Real.logb 2 m - 1) := by ring

private lemma hpvEdgeBound_step_case1 {c m m₁ m₂ u : ℕ} (hc : 12 ≤ c) (hm : 2048 < m)
    (hm₁ : m₁ ≤ m / 2) (hm₂ : m₂ ≤ m / 2)
    (hu : u ≤ Nat.floor (2 * (m : ℝ) / Real.logb 2 m)) :
    u + max (hpvEdgeBound c m₁) (hpvEdgeBound c m₂) ≤ hpvEdgeBound c m := by
  rw [hpvEdgeBound_of_le (by omega : 256 ≤ m)]
  refine Nat.le_floor ?_
  set L : ℝ := Real.logb 2 m
  have hL0 : 0 < L := by linarith [eleven_lt_logb_two hm]
  have hu_le : (u : ℝ) ≤ 2 * m / L := by
    have hu_r : (u : ℝ) ≤ (Nat.floor (2 * (m : ℝ) / L) : ℝ) := by exact_mod_cast hu
    exact hu_r.trans (Nat.floor_le (by positivity))
  have hm₁_b := hpvEdgeBound_half_le hc hm hm₁
  have hm₂_b := hpvEdgeBound_half_le hc hm hm₂
  have hmax : ((max (hpvEdgeBound c m₁) (hpvEdgeBound c m₂) : ℕ) : ℝ) ≤
      (c : ℝ) * ((m : ℝ) / 2) / (L - 1) := by
    rw [Nat.cast_max]
    exact max_le hm₁_b hm₂_b
  have hhalf_le := mul_half_div_logb_sub_one_le (c := c) hm
  have hc12 : (12 : ℝ) ≤ c := by exact_mod_cast hc
  have hsum : (u : ℝ) + (max (hpvEdgeBound c m₁) (hpvEdgeBound c m₂) : ℕ) ≤
      (2 + 9 / 16 * (c : ℝ)) * (m / L) := by
    calc
      (u : ℝ) + (max (hpvEdgeBound c m₁) (hpvEdgeBound c m₂) : ℕ)
          ≤ 2 * m / L + (9 / 16 : ℝ) * ((c : ℝ) * m / L) :=
        add_le_add hu_le (hmax.trans hhalf_le)
      _ = (2 + 9 / 16 * (c : ℝ)) * (m / L) := by ring
  have hrem : (2 + 9 / 16 * (c : ℝ)) * (m / L) ≤ (c : ℝ) * m / L := by
    have hcoeff : 2 + 9 / 16 * (c : ℝ) ≤ c := by linarith
    have hmL : 0 ≤ (m : ℝ) / L := by positivity
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right hcoeff hmL
  rw [Nat.cast_add, Nat.cast_max]
  rw [Nat.cast_max] at hsum
  exact hsum.trans hrem

private lemma half_sub_div_logb_le {m : ℕ} (hm : 2048 < m) :
    let L : ℝ := Real.logb 2 m
    2 * (((m : ℝ) * (1 - 2 / L) / 2) / Real.logb 2 ((m : ℝ) * (1 - 2 / L) / 2)) ≤
      ((m : ℝ) / L) * (1 - 1 / (2 * L)) := by
  intro L
  have hL11 : 11 < L := eleven_lt_logb_two hm
  have hL0 : 0 < L := by linarith
  have h1u_pos : 0 < 1 - 2 / L := by
    have : 2 / L < 2 / 11 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hL11
    linarith
  have hlog_denom : L * (1 - 3 / (2 * L)) < Real.logb 2 ((m : ℝ) * (1 - 2 / L) / 2) := by
    have hm_pos : (0 : ℝ) < m := by cast_linarith
    have hm0 : (m : ℝ) * (1 - 2 / L) ≠ 0 := by positivity
    rw [Real.logb_div hm0 (by norm_num), Real.logb_mul hm_pos.ne' h1u_pos.ne',
      Real.logb_self_eq_one one_lt_two]
    have h4L := logb_two_one_sub_two_div_ge hL11.le
    have h4L' : 4 / L < 1 / 2 := by rw [div_lt_iff₀ hL0]; linarith
    have hneg4 : (-4 : ℝ) / L = -(4 / L) := by ring
    have heq : L * (1 - 3 / (2 * L)) = L - 3 / 2 := by field_simp [hL0.ne']
    change L * (1 - 3 / (2 * L)) < L + Real.logb 2 (1 - 2 / L) - 1
    linarith
  have hden_pos : 0 < L * (1 - 3 / (2 * L)) := by
    have : L * (1 - 3 / (2 * L)) = L - 3 / 2 := by field_simp [hL0.ne']
    linarith
  have hfrac1 : 2 * (((m : ℝ) * (1 - 2 / L) / 2) / Real.logb 2 ((m : ℝ) * (1 - 2 / L) / 2)) ≤
      ((m : ℝ) * (1 - 2 / L)) / (L * (1 - 3 / (2 * L))) := by
    rw [show 2 * (((m : ℝ) * (1 - 2 / L) / 2) / Real.logb 2 ((m : ℝ) * (1 - 2 / L) / 2)) =
        ((m : ℝ) * (1 - 2 / L)) / Real.logb 2 ((m : ℝ) * (1 - 2 / L) / 2) by ring]
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hlog_denom.le
  have hfrac2 : ((m : ℝ) * (1 - 2 / L)) / (L * (1 - 3 / (2 * L))) ≤
      ((m : ℝ) / L) * (1 - 1 / (2 * L)) := by
    rw [← div_mul_div_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h32L : 0 < 1 - 3 / (2 * L) := by
      have : 3 / (2 * L) < 3 / 22 :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
      linarith
    rw [div_le_iff₀ h32L]
    have hsq_pos : 0 ≤ 3 / (4 * L ^ 2) := by positivity
    have hid : (1 - 1 / (2 * L)) * (1 - 3 / (2 * L)) = 1 - 2 / L + 3 / (4 * L ^ 2) := by
      field_simp [hL0.ne']
      ring
    linarith
  exact hfrac1.trans hfrac2

private lemma hpvEdgeBound_step_case2a {d m m₁ m₂ u : ℕ} (hd : 1 ≤ d)
    (hm : 2 ^ (2 * d + 9) < m) (hpart : m₁ + m₂ + u ≤ m)
    (hm₁ : 256 ≤ m₁) (hm₂ : 256 ≤ m₂)
    (hu : Nat.floor (2 * (m : ℝ) / Real.logb 2 m) < u) :
    hpvEdgeBound (2 * d + 10) m₁ + hpvEdgeBound (2 * d + 10) m₂ + d ≤
      hpvEdgeBound (2 * d + 10) m := by
  set c : ℕ := 2 * d + 10
  have hm2048 : 2048 < m := lt_2048_of_pow_lt hd hm
  rw [hpvEdgeBound_of_le (by omega : 256 ≤ m)]
  refine Nat.le_floor ?_
  set L : ℝ := Real.logb 2 m
  have hL_gt_c1 : ((2 * d + 9 : ℕ) : ℝ) < L := by
    real_log [L, Real.logb, show (2 : ℝ) ^ (2 * d + 9) < m by exact_mod_cast hm]
  have hL11 : 11 < L := eleven_lt_logb_two hm2048
  have hL0 : 0 < L := by linarith
  have hu_gt : 2 * (m : ℝ) / L < u :=
    (Nat.lt_floor_add_one (2 * (m : ℝ) / L)).trans_le (by exact_mod_cast hu)
  set M : ℕ := m₁ + m₂
  have hM512 : 512 ≤ M := by omega
  have hM_lt : (M : ℝ) < m * (1 - 2 / L) := by
    have heq : (m : ℝ) * (1 - 2 / L) = m - 2 * m / L := by ring
    cast_linarith
  have hmid := div_logb_two_mid_le (x := (m₁ : ℝ)) (y := (m₂ : ℝ))
    (by cast_linarith) (by cast_linarith)
  have hM_half : ((m₁ : ℝ) + m₂) / 2 = (M : ℝ) / 2 := by simp only [M, Nat.cast_add]
  rw [hM_half] at hmid
  have hm12L : 4 ≤ (m : ℝ) * (1 - 2 / L) / 2 := by
    have h1u : 9 / 11 ≤ 1 - 2 / L := by
      have : 2 / L ≤ 2 / 11 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL11.le
      linarith
    cast_nlinarith
  have hmono := div_logb_two_monoOn (Set.mem_Ici.2 (by cast_linarith))
    (Set.mem_Ici.2 hm12L) (by linarith : (M : ℝ) / 2 ≤ m * (1 - 2 / L) / 2)
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have hbound1 : (hpvEdgeBound c m₁ : ℝ) + hpvEdgeBound c m₂ ≤
      (c : ℝ) * m / L - (c : ℝ) * m / (2 * L ^ 2) := by
    have hb1 := hpvEdgeBound_le_mul_div_logb (c := c) hm₁
    have hb2 := hpvEdgeBound_le_mul_div_logb (c := c) hm₂
    calc
      (hpvEdgeBound c m₁ : ℝ) + hpvEdgeBound c m₂
          ≤ (c : ℝ) * (m₁ / Real.logb 2 m₁ + m₂ / Real.logb 2 m₂) := by
            linarith [show (c : ℝ) * m₁ / Real.logb 2 m₁ = (c : ℝ) * (m₁ / Real.logb 2 m₁) by ring,
              show (c : ℝ) * m₂ / Real.logb 2 m₂ = (c : ℝ) * (m₂ / Real.logb 2 m₂) by ring]
      _ ≤ (c : ℝ) * (2 * (((M : ℝ) / 2) / Real.logb 2 ((M : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left hmid hc0
      _ ≤ (c : ℝ) * (2 * ((m * (1 - 2 / L) / 2) / Real.logb 2 (m * (1 - 2 / L) / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (by norm_num)) hc0
      _ ≤ (c : ℝ) * ((m / L) * (1 - 1 / (2 * L))) :=
        mul_le_mul_of_nonneg_left (half_sub_div_logb_le hm2048) hc0
      _ = (c : ℝ) * m / L - (c : ℝ) * m / (2 * L ^ 2) := by ring
  have hd_lt : (d : ℝ) < (c : ℝ) * m / (2 * L ^ 2) := by
    have h1 : (c : ℝ) * L / 2 < (c : ℝ) * m / (2 * L ^ 2) := by
      rw [lt_div_iff₀ (by positivity : 0 < 2 * L ^ 2)]
      rw [show (c : ℝ) * L / 2 * (2 * L ^ 2) = (c : ℝ) * L ^ 3 by ring]
      exact mul_lt_mul_of_pos_left (rpow_three_lt_of_eleven_le_logb hL11.le) (by positivity)
    have hd_r : (d : ℝ) < (c : ℝ) * L / 2 := by
      have hc_eq : c = 2 * d + 10 := rfl
      cast_nlinarith
    linarith
  cast_linarith

private lemma hpvEdgeBound_step_case2b {d m m₁ m₂ : ℕ} (hd : 1 ≤ d)
    (hm : 2 ^ (2 * d + 9) < m) (hm₁ : m₁ ≤ m / 2) (hm₂ : m₂ ≤ m / 2)
    (hsmall : m₁ < 256 ∨ m₂ < 256) :
    hpvEdgeBound (2 * d + 10) m₁ + hpvEdgeBound (2 * d + 10) m₂ + d ≤
      hpvEdgeBound (2 * d + 10) m := by
  set c : ℕ := 2 * d + 10
  have hc12 : 12 ≤ c := by omega
  have hm2048 : 2048 < m := lt_2048_of_pow_lt hd hm
  rw [hpvEdgeBound_of_le (by omega : 256 ≤ m)]
  refine Nat.le_floor ?_
  set L : ℝ := Real.logb 2 m
  have hhalf_le := mul_half_div_logb_sub_one_le (c := c) hm2048
  have hsum_r : (hpvEdgeBound c m₁ : ℝ) + hpvEdgeBound c m₂ ≤
      256 + (9 / 16 : ℝ) * ((c : ℝ) * m / L) := by
    rcases hsmall with h1 | h2
    · rw [hpvEdgeBound_of_lt h1]
      have hk : ((m₁ + 1 : ℕ) : ℝ) ≤ 256 := by exact_mod_cast h1
      have hm2_b := hpvEdgeBound_half_le hc12 hm2048 hm₂
      linarith
    · rw [hpvEdgeBound_of_lt h2]
      have hk : ((m₂ + 1 : ℕ) : ℝ) ≤ 256 := by exact_mod_cast h2
      have hm1_b := hpvEdgeBound_half_le hc12 hm2048 hm₁
      linarith
  have hm_r : (2048 : ℝ) < m := by exact_mod_cast hm2048
  have hmL_ge : (2048 / 11 : ℝ) ≤ (m : ℝ) / L := by
    have h2048 : Real.logb 2 2048 = 11 := by real_log [Real.logb]
    rw [← h2048]
    exact div_logb_two_monoOn (Set.mem_Ici.2 (by norm_num))
      (Set.mem_Ici.2 (by linarith)) hm_r.le
  have hc_eq : (c : ℝ) = 2 * (d : ℝ) + 10 := by
    dsimp only [c]
    push_cast
    ring
  have hd_r : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hmul : (7 / 16 : ℝ) * (c : ℝ) * (2048 / 11 : ℝ) ≤
      (7 / 16 : ℝ) * (c : ℝ) * (m / L) :=
    mul_le_mul_of_nonneg_left hmL_ge (by positivity)
  have hmul_eq : (7 / 16 : ℝ) * (c : ℝ) * (m / L) = (7 / 16 : ℝ) * ((c : ℝ) * m / L) := by ring
  have hnum : 256 + (d : ℝ) ≤ (7 / 16 : ℝ) * (c : ℝ) * (2048 / 11 : ℝ) := by nlinarith
  have htail : 256 + (d : ℝ) ≤ (7 / 16 : ℝ) * ((c : ℝ) * m / L) := by linarith
  cast_linarith

/-! ## Induced subgraphs and topological order -/

private def induce {V : Type*} (G : Digraph V) (S : Finset V) : Digraph S where
  Adj u v := G.Adj u.val v.val

private lemma wellFounded_induce {V : Type*} {G : Digraph V} (hG : WellFounded G.Adj)
    (S : Finset V) : WellFounded (induce G S).Adj :=
  InvImage.wf Subtype.val hG

private lemma ncard_induce_adj_le {V : Type*} [Finite V] {G : Digraph V} {d : ℕ}
    (hd : ∀ v, {u | G.Adj u v}.ncard ≤ d) (S : Finset V) (v : S) :
    {u : S | (induce G S).Adj u v}.ncard ≤ d := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (hd v.val)
  rintro _ ⟨u, hu, rfl⟩
  exact hu

private lemma ncard_edges_le_mul {V : Type*} [Fintype V] {G : Digraph V} {d : ℕ}
    (hd : ∀ v, {u | G.Adj u v}.ncard ≤ d) :
    {p : V × V | G.Adj p.1 p.2}.ncard ≤ d * Fintype.card V := by
  classical
  have hcard : {p : V × V | G.Adj p.1 p.2}.ncard =
      (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rw [hcard]
  have hsum : (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2).card =
      ∑ v : V, (Finset.univ.filter fun u : V => G.Adj u v).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, hp]
    · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Prod.ext h.2 h.1
    · intro ⟨v, u⟩ h
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h
      exact ⟨(u, v), by simp only [Finset.mem_filter, Finset.mem_univ, true_and, h], rfl⟩
  rw [hsum]
  calc
    ∑ v : V, (Finset.univ.filter fun u : V => G.Adj u v).card
        ≤ ∑ _v : V, d := by
      refine Finset.sum_le_sum fun v _ => ?_
      have hsub := hd v
      rw [← Set.ncard_coe_finset]
      convert hsub using 2
      ext u
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    _ = d * Fintype.card V := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private lemma exists_topological_order {V : Type*} [Fintype V] {G : Digraph V}
    (hG : WellFounded G.Adj) :
    ∃ ord : V ≃ Fin (Fintype.card V), ∀ {u v}, G.Adj u v → (ord u).val < (ord v).val := by
  classical
  obtain ⟨l, hl_nd, hl_mem, hl_pw⟩ :=
    exists_topological_list hG.transGen.irrefl Finset.univ
  have hlen : l.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hl_nd]
    congr 1
    ext x
    simp only [List.mem_toFinset, hl_mem]
  let e : Fin (Fintype.card V) ≃ V :=
    Equiv.ofBijective (fun i => l[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm))
      ⟨fun i j hij => Fin.ext (hl_nd.getElem_inj_iff.1 hij),
       fun v => by
         obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hl_mem v).2 (Finset.mem_univ v))
         exact ⟨⟨i, Nat.lt_of_lt_of_eq hi hlen⟩, rfl⟩⟩
  refine ⟨e.symm, fun {u v} huv => ?_⟩
  by_contra hle
  rcases Nat.eq_or_lt_of_le (Nat.not_lt.1 hle) with heq | hlt
  · exact hG.irrefl.irrefl u ((e.symm.injective (Fin.ext heq)) ▸ huv)
  · have hno := List.pairwise_iff_getElem.1 hl_pw (e.symm v).val (e.symm u).val
      (Nat.lt_of_lt_of_eq (e.symm v).isLt hlen.symm)
      (Nat.lt_of_lt_of_eq (e.symm u).isLt hlen.symm) hlt
    change ¬ Relation.TransGen G.Adj (e (e.symm u)) (e (e.symm v)) at hno
    rw [e.apply_symm_apply, e.apply_symm_apply] at hno
    exact hno (.single huv)

/-! ## Ancestor bound, induced-walk lifting, and prefix-split combinators -/

private lemma mTr_lift_induce {V : Type*} [DecidableEq V] {G : Digraph V}
    (S : Finset V) (F : Finset V)
    (hF : ∀ (u : V) (v : S), G.Adj u v.val → u ∈ S ∨ u ∈ F)
    {s : ℕ} {C D : Finset S} {ms : List (Move S)}
    (h : (blackPebbleGame (induce G S) s).MTr C ms D) :
    ∃ ms', (blackPebbleGame G (s + F.card)).MTr
      (C.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ F) ms'
      (D.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ F) := by
  let emb : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  induction h with
  | refl => exact ⟨[], .refl⟩
  | @stepL C₁ m C₂ _ _ hstep _ ih =>
    obtain ⟨ms', ih⟩ := ih
    have hcard' : (C₂.map emb ∪ F).card ≤ s + F.card :=
      (Finset.card_union_le _ _).trans
        (by rw [Finset.card_map]; exact Nat.add_le_add_right hstep.2 _)
    cases hstep.1 with
    | @place v hv =>
      have hplace : BlackStep G (C₁.map emb ∪ F) (.place v.val) (insert v.val (C₁.map emb ∪ F)) :=
          by
        refine .place fun u hu => ?_
        rcases hF u v hu with huS | huF
        · exact Finset.mem_union_left F (Finset.mem_map_of_mem emb (hv ⟨u, huS⟩ hu))
        · exact Finset.mem_union_right _ huF
      have heq : insert v.val (C₁.map emb ∪ F) = (insert v C₁).map emb ∪ F := by
        rw [Finset.map_insert, Finset.insert_union]
        rfl
      exact ⟨.place v.val :: ms', .stepL ⟨heq ▸ hplace, hcard'⟩ ih⟩
    | @remove v =>
      by_cases hvF : v.val ∈ F
      · have heq : (C₁.erase v).map emb ∪ F = C₁.map emb ∪ F := by
          rw [Finset.map_erase]
          change (C₁.map emb).erase v.val ∪ F = C₁.map emb ∪ F
          exact Finset.erase_union_of_mem hvF (C₁.map emb)
        exact ⟨ms', heq ▸ ih⟩
      · have heq : (C₁.erase v).map emb ∪ F = (C₁.map emb ∪ F).erase v.val := by
          rw [Finset.map_erase]
          change (C₁.map emb).erase v.val ∪ F = (C₁.map emb ∪ F).erase v.val
          rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hvF]
        exact ⟨.remove v.val :: ms', .stepL ⟨heq ▸ .remove, hcard'⟩ ih⟩

private lemma blackPebblable_lift_downward {V : Type*} [DecidableEq V] {G : Digraph V}
    (V₁ : Finset V) (hdown : ∀ u v, G.Adj u v → v ∈ V₁ → u ∈ V₁) {s₁ : ℕ}
    (h₁ : ∀ u : V₁, BlackPebblable (induce G V₁) s₁ u) (u : V₁) :
    BlackPebblable G s₁ u.val := by
  let emb₁ : V₁ ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨ms, C, hC, huC⟩ := h₁ u
  obtain ⟨ms', hms'⟩ := mTr_lift_induce V₁ ∅ (fun x v hx => Or.inl (hdown x v.val hx v.property)) hC
  simp only [Finset.card_empty, add_zero, Finset.map_empty, Finset.union_empty] at hms'
  exact ⟨ms', C.map emb₁, hms', Finset.mem_map_of_mem emb₁ huC⟩

private lemma blackPebblable_edgeCount_add_one {V : Type*} [Finite V] [DecidableEq V]
    {G : Digraph V} (hG : WellFounded G.Adj) (w : V) :
    BlackPebblable G ({p : V × V | G.Adj p.1 p.2}.ncard + 1) w := by
  classical
  let := Fintype.ofFinite V
  let anc : Finset V := Finset.univ.filter fun u : V => Relation.ReflTransGen G.Adj u w
  have hw_anc : w ∈ anc := Finset.mem_filter.2 ⟨Finset.mem_univ w, .refl⟩
  let E : Finset (V × V) := Finset.univ.filter fun p : V × V => G.Adj p.1 p.2
  have hm_eq : E.card = {p : V × V | G.Adj p.1 p.2}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [E, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  have hanc_card : anc.card ≤ {p : V × V | G.Adj p.1 p.2}.ncard + 1 := by
    have hsucc : ∀ u ∈ anc.erase w, ∃ u' : V, G.Adj u u' := by
      intro u hu
      rcases Finset.mem_erase.1 hu with ⟨huw, hu_anc⟩
      have hreach := (Finset.mem_filter.1 hu_anc).2
      rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨u', huu', -⟩
      · exact absurd rfl huw
      · exact ⟨u', huu'⟩
    let f : V → V × V := fun u =>
      (u, if hu : u ∈ anc.erase w then Classical.choose (hsucc u hu) else u)
    have hinj : (anc.erase w).card ≤ E.card := by
      refine Finset.card_le_card_of_injOn f ?_ (fun _ _ _ _ huv => congrArg Prod.fst huv)
      intro u hu
      have hu' : u ∈ anc.erase w := Finset.mem_coe.1 hu
      simp only [f, hu', ↓reduceDIte, E, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact Classical.choose_spec (hsucc u hu')
    rw [← Finset.card_erase_add_one hw_anc, ← hm_eq]
    omega
  have hdown : ∀ u v, G.Adj u v → v ∈ anc → u ∈ anc := fun u v huv hv =>
    Finset.mem_filter.2 ⟨Finset.mem_univ u, .head huv (Finset.mem_filter.1 hv).2⟩
  have hpeb_anc : ∀ u : anc, BlackPebblable (induce G anc) anc.card u := fun u => by
    have := blackPebblable_fintypeCard (wellFounded_induce hG anc) u
    rwa [Fintype.card_coe] at this
  exact (blackPebblable_lift_downward anc hdown hpeb_anc ⟨w, hw_anc⟩).mono hanc_card

private lemma mTr_union_of_forall_blackPebblable {V : Type*} [DecidableEq V] {G : Digraph V}
    {s₁ B : ℕ} (F Q : Finset V)
    (hB : Q.Nonempty → s₁ + F.card + Q.card - 1 ≤ B)
    (hQ : ∀ u ∈ Q, BlackPebblable G s₁ u) :
    ∃ ms, (blackPebbleGame G B).MTr F ms (F ∪ Q) := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨[], by simp only [Finset.union_empty]; exact .refl⟩
  | @insert a Q' haQ' ih =>
    have hB' : Q'.Nonempty → s₁ + F.card + Q'.card - 1 ≤ B := fun hne =>
      Nat.le_trans (by
        have := Finset.card_insert_of_notMem haQ'
        omega) (hB ⟨a, Finset.mem_insert_self a Q'⟩)
    obtain ⟨ms₁, hms₁⟩ := ih hB' fun u hu => hQ u (Finset.mem_insert_of_mem hu)
    have ha_peb := hQ a (Finset.mem_insert_self a Q')
    have hs₁ : 1 ≤ s₁ := ha_peb.one_le
    obtain ⟨ms₂, hms₂⟩ := blackPebblable_iff_exists_mTr_singleton.1 ha_peb
    obtain ⟨ms₃, hms₃⟩ := exists_blackPebbleGame_mTr_union hms₂ (F ∪ Q')
    rw [Finset.empty_union, Finset.singleton_union] at hms₃
    have hbudget : s₁ + (F ∪ Q').card ≤ B := by
      have hB_ins := hB ⟨a, Finset.mem_insert_self a Q'⟩
      finset_card
    have hms₃' := blackPebbleGame_mTr_mono hbudget hms₃
    have heq : insert a (F ∪ Q') = F ∪ insert a Q' := by rw [Finset.union_insert]
    exact ⟨ms₁ ++ ms₃, LTS.MTr.comp _ hms₁ (heq ▸ hms₃')⟩

private lemma blackPebblable_of_split_keep {V : Type*} [DecidableEq V] {G : Digraph V}
    (V₁ V₂ : Finset V) (hpart : ∀ u, u ∈ V₁ ∨ u ∈ V₂)
    (hdown : ∀ u v, G.Adj u v → v ∈ V₁ → u ∈ V₁)
    {s₁ s₂ : ℕ}
    (h₁ : ∀ u : V₁, BlackPebblable (induce G V₁) s₁ u)
    (h₂ : ∀ v : V₂, BlackPebblable (induce G V₂) s₂ v)
    (U : Finset V₁) (hU : ∀ (u : V) (v : V₂), G.Adj u v.val → u ∈ V₂ ∨ u ∈ U.map
      ⟨Subtype.val, Subtype.val_injective⟩)
    (w : V) :
    BlackPebblable G (U.card + max s₁ s₂) w := by
  let emb₁ : V₁ ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hlift₁ : ∀ u : V₁, BlackPebblable G s₁ u.val :=
    blackPebblable_lift_downward V₁ hdown h₁
  rcases hpart w with hw₁ | hw₂
  · exact (hlift₁ ⟨w, hw₁⟩).mono (Nat.le_trans (le_max_left s₁ s₂) (Nat.le_add_left _ _))
  · let F : Finset V := U.map emb₁
    have hF_card : F.card = U.card := Finset.card_map emb₁
    obtain ⟨ms₁, hms₁⟩ := mTr_union_of_forall_blackPebblable (G := G) (s₁ := s₁)
      (B := U.card + max s₁ s₂) ∅ F
      (fun hne => by
        obtain ⟨x, hx⟩ := hne
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hx
        have := (hlift₁ u).one_le
        rw [Finset.card_empty, add_zero, hF_card]
        omega)
      (fun u hu => by
        obtain ⟨u', _, rfl⟩ := Finset.mem_map.1 hu
        exact hlift₁ u')
    rw [Finset.empty_union] at hms₁
    obtain ⟨ms₂, C₂, hC₂, hwC₂⟩ := h₂ ⟨w, hw₂⟩
    obtain ⟨ms₂', hms₂'⟩ := mTr_lift_induce V₂ F hU hC₂
    rw [Finset.map_empty, Finset.empty_union, hF_card] at hms₂'
    have hms₂'' := blackPebbleGame_mTr_mono
      (show s₂ + U.card ≤ U.card + max s₁ s₂ by omega) hms₂'
    refine ⟨ms₁ ++ ms₂', C₂.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ F,
      LTS.MTr.comp _ hms₁ hms₂'', Finset.mem_union_left F (Finset.mem_map_of_mem _ hwC₂)⟩

private lemma blackPebblable_of_split_repebble {V : Type*} [DecidableEq V] {G : Digraph V}
    (V₁ V₂ : Finset V) (hpart : ∀ u, u ∈ V₁ ∨ u ∈ V₂)
    (hdisj : Disjoint V₁ V₂)
    (hdown : ∀ u v, G.Adj u v → v ∈ V₁ → u ∈ V₁)
    {d s₁ s₂ : ℕ} (hd : ∀ v : V₂, {u : V₁ | G.Adj u.val v.val}.ncard ≤ d)
    (h₁ : ∀ u : V₁, BlackPebblable (induce G V₁) s₁ u)
    (h₂ : ∀ v : V₂, BlackPebblable (induce G V₂) s₂ v)
    (w : V) :
    BlackPebblable G (s₁ + s₂ + d) w := by
  classical
  let emb₁ : V₁ ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let emb₂ : V₂ ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hlift₁ : ∀ u : V₁, BlackPebblable G s₁ u.val :=
    blackPebblable_lift_downward V₁ hdown h₁
  rcases hpart w with hw₁ | hw₂
  · exact (hlift₁ ⟨w, hw₁⟩).mono (by omega)
  · obtain ⟨ms₂, C₂, hC₂, hwC₂⟩ := h₂ ⟨w, hw₂⟩
    have key : ∀ {A B : Finset V₂} {ms : List (Move V₂)},
        (blackPebbleGame (induce G V₂) s₂).MTr A ms B → A.card ≤ s₂ →
        ∃ ms', (blackPebbleGame G (s₁ + s₂ + d)).MTr (A.map emb₂) ms' (B.map emb₂) := by
      intro A B ms htr hA
      induction htr with
      | refl => exact ⟨[], .refl⟩
      | @stepL A₁ m A₂ ms_tail _ htr_step _ ih =>
        obtain ⟨ms', ih⟩ := ih htr_step.2
        cases htr_step.1 with
        | @remove v =>
          have hcard' : (Finset.map emb₂ (A₁.erase v)).card ≤ s₁ + s₂ + d := by
            rw [Finset.card_map]
            exact htr_step.2.trans (by omega)
          exact ⟨.remove v.val :: ms', .stepL ⟨Finset.map_erase emb₂ A₁ v ▸ .remove, hcard'⟩ ih⟩
        | @place v hv =>
          by_cases hvA : v ∈ A₁
          · rw [Finset.insert_eq_of_mem hvA] at ih
            exact ⟨ms', ih⟩
          · have hA₁_lt : A₁.card + 1 ≤ s₂ := by
              have hcard_ins := htr_step.2
              rw [Finset.card_insert_of_notMem hvA] at hcard_ins
              exact hcard_ins
            let Uv : Finset V₁ := Finset.univ.filter fun u : V₁ => G.Adj u.val v.val
            let Qv : Finset V := Uv.map emb₁
            have hQv_card : Qv.card ≤ d := by
              rw [Finset.card_map, ← Set.ncard_coe_finset]
              convert hd v using 2
              ext u
              simp only [Uv, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
                Set.mem_ofPred_eq]
            obtain ⟨ms_peb, hms_peb⟩ := mTr_union_of_forall_blackPebblable (G := G) (s₁ := s₁)
              (B := s₁ + s₂ + d) (A₁.map emb₂) Qv
              (fun _ => by rw [Finset.card_map]; omega)
              (fun u hu => by
                obtain ⟨u', _, rfl⟩ := Finset.mem_map.1 hu
                exact hlift₁ u')
            have hplace_v : BlackStep G (A₁.map emb₂ ∪ Qv) (.place v.val)
                (insert v.val (A₁.map emb₂ ∪ Qv)) := by
              refine .place fun u hu => ?_
              rcases hpart u with hu₁ | hu₂
              · refine Finset.mem_union_right _
                  (Finset.mem_map.2 ⟨⟨u, hu₁⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩, rfl⟩)
              · exact Finset.mem_union_left _ (Finset.mem_map_of_mem emb₂ (hv ⟨u, hu₂⟩ hu))
            have hcard_mid : (insert v.val (A₁.map emb₂ ∪ Qv)).card ≤ s₁ + s₂ + d := by
              finset_card
            obtain ⟨ms_clean, hms_clean⟩ := exists_blackPebbleGame_mTr_sdiff (G := G) hcard_mid Qv
            have hclean_eq : insert v.val (A₁.map emb₂ ∪ Qv) \ Qv = (insert v A₁).map emb₂ := by
              rw [Finset.map_insert]
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
                emb₂, Function.Embedding.coeFn_mk]
              constructor
              · rintro ⟨rfl | (⟨y, hyA, rfl⟩ | hQv), hnx⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨y, hyA, rfl⟩
                · exact absurd hQv hnx
              · rintro (rfl | ⟨y, hyA, rfl⟩)
                · refine ⟨Or.inl rfl, fun hQv => ?_⟩
                  obtain ⟨z, _, hzv⟩ := Finset.mem_map.1 hQv
                  exact Finset.disjoint_left.1 hdisj (hzv ▸ z.property) v.property
                · refine ⟨Or.inr (Or.inl ⟨y, hyA, rfl⟩), fun hQv => ?_⟩
                  obtain ⟨z, _, hzy⟩ := Finset.mem_map.1 hQv
                  exact Finset.disjoint_left.1 hdisj (hzy ▸ z.property) y.property
            rw [hclean_eq] at hms_clean
            have hstep_v : (blackPebbleGame G (s₁ + s₂ + d)).MTr
                (A₁.map emb₂ ∪ Qv) (.place v.val :: ms_clean) ((insert v A₁).map emb₂) :=
              .stepL ⟨hplace_v, hcard_mid⟩ hms_clean
            have hstep_comp := LTS.MTr.comp _ hms_peb hstep_v
            exact ⟨ms_peb ++ (.place v.val :: ms_clean) ++ ms',
              LTS.MTr.comp _ hstep_comp ih⟩
    obtain ⟨ms', hms'⟩ := key hC₂ (by simp only [Finset.card_empty, Nat.zero_le])
    rw [Finset.map_empty] at hms'
    exact ⟨ms', C₂.map emb₂, hms', Finset.mem_map_of_mem emb₂ hwC₂⟩

private lemma ncard_induce_edges_eq_card {V : Type*} (G : Digraph V) (S : Finset V)
    (ES : Finset (V × V)) (hES : ∀ p : V × V, p ∈ ES ↔ G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S) :
    {p : S × S | (induce G S).Adj p.1 p.2}.ncard = ES.card := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
  · intro p hp
    simp only [Set.mem_ofPred_eq, induce] at hp
    simp only [Finset.mem_coe, hES]
    exact ⟨hp, p.1.property, p.2.property⟩
  · intro p q _ _ h
    cases p; cases q
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  · intro p hp
    simp only [Finset.mem_coe, hES] at hp
    exact ⟨(⟨p.1, hp.2.1⟩, ⟨p.2, hp.2.2⟩), hp.1, rfl⟩

private lemma exists_prefixCut_index {V : Type*} [Fintype V]
    (ord : V ≃ Fin (Fintype.card V)) (E : Finset (V × V)) (hm : 1 ≤ E.card) :
    ∃ k < Fintype.card V,
      (E.filter fun p : V × V => (ord p.1).val < k ∧ (ord p.2).val < k).card ≤ E.card / 2 ∧
      E.card / 2 <
        (E.filter fun p : V × V => (ord p.1).val < k + 1 ∧ (ord p.2).val < k + 1).card := by
  classical
  let n : ℕ := Fintype.card V
  let prefixEdges (k : ℕ) : Finset (V × V) :=
    E.filter fun p : V × V => (ord p.1).val < k ∧ (ord p.2).val < k
  let Sk : Finset ℕ := (Finset.range (n + 1)).filter fun k => (prefixEdges k).card ≤ E.card / 2
  have h0_mem : 0 ∈ Sk := by
    simp only [Sk, Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and]
    have hempty : prefixEdges 0 = ∅ := by
      ext p
      simp only [prefixEdges, Finset.mem_filter, Nat.not_lt_zero, and_false, Finset.notMem_empty]
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  let k : ℕ := Sk.max' ⟨0, h0_mem⟩
  have hk_mem : k ∈ Sk := Sk.max'_mem ⟨0, h0_mem⟩
  have hk_le_n : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hk_mem).1)
  have hk_card : (prefixEdges k).card ≤ E.card / 2 := (Finset.mem_filter.1 hk_mem).2
  have hn_not : n ∉ Sk := by
    intro hn_mem
    have hfull : prefixEdges n = E := by
      ext p
      simp only [prefixEdges, Finset.mem_filter, and_iff_left_iff_imp]
      intro _
      exact ⟨(ord p.1).isLt, (ord p.2).isLt⟩
    have hle := (Finset.mem_filter.1 hn_mem).2
    rw [hfull] at hle
    omega
  have hk_lt_n : k < n := lt_of_le_of_ne hk_le_n fun heq => hn_not (heq ▸ hk_mem)
  have hk1_gt : E.card / 2 < (prefixEdges (k + 1)).card := by
    by_contra hle
    have hk1_mem : k + 1 ∈ Sk :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), Nat.not_lt.1 hle⟩
    have := Sk.le_max' (k + 1) hk1_mem
    change k + 1 ≤ k at this
    omega
  exact ⟨k, hk_lt_n, hk_card, hk1_gt⟩

private lemma card_boundary_le_cross_edges {V : Type*} {G : Digraph V}
    (V₁ V₂ : Finset V) (U : Finset V₁) (E_cross : Finset (V × V))
    (hU : ∀ u : V₁, u ∈ U → ∃ v : V₂, G.Adj u.val v.val)
    (hE_cross : ∀ p : V × V, p ∈ E_cross ↔ G.Adj p.1 p.2 ∧ p.1 ∈ V₁ ∧ p.2 ∈ V₂) :
    U.card ≤ E_cross.card := by
  classical
  let witnessEdge : V₁ → V × V := fun u =>
    (u.val, if hu : u ∈ U then (Classical.choose (hU u hu)).val else u.val)
  refine Finset.card_le_card_of_injOn witnessEdge ?_
    (fun _ _ _ _ huv => Subtype.ext (congrArg Prod.fst huv))
  intro u hu
  have hu' : u ∈ U := Finset.mem_coe.1 hu
  have hspec := Classical.choose_spec (hU u hu')
  simp only [witnessEdge, hu', ↓reduceDIte, Finset.mem_coe, hE_cross]
  exact ⟨hspec, u.property, (Classical.choose (hU u hu')).property⟩

private lemma exists_prefixSplit {V : Type*} [Finite V] {G : Digraph V}
    (hG : WellFounded G.Adj) (hm : 1 ≤ {p : V × V | G.Adj p.1 p.2}.ncard) :
    ∃ (V₁ V₂ : Finset V) (U : Finset V₁),
      (∀ u, u ∈ V₁ ∨ u ∈ V₂) ∧ Disjoint V₁ V₂ ∧
      (∀ u v, G.Adj u v → v ∈ V₁ → u ∈ V₁) ∧
      (∀ (u : V) (v : V₂), G.Adj u v.val → u ∈ V₂ ∨ u ∈ U.map
        ⟨Subtype.val, Subtype.val_injective⟩) ∧
      {p : V₁ × V₁ | (induce G V₁).Adj p.1 p.2}.ncard ≤
        {p : V × V | G.Adj p.1 p.2}.ncard / 2 ∧
      {p : V₂ × V₂ | (induce G V₂).Adj p.1 p.2}.ncard ≤
        ({p : V × V | G.Adj p.1 p.2}.ncard - 1) / 2 ∧
      {p : V₁ × V₁ | (induce G V₁).Adj p.1 p.2}.ncard +
        {p : V₂ × V₂ | (induce G V₂).Adj p.1 p.2}.ncard + U.card ≤
          {p : V × V | G.Adj p.1 p.2}.ncard := by
  classical
  let := Fintype.ofFinite V
  set m : ℕ := {p : V × V | G.Adj p.1 p.2}.ncard
  obtain ⟨ord, hord⟩ := exists_topological_order hG
  let E : Finset (V × V) := Finset.univ.filter fun p : V × V => G.Adj p.1 p.2
  have hE_card : E.card = m := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [E, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  obtain ⟨k, _, hk_card, hk1_gt⟩ := exists_prefixCut_index ord E (hE_card ▸ hm)
  rw [hE_card] at hk_card hk1_gt
  let V₁ : Finset V := Finset.univ.filter fun u : V => (ord u).val < k
  let V₂ : Finset V := Finset.univ.filter fun u : V => k ≤ (ord u).val
  have hpart : ∀ u, u ∈ V₁ ∨ u ∈ V₂ := fun u => by
    simp only [V₁, V₂, Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_or_ge (ord u).val k
  have hdisj : Disjoint V₁ V₂ := Finset.disjoint_left.2 fun u hu₁ hu₂ => by
    simp only [V₁, V₂, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    omega
  have hdown : ∀ u v, G.Adj u v → v ∈ V₁ → u ∈ V₁ := fun u v huv hv => by
    simp only [V₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact (hord huv).trans hv
  let U : Finset V₁ := Finset.univ.filter fun u : V₁ => ∃ v : V₂, G.Adj u.val v.val
  let emb₁ : V₁ ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hU : ∀ (u : V) (v : V₂), G.Adj u v.val → u ∈ V₂ ∨ u ∈ U.map emb₁ := fun u v huv => by
    rcases hpart u with hu₁ | hu₂
    · exact Or.inr (Finset.mem_map.2
        ⟨⟨u, hu₁⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, v, huv⟩, rfl⟩)
    · exact Or.inl hu₂
  let E₁ : Finset (V × V) := E.filter fun p => p.1 ∈ V₁ ∧ p.2 ∈ V₁
  let E₂ : Finset (V × V) := E.filter fun p => p.1 ∈ V₂ ∧ p.2 ∈ V₂
  let E_cross : Finset (V × V) := E.filter fun p => p.1 ∈ V₁ ∧ p.2 ∈ V₂
  have hm₁_eq : {p : V₁ × V₁ | (induce G V₁).Adj p.1 p.2}.ncard = E₁.card :=
    ncard_induce_edges_eq_card G V₁ E₁
      (fun p => by simp only [E₁, E, Finset.mem_filter, Finset.mem_univ, true_and])
  have hm₂_eq : {p : V₂ × V₂ | (induce G V₂).Adj p.1 p.2}.ncard = E₂.card :=
    ncard_induce_edges_eq_card G V₂ E₂
      (fun p => by simp only [E₂, E, Finset.mem_filter, Finset.mem_univ, true_and])
  have hE_part : E = E₁ ∪ E₂ ∪ E_cross := by
    ext p
    simp only [E₁, E₂, E_cross, E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hp => ?_, fun h => by rcases h with (⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩ <;> exact hp⟩
    rcases hpart p.1 with h1 | h1 <;> rcases hpart p.2 with h2 | h2
    · exact Or.inl (Or.inl ⟨hp, h1, h2⟩)
    · exact Or.inr ⟨hp, h1, h2⟩
    · have hlt := hord hp
      simp only [V₁, V₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    · exact Or.inl (Or.inr ⟨hp, h1, h2⟩)
  have hd12 : Disjoint E₁ E₂ := Finset.disjoint_left.2 fun p hp1 hp2 => by
    simp only [E₁, E₂, Finset.mem_filter] at hp1 hp2
    exact Finset.disjoint_left.1 hdisj hp1.2.1 hp2.2.1
  have hd12c : Disjoint (E₁ ∪ E₂) E_cross := Finset.disjoint_left.2 fun p hp12 hpc => by
    simp only [E₁, E₂, E_cross, Finset.mem_union, Finset.mem_filter] at hp12 hpc
    rcases hp12 with ⟨_, _, h2⟩ | ⟨_, h1, _⟩
    · exact Finset.disjoint_left.1 hdisj h2 hpc.2.2
    · exact Finset.disjoint_left.1 hdisj hpc.2.1 h1
  have hm_split : E₁.card + E₂.card + E_cross.card = m := by
    rw [← hE_card, hE_part, Finset.card_union_of_disjoint hd12c,
      Finset.card_union_of_disjoint hd12]
  have hE₁_eq : E₁ = E.filter fun p => (ord p.1).val < k ∧ (ord p.2).val < k := by
    ext p
    simp only [E₁, V₁, Finset.mem_filter, Finset.mem_univ, true_and]
  have hm₁_le : E₁.card ≤ m / 2 := hE₁_eq ▸ hk_card
  have hpref_sub : (E.filter fun p => (ord p.1).val < k + 1 ∧ (ord p.2).val < k + 1) ⊆
      E₁ ∪ E_cross := fun p hp => by
    simp only [Finset.mem_filter] at hp
    have hlt := hord (Finset.mem_filter.1 hp.1).2
    have hp1 : p.1 ∈ V₁ := Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
    rcases hpart p.2 with hp2 | hp2
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp.1, hp1, hp2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp.1, hp1, hp2⟩)
  have hm₂_le : E₂.card ≤ (m - 1) / 2 := by
    have h1c : (E.filter fun p => (ord p.1).val < k + 1 ∧ (ord p.2).val < k + 1).card ≤
        E₁.card + E_cross.card := by
      finset_card
    omega
  have hU_le : U.card ≤ E_cross.card :=
    card_boundary_le_cross_edges (G := G) V₁ V₂ U E_cross
      (fun u hu => (Finset.mem_filter.1 hu).2)
      (fun p => by simp only [E_cross, E, Finset.mem_filter, Finset.mem_univ, true_and])
  refine ⟨V₁, V₂, U, hpart, hdisj, hdown, hU, hm₁_eq ▸ hm₁_le, hm₂_eq ▸ hm₂_le, ?_⟩
  rw [hm₁_eq, hm₂_eq]
  omega

/-! ## Hopcroft–Paul–Valiant universal upper bound -/

/-- **Hopcroft–Paul–Valiant universal black-pebbling edge bound** ([HopcroftPaulValiant1977]):
every vertex `w` of a finite DAG `G` with maximum in-degree at most `d` and `m` edges is
black-pebblable (in Nordström's no-sliding model, [Nordstrom2015Survey, Definition 1.1]) with
at most `hpvEdgeBound (2 * d + 10) m` pebbles. -/
theorem blackPebblable_hopcroftPaulValiant_edges
    {V : Type*} [Finite V] [DecidableEq V] {G : Digraph V}
    (hG : WellFounded G.Adj) {d : ℕ} (hd : ∀ v, {u | G.Adj u v}.ncard ≤ d) (w : V) :
    BlackPebblable G (hpvEdgeBound (2 * d + 10) {p : V × V | G.Adj p.1 p.2}.ncard) w := by
  have key : ∀ m : ℕ, ∀ {W : Type _} [Finite W] [DecidableEq W] (H : Digraph W),
      WellFounded H.Adj → (∀ v, {u | H.Adj u v}.ncard ≤ d) →
      {p : W × W | H.Adj p.1 p.2}.ncard = m → ∀ x : W,
      BlackPebblable H (hpvEdgeBound (2 * d + 10) m) x := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro W _ _ H hH hdH hm_eq x
      by_cases hbase : m ≤ 2 ^ (2 * d + 9)
      · have hle : m + 1 ≤ hpvEdgeBound (2 * d + 10) m :=
          hpvEdgeBound_ge_succ_of_le_pow (by omega) (by simpa using hbase)
        exact (hm_eq ▸ blackPebblable_edgeCount_add_one hH x).mono hle
      · have hm_gt : 2 ^ (2 * d + 9) < m := Nat.not_le.1 hbase
        have hd_pos : 1 ≤ d := by
          by_contra hd0
          have hdz : d = 0 := by omega
          have hno : ∀ u v : W, ¬ H.Adj u v := fun u v huv => by
            have hle0 := hdz ▸ hdH v
            have hpos : 0 < {u | H.Adj u v}.ncard :=
              Set.ncard_pos (Set.toFinite _) |>.2 ⟨u, huv⟩
            omega
          have hm0 : m = 0 := by
            rw [← hm_eq, Set.ncard_eq_zero]
            ext ⟨u, v⟩
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            exact hno u v
          rw [hm0] at hm_gt
          exact absurd hm_gt (Nat.not_lt_zero _)
        have hm1 : 1 ≤ {p : W × W | H.Adj p.1 p.2}.ncard := by
          have : 2 ^ 11 ≤ 2 ^ (2 * d + 9) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        obtain ⟨V₁, V₂, U, hpart, hdisj, hdown, hU, hm₁_le, hm₂_le, hsum_le⟩ :=
          exists_prefixSplit hH hm1
        rw [hm_eq] at hm₁_le hm₂_le hsum_le
        set m₁ : ℕ := {p : V₁ × V₁ | (induce H V₁).Adj p.1 p.2}.ncard
        set m₂ : ℕ := {p : V₂ × V₂ | (induce H V₂).Adj p.1 p.2}.ncard
        have hm₁_lt : m₁ < m := by omega
        have hm₂_lt : m₂ < m := by omega
        have hih₁ : ∀ u : V₁, BlackPebblable (induce H V₁) (hpvEdgeBound (2 * d + 10) m₁) u :=
          fun u => ih m₁ hm₁_lt (induce H V₁) (wellFounded_induce hH V₁)
            (ncard_induce_adj_le hdH V₁) rfl u
        have hih₂ : ∀ v : V₂, BlackPebblable (induce H V₂) (hpvEdgeBound (2 * d + 10) m₂) v :=
          fun v => ih m₂ hm₂_lt (induce H V₂) (wellFounded_induce hH V₂)
            (ncard_induce_adj_le hdH V₂) rfl v
        have hm2048 : 2048 < m := by
          have : 2 ^ 11 ≤ 2 ^ (2 * d + 9) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hm₁_half : m₁ ≤ m / 2 := hm₁_le
        have hm₂_half : m₂ ≤ m / 2 := hm₂_le.trans (Nat.div_le_div_right (by omega))
        set s : ℕ := Nat.floor (2 * (m : ℝ) / Real.logb 2 m)
        by_cases hu : U.card ≤ s
        · have hpeb := blackPebblable_of_split_keep V₁ V₂ hpart hdown hih₁ hih₂ U hU x
          exact hpeb.mono (hpvEdgeBound_step_case1 (by omega) hm2048 hm₁_half hm₂_half hu)
        · have hu_gt : s < U.card := Nat.not_le.1 hu
          have hpeb := blackPebblable_of_split_repebble V₁ V₂ hpart hdisj hdown
            (fun v => by
              have hle : {u : V₁ | H.Adj u.val v.val}.ncard ≤ {u : W | H.Adj u v.val}.ncard := by
                rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
                refine Set.ncard_le_ncard ?_ (Set.toFinite _)
                rintro _ ⟨u, hu', rfl⟩
                exact hu'
              exact hle.trans (hdH v.val))
            hih₁ hih₂ x
          by_cases hsmall : m₁ < 256 ∨ m₂ < 256
          · exact hpeb.mono (hpvEdgeBound_step_case2b hd_pos hm_gt hm₁_half hm₂_half hsmall)
          · push Not at hsmall
            exact hpeb.mono (hpvEdgeBound_step_case2a hd_pos hm_gt hsum_le
              hsmall.1 hsmall.2 hu_gt)
  exact key _ G hG hd rfl w

/-- **Hopcroft–Paul–Valiant theorem** ([HopcroftPaulValiant1977]): on any finite DAG `G` with
`n ≥ 2` vertices and maximum in-degree at most `d ≥ 1`, every vertex `w` has finite no-sliding
black pebbling price at most `d * (2 * d + 10) * n / log₂ n`. -/
theorem blackPebblingPrice_hopcroftPaulValiant
    {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : WellFounded G.Adj) {d : ℕ} (hd1 : 1 ≤ d) (hd : ∀ v, {u | G.Adj u v}.ncard ≤ d)
    (hn : 2 ≤ Fintype.card V) (w : V) :
    blackPebblingPrice G w ≠ ⊤ ∧
      ((blackPebblingPrice G w).toNat : ℝ) ≤
        (d : ℝ) * (2 * (d : ℝ) + 10) * (Fintype.card V : ℝ) / Real.logb 2 (Fintype.card V) := by
  set n : ℕ := Fintype.card V
  set m : ℕ := {p : V × V | G.Adj p.1 p.2}.ncard
  have hle_n : blackPebblingPrice G w ≤ n := blackPebblingPrice_le_fintypeCard hG w
  refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle_n, ?_⟩
  have hn_pos : (0 : ℝ) < n := by cast_linarith
  have hlogn_pos : 0 < Real.logb 2 n := Real.logb_pos one_lt_two (by cast_linarith)
  have h12 : (12 : ℝ) ≤ (d : ℝ) * (2 * (d : ℝ) + 10) := by cast_nlinarith
  by_cases hn4096 : n ≤ 4096
  · have hprice : ((blackPebblingPrice G w).toNat : ℝ) ≤ n :=
      Nat.cast_le.2 (ENat.toNat_le_of_le_natCast hle_n)
    have hlogn_le : Real.logb 2 n ≤ 12 := by
      real_log [Real.logb, show (n : ℝ) ≤ 4096 by exact_mod_cast hn4096]
    refine hprice.trans ?_
    rw [le_div_iff₀ hlogn_pos]
    calc
      (n : ℝ) * Real.logb 2 n ≤ (n : ℝ) * 12 := mul_le_mul_of_nonneg_left hlogn_le hn_pos.le
      _ ≤ (d : ℝ) * (2 * (d : ℝ) + 10) * n := by nlinarith
  · have hn_gt : 4096 < n := Nat.not_le.1 hn4096
    have hm_le_dn : m ≤ d * n := ncard_edges_le_mul hd
    have hprice_r : ((blackPebblingPrice G w).toNat : ℝ) ≤ hpvEdgeBound (2 * d + 10) m :=
      Nat.cast_le.2 <| ENat.toNat_le_of_le_natCast <|
        blackPebblingPrice_le (blackPebblable_hopcroftPaulValiant_edges hG hd w)
    by_cases hm256 : m < 256
    · have hm1 : ((hpvEdgeBound (2 * d + 10) m : ℕ) : ℝ) ≤ 256 := by
        rw [hpvEdgeBound_of_lt hm256]
        exact_mod_cast hm256
      have h4096 : (4096 : ℝ) / 12 ≤ (n : ℝ) / Real.logb 2 n := by
        have hlog4096 : Real.logb 2 4096 = 12 := by real_log [Real.logb]
        rw [← hlog4096]
        exact div_logb_two_monoOn (Set.mem_Ici.2 (by norm_num))
          (Set.mem_Ici.2 (by cast_linarith)) (by exact_mod_cast hn_gt.le)
      have hprod : 256 ≤ (d : ℝ) * (2 * (d : ℝ) + 10) * ((n : ℝ) / Real.logb 2 n) := by
        have : (12 : ℝ) * (4096 / 12 : ℝ) ≤ (d : ℝ) * (2 * (d : ℝ) + 10) * (n / Real.logb 2 n) :=
          mul_le_mul h12 h4096 (by norm_num) (by positivity)
        linarith
      linarith [show (d : ℝ) * (2 * (d : ℝ) + 10) * ((n : ℝ) / Real.logb 2 n) =
        (d : ℝ) * (2 * (d : ℝ) + 10) * n / Real.logb 2 n by ring]
    · have hm_ge : 256 ≤ m := Nat.not_lt.1 hm256
      have hm_le_dn_r : (m : ℝ) ≤ ((d * n : ℕ) : ℝ) := by exact_mod_cast hm_le_dn
      have hmono := div_logb_two_monoOn (Set.mem_Ici.2 (by cast_linarith))
        (Set.mem_Ici.2 (by cast_linarith)) hm_le_dn_r
      have hdn_pos : (0 : ℝ) < (d * n : ℕ) := by cast_linarith
      have hlog_le : Real.logb 2 n ≤ Real.logb 2 ((d * n : ℕ) : ℝ) := by
        apply Real.logb_le_logb_of_le one_lt_two hn_pos
        cast_nlinarith
      have hdiv_le : ((d * n : ℕ) : ℝ) / Real.logb 2 ((d * n : ℕ) : ℝ) ≤
          ((d * n : ℕ) : ℝ) / Real.logb 2 n :=
        div_le_div_of_nonneg_left hdn_pos.le hlogn_pos hlog_le
      have hb_m := hpvEdgeBound_le_mul_div_logb (c := 2 * d + 10) hm_ge
      have hc_eq : ((2 * d + 10 : ℕ) : ℝ) = 2 * (d : ℝ) + 10 := by push_cast; ring
      have hstep : ((2 * d + 10 : ℕ) : ℝ) * ((m : ℝ) / Real.logb 2 m) ≤
          ((2 * d + 10 : ℕ) : ℝ) * (((d * n : ℕ) : ℝ) / Real.logb 2 n) :=
        mul_le_mul_of_nonneg_left (hmono.trans hdiv_le) (by positivity)
      rw [hc_eq] at hb_m hstep
      have heq1 : (2 * (d : ℝ) + 10) * m / Real.logb 2 m =
          (2 * (d : ℝ) + 10) * ((m : ℝ) / Real.logb 2 m) := by ring
      have heq2 : (2 * (d : ℝ) + 10) * (((d * n : ℕ) : ℝ) / Real.logb 2 n) =
          (d : ℝ) * (2 * (d : ℝ) + 10) * n / Real.logb 2 n := by
        push_cast
        ring
      linarith

/-- **Hopcroft–Paul–Valiant fan-in-2 bound** ([HopcroftPaulValiant1977]): every vertex of a finite
DAG on `n ≥ 2` vertices with maximum in-degree at most `2` has finite no-sliding black pebbling
price at most `28 * n / log₂ n`. -/
theorem blackPebblingPrice_hopcroftPaulValiant_fanInTwo
    {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : WellFounded G.Adj) (hd : ∀ v, {u | G.Adj u v}.ncard ≤ 2)
    (hn : 2 ≤ Fintype.card V) (w : V) :
    blackPebblingPrice G w ≠ ⊤ ∧
      ((blackPebblingPrice G w).toNat : ℝ) ≤
        28 * (Fintype.card V : ℝ) / Real.logb 2 (Fintype.card V) := by
  have h := blackPebblingPrice_hopcroftPaulValiant hG (by omega) hd hn w
  norm_num at h ⊢
  exact h

end Cslib.Pebbling
