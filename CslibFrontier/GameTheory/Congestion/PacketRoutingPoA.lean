/-
Copyright (c) 2026 Sebastian Senge. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Senge
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.PacketRouting
import CslibFrontier.GameTheory.Congestion.PacketRoutingTight
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The price of anarchy of two-layer packet routing is 7/5

Let `C` be the makespan of a uniformly fastest route (UFR) equilibrium of a two-layer FIFO packet
network with finitely many links, and let `T` be the makespan of any other state of the same
packets. Then `3 * C ≤ 4 * T + 1`. This gives `5 * C ≤ 7 * T` unless `T = 2`, and in that case every
packet finds an unused link of transit time `1` in both layers, so `C ≤ 2`. With the instance of
`CslibFrontier.GameTheory.Congestion.PacketRoutingTight`, the price of anarchy is exactly `7/5`.

## Proof outline

For links with transit times `w`, `volume w y = ∑ g, (y - w g)` is the number of packets that
queues of level `y` hold, where the level of a link is its transit time plus its queue length, and
`width w y` is the number of links with transit time below `y`.

* *Second layer.* In an equilibrium every packet joins a link of least level, so the levels of all
  nonempty queues differ by at most one (`Balanced`). The total queue length is then at most the
  process `backlog`, which depends only on the numbers of packets that reach the relay at each time
  (`queue_invariant`), and the last level is a function of the backlog (`sinkArrival_le_level`).
* *Potential.* Give the `j`-th unit of a backlog the weight `min (slope j) k / slope j`, where
  `slope j` is the number of links that share it. The sum `share` of these weights grows by at most
  `(c - k) + k / 4 * (1 + Δ)` in a time step with `c` arrivals, where `Δ` is the change of the fluid
  level `height` (`share_tick_le`). The constant `1 / 4` comes from `4 * d * (k - d) ≤ k ^ 2`.
* *First layer.* While a packet is on its way to the relay, every shorter first link delivers one
  packet per time step (`width_le_arrivals`).
* *Cut.* The cut bound `card_le_cut` for the other state is evaluated at a time where both layers
  have about the same width `k` (`exists_cut`).

The bound is original. The packet routing game with FIFO is studied in
[SchmandSchurenbergStrehler2025].

## Main results

* `Cslib.GameTheory.TwoLayerPacketNetwork.IsUFR.three_mul_makespan_le`: `3 * C ≤ 4 * T + 1`.
* `Cslib.GameTheory.TwoLayerPacketNetwork.IsUFR.makespan_le_two`: `C ≤ 2` if `T ≤ 2`.
* `Cslib.GameTheory.TwoLayerPacketNetwork.IsUFR.five_mul_makespan_le`: `5 * C ≤ 7 * T`.
* `Cslib.GameTheory.TwoLayerPacketNetwork.isGreatest_makespan_ratio`: `7/5` is the largest ratio of
  the makespan of a UFR equilibrium to the minimum makespan.

## References

* [SchmandSchurenbergStrehler2025]
-/

public section

namespace Cslib.GameTheory.TwoLayerPacketNetwork

open Finset

/-! ### Volume, width and level of parallel links -/

section Links

variable {E : Type*} [Fintype E] (w : E → ℕ)

/-- The number of packets that queues of level `y` hold. -/
private def volume (y : ℕ) : ℕ := ∑ g, (y - w g)

/-- The number of links with transit time below `y`. -/
private def width (y : ℕ) : ℕ := #(univ.filter fun g => w g < y)

private theorem volume_succ (y : ℕ) : volume w (y + 1) = volume w y + width w (y + 1) := by
  rw [volume, volume, width, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs <;> omega

private theorem volume_eq_sum (y : ℕ) : volume w y = ∑ u ∈ range y, width w (u + 1) := by
  induction y with
  | zero => simp [volume]
  | succ y ih => rw [volume_succ, ih, Finset.sum_range_succ]

private theorem volume_mono : Monotone (volume w) := fun _ _ h =>
  Finset.sum_le_sum fun g _ => Nat.sub_le_sub_right h (w g)

private theorem width_mono : Monotone (width w) := fun _ _ h =>
  Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ hg => hg.trans_le h)

private theorem width_le_volume (y : ℕ) : width w y ≤ volume w y := by
  cases y with
  | zero => simp [width]
  | succ y => exact (Nat.le_add_left _ _).trans_eq (volume_succ w y).symm

private theorem volume_one (hw : ∀ g, 1 ≤ w g) : volume w 1 = 0 :=
  Finset.sum_eq_zero fun g _ => Nat.sub_eq_zero_of_le (hw g)

/-- The largest level `y` with `volume w y ≤ x`. -/
private def level (x : ℕ) : ℕ := Nat.findGreatest (fun y => volume w y ≤ x) (x + ∑ g, w g)

private theorem volume_level_le (x : ℕ) : volume w (level w x) ≤ x :=
  Nat.findGreatest_spec (P := fun y => volume w y ≤ x) (Nat.zero_le _) (by simp [volume])

private theorem lt_volume_level_succ [Nonempty E] (x : ℕ) : x < volume w (level w x + 1) := by
  by_contra h
  obtain ⟨g⟩ := ‹Nonempty E›
  have h₁ : level w x + 1 - w g ≤ volume w (level w x + 1) :=
    Finset.single_le_sum (f := fun g => level w x + 1 - w g) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ g)
  have h₂ : w g ≤ ∑ g, w g :=
    Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
  exact Nat.not_succ_le_self _ (Nat.le_findGreatest (P := fun y => volume w y ≤ x)
    (show level w x + 1 ≤ x + ∑ g, w g by omega) (not_lt.mp h))

private theorem level_lt {x y : ℕ} (h : x < volume w y) : level w x < y :=
  lt_of_not_ge fun hy => absurd ((volume_mono w hy).trans (volume_level_le w x)) (not_le.mpr h)

private theorem le_level [Nonempty E] {x y : ℕ} (h : volume w y ≤ x) : y ≤ level w x :=
  le_of_not_gt fun hy =>
    absurd ((lt_volume_level_succ w x).trans_le (volume_mono w hy)) (not_lt.mpr h)

private theorem level_mono [Nonempty E] : Monotone (level w) := fun _ _ h =>
  le_level w ((volume_level_le w _).trans h)

/-! ### Balanced queues -/

/-- A bound on the backlog one time step later, if the backlog is now `x` and the queues are
balanced. -/
private def tick (x : ℕ) : ℕ := min (x - width w (level w x)) (volume w (level w x))

private theorem tick_le (x : ℕ) : tick w x ≤ x := (min_le_left _ _).trans (Nat.sub_le _ _)

private theorem tick_mono [Nonempty E] : Monotone (tick w) := by
  intro x x' h
  have hle := volume_level_le w x'
  rcases (level_mono w h).eq_or_lt with he | hlt
  · rw [tick, tick, he]
    omega
  · obtain ⟨y, hy⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hlt)
    have h₁ := volume_mono w (show level w x ≤ y by omega)
    have h₂ := volume_succ w y
    rw [tick, tick, hy]
    rw [hy] at hle
    omega

/-- The level of every nonempty queue is at most one more than the level of every link. -/
private def Balanced (q : E → ℕ) : Prop := ∀ g g', 0 < q g → w g + q g ≤ w g' + q g' + 1

variable {w}

/-- In balanced queues, the least level is a function of the backlog. -/
private theorem level_sum_eq [Nonempty E] {q : E → ℕ} (h : Balanced w q) {g : E}
    (hg : ∀ g', w g + q g ≤ w g' + q g') : level w (∑ g', q g') = w g + q g := by
  refine le_antisymm (Nat.le_of_lt_succ (level_lt w ?_)) (le_level w ?_)
  · refine Finset.sum_lt_sum (fun g' _ => ?_) ⟨g, Finset.mem_univ g, by omega⟩
    rcases Nat.eq_zero_or_pos (q g') with h0 | hpos
    · omega
    · have := h g' g hpos
      omega
  · refine Finset.sum_le_sum fun g' _ => ?_
    have := hg g'
    omega

private theorem sum_pred_le_tick [Nonempty E] {q : E → ℕ} (h : Balanced w q) :
    ∑ g, (q g - 1) ≤ tick w (∑ g, q g) := by
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, ∀ g, w g₀ + q g₀ ≤ w g + q g := Finite.exists_min fun g => w g + q g
  rw [tick, level_sum_eq h hg₀]
  refine le_min ?_ (Finset.sum_le_sum fun g _ => ?_)
  · have hsplit : ∑ g, (q g - 1) + #(univ.filter fun g => 0 < q g) = ∑ g, q g := by
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs <;> omega
    have hsub : width w (w g₀ + q g₀) ≤ #(univ.filter fun g => 0 < q g) := by
      refine Finset.card_le_card (Finset.monotone_filter_right _ fun g _ hg => ?_)
      have := hg₀ g
      change w g < w g₀ + q g₀ at hg
      change 0 < q g
      omega
    omega
  · rcases Nat.eq_zero_or_pos (q g) with h0 | hpos
    · omega
    · have := h g g₀ hpos
      omega

omit [Fintype E] in
private theorem balanced_pred {q : E → ℕ} (h : Balanced w q) : Balanced w fun g => q g - 1 := by
  intro g g' hg
  change 0 < q g - 1 at hg
  change w g + (q g - 1) ≤ w g' + (q g' - 1) + 1
  have := h g g' (by omega)
  omega

omit [Fintype E] in
private theorem balanced_join [DecidableEq E] {q : E → ℕ} (h : Balanced w q) {g₀ : E}
    (hg₀ : ∀ g, w g₀ + q g₀ ≤ w g + q g) :
    Balanced w fun g => q g + if g = g₀ then 1 else 0 := by
  intro g g' hg
  change 0 < q g + (if g = g₀ then 1 else 0) at hg
  change w g + (q g + if g = g₀ then 1 else 0) ≤ w g' + (q g' + if g' = g₀ then 1 else 0) + 1
  by_cases hgg : g = g₀
  · subst hgg
    have := hg₀ g'
    rw [ite_eq_left rfl]
    omega
  · rw [ite_eq_right hgg] at hg ⊢
    have := h g g' (by omega)
    omega

variable (w)

/-- A bound on the backlog at each time, if `c t` packets arrive at time `t`. -/
private def backlog (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => tick w (backlog c t + c t)

private theorem backlog_succ (c : ℕ → ℕ) (t : ℕ) :
    backlog w c (t + 1) = tick w (backlog w c t + c t) := rfl

private theorem backlog_congr {c c' : ℕ → ℕ} {t : ℕ} (h : ∀ s < t, c s = c' s) :
    backlog w c t = backlog w c' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [backlog_succ, backlog_succ, ih fun s hs => h s (hs.trans t.lt_succ_self),
      h t t.lt_succ_self]

/-! ### The potential -/

/-- The number of links that share the `j`-th unit of a backlog. -/
private def slope (j : ℕ) : ℕ := width w (level w j + 1)

private theorem slope_pos [Nonempty E] (j : ℕ) : 0 < slope w j := by
  have h₁ := volume_level_le w j
  have h₂ := lt_volume_level_succ w j
  rw [volume_succ] at h₂
  exact Nat.pos_of_lt_add_right (h₁.trans_lt h₂)

private theorem slope_le_width {j y : ℕ} (h : j < volume w y) : slope w j ≤ width w y :=
  width_mono w (level_lt w h)

private theorem width_le_slope [Nonempty E] {j y : ℕ} (h : volume w y ≤ j) :
    width w (y + 1) ≤ slope w j :=
  width_mono w (Nat.succ_le_succ (le_level w h))

private theorem slope_le_of_lt_tick {j x : ℕ} (h : j < tick w x) :
    slope w j ≤ x - tick w x := by
  have h₁ := slope_le_width w (h.trans_le (min_le_right _ _))
  have h₂ : tick w x ≤ x - width w (level w x) := min_le_left _ _
  have h₃ := width_le_volume w (level w x)
  have h₄ := volume_level_le w x
  omega

private theorem le_slope_of_tick_le [Nonempty E] {j x : ℕ} (h : tick w x ≤ j) :
    x - tick w x ≤ slope w j := by
  have hle := volume_level_le w x
  have hlt := lt_volume_level_succ w x
  rw [volume_succ] at hlt
  rw [tick] at h ⊢
  generalize level w x = y at h hle hlt ⊢
  rcases le_total (volume w y) (x - width w y) with hc | hc
  · rw [min_eq_right hc] at h ⊢
    have := width_le_slope w h
    omega
  · rw [min_eq_left hc] at h ⊢
    cases y with
    | zero =>
      have : width w 0 = 0 := by simp [width]
      omega
    | succ y =>
      have h₁ := volume_succ w y
      have := width_le_slope w (show volume w y ≤ j by omega)
      omega

/-- The fluid level of a backlog, above level `1`. -/
private def height (B : ℕ) : ℚ := ∑ j ∈ range B, 1 / (slope w j : ℚ)

/-- The part of a backlog that lies on the `k` shortest links. -/
private def share (k B : ℕ) : ℚ :=
  ∑ j ∈ range B, ((min (slope w j) k : ℕ) : ℚ) / (slope w j : ℚ)

/-- The number of packets that queues of level `y` hold on the `k` shortest links. -/
private def slice (k y : ℕ) : ℕ := ∑ u ∈ range y, min (width w (u + 1)) k

private theorem height_mono : Monotone (height w) := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => by positivity

private theorem share_mono (k : ℕ) : Monotone (share w k) := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => by positivity

private theorem share_add_le (k B r : ℕ) : share w k (B + r) ≤ share w k B + r := by
  have h := Finset.sum_le_card_nsmul (range r)
    (fun x => ((min (slope w (B + x)) k : ℕ) : ℚ) / (slope w (B + x) : ℚ)) 1 fun x _ =>
      div_le_one_of_le₀ (Nat.cast_le.mpr (min_le_left _ _)) (Nat.cast_nonneg _)
  rw [Finset.card_range, nsmul_eq_mul, mul_one] at h
  rw [share, share, Finset.sum_range_add]
  linarith

/-- The rational inequality behind one step of the potential. -/
private theorem le_add_quarter_mul {D d k : ℕ} {δ : ℚ} (hd : 0 < d) (hδ : (D : ℚ) / d ≤ δ) :
    (D : ℚ) ≤ ((D + d - k : ℕ) : ℚ) + k / 4 * (1 + δ) := by
  obtain ⟨m, r, hm, hmk, hr, hDd⟩ :
      ∃ m r, m ≤ D + d ∧ m ≤ k ∧ D + d - k = r ∧ r + m = D + d :=
    ⟨min (D + d) k, D + d - k, min_le_left _ _, min_le_right _ _, rfl, by omega⟩
  have hd' : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  have hδ' : (D : ℚ) ≤ δ * d := (div_le_iff₀ hd').mp hδ
  have hDd' : (r : ℚ) + m = D + d := by exact_mod_cast hDd
  have h₁ : (m : ℚ) * m ≤ k * (D + d) := by exact_mod_cast Nat.mul_le_mul hmk hm
  have h₂ : (k : ℚ) * (D + d) ≤ k * ((1 + δ) * d) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)
  have h₃ : ((m : ℚ) - d) * d ≤ k / 4 * (1 + δ) * d := by
    nlinarith [sq_nonneg ((m : ℚ) - 2 * d)]
  have h₄ := le_of_mul_le_mul_right h₃ hd'
  rw [hr]
  linarith

/-- In a time step with `c` arrivals, `share` grows by at most `(c - k) + k / 4 * (1 + Δ)`, where
`Δ` is the change of `height`. -/
private theorem share_tick_le [Nonempty E] (k B c : ℕ) :
    share w k (tick w (B + c)) ≤ share w k B + ((c - k : ℕ) : ℚ) +
      k / 4 * (1 + height w (tick w (B + c)) - height w B) := by
  have hge : ∀ j, tick w (B + c) ≤ j → B + c - tick w (B + c) ≤ slope w j :=
    fun _ => le_slope_of_tick_le w
  have hle : ∀ j, j < tick w (B + c) → slope w j ≤ B + c - tick w (B + c) :=
    fun _ => slope_le_of_lt_tick w
  have hx := tick_le w (B + c)
  generalize tick w (B + c) = B' at hge hle hx ⊢
  rcases le_or_gt B' B with h | h
  · -- The potential does not grow, and the fluid level drops by at most one.
    have hs := share_mono w k h
    have hh : height w B ≤ height w B' + 1 := by
      obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le h
      have hsum : ∑ x ∈ range D, 1 / (slope w (B' + x) : ℚ) ≤ 1 := by
        refine (Finset.sum_le_card_nsmul _ _ (1 / (D : ℚ)) fun x hxD => ?_).trans ?_
        · have hxD' := Finset.mem_range.mp hxD
          have := hge (B' + x) (Nat.le_add_right _ _)
          exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hxD'))
            (Nat.cast_le.mpr (by omega))
        · rw [Finset.card_range, nsmul_eq_mul, mul_one_div]
          exact div_self_le_one _
      rw [height, height, Finset.sum_range_add]
      linarith
    have hc : (0 : ℚ) ≤ ((c - k : ℕ) : ℚ) := Nat.cast_nonneg _
    have := mul_nonneg (show (0 : ℚ) ≤ k / 4 by positivity)
      (show 0 ≤ 1 + height w B' - height w B by linarith)
    linarith
  · -- The backlog grows by `D` while `d` packets leave.
    obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le h.le
    obtain ⟨d, rfl⟩ : ∃ d, c = D + d := Nat.exists_eq_add_of_le (by omega)
    have hs := share_add_le w k B D
    have hd : 0 < d := (slope_pos w B).trans_le ((hle B h).trans_eq (by omega))
    have hh : (D : ℚ) / d ≤ height w (B + D) - height w B := by
      rw [height, height, Finset.sum_range_add, add_sub_cancel_left]
      refine Eq.trans_le ?_ (Finset.card_nsmul_le_sum _ _ (1 / (d : ℚ)) fun x hxD => ?_)
      · rw [Finset.card_range, nsmul_eq_mul, mul_one_div]
      · have hxD' := Finset.mem_range.mp hxD
        have := hle (B + x) (by omega)
        exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (slope_pos w _))
          (Nat.cast_le.mpr (by omega))
    have := le_add_quarter_mul (k := k) hd hh
    linarith

private theorem share_backlog_le [Nonempty E] (k : ℕ) {c : ℕ → ℕ} (hc : c 0 = 0) (t : ℕ) :
    share w k (backlog w c (t + 1)) ≤ ((∑ s ∈ range (t + 1), (c s - k) : ℕ) : ℚ) +
      k / 4 * (t + height w (backlog w c (t + 1))) := by
  induction t with
  | zero =>
    have h0 : backlog w c (0 + 1) = 0 := by
      rw [backlog_succ, hc]
      exact Nat.le_zero.mp (tick_le w 0)
    rw [h0, show share w k 0 = 0 by simp [share], show height w 0 = 0 by simp [height]]
    positivity
  | succ t ih =>
    have h := share_tick_le w k (backlog w c (t + 1)) (c (t + 1))
    rw [← backlog_succ] at h
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_add_one t]
    linarith

private theorem sum_slope [Nonempty E] (F : ℕ → ℚ) {y B : ℕ} (h₁ : volume w y ≤ B)
    (h₂ : B ≤ volume w (y + 1)) :
    ∑ j ∈ range B, F (slope w j) =
      ∑ j ∈ range (volume w y), F (slope w j) +
        ((B - volume w y : ℕ) : ℚ) * F (width w (y + 1)) := by
  have h : ∑ j ∈ Ico (volume w y) B, F (slope w j) =
      ∑ _j ∈ Ico (volume w y) B, F (width w (y + 1)) :=
    Finset.sum_congr rfl fun j hj => congrArg F (le_antisymm
      (slope_le_width w ((Finset.mem_Ico.mp hj).2.trans_le h₂))
      (width_le_slope w (Finset.mem_Ico.mp hj).1))
  rw [← Finset.sum_range_add_sum_Ico _ h₁, h, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

private theorem share_eq [Nonempty E] (k : ℕ) {y B : ℕ} (h₁ : volume w y ≤ B)
    (h₂ : B ≤ volume w (y + 1)) :
    share w k B = share w k (volume w y) + ((B - volume w y : ℕ) : ℚ) *
      (((min (width w (y + 1)) k : ℕ) : ℚ) / (width w (y + 1) : ℚ)) :=
  sum_slope w (fun s => ((min s k : ℕ) : ℚ) / (s : ℚ)) h₁ h₂

private theorem height_eq [Nonempty E] {y B : ℕ} (h₁ : volume w y ≤ B)
    (h₂ : B ≤ volume w (y + 1)) :
    height w B = height w (volume w y) +
      ((B - volume w y : ℕ) : ℚ) * (1 / (width w (y + 1) : ℚ)) :=
  sum_slope w (fun s => 1 / (s : ℚ)) h₁ h₂

private theorem volume_succ_sub (y : ℕ) : volume w (y + 1) - volume w y = width w (y + 1) := by
  rw [volume_succ, Nat.add_sub_cancel_left]

private theorem share_volume [Nonempty E] (k y : ℕ) :
    share w k (volume w y) = (slice w k y : ℚ) := by
  induction y with
  | zero => simp [share, volume, slice]
  | succ y ih =>
    have hs : slice w k (y + 1) = slice w k y + min (width w (y + 1)) k :=
      Finset.sum_range_succ _ _
    rw [share_eq w k (volume_mono w (Nat.le_add_right y 1)) le_rfl, ih, volume_succ_sub, hs,
      Nat.cast_add]
    generalize width w (y + 1) = n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp

private theorem height_volume_le [Nonempty E] (hw : ∀ g, 1 ≤ w g) (y : ℕ) :
    height w (volume w (y + 1)) ≤ y := by
  induction y with
  | zero => simp [volume_one w hw, height]
  | succ y ih =>
    rw [height_eq w (volume_mono w (Nat.le_add_right (y + 1) 1)) le_rfl, volume_succ_sub,
      mul_one_div, Nat.cast_add_one y]
    have := div_self_le_one (width w (y + 1 + 1) : ℚ)
    linarith

private theorem slice_le_mul (hw : ∀ g, 1 ≤ w g) (k l : ℕ) :
    slice w k (l + 1) ≤ l * min (width w (l + 1 + 1)) k := by
  have h0 : width w (0 + 1) = 0 :=
    Nat.le_zero.mp ((width_le_volume w 1).trans_eq (volume_one w hw))
  rw [slice, Finset.sum_range_succ', h0, Nat.zero_min, Nat.add_zero]
  refine (Finset.sum_le_card_nsmul _ _ (min (width w (l + 1 + 1)) k) fun u hu => ?_).trans_eq ?_
  · have := Finset.mem_range.mp hu
    exact min_le_min_right k (width_mono w (by omega))
  · rw [Finset.card_range, smul_eq_mul]

/-- The key inequality for the second layer: a lower bound on the inflow, in terms of the level that
is reached at time `t + 1`. -/
private theorem slice_level_le [Nonempty E] (hw : ∀ g, 1 ≤ w g) (k : ℕ) {c : ℕ → ℕ}
    (hc : c 0 = 0) (t R : ℕ) :
    ∃ l, level w (backlog w c (t + 1) + R) = l + 1 ∧
      (slice w k (l + 1) : ℚ) ≤
        ((∑ s ∈ range (t + 1), (c s - k) : ℕ) : ℚ) + R + k / 4 * (t + l) := by
  obtain ⟨l, hl⟩ : ∃ l, level w (backlog w c (t + 1) + R) = l + 1 :=
    Nat.exists_eq_add_of_le' (le_level w ((volume_one w hw).trans_le (Nat.zero_le _)))
  refine ⟨l, hl, ?_⟩
  have hV := volume_level_le w (backlog w c (t + 1) + R)
  have hV' := lt_volume_level_succ w (backlog w c (t + 1) + R)
  have hB := share_backlog_le w k hc t
  rw [hl] at hV hV'
  generalize backlog w c (t + 1) = B at hV hV' hB
  have hE : (0 : ℚ) ≤ ((∑ s ∈ range (t + 1), (c s - k) : ℕ) : ℚ) := Nat.cast_nonneg _
  have hR : (0 : ℚ) ≤ R := Nat.cast_nonneg _
  have hk : (0 : ℚ) ≤ k / 4 := by positivity
  have hkt : (0 : ℚ) ≤ k / 4 * t := by positivity
  have hh := mul_le_mul_of_nonneg_left (height_volume_le w hw l) hk
  rcases le_total B (volume w (l + 1)) with h | h
  · have h₁ := mul_le_mul_of_nonneg_left (height_mono w h) hk
    have h₂ := (share_mono w k hV).trans (share_add_le w k B R)
    rw [share_volume] at h₂
    linarith
  · have hB' : B ≤ volume w (l + 1 + 1) := (Nat.le_add_right B R).trans hV'.le
    have hsl : (slice w k (l + 1) : ℚ) ≤ l * (min (width w (l + 1 + 1)) k : ℕ) := by
      exact_mod_cast slice_le_mul w hw k l
    rw [share_eq w k h hB', height_eq w h hB', share_volume] at hB
    generalize min (width w (l + 1 + 1)) k = m at hB hsl
    set φ : ℚ := ((B - volume w (l + 1) : ℕ) : ℚ) * (1 / (width w (l + 1 + 1) : ℚ)) with hφ
    have hφ0 : 0 ≤ φ := by positivity
    have hφm : ((B - volume w (l + 1) : ℕ) : ℚ) * ((m : ℚ) / (width w (l + 1 + 1) : ℚ)) =
        φ * m := by
      rw [hφ]
      ring
    rw [hφm] at hB
    rcases le_total (k / 4 : ℚ) m with hm | hm
    · have := mul_le_mul_of_nonneg_left hm hφ0
      linarith
    · have := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℚ) l)
      linarith

/-! ### The cut -/

/-- As a function of `t`, `slice w k t - k * t` is smallest at a level `Y` where the width passes
`k`. -/
private theorem volume_add_mul_le {k Y : ℕ} (hk : width w Y ≤ k) (hk' : k ≤ width w (Y + 1))
    (t : ℕ) : volume w Y + k * t ≤ slice w k t + k * Y := by
  have hY : volume w Y = slice w k Y := by
    rw [volume_eq_sum]
    exact Finset.sum_congr rfl fun u hu =>
      (min_eq_left ((width_mono w (Finset.mem_range.mp hu)).trans hk)).symm
  rw [hY]
  rcases le_total t Y with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := Finset.sum_le_card_nsmul (range d) (fun x => min (width w (t + x + 1)) k) k
      fun _ _ => min_le_right _ _
    rw [Finset.card_range, smul_eq_mul] at this
    rw [slice, slice, Finset.sum_range_add]
    linarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := Finset.card_nsmul_le_sum (range d) (fun x => min (width w (Y + x + 1)) k) k
      fun x _ => le_min (hk'.trans (width_mono w (by omega))) le_rfl
    rw [Finset.card_range, smul_eq_mul] at this
    rw [slice, slice, Finset.sum_range_add]
    linarith

/-- The time horizon `M` splits into `Y + Z` such that both layers have width about `k` at these
levels. This gives an upper bound on the value of the cut at `Y`. -/
private theorem exists_cut {E' : Type*} [Fintype E'] (w' : E' → ℕ) (M : ℕ) :
    ∃ Y k, ∀ t l, volume w Y + volume w' (M - Y) + k * (t + l) ≤
      slice w k t + slice w' k l + k * M := by
  have hM : width w' (M - M) ≤ width w (M + 1) := by simp [width]
  have hex : ∃ Y, width w' (M - Y) ≤ width w (Y + 1) := ⟨M, hM⟩
  have hYM : Nat.find hex ≤ M := Nat.find_min' hex hM
  have hY := Nat.find_spec hex
  have hmin : ∀ y < Nat.find hex, width w (y + 1) < width w' (M - y) :=
    fun y hy => not_le.mp (Nat.find_min hex hy)
  generalize Nat.find hex = Y at hYM hY hmin
  have hY' : width w Y ≤ width w' (M - Y + 1) := by
    cases Y with
    | zero => simp [width]
    | succ y =>
      rw [show M - (y + 1) + 1 = M - y by omega]
      exact (hmin y y.lt_succ_self).le
  refine ⟨Y, max (width w Y) (width w' (M - Y)), fun t l => ?_⟩
  have h₁ := volume_add_mul_le w (le_max_left (width w Y) (width w' (M - Y)))
    (max_le (width_mono w (Nat.le_add_right Y 1)) hY) t
  have h₂ := volume_add_mul_le w' (le_max_right (width w Y) (width w' (M - Y)))
    (max_le hY' (width_mono w' (Nat.le_add_right _ 1))) l
  generalize max (width w Y) (width w' (M - Y)) = k at h₁ h₂ ⊢
  obtain ⟨Z, rfl⟩ := Nat.exists_eq_add_of_le hYM
  rw [Nat.add_sub_cancel_left] at h₂ ⊢
  linarith

end Links

/-! ### Queues in an equilibrium -/

section Queues

variable {ι E : Type*} [LinearOrder ι]

/-- The number of packets of `s` that arrive at time `t`. -/
private def arrivals (α : ι → ℕ) (s : Finset ι) (t : ℕ) : ℕ := #(s.filter fun j => α j = t)

private theorem arrivals_insert {α : ι → ℕ} {a : ι} {s : Finset ι} (ha : a ∉ s) (t : ℕ) :
    arrivals α (insert a s) t = arrivals α s t + if α a = t then 1 else 0 := by
  rw [arrivals, arrivals, Finset.filter_insert]
  split_ifs
  · exact Finset.card_insert_of_notMem fun h => ha (Finset.mem_of_mem_filter a h)
  · rfl

variable [DecidableEq E]

/-- The first time at which link `g` is free after the departures `d` of the packets of `s`. -/
private def nextFree (d : ι → ℕ) (link : ι → E) (s : Finset ι) (g : E) : ℕ :=
  (s.filter fun j => link j = g).sup fun j => d j + 1

private theorem nextFree_insert (d : ι → ℕ) (link : ι → E) (a : ι) (s : Finset ι) (g : E) :
    nextFree d link (insert a s) g =
      if link a = g then max (d a + 1) (nextFree d link s g) else nextFree d link s g := by
  rw [nextFree, nextFree, Finset.filter_insert]
  split_ifs
  · exact Finset.sup_insert
  · rfl

variable [Fintype ι] [Fintype E] {w : E → ℕ} {α d : ι → ℕ} {link : ι → E}

/-- Suppose that packets arrive in the order of their indices and each one joins a link of least
level. Then after any initial segment `s` of the packets, the queues are balanced and hold at most
`backlog` packets. -/
private theorem queue_invariant [Nonempty E] (hα : Monotone α)
    (hd : ∀ i, d i = max (α i) (nextFree d link (univ.filter (· < i)) (link i)))
    (hmin : ∀ i g, d i + w (link i) ≤
      max (α i) (nextFree d link (univ.filter (· < i)) g) + w g)
    (s : Finset ι) (hs : ∀ i ∈ s, ∀ j < i, j ∈ s) (t : ℕ) (ht : ∀ j ∈ s, α j ≤ t) :
    Balanced w (fun g => nextFree d link s g - t) ∧
      ∑ g, (nextFree d link s g - t) ≤ backlog w (arrivals α s) t + arrivals α s t := by
  induction s using Finset.induction_on_max generalizing t with
  | empty => simp [nextFree, Balanced]
  | insert a s hlt ih =>
    have hsub : ∀ i ∈ s, ∀ j < i, j ∈ s := fun i hi j hj =>
      (Finset.mem_insert.mp (hs i (Finset.mem_insert_of_mem hi) j hj)).resolve_left
        (hj.trans (hlt i hi)).ne
    obtain ⟨hB, hsum⟩ := ih hsub (α a) fun j hj => hα (hlt j hj).le
    have hsa : univ.filter (· < a) = s := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hj => (Finset.mem_insert.mp
        (hs a (Finset.mem_insert_self a s) j hj)).resolve_left hj.ne, hlt j⟩
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hda := hd a
    have hma := hmin a
    rw [hsa] at hda
    simp only [hsa] at hma
    have hjoin : ∀ g, nextFree d link (insert a s) g - α a =
        nextFree d link s g - α a + if g = link a then 1 else 0 := by
      intro g
      rw [nextFree_insert]
      by_cases hg : g = link a
      · subst hg
        rw [ite_eq_left rfl, ite_eq_left rfl]
        omega
      · rw [ite_eq_right (Ne.symm hg), ite_eq_right hg, Nat.add_zero]
    have hat := ht a (Finset.mem_insert_self a s)
    clear ht
    induction t, hat using Nat.le_induction with
    | base =>
      have hc : backlog w (arrivals α (insert a s)) (α a) = backlog w (arrivals α s) (α a) :=
        backlog_congr w fun u hu => by rw [arrivals_insert has, ite_eq_right hu.ne', Nat.add_zero]
      simp only [hjoin]
      refine ⟨balanced_join hB fun g => ?_, ?_⟩
      · have := hma g
        omega
      · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ (link a),
          ite_eq_left (Finset.mem_univ _), hc, arrivals_insert has, ite_eq_left rfl]
        omega
    | succ t _ iht =>
      simp only [Nat.sub_add_eq]
      exact ⟨balanced_pred iht.1, (sum_pred_le_tick iht.1).trans
        ((tick_mono w iht.2).trans (Nat.le_add_right _ _))⟩

/-- The arrival of packet `i` at the sink is bounded by the level of the backlog that it finds. -/
private theorem sinkArrival_le_level [Nonempty E] (hα : Monotone α)
    (hd : ∀ i, d i = max (α i) (nextFree d link (univ.filter (· < i)) (link i)))
    (hmin : ∀ i g, d i + w (link i) ≤
      max (α i) (nextFree d link (univ.filter (· < i)) g) + w g) (i : ι) :
    d i + w (link i) ≤ α i + level w (backlog w (arrivals α (univ.filter (· < i))) (α i) +
      arrivals α (univ.filter (· < i)) (α i)) := by
  obtain ⟨hB, hsum⟩ := queue_invariant hα hd hmin (univ.filter (· < i))
    (fun j hj k hk => Finset.mem_filter.mpr
      ⟨Finset.mem_univ k, hk.trans (Finset.mem_filter.mp hj).2⟩)
    (α i) fun j hj => hα (Finset.mem_filter.mp hj).2.le
  have hdi := hd i
  have hlevel := level_sum_eq hB (g := link i) fun g => by
    have := hmin i g
    omega
  have := (hlevel.symm.trans_le (level_mono w hsum))
  omega

/-- If at least as many links as packets have transit time `1`, then every packet finds one that no
packet of smaller index uses. -/
private theorem exists_unused_link (link : ι → E) (hw : ∀ g, 1 ≤ w g)
    (hn : Fintype.card ι ≤ ∑ g, (2 - w g)) (i : ι) :
    ∃ g, w g = 1 ∧ (univ.filter fun j => link j = g ∧ j < i) = ∅ := by
  have hS : Fintype.card ι ≤ #(univ.filter fun g => w g = 1) := by
    rw [Finset.card_filter]
    refine hn.trans (Finset.sum_le_sum fun g _ => ?_)
    have := hw g
    split_ifs <;> omega
  have hi : #(univ.filter (· < i)) < Fintype.card ι :=
    Finset.card_lt_univ_of_notMem (x := i) (by simp)
  obtain ⟨g, hg, hng⟩ := Finset.exists_mem_notMem_of_card_lt_card
    ((Finset.card_image_le (f := link)).trans_lt (hi.trans_le hS))
  refine ⟨g, (Finset.mem_filter.mp hg).2, Finset.filter_eq_empty_iff.mpr fun j _ hj => hng ?_⟩
  exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.2⟩, hj.1⟩

end Queues

/-! ### The upper bound -/

variable {ι E₁ E₂ : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq E₁] [DecidableEq E₂]
  {N : TwoLayerPacketNetwork E₁ E₂} {S : ι → Route E₁ E₂}

/-- In an equilibrium, every first link of transit time at most `t` delivers a packet at time `t`,
if packet `i` reaches the relay later than `t`. -/
private theorem width_le_arrivals [Fintype E₁] (h : N.IsUFR S) {i : ι} {t : ℕ}
    (ht : t < N.relayArrival S i) :
    width N.firstTransit (t + 1) ≤ arrivals (N.relayArrival S) (univ.filter (· < i)) t := by
  refine (Finset.card_le_card fun e he => ?_).trans
    (Finset.card_image_le (f := fun j => (S j).first))
  have he' : N.firstTransit e < t + 1 := (Finset.mem_filter.mp he).2
  have hle := h.relayArrival_le i e
  set s := univ.filter fun j => (S j).first = e ∧ j < i with hs
  have hmem : ∀ {j}, j ∈ s ↔ (S j).first = e ∧ j < i := by simp [hs]
  -- The packets of `s` arrive one by one, without a gap.
  have himg : s.image (N.relayArrival S) =
      Finset.Ico (N.firstTransit e) (N.firstTransit e + #s) := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun j hj => ?_) ?_
    · obtain ⟨hje, hji⟩ := hmem.mp hj
      have hlt : #(univ.filter fun k => (S k).first = (S j).first ∧ k < j) < #s := by
        refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun k hk => ?_).mpr
          ⟨j, hj, by simp⟩)
        obtain ⟨-, hk₁, hk₂⟩ := Finset.mem_filter.mp hk
        exact hmem.mpr ⟨hk₁.trans hje, hk₂.trans hji⟩
      rw [Finset.mem_Ico, relayArrival_eq, hje]
      rw [hje] at hlt
      omega
    · rw [Nat.card_Ico, Finset.card_image_of_injOn, Nat.add_sub_cancel_left]
      intro j hj k hk hjk
      by_contra hne
      exact N.relayArrival_ne hne ((hmem.mp hj).1.trans (hmem.mp hk).1.symm) hjk
  obtain ⟨j, hj, hjt⟩ := Finset.mem_image.mp
    (himg.symm ▸ Finset.mem_Ico.mpr ⟨by omega, by omega⟩ : t ∈ s.image (N.relayArrival S))
  exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hmem.mp hj).2⟩, hjt⟩, (hmem.mp hj).1⟩

private theorem three_mul_sinkArrival_le [Finite E₁] [Finite E₂] (h : N.IsUFR S)
    (T : ι → Route E₁ E₂) (i : ι) : 3 * N.sinkArrival S i ≤ 4 * N.makespan T + 1 := by
  cases nonempty_fintype E₁
  cases nonempty_fintype E₂
  have hnf : ∀ j g, nextFree (N.relayDeparture S) (fun j => (S j).second) (univ.filter (· < j)) g =
      (univ.filter fun k => (S k).second = g ∧ k < j).sup fun k => N.relayDeparture S k + 1 := by
    intro j g
    simp only [nextFree, Finset.filter_filter, and_comm]
  have hα := h.monotone_relayArrival
  have : Nonempty E₂ := ⟨(S i).second⟩
  have hsink := sinkArrival_le_level (w := N.secondTransit) (d := N.relayDeparture S)
    (link := fun j => (S j).second) hα
    (fun j => by
      rw [hnf, relayDeparture, FIFOLink.departure_eq, FIFOLink.ahead_of_monotone hα]
      rfl)
    (fun j g => by
      rw [hnf]
      exact h.sinkArrival_le j g) i
  change N.sinkArrival S i ≤ _ at hsink
  have hpos : ∀ j, 1 ≤ N.relayArrival S j := fun j =>
    (N.one_le_firstTransit _).trans (N.firstTransit_le_relayArrival S j)
  have hfirst : ∀ s < N.relayArrival S i, width N.firstTransit (s + 1) ≤
      arrivals (N.relayArrival S) (univ.filter (· < i)) s := fun s hs => width_le_arrivals h hs
  have hc0 : arrivals (N.relayArrival S) (univ.filter (· < i)) 0 = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ => Nat.ne_of_gt (hpos j))
  have hcount : #(univ.filter (· < i)) = ∑ s ∈ range (N.relayArrival S i + 1),
      arrivals (N.relayArrival S) (univ.filter (· < i)) s :=
    Finset.card_eq_sum_card_fiberwise fun j hj => Finset.mem_coe.mpr (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hα (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2.le)))
  have hlt : #(univ.filter (· < i)) < Fintype.card ι :=
    Finset.card_lt_univ_of_notMem (x := i) (by simp)
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (hpos i)
  rw [ht] at hsink hfirst hcount
  generalize arrivals (N.relayArrival S) (univ.filter (· < i)) = c at hsink hfirst hc0 hcount
  obtain ⟨Y, k, hcut⟩ := exists_cut N.firstTransit N.secondTransit (N.makespan T + 1)
  obtain ⟨l, hl, hslice⟩ :=
    slice_level_le N.secondTransit N.one_le_secondTransit k hc0 t (c (t + 1))
  rw [hl] at hsink
  have hcard : Fintype.card ι ≤
      volume N.firstTransit Y + volume N.secondTransit (N.makespan T + 1 - Y) :=
    N.card_le_cut T Y
  have hA : slice N.firstTransit k (t + 1) ≤ ∑ s ∈ range (t + 1), min (c s) k :=
    Finset.sum_le_sum fun s hs => min_le_min_right k (hfirst s (Finset.mem_range.mp hs))
  have hsplit : ∑ s ∈ range (t + 1), min (c s) k + ∑ s ∈ range (t + 1), (c s - k) =
      ∑ s ∈ range (t + 1), c s := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by omega
  rw [Finset.sum_range_succ] at hcount
  have key : 1 + ∑ s ∈ range (t + 1), (c s - k) + c (t + 1) + k * (t + 1 + (l + 1)) ≤
      slice N.secondTransit k (l + 1) + k * (N.makespan T + 1) := by
    have := hcut (t + 1) (l + 1)
    omega
  have key' : (1 : ℚ) + ((∑ s ∈ range (t + 1), (c s - k) : ℕ) : ℚ) + c (t + 1) +
      k * (t + 1 + (l + 1)) ≤
        slice N.secondTransit k (l + 1) + k * (N.makespan T + 1) := by
    exact_mod_cast key
  by_contra hcon
  have hcon' : (4 : ℚ) * N.makespan T + 2 ≤ 3 * (t + 1 + (l + 1)) := by
    exact_mod_cast (show 4 * N.makespan T + 2 ≤ 3 * (t + 1 + (l + 1)) by omega)
  have := mul_le_mul_of_nonneg_left hcon' (Nat.cast_nonneg (α := ℚ) k)
  linarith

/-- **Upper bound on the makespan of equilibria.** If `C` is the makespan of a UFR equilibrium and
`T` is any state of the same packets, then `3 * C ≤ 4 * makespan T + 1`. -/
theorem IsUFR.three_mul_makespan_le [Finite E₁] [Finite E₂] (h : N.IsUFR S)
    (T : ι → Route E₁ E₂) : 3 * N.makespan S ≤ 4 * N.makespan T + 1 := by
  have : N.makespan S ≤ (4 * N.makespan T + 1) / 3 := Finset.sup_le fun i _ => by
    have := three_mul_sinkArrival_le h T i
    omega
  omega

/-- If some state has makespan at most `2`, then so has every UFR equilibrium of the same
packets. -/
theorem IsUFR.makespan_le_two [Finite E₁] [Finite E₂] (h : N.IsUFR S) {T : ι → Route E₁ E₂}
    (hT : N.makespan T ≤ 2) : N.makespan S ≤ 2 := by
  cases nonempty_fintype E₁
  cases nonempty_fintype E₂
  -- The cuts at the times `2` and `1` show that both layers have enough links of transit time `1`.
  have h₁ : Fintype.card ι ≤ ∑ e, (2 - N.firstTransit e) := by
    have hcut := N.card_le_cut T 2
    rwa [Finset.sum_eq_zero (f := fun f => N.makespan T + 1 - 2 - N.secondTransit f) fun f _ => by
      have := N.one_le_secondTransit f
      omega, Nat.add_zero] at hcut
  have h₂ : Fintype.card ι ≤ ∑ f, (2 - N.secondTransit f) := by
    have hcut := N.card_le_cut T 1
    rw [Finset.sum_eq_zero (f := fun e => 1 - N.firstTransit e) fun e _ =>
      Nat.sub_eq_zero_of_le (N.one_le_firstTransit e), Nat.zero_add] at hcut
    exact hcut.trans (Finset.sum_le_sum fun f _ => by omega)
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨e, he, he'⟩ := exists_unused_link (fun j => (S j).first) N.one_le_firstTransit h₁ i
  obtain ⟨f, hf, hf'⟩ := exists_unused_link (fun j => (S j).second) N.one_le_secondTransit h₂ i
  have hrelay := h.relayArrival_le i e
  have hsink := h.sinkArrival_le i f
  rw [he', he, Finset.card_empty] at hrelay
  rw [hf', hf, Finset.sup_empty, Nat.bot_eq_zero] at hsink
  omega

/-- **The price of anarchy is at most `7/5`.** If `C` is the makespan of a UFR equilibrium and `T`
is any state of the same packets, then `5 * C ≤ 7 * makespan T`. -/
theorem IsUFR.five_mul_makespan_le [Finite E₁] [Finite E₂] (h : N.IsUFR S)
    (T : ι → Route E₁ E₂) : 5 * N.makespan S ≤ 7 * N.makespan T := by
  have h₁ := h.three_mul_makespan_le T
  obtain hT | hT | hT | hT :
      N.makespan T = 0 ∨ N.makespan T = 1 ∨ N.makespan T = 2 ∨ 3 ≤ N.makespan T := by omega
  · omega
  · omega
  · have := h.makespan_le_two hT.le
    omega
  · omega

/-- **The price of anarchy of FIFO packet routing on two-layer networks is `7/5`**, for UFR
equilibria and the makespan. Among all two-layer networks with finitely many links and packets,
`7/5` is the largest ratio of the makespan of a UFR equilibrium to the minimum makespan `opt` over
all states, and it is attained. Links and packets are numbered here;
`IsUFR.five_mul_makespan_le` gives the upper bound for arbitrary index types. -/
theorem isGreatest_makespan_ratio :
    IsGreatest {r : ℚ | ∃ (n k l : ℕ) (N : TwoLayerPacketNetwork (Fin k) (Fin l))
      (S : Fin n → Route (Fin k) (Fin l)) (opt : ℕ),
        N.IsUFR S ∧ IsLeast (Set.range (N.makespan (ι := Fin n))) opt ∧ 0 < opt ∧
          r = N.makespan S / opt} (7 / 5) := by
  constructor
  · obtain ⟨N, S, opt, hS, hopt, hpos, h⟩ := exists_isUFR_makespan_eq_seven_fifths_mul
    exact ⟨11, 5, 5, N, S, opt, hS, hopt, hpos,
      (eq_div_iff (Nat.cast_ne_zero.mpr hpos.ne')).mpr h.symm⟩
  · rintro r ⟨n, k, l, N, S, opt, hS, ⟨⟨T, rfl⟩, -⟩, hpos, rfl⟩
    have h : (5 : ℚ) * N.makespan S ≤ 7 * N.makespan T := by
      exact_mod_cast hS.five_mul_makespan_le T
    rw [div_le_iff₀ (Nat.cast_pos.mpr hpos)]
    linarith

end Cslib.GameTheory.TwoLayerPacketNetwork
