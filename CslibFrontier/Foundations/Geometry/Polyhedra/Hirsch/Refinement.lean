/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Tuning

/-!
# Stage refinement, foil attachment, and switched-direction setup

Connects the stage-`k` screened rule of `Tuning` with straddler scale-coloring, dyadic band
bucketing, foil barrier attachment, and fresh-pin advancement in [OpenAI2026Hirsch]. Given a
stage-`k` invariant, defines per-vertex scale colors `Stage.scale`, cut bands `Stage.band`,
bucket labels `Stage.pick`, foil barriers `Stage.bars`, and the advanced rule `Stage.advance`,
culminating in `Cslib.Polyhedra.Hirsch.Layer.Board.Stage.switched` to supply `Ledger.Switched` for
any nonempty dyadic bin.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Board.Stage.scale`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Stage.band`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Stage.pick`: per-vertex straddler scale signature, stage-`k`
  cut band in round `mid`, and its dyadic mass bucket.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Stage.bars`: foil barrier bits attached to a vertex based on
  its dyadic bucket `pick`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Stage.advance`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Stage.draw`: advanced stage-`(k + 1)` rule and the
  associated fresh-pin thinning draw.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Board.Stage.band_eq`: identifies `Stage.band` with `Ledger.band`
  on a fixed `u.a ^ (k + 1)`-block.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Stage.support`: every barrier bit in `Stage.bars` is a
  non-pin bit in the stage-`(k + 1)` visibility scope.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Stage.visible_next`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Stage.reliable_next`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Stage.thin`: visibility, reliability, and thinning inclusion
  for `Stage.advance`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Stage.switched`: builds `Ledger.Switched` on any
  `u.a ^ (k + 1)`-block for rounds linked to a fixed scale color and nonempty dyadic bin.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Refinement` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Board.Stage

open Coins

variable {I Bit : Type*} [Fintype Bit] [DecidableEq Bit] [Fintype I] {coin : Coins Bit}
  {raw fresh : coin.Raw I} {n : ℕ} {w : Board I n} {tag : Stamp Bit I} {k : ℕ} {u : Dials}
  {rule : Rules raw} {old mid q : w.Round} {d : Bool}
  (G : Stage tag u k rule old d) (v : u.Valid) (hk : k < u.h)

open Classical in
/-- Straddler scale-color signature assigned to vertex `i` inside its `u.a ^ (k + 1)`-block. -/
def scale (i : I) : u.Scale :=
  Ledger.colors (G.gate v hk.le) old (piece (u.a ^ (k + 1)) (w.place i / u.a ^ (k + 1))) d (u.D k)
    u.a u.h u.theta i
open Classical in
/-- Stage-`k` ledger cut band at vertex `i` in round `mid` on `i`'s `u.a ^ (k + 1)`-block. -/
def band (mid : w.Round) (i : I) :=
  Ledger.band (G.gate v hk.le) (piece (u.a ^ (k + 1)) (w.place i / u.a ^ (k + 1))) d (u.D k) mid i
open Classical in
/-- Dyadic mass bucket assigned to the pin mass of `G.band v hk mid i`. -/
def pick (mid : w.Round) (i : I) : u.Bin := bucket u.t u.J (raw.pins.mass (G.band v hk mid i))

open Classical in
/-- On `piece (u.a ^ (k + 1)) j`, `G.band` coincides with `Ledger.band` over that block. -/
theorem band_eq {i : I} {j : ℕ} (hi : w.place i ∈ piece (u.a ^ (k + 1)) j) :
    G.band v hk mid i = Ledger.band (G.gate v hk.le) (piece (u.a ^ (k + 1)) j) d (u.D k) mid i := by
  change w.place i / u.a ^ (k + 1) = j at hi
  subst j
  rfl

open Classical in
include G v in
/-- Stage-`k` ledger per-key weight parameter is bounded above by `u.key`. -/
private theorem key_le : Ledger.key raw.pins u.A ≤ u.key :=
  mul_le_mul_of_nonneg_left (G.rate.le.trans (v.rate_le k)) (by linarith [v.link])

open Classical in
include G v in
/-- Stage-`k` ledger pair-collision parameter `Ledger.beta` is bounded above by `u.beta`. -/
private theorem beta_le : Ledger.beta raw.pins u.K u.M u.A ≤ u.beta :=
  mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add_left (G.key_le v) _) (by positivity))
    (mul_nonneg (by norm_num) v.mass)

open Classical in
/-- When `mid` links along a fixed scale color `c`, the straddler mass at every `d`-shore vertex
in `piece (u.a ^ (k + 1)) j` is at most `u.err`. -/
private theorem rare (hn : n ≤ u.a ^ u.h) (hm : mid.Finer old) {c : u.Scale}
    (hl : mid.Links d (fun i => G.scale v hk i = c)) (j : ℕ) (i : I)
    (hi : w.place i ∈ piece (u.a ^ (k + 1)) j) (he : w.Shore d i) :
    raw.pins.mass ((Ledger.book (G.gate v hk.le) (piece (u.a ^ (k + 1)) j) d (u.D k) mid i
      (flat (u.D k).limit)).filter (fun s => mid.Straddles d s (piece (u.a ^ (k + 1)) j) i)) ≤
      u.err := by
  let L := G.ledger v hk j
  have suff : ∀ i, G.scale v hk i = c → w.place i ∈ piece (u.a ^ (k + 1)) j →
    Ledger.colors (G.gate v hk.le) old (piece (u.a ^ (k + 1)) j) d (u.D k) u.a u.h u.theta i = c :=
    by
      intro x h hx
      change w.place x / u.a ^ (k + 1) = j at hx
      exact (congrArg (fun z => Ledger.colors (G.gate v hk.le) old (piece (u.a ^ (k + 1)) z) d
        (u.D k) u.a u.h u.theta x) hx.symm).trans h
  apply L.straddlers hm (by have := v.base; omega) hn v.scale
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (G.beta_le v) (by norm_num)) v.compare)
    ((add_le_add_left (G.key_le v) _).trans v.discard) (color := c) ?_ hi he
  refine ⟨fun i h => suff _ (hl.east i h), fun i h => ?_⟩
  obtain ⟨y, hy, hm, hv, hh⟩ := hl.west i h
  exact ⟨y, hy, hm, hv, suff _ hh⟩

variable (foil : ∀ j : Fin u.J, Foil coin tag (k + 1) raw.pins.rate u.L (price u.t j))

open Classical in
/-- Foil barrier bits attached to vertex `i`: empty for bin `none`, and `(foil j).bits` of `band`
for bin `some j`. -/
def bars (mid : w.Round) (i : I) : Finset Bit :=
  match G.pick v hk mid i with
  | none => ∅
  | some j => (foil j).bits (G.band v hk mid i)

open Classical in
/-- Every bit in `G.bars v hk foil mid i` is a non-pin bit inside the stage-`(k + 1)` visibility
scope of `i`. -/
theorem support (mid : w.Round) (i : I) (b : Bit) (h : b ∈ G.bars v hk foil mid i) :
    ¬tag.pin b ∧ b ∈ tag.scope w (k + 1) (u.a ^ (k + 1)) i := by
  unfold bars at h
  split at h
  · simp at h
  · rename_i j _
    exact (foil j).visible _ i (fun _ hs => Ledger.support rfl (Ledger.band_sub hs)) b h

open Classical in
/-- Total coin weight of `G.bars v hk foil mid i` is at least `exp (-8 * u.L)`. -/
private theorem barrier_bound (mid : w.Round) (i : I) :
    Real.exp (-8 * u.L) ≤ coin.weight (G.bars v hk foil mid i) := by
  unfold bars
  split
  · simp [Coins.weight, v.lambda]
  · rename_i j h
    exact (foil j).low _ (bucket_high h).2.le

variable (hf : tag.Fresh fresh k)

open Classical in
/-- Stage-`(k + 1)` rule obtained by advancing the screened stage-`k` rule with `fresh` pins and
foil barriers `G.bars`. -/
def advance (mid : w.Round) := hf.advance G.view (G.bars v hk foil mid) (G.support v hk foil mid)

open Classical in
/-- The advanced rule satisfies `Stamp.Visible` at stage `k + 1` and width `u.a ^ (k + 1)`. -/
theorem visible_next (mid : w.Round) : tag.Visible w (G.advance v hk foil hf mid) (k + 1)
    (u.a ^ (k + 1)) :=
  hf.visible G.view _ _

open Classical in
/-- The advanced rule is reliable with margin `u.margin (k + 1)` and loss `u.cost (k + 1)`. -/
theorem reliable_next (mid : w.Round) :
    (G.advance v hk foil hf mid).Reliable w.place u.K (u.margin (k + 1)) (u.cost (k + 1)) := by
  rw [Dials.margin, pow_succ (Real.exp _)]
  exact hf.reliable G.view _ _ (Real.exp_pos _) (by simp [v.lambda])
    (G.barrier_bound v hk foil mid) (G.checked v)

variable (hide s : Finset I) (hs : s ⊆ hide)

open Classical in
/-- Fresh-pin thinning draw pairing the screened stage-`k` watched selector with `fresh.pins`. -/
def draw := hf.draw G.view (G.gate v hk.le) rfl hide s hs

open Classical in
/-- Keys watched under `G.advance` are contained in the thinned draw `(G.draw ...).thin`. -/
theorem thin (x : Table Bit) : (G.advance v hk foil hf mid).watch hide s x ⊆
    (G.draw v hk hf hide s hs).thin x :=
  fun g hg => (hf.watched G.view _ rfl hide s hs _ _ x g hg).1

open Classical in
/-- Assembles the `Ledger.Switched` package on `piece (u.a ^ (k + 1)) j` when `mid` links a
scale color `c` and `q` links a nonempty dyadic bin `some bin`. -/
theorem switched (hn : n ≤ u.a ^ u.h) (hm : mid.Finer old) (hq : q.Finer mid) {c : u.Scale}
    (hl : mid.Links d (fun i => G.scale v hk i = c)) {bin : Fin u.J}
    (hl' : q.Links d (fun i => G.pick v hk mid i = some bin)) (j : ℕ) :
    Ledger.Switched (G.gate v hk.le) old (piece (u.a ^ (k + 1)) j) d (u.D k) u.M u.A
      (G.draw v hk hf hide s hs) mid q (fun i => G.pick v hk mid i = some bin)
      ((G.advance v hk foil hf mid).watch hide s) (price u.t bin) u.err (Real.exp (-u.L)) u.U := by
  have hlow := price_low v.tpos bin.val
  have ht := v.tpos
  have key : 0 ≤ u.key := (G.ledger v hk j).positive.2.1.trans (G.key_le v)
  refine ⟨G.ledger v hk j, hm, hq, hl', G.thin v hk foil hf hide s hs, G.crude v hide s hs j,
    G.rare v hk hn hm hl j, ?_, (foil bin).positive, ?_, ?_, (Real.exp_pos _).le, ?_⟩
  · intro i hi hp
    rw [← G.band_eq v hk hi]
    exact (bucket_high hp).1
  · change u.err + u.loss ≤ _
    linarith [v.err_pos, v.discard, v.rare]
  · nlinarith [G.beta_le v, v.compare, v.err_pos, v.rare, v.scale]
  intro B hB
  refine ⟨_, (foil bin).high B hB, ?_, fun g hh R =>
    (foil bin).independent B (G.visible_next v hk foil hf mid) hide s q _ d R g hh⟩
  intro g hg hp hsub x hx
  have hh := (hf.watched G.view (G.gate v hk.le) rfl hide s hs _ _ x g hx).2
  change All (G.bars v hk foil mid g) x at hh
  rw [bars, hp, G.band_eq v hk hg] at hh
  exact fun b hb => hh _ (Finset.image_mono _ hsub hb)

end Cslib.Polyhedra.Hirsch.Layer.Board.Stage
