/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Footprint

/-!
# Geometric module interface and reduction to `Bank.Schedules`

Defines the `Cslib.Polyhedra.Hirsch.Forest.Modules` realization interface and the conditional
statement `Cslib.Polyhedra.Hirsch.Forest.ModuleTheorem` of [OpenAI2026Hirsch]. A `Modules` witness
implements an upgraded forest over `Port client.Coord B V` with interior sample times, physical
`Descent` at perturbed extreme points, endpoint `Anchor` bounds, `Footprint` support controls, and
a cubic row budget; `Cslib.Polyhedra.Hirsch.Forest.schedules` compiles any family of such modules
into a `Bank.Schedules` witness between `Forest.bank A H` and
`Forest.bank (Upgrade V A) (h + 2 * H)`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Forest.device`: packages a blocking system on `Port client.Coord B V`
  with the compiled forest program `(tree.compiled B).program`.
* `Cslib.Polyhedra.Hirsch.Forest.Modules`: colored blocking realization of an upgraded forest with
  perturbed physical descents, endpoint anchors, footprint bounds, and cubic row count.
* `Cslib.Polyhedra.Hirsch.Forest.ModuleTheorem`: conditional existence of `Modules` at exponential
  episode counts `L ^ h` with `(2 * V) ^ rate ≤ L`.

## Main results

* `Cslib.Polyhedra.Hirsch.Forest.schedules`: converts a uniform supply of `Modules` into a
  `Bank.Schedules` witness from `Forest.bank A H` to `Forest.bank (Upgrade V A) (h + 2 * H)` with
  span `6 * V + 2 * (h + 2 * H + 1)`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Modules` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Forest

variable {client : Program} {A : Type} [Nonempty A] {B V h H N : ℕ}
  (tree : Forest client.Coord (Upgrade V A) (h + 2 * H))

/-- Packages a blocking system `block` on `Port client.Coord B V` with `(tree.compiled B).program`.
-/
-- mono-type: Package bundles Row and Program.Coord in Type
abbrev device {Row : Type} [Fintype Row] (block : Blocking (Port client.Coord B V) Row) : Package
    where
  prog := (tree.compiled B).program
  Row := Row
  block := block

/-- Geometric module realization of an upgraded forest `tree` over `ep`, bundling a colored blocking
system on `Port client.Coord B V` with perturbed physical descents, anchors, footprints, and a
cubic row bound. -/
-- mono-type: Packages Forest.device into Type-bundled Package
structure Modules (ep : Episodes N) (B overhead : ℕ) where
  /-- Row index type of the module blocking system. -/
  Row : Type
  [finiteRow : Fintype Row]
  /-- Blocking system on compiled port coordinates `Port client.Coord B V`. -/
  block : Blocking (Port client.Coord B V) Row
  /-- Bucket-and-coordinate coloring of `tree.device block` for `client`. -/
  paint : Coloring (tree.device block) client B
  /-- Interior sample time chosen for each episode and bucket. -/
  time : Fin N → Fin B → ℝ
  /-- Every sample time lies strictly inside its episode interval. -/
  interior : ∀ idx b, time idx b ∈ Ioo (ep.left idx) (ep.right idx)
  /-- Positive perturbation radius. -/
  eps : ℝ
  /-- Positivity of `eps`. -/
  positive : 0 < eps
  /-- Every extreme point of a small red-perturbed restricted slice admits a physical `Descent` into
  its represented client coordinates. -/
  probe : ∀ delta : Row → ℝ, (∀ row, 0 ≤ delta row ∧ delta row < eps) →
    ∀ idx b usable,
      let sys := block.restriction usable ((block.slice (time idx b)).rhs + paint.vary true delta)
      ∀ pt ∈ sys.body.extremePoints ℝ,
        tree.physical.Descent usable b (paint.represented b (Subtype.val '' sys.active pt))
  /-- Endpoint anchor bound at tolerance `2 * eps` with at most `2 * V * card Coord` touched
  buckets. -/
  anchor : ∀ idx pt, pt = ep.left idx ∨ pt = ep.right idx →
    paint.Anchor pt (2 * eps) (2 * V * Fintype.card client.Coord)
  /-- Each `(bucket, node)` color group contains at most `2 * V` rows. -/
  groupBound : ∀ b i, (paint.group b i).ncard ≤ 2 * V
  /-- Every colored (red) row in `paint.group b i` has a `3`-footprint at `(b, b, i)`. -/
  red : ∀ b i row, row ∈ paint.group b i → tree.physical.Footprint b b i 3 (block.support row)
  /-- Every row of `block` has a `(6 * V)`-footprint for some bucket pair `(b, d)` and node `i`. -/
  support : ∀ row, ∃ b d i, tree.physical.Footprint b d i (6 * V) (block.support row)
  /-- Total row count is bounded by `overhead * N * (B * Fintype.card client.Coord) ^ 3`. -/
  rows : Fintype.card Row ≤ overhead * N * (B * Fintype.card client.Coord) ^ 3

attribute [instance] Modules.finiteRow

/-- Compiles a uniform supply of `Modules` realizations (with `4 * V ≤ overhead`) into a
`Bank.Schedules` witness from `Forest.bank A H` to `Forest.bank (Upgrade V A) (h + 2 * H)` with span
`6 * V + 2 * (h + 2 * H + 1)`. -/
-- mono-type: Bank bundles Program.Coord and alphabet A in Type
theorem schedules [Nonempty (Upgrade V A)] {overhead : ℕ} (ho : 4 * V ≤ overhead)
    (supply : ∀ (prog : Program) (tree : Forest prog.Coord (Upgrade V A) (h + 2 * H)),
      0 < Fintype.card prog.Coord → ∀ B, 0 < B → ∀ ep : Episodes N,
      Nonempty (tree.Modules ep B overhead)) :
    (bank A H).Schedules (bank (Upgrade V A) (h + 2 * H)) N V overhead
      (6 * V + 2 * (h + 2 * H + 1)) := by
  rintro prog ⟨src, hv, ha⟩ hm B hb ep
  obtain ⟨mod⟩ := supply prog src hm B hb ep
  have he : prog.closure = src.program.closure := by
    funext s
    unfold Program.closure
    rw [ha]
  let samples : Samples prog ep B V := {
    pkg := src.device mod.block, paint := mod.paint, time := mod.time, interior := mod.interior,
    eps := mod.eps, positive := mod.positive, anchor := mod.anchor, groupBound := mod.groupBound,
    probe := by
      intro delta hd idx b usable hu sys pt hp
      rw [hv]
      exact src.compile_viable usable b _ hu (mod.probe delta hd idx b usable pt hp),
    spanBound := by
      intro b coords pick hp
      rw [he]
      exact src.compile_union b coords _ (fun i hi => mod.red b i _ (hp i hi)) }
  apply samples.schedule
  refine ⟨(src.compiled B).accepts, ?_, mod.rows, ?_⟩
  · change Fintype.card (Port prog.Coord B V) ≤ _
    simp only [Port, Position, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
      Fintype.card_bool]
    calc
      _ ≤ Fintype.card prog.Coord * ((2 * B) * (2 * V)) := by gcongr; omega
      _ = 4 * V * (B * Fintype.card prog.Coord) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ho
  · intro row
    obtain ⟨b, d, i, hf⟩ := mod.support row
    exact src.compile_span b d i hf

/-- Conditional module-existence interface of [OpenAI2026Hirsch]: for every `rate`, there exist
`L ≥ 2`, `V > 0`, and `overhead ≥ 4 * V` with `(2 * V) ^ rate ≤ L` such that every upgraded forest
of height `h + 2 * H` (with `0 < h`), nonempty coordinates, positive `B`, and `L ^ h` episodes
admits a `Forest.Modules` realization. -/
def ModuleTheorem : Prop :=
  ∀ rate : ℕ, ∃ L V overhead : ℕ, 2 ≤ L ∧ 0 < V ∧ (2 * V) ^ rate ≤ L ∧ 4 * V ≤ overhead ∧
    ∀ (h H : ℕ), 0 < h → ∀ (A : Type) [Nonempty A] (prog : Program)
      (tree : Forest prog.Coord (Upgrade V A) (h + 2 * H)), 0 < Fintype.card prog.Coord →
      ∀ B, 0 < B → ∀ ep : Episodes (L ^ h), Nonempty (tree.Modules ep B overhead)

end Cslib.Polyhedra.Hirsch.Forest
