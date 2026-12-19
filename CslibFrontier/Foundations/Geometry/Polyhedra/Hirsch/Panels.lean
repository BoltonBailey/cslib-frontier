/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Scene

/-!
# Affine time lines, node panels, and forest plans

Defines the interface between local per-node inequality panels and the global forest blocking
system in [OpenAI2026Hirsch]. An affine time function `Line` specifies time-varying right-hand
sides; a `Panel` collects the monotone, positive, bank-localized linear inequalities at a single
node `i` satisfying `Panel.Leaf` or `Panel.Internal` at probe times; and a `Plan` assembles panels,
shifts, lower-supporting tangent lines, and `SampleData` across all nodes and probes, inducing the
underlying `Network` (`Plan.net`) and gap schedule (`Plan.gap`).

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Line`, `Cslib.Polyhedra.Hirsch.Layer.Line.const`: affine functions
  `x ↦ slope * x + offset` on `ℝ` and constant lines.
* `Cslib.Polyhedra.Hirsch.Layer.Probe`: episode-bank probe pair `Fin N × Fin B`.
* `Cslib.Polyhedra.Hirsch.Layer.Panel`, `Cslib.Polyhedra.Hirsch.Layer.Panel.Feasible`,
  `Cslib.Polyhedra.Hirsch.Layer.Panel.Stops`, `Cslib.Polyhedra.Hirsch.Layer.Panel.Leaf`,
  `Cslib.Polyhedra.Hirsch.Layer.Panel.Internal`: per-node monotone inequality panel, feasibility,
  active-row stationarity, and leaf/internal behavioral specifications.
* `Cslib.Polyhedra.Hirsch.Layer.Plan`: complete forest plan combining probe times, node panels,
  parameters, shifts, tangent lines, and internal `SampleData`.
* `Cslib.Polyhedra.Hirsch.Layer.Plan.size`, `Cslib.Polyhedra.Hirsch.Layer.Plan.price`,
  `Cslib.Polyhedra.Hirsch.Layer.Plan.net`, `Cslib.Polyhedra.Hirsch.Layer.Plan.eps`,
  `Cslib.Polyhedra.Hirsch.Layer.Plan.gap`: derived node sizes, shifted prices, induced `Network`,
  scaling factors, and step-`k` pairwise gap targets.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Line.const_apply`, `Cslib.Polyhedra.Hirsch.Layer.Line.add_apply`,
  `Cslib.Polyhedra.Hirsch.Layer.Line.smul_apply`: evaluation formulas for `Line` operations.
* `Cslib.Polyhedra.Hirsch.Layer.Panel.silent`: any direction `Silent` at node `i` satisfies
  `panel.Stops`.
* `Cslib.Polyhedra.Hirsch.Layer.Plan.size_pos`: positivity of `plan.size i`.
* `Cslib.Polyhedra.Hirsch.Layer.Plan.gap_low`: `plan.size (tree.node i k) ≤ plan.gap i pos k` for
  all `k ≤ tree.depth i`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Panels` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Layer

open Forest

/-- Affine real function `x ↦ slope * x + offset` for time-varying inequality right-hand sides. -/
structure Line where
  /-- Linear slope coefficient of the affine function. -/
  slope : ℝ
  /-- Constant offset term of the affine function. -/
  offset : ℝ

instance : CoeFun Line (fun _ => ℝ → ℝ) := ⟨fun f x => f.slope * x + f.offset⟩

namespace Line

/-- Constant affine line `x ↦ a`. -/
def const (a : ℝ) : Line := ⟨0, a⟩
instance : Add Line := ⟨fun f g => ⟨f.slope + g.slope, f.offset + g.offset⟩⟩
instance : SMul ℝ Line := ⟨fun a f => ⟨a * f.slope, a * f.offset⟩⟩

@[simp] theorem const_apply (a x : ℝ) : const a x = a := by change 0 * x + a=a; ring
@[simp] theorem add_apply (f g : Line) (x : ℝ) : (f + g) x = f x + g x := by
  change (f.slope + g.slope) * x + (f.offset + g.offset) = (f.slope * x + f.offset) +
    (g.slope * x + g.offset)
  ring
@[simp] theorem smul_apply (a : ℝ) (f : Line) (x : ℝ) : (a • f) x = a * f x := by
  change (a * f.slope) * x + a * f.offset = a * (f.slope * x + f.offset)
  ring

end Line

variable {I : Type*} {L V h B N : ℕ} {code : Bundles L V}

/-- Episode-and-bank probe index `(episode, bank) : Fin N × Fin B`. -/
abbrev Probe (N B : ℕ) := Fin N × Fin B

/-- Per-node finite family of monotone, strictly positive, bank-localized time-varying linear
inequalities at node `i`. -/
structure Panel (I : Type*) (B V : ℕ) (i : I) where
  /-- Finite index type of rows in the panel. -/
  Row : Type
  [finite : Fintype Row]
  /-- Spatial linear functional for each panel row. -/
  coeff : Row → Form I B V
  /-- Affine time-dependent lower bound for each panel row. -/
  rhs : Row → Line
  /-- Every panel row functional is coordinatewise monotone. -/
  mono : ∀ r, Monotone (coeff r)
  /-- Every panel row functional evaluates strictly positively on `1`. -/
  pos : ∀ r, 0 < coeff r 1
  /-- Every single-port coordinate projection at node `i` appears as a panel row. -/
  individual : ∀ role pos, ∃ r, coeff r = LinearMap.proj (i, role, pos)
  /-- Each row depends only on the `none` ports and a single bank `some b` at node `i`. -/
  localizes : ∀ r, ∃ b : Fin B, ∀ x, (∀ pos, x (i, none, pos) = 0 ∧ x (i, some b, pos) = 0) →
    coeff r x = 0

attribute [instance] Panel.finite

namespace Panel

variable {i : I} (panel : Panel I B V i)

/-- Feasibility of `x` for all rows of `panel` at time `time`. -/
def Feasible (time : ℝ) (x : Space I B V) : Prop := ∀ r, panel.rhs r time ≤ panel.coeff r x
/-- Direction `dir` is annihilated by every row of `panel` that is active at `(time, x)`. -/
def Stops (time : ℝ) (x dir : Space I B V) : Prop :=
  ∀ r, panel.coeff r x = panel.rhs r time → panel.coeff r dir = 0

/-- Any direction `Silent` at node `i` satisfies `panel.Stops time x dir`. -/
theorem silent {time : ℝ} {x dir : Space I B V} (hs : Silent dir i) : panel.Stops time x dir := by
  intro r _
  obtain ⟨b, hb⟩ := panel.localizes r
  exact hb _ (fun pos => ⟨hs none pos, hs (some b) pos⟩)

/-- Leaf-panel contract at `(time, shift, b)`: feasible points keep non-`b` shifted terminals above
`1`, and nonnegative shifted `b`-terminals allow arbitrary `f`-impulses to satisfy `Stops`. -/
def Leaf (time shift : ℝ) (b : Fin B) : Prop :=
  ∀ x, panel.Feasible time x →
    (∀ pos d, d ≠ b → 1 < terminal i d pos x - shift) ∧
    ((∀ pos, shift ≤ terminal i b pos x) → ∀ f, panel.Stops time x (impulse i b 0 0 f 0))

/-- Internal-panel contract at `(time, shift, b, data)`: feasible points satisfy `data.Prices`,
separate non-`b` bank values above `z` and `eps * (cost + lam)`, and stop admissible `Motion`
impulses when bank-`b` values are strictly positive. -/
def Internal {par : Parameters code} (time shift : ℝ) (b : Fin B) (data : SampleData par) : Prop :=
  ∀ x, panel.Feasible time x →
    let z := fun l => W i l x - shift / 2 - data.shift
    let p := fun l => P i l x - shift
    let value := fun pos d => base i pos x + terminal i d pos x - shift
    data.Prices z p ∧
    (∀ l d, d ≠ b → z l ≤ value (false, l) d) ∧
    (∀ l d, d ≠ b → par.eps * (data.cost p l + par.lam) ≤ value (true, l) d) ∧
    ((∀ pos, 0 < value pos b) → ∀ w v f g, data.Motion z p w v f g →
      panel.Stops time x (impulse i b w v f g))

end Panel

/-- Complete forest plan combining probe times, per-node panels, parameters, concave/convex shift
tangents, and internal `SampleData` over episodes `ep`. -/
structure Plan (tree : Forest I (Fin V) h) (code : Bundles L V) (ep : Episodes N) (B C : ℕ) where
  /-- Probe timestamp assigned to each episode-bank pair `t : Probe N B`. -/
  time : Probe N B → ℝ
  /-- Each probe time `time t` lies strictly inside its episode `(ep.left t.1, ep.right t.1)`. -/
  interior : ∀ t, time t ∈ Ioo (ep.left t.1) (ep.right t.1)
  /-- Local inequality panel attached to each forest node `i`. -/
  panel : ∀ i, Panel I B V i
  /-- Row count upper bound `C * N * B ^ 2` for each node panel. -/
  rows : ∀ i, Fintype.card (panel i).Row ≤ C * N * B ^ 2
  /-- Scale parameters assigned to each forest node `i`. -/
  par : I → Parameters code
  /-- Reference shift `shift i t` at node `i` and probe `t`. -/
  shift : I → Probe N B → ℝ
  /-- Lower-supporting affine tangent line `tangent i t` for `shift i` at probe `t`. -/
  tangent : I → Probe N B → Line
  /-- Tangent line `tangent i t` agrees with `shift i t` at `time t`. -/
  touches : ∀ i t, tangent i t (time t) = shift i t
  /-- Every tangent line `tangent i s` lies below `shift i t` at every probe time `time t`. -/
  below : ∀ i s t, tangent i s (time t) ≤ shift i t
  /-- Root nodes (`tree.depth i = 0`) have identically zero shift. -/
  root : ∀ i, tree.depth i = 0 → ∀ t, shift i t = 0
  /-- Parent-to-child margin condition `10 * (par j).delta < size i` along every forest edge. -/
  margin : ∀ i j l, tree.path i = (j, l) :: tree.path j →
    10 * (par j).delta < if tree.depth i < h then (par i).allow else 1 / 2
  /-- Local `SampleData` attached to each internal node `i` and probe `t`. -/
  data : ∀ i, tree.depth i < h → Probe N B → SampleData (par i)
  /-- Along each edge `i → (j, l)`, the parent's `child` shift equals `shift i t`. -/
  child : ∀ i j l (he : tree.path i = (j, l) :: tree.path j) t,
    (data j (Network.parent_bound he) t).child = shift i t
  /-- Every leaf panel satisfies `Panel.Leaf` at every probe `t`. -/
  leaf : ∀ i, ¬tree.depth i < h → ∀ t, (panel i).Leaf (time t) (shift i t) t.2
  /-- Every internal panel satisfies `Panel.Internal` at every probe `t` for `data i hi t`. -/
  internal : ∀ i hi t, (panel i).Internal (time t) (shift i t) t.2 (data i hi t)

namespace Plan

variable {tree : Forest I (Fin V) h} {ep : Episodes N} {C : ℕ} (plan : Plan tree code ep B C)

/-- Node threshold size: `(plan.par i).allow` for internal nodes and `1 / 2` for leaves. -/
def size (i : I) := if tree.depth i < h then (plan.par i).allow else (1 / 2 : ℝ)
/-- Every node size `plan.size i` is strictly positive. -/
theorem size_pos (i : I) : 0 < plan.size i := by
  unfold size
  split
  · exact (plan.par i).allow_pos
  · norm_num

/-- Shifted price vector `l ↦ P i l x - plan.shift i t` at node `i` and probe `t`. -/
def price (t : Probe N B) (x : Space I B V) (i : I) (l : Fin V) := P i l x - plan.shift i t

/-- Forest `Network` induced by `plan` at probe `t` and point `x`. -/
def net (t : Probe N B) (x : Space I B V) : Network tree code where
  par := plan.par
  cost i := if hi : tree.depth i < h then (plan.data i hi t).cost (plan.price t x i) else 0
  size := plan.size
  positive := plan.size_pos
  internal i hi := by simp [size, hi]
  margin := plan.margin

/-- Price scaling factor `(plan.par i).eps` at node `i`. -/
def eps (i : I) := (plan.par i).eps

/-- Target pairwise gap at `(i, pos, k)`: `allow`/`mu`/`1` at `k = 0`, and
`eps * delta` of `tree.node i k` at `k > 0`. -/
def gap (i : I) (pos : Position V) (k : ℕ) :=
  if k = 0 then if tree.depth i < h then
    if pos.1 then (plan.par i).allow else (plan.par i).mu
    else 1
  else plan.eps (tree.node i k) * (plan.par (tree.node i k)).delta

/-- At every step `k ≤ tree.depth i`, the target gap dominates the ancestor node's size. -/
theorem gap_low (i : I) (pos : Position V) {k : ℕ} (hk : k ≤ tree.depth i) :
    plan.size (tree.node i k) ≤ plan.gap i pos k := by
  cases k with
  | zero =>
    change plan.size i ≤ plan.gap i pos 0
    by_cases hi : tree.depth i < h
    · simp only [gap, size, hi, ↓reduceIte]
      split
      · rfl
      · exact (plan.par i).floorSmall
    · norm_num [gap, size, hi]
  | succ k =>
    have hi := Network.parent_bound (tree.step_node i hk)
    simp only [size, gap, hi, Nat.succ_ne_zero, ↓reduceIte, eps, Parameters.allow, mul_div_assoc]
    let par := plan.par (tree.node i (k + 1))
    exact mul_le_mul_of_nonneg_left (by linarith [par.lsmall, par.dpos] : par.lam / 4 ≤ par.delta)
      par.epos.le

end Plan
end Cslib.Polyhedra.Hirsch.Layer
