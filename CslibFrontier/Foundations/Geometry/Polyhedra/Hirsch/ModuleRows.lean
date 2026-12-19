/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Panels

/-!
# Blocking-system rows, colors, and propagated values of a plan

Assembles a `Plan` into a full time-varying `Blocking` system (`Plan.block`) on `Port I B V` in
[OpenAI2026Hirsch]. Its row index `Plan.Rows` combines per-node panel rows, root red output rows
`Plan.Red`, and step-by-step floor/pair-gap rows `Plan.Pairs` backed by tangent lines `Plan.line`.
Establishes monotonicity and positivity of all row functionals, ordinary coordinate-lower-bound
rows, and the step recurrence `Plan.value_step` for shifted propagated values `Plan.value`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Plan.Red`, `Cslib.Polyhedra.Hirsch.Layer.Plan.Pairs`,
  `Cslib.Polyhedra.Hirsch.Layer.Plan.Rows`: index types for root red rows, floor/pair-gap rows,
  and all rows of a plan.
* `Cslib.Polyhedra.Hirsch.Layer.Plan.red`, `Cslib.Polyhedra.Hirsch.Layer.Plan.pair`: constructors
  embedding red and pair indices into `plan.Rows`.
* `Cslib.Polyhedra.Hirsch.Layer.Plan.coeff`, `Cslib.Polyhedra.Hirsch.Layer.Plan.line`,
  `Cslib.Polyhedra.Hirsch.Layer.Plan.rhs`, `Cslib.Polyhedra.Hirsch.Layer.Plan.color`: row linear
  functionals, step tangent lines, affine right-hand sides, and bank-node coloring of red rows.
* `Cslib.Polyhedra.Hirsch.Layer.Plan.block`, `Cslib.Polyhedra.Hirsch.Layer.Plan.raised`,
  `Cslib.Polyhedra.Hirsch.Layer.Plan.value`: induced `Blocking` system, red-perturbed right-hand
  side at probe `t`, and shifted propagated value at step `k`.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Plan.line_touch`, `Cslib.Polyhedra.Hirsch.Layer.Plan.line_below`:
  each step line `plan.line i k` touches `plan.shift (tree.node i k) t` at `time t` and stays
  below it at all probe times.
* `Cslib.Polyhedra.Hirsch.Layer.Plan.coeff_pos`, `Cslib.Polyhedra.Hirsch.Layer.Plan.ordinary`:
  monotonicity and strict positivity of every row functional, and existence of uncolored
  single-coordinate lower-bound rows.
* `Cslib.Polyhedra.Hirsch.Layer.Plan.value_root`,
  `Cslib.Polyhedra.Hirsch.Layer.Plan.value_internal`,
  `Cslib.Polyhedra.Hirsch.Layer.Plan.value_leaf`, `Cslib.Polyhedra.Hirsch.Layer.Plan.value_step`:
  identities evaluating `plan.value` at the root, at step `0` of internal/leaf nodes, and across a
  single propagation step.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.ModuleRows` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Layer

open Forest

variable {I : Type*} {L V h B N C : ℕ} {code : Bundles L V}
  {tree : Forest I (Fin V) h} {ep : Episodes N}

/-- Every propagated output functional `output tree eps i pos b k` is coordinatewise monotone and
strictly positive on `1` whenever `eps` is strictly positive. -/
private theorem output_positive (eps : I → ℝ) (he : ∀ i, 0 < eps i) (i : I) (pos : Position V)
    (b : Fin B) (k : ℕ) : Monotone (output tree eps i pos b k) ∧ 0 < output tree eps i pos b k 1 :=
      by
  induction k with
  | zero =>
    simp only [output, quick, base]
    split
    · split
      · exact ⟨fun _ _ hh => add_le_add (add_le_add (hh _) (hh _)) (hh _), by
        norm_num [P, W, terminal]⟩
      · exact ⟨fun _ _ hh => add_le_add (hh _) (hh _), by norm_num [W, terminal]⟩
    · rw [zero_add]
      exact ⟨fun _ _ hh => hh _, one_pos⟩
  | succ k ih =>
    rw [output]
    split
    · exact ⟨fun _ _ hh => add_le_add (add_le_add (hh _) (hh _))
        (mul_le_mul_of_nonneg_left (ih.1 hh) (he _).le),
        add_pos (add_pos one_pos one_pos) (mul_pos (he _) ih.2)⟩
    · exact ih

namespace Plan

variable (plan : Plan tree code ep B C)

/-- Index type `I × Position V × Fin B` of root red output rows. -/
abbrev Red (I : Type*) (B V : ℕ) := I × Position V × Fin B
/-- Index type of per-step floor (`b = d`) and pairwise gap (`b ≠ d`) rows along `tree.path i`. -/
abbrev Pairs (tree : Forest I (Fin V) h) (N B : ℕ) :=
  Σ i, Position V × Fin (tree.depth i + 1) × Probe N B × Fin B × Fin B

/-- Disjoint union of all node panel rows, red rows, and floor/pair-gap rows of `plan`. -/
abbrev Rows := (Σ i, (plan.panel i).Row) ⊕ Red I B V ⊕ Pairs tree N B

/-- Embeds a red-row index `(i, pos, b)` into `plan.Rows`. -/
def red (i : I) (pos : Position V) (b : Fin B) : plan.Rows := .inr (.inl (i, pos, b))

/-- Embeds a floor/pair-gap row index `(i, pos, k, t, b, d)` into `plan.Rows`. -/
def pair (i : I) (pos : Position V) (k : Fin (tree.depth i + 1)) (t : Probe N B) (b d : Fin B) :
    plan.Rows := .inr (.inr ⟨i, pos, k, t, b, d⟩)

/-- Spatial linear functional of each row in `plan.Rows`: panel coefficients, root outputs for red
rows, and single (`b = d`) or summed (`b ≠ d`) step-`k` outputs for pair rows. -/
def coeff : plan.Rows → Form I B V
  | .inl ⟨i, r⟩ => (plan.panel i).coeff r
  | .inr (.inl (i, pos, b)) => output tree plan.eps i pos b (tree.depth i)
  | .inr (.inr ⟨i, pos, k, _, b, d⟩) =>
    if b = d then output tree plan.eps i pos b k
    else output tree plan.eps i pos b k + output tree plan.eps i pos d k

/-- Affine shift tangent at step `k` along `tree.path i`: `Line.const 0` at the root
(`k = tree.depth i`) and `plan.tangent (tree.node i k) t` otherwise. -/
def line (i : I) (k : ℕ) (t : Probe N B) :=
  if k = tree.depth i then Line.const 0 else plan.tangent (tree.node i k) t

/-- The shift at the root node `tree.node i (tree.depth i)` is zero for every probe `t`. -/
private theorem root_shift (i : I) (t : Probe N B) : plan.shift (tree.node i
    (tree.depth i)) t = 0 :=
  plan.root _ (by rw [tree.depth_node i le_rfl, Nat.sub_self]) _

/-- Evaluating `plan.line i k t` at `plan.time t` recovers `plan.shift (tree.node i k) t`. -/
theorem line_touch (i : I) (k : ℕ) (t : Probe N B) :
    plan.line i k t (plan.time t) = plan.shift (tree.node i k) t := by
  unfold line
  split
  · subst k
    simp [plan.root_shift]
  · exact plan.touches ..

/-- For all probes `s` and `t`, `plan.line i k s (plan.time t) ≤ plan.shift (tree.node i k) t`. -/
theorem line_below (i : I) (k : ℕ) (s t : Probe N B) :
    plan.line i k s (plan.time t) ≤ plan.shift (tree.node i k) t := by
  unfold line
  split
  · subst k
    simp [plan.root_shift]
  · exact plan.below ..

/-- Affine time-varying right-hand side of each row in `plan.Rows`. -/
def rhs : plan.Rows → Line
  | .inl ⟨i, r⟩ => (plan.panel i).rhs r
  | .inr (.inl _) => Line.const 0
  | .inr (.inr ⟨i, pos, k, t, b, d⟩) =>
    if b = d then plan.line i k t else (2 : ℝ) • plan.line i k t + Line.const (plan.gap i pos k)

/-- Colors red rows `red i pos b` with `some (b, i)` and leaves panel and pair rows uncolored. -/
def color : plan.Rows → Option (Fin B × I)
  | .inr (.inl (i, _, b)) => some (b, i)
  | _ => none

/-- Every row functional `plan.coeff r` is coordinatewise monotone and strictly positive on `1`. -/
theorem coeff_pos (r : plan.Rows) : Monotone (plan.coeff r) ∧ 0 < plan.coeff r 1 := by
  have hout := output_positive (tree := tree) (B := B) plan.eps (fun i => (plan.par i).epos)
  rcases r with ⟨i, r⟩ | ⟨i, pos, b⟩ | ⟨i, pos, k, t, b, d⟩
  · exact ⟨(plan.panel i).mono r, (plan.panel i).pos r⟩
  · exact hout ..
  · simp only [coeff]
    split
    · exact hout ..
    · exact ⟨fun _ _ hh => add_le_add ((hout ..).1 hh) ((hout ..).1 hh),
      add_pos (hout ..).2 (hout ..).2⟩

/-- Every port `x` has an uncolored positive-weight single-coordinate row coming from its panel. -/
theorem ordinary (x : Port I B V) : ∃ r, ∃ w : ℝ, plan.color r = none ∧
    0 < w ∧ plan.coeff r = w • LinearMap.proj x := by
  obtain ⟨i, role, pos⟩ := x
  obtain ⟨r, hr⟩ := (plan.panel i).individual role pos
  exact ⟨.inl ⟨i, r⟩, 1, rfl, one_pos, by simpa [coeff] using hr⟩

/-- Time-varying `Blocking` system on `Port I B V` induced by `plan.coeff` and `plan.rhs`. -/
def block : Blocking (Port I B V) plan.Rows where
  coeff := plan.coeff
  slope r := (plan.rhs r).slope
  offset r := (plan.rhs r).offset
  monotone r := (plan.coeff_pos r).1
  positive r := (plan.coeff_pos r).2
  individual x := by obtain ⟨r, w, _, hw⟩ := plan.ordinary x; exact ⟨r, w, hw⟩

/-- Right-hand side at probe `t` with red rows replaced by the perturbation values `a`. -/
def raised (t : Probe N B) (a : Red I B V → ℝ) : plan.Rows → ℝ
  | .inr (.inl r) => a r
  | r => plan.rhs r (plan.time t)

/-- Shifted propagated value `output tree plan.eps i pos b k x - plan.shift (tree.node i k) t`. -/
def value (t : Probe N B) (x : Space I B V) (i : I) (pos : Position V) (k : ℕ) (b : Fin B) :=
  output tree plan.eps i pos b k x - plan.shift (tree.node i k) t

/-- At the root (`k = tree.depth i`), `plan.value` equals the red-row evaluation
`plan.coeff (plan.red i pos b) x`. -/
theorem value_root (t : Probe N B) (x : Space I B V) (i : I) (pos : Position V) (b : Fin B) :
    plan.value t x i pos (tree.depth i) b = plan.coeff (plan.red i pos b) x := by
  simp [value, plan.root_shift, coeff, red]

/-- At step `0` of an internal node, `plan.value` equals `base + terminal - shift`. -/
theorem value_internal (t : Probe N B) (x : Space I B V) (i : I) (hi : tree.depth i < h)
    (pos : Position V) (b : Fin B) :
    plan.value t x i pos 0 b = base i pos x + terminal i b pos x - plan.shift i t := by
  simp [value, output, quick, hi, Forest.node]

/-- At step `0` of a leaf node, `plan.value` equals `terminal - shift`. -/
theorem value_leaf (t : Probe N B) (x : Space I B V) (i : I) (hi : ¬tree.depth i < h)
    (pos : Position V) (b : Fin B) :
    plan.value t x i pos 0 b = terminal i b pos x - plan.shift i t := by
  simp [value, output, quick, hi, Forest.node]

/-- Expresses `plan.value` at step `k + 1` as `plan.eps j` times the parent edge cost plus the
step-`k` value for `j = tree.node i (k + 1)`. -/
theorem value_step (t : Probe N B) (x : Space I B V) (i : I) (pos : Position V) (k : ℕ)
    (hk : k < tree.depth i) (b : Fin B) :
    let j := tree.node i (k + 1)
    plan.value t x i pos (k + 1) b =
      plan.eps j * ((plan.net t x).cost j (tree.path i)[k].2 + plan.value t x i pos k b) := by
  have edge := tree.step_node i hk
  have hi := Network.parent_bound edge
  simp only [value, output_next _ _ _ _ _ hk, net, hi, ↓reduceDIte, SampleData.cost,
    plan.child _ _ _ edge,
    price, eps]
  field_simp [(plan.par (tree.node i (k + 1))).epos.ne']
  ring

end Plan
end Cslib.Polyhedra.Hirsch.Layer
