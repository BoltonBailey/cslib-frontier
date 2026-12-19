/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Propagation

/-!
# Port linear forms, propagated outputs, and localized impulses

Defines the ambient vector space `Space I B V = Vec (Port I B V)` and the linear functionals
extracting node widths `W`, prices `P`, bank terminals `terminal`, local outputs `quick`, and
rootward propagated outputs `output` in [OpenAI2026Hirsch]. Also constructs localized single-node
perturbations `impulse i b w v f g` and characterizes their evaluation, support, injectivity, and
vanishing at `Silent` nodes.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Space`, `Cslib.Polyhedra.Hirsch.Layer.Form`: port-indexed real
  vector space and its dual space of linear functionals.
* `Cslib.Polyhedra.Hirsch.Layer.W`, `Cslib.Polyhedra.Hirsch.Layer.P`,
  `Cslib.Polyhedra.Hirsch.Layer.terminal`, `Cslib.Polyhedra.Hirsch.Layer.base`: coordinate
  projections and sums for node width, price, bank terminal, and position-selected base form.
* `Cslib.Polyhedra.Hirsch.Layer.quick`, `Cslib.Polyhedra.Hirsch.Layer.output`: local node-bank
  output functional and its `k`-step rootward affine accumulation along `tree.path i`.
* `Cslib.Polyhedra.Hirsch.Layer.impulse`: vector supported at node `i` and bank `b` realizing
  prescribed width, price, and first/second terminal perturbations `(w, v, f, g)`.
* `Cslib.Polyhedra.Hirsch.Layer.Silent`: predicate stating that a vector vanishes on all ports at
  node `i`.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.output_next`: recurrence relating `output ... (k + 1)` to
  `output ... k` and the parent price form `P`.
* `Cslib.Polyhedra.Hirsch.Layer.impulse.supported`, `Cslib.Polyhedra.Hirsch.Layer.impulse.width`,
  `Cslib.Polyhedra.Hirsch.Layer.impulse.price`, `Cslib.Polyhedra.Hirsch.Layer.impulse.endpt`,
  `Cslib.Polyhedra.Hirsch.Layer.impulse.other`, `Cslib.Polyhedra.Hirsch.Layer.impulse.zero`:
  support under `Ready`, exact evaluations on `W`/`P`/`terminal`, vanishing off node `i`, and
  injectivity at zero.
* `Cslib.Polyhedra.Hirsch.Layer.Silent.price`, `Cslib.Polyhedra.Hirsch.Layer.Silent.quick`:
  vanishing of `P` and `quick` at a `Silent` node.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Outputs` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Layer

open Forest

variable {I : Type*} {B V h : ℕ}

/-- Ambient real vector space indexed by `Port I B V`. -/
abbrev Space (I : Type*) (B V : ℕ) := Vec (Port I B V)
/-- Real linear functional on `Space I B V`. -/
abbrev Form (I : Type*) (B V : ℕ) := Space I B V →ₗ[ℝ] ℝ

/-- Width coordinate linear functional at node `i` and label `l` (role `none`, kind `false`). -/
def W (i : I) (l : Fin V) : Form I B V := LinearMap.proj (i, none, false, l)
/-- Price linear functional `W i l + proj (i, none, true, l)` at node `i` and label `l`. -/
def P (i : I) (l : Fin V) : Form I B V := W i l + LinearMap.proj (i, none, true, l)
/-- Bank-`b` terminal coordinate functional at node `i` and position `pos`. -/
def terminal (i : I) (b : Fin B) (pos : Position V) : Form I B V := LinearMap.proj (i, some b, pos)

/-- Base functional at node `i` and position `pos`: `P i pos.2` if `pos.1`, else `W i pos.2`. -/
def base (i : I) (pos : Position V) : Form I B V :=
  if pos.1 then P i pos.2 else W i pos.2

variable (tree : Forest I (Fin V) h)

/-- Step-0 output functional at `(i, pos, b)`: `base i pos + terminal i b pos` at internal nodes
(`tree.depth i < h`) and `terminal i b pos` at leaves. -/
def quick (i : I) (pos : Position V) (b : Fin B) : Form I B V :=
  (if tree.depth i < h then base i pos else 0) + terminal i b pos

/-- Propagated output functional after `k` steps along `tree.path i`, starting from `quick` and
accumulating parent prices `P` with weights `eps`. -/
def output (eps : I → ℝ) (i : I) (pos : Position V) (b : Fin B) : ℕ → Form I B V
  | 0 => quick tree i pos b
  | k + 1 =>
    if hk : k < tree.depth i then
      P (tree.node i (k + 1)) (tree.path i)[k].2 + eps (tree.node i (k + 1)) • output eps i pos b k
    else output eps i pos b k

/-- Unfolds `output ... (k + 1) x` as the parent price plus `eps` times `output ... k x` for
`k < tree.depth i`. -/
theorem output_next (eps : I → ℝ) (i : I) (pos : Position V) (b : Fin B) {k : ℕ}
    (hk : k < tree.depth i) (x : Space I B V) :
    output tree eps i pos b (k + 1) x =
      P (tree.node i (k + 1)) (tree.path i)[k].2 x + eps (tree.node i (k + 1)) *
        output tree eps i pos b k x := by
  simp [output, hk]

/-- Localized perturbation vector supported at node `i` and bank `b` that evaluates to `w` on `W`,
`v` on `P`, `f` on first terminals, and `g` on second terminals. -/
def impulse (i : I) (b : Fin B) (w v f g : Values V) : Space I B V :=
  open Classical in
  fun (j, role, kind, l) => if j = i then
    match role with
    | none => if kind then v l - w l else w l
    | some d => if d = b then (if kind then g l else f l) else 0
    else 0

namespace impulse

variable (i : I) (b : Fin B) (w v f g : Values V)

/-- If node `i` is `Ready` for bank `b` in `usable`, then `impulse i b w v f g` is supported on
`usable`. -/
theorem supported {usable : Set (Port I B V)} (hr : Ready usable b i) :
    impulse i b w v f g ∈ Cslib.Polyhedra.Hirsch.supported usable := by
  rintro ⟨j, role, kind, l⟩ hn
  by_cases he : j = i
  · subst j
    cases role with
    | none => exact (hn (hr _).1).elim
    | some d =>
      have hh : d ≠ b := by rintro rfl; exact hn (hr _).2
      simp [impulse, hh]
  · simp [impulse, he]

open Classical in
@[simp] theorem width (l : Fin V) : W i l (impulse i b w v f g) = w l := by simp [W, impulse]

open Classical in
@[simp] theorem price (l : Fin V) : P i l (impulse i b w v f g) = v l := by simp [P, W, impulse]

open Classical in
@[simp] theorem endpt (d : Fin B) (pos : Position V) :
    terminal i d pos (impulse i b w v f g) =
      if d = b then (if pos.1 then g pos.2 else f pos.2) else 0 := by
  cases pos
  simp [terminal, impulse]

/-- Every coordinate of `impulse i b w v f g` at any node `j ≠ i` is zero. -/
theorem other {j : I} (hn : j ≠ i) (role : Option (Fin B)) (pos : Position V) :
    impulse i b w v f g (j, role, pos) = 0 := by cases pos; simp [impulse, hn]

/-- Vanishing of `impulse i b w v f g` forces all four component vectors `w`, `v`, `f`, `g` to
be zero. -/
theorem zero (he : impulse i b w v f g = 0) : w = 0 ∧ v = 0 ∧ f = 0 ∧ g = 0 := by
  refine ⟨funext fun l => ?_, funext fun l => ?_, funext fun l => ?_, funext fun l => ?_⟩
  · simpa using congrArg (W i l) he
  · simpa using congrArg (P i l) he
  · simpa using congrArg (terminal i b (false, l)) he
  · simpa using congrArg (terminal i b (true, l)) he

end impulse

/-- Predicate asserting that `x` vanishes on every port belonging to node `i`. -/
def Silent (x : Space I B V) (i : I) : Prop := ∀ role pos, x (i, role, pos) = 0

/-- At a `Silent` node `i`, every price form `P i l x` vanishes. -/
theorem Silent.price {x : Space I B V} {i : I} (hs : Silent x i) (l : Fin V) : P i l x = 0 := by
  simp [P, W, hs none]

/-- At a `Silent` node `i`, every local output form `quick tree i pos b x` vanishes. -/
theorem Silent.quick {x : Space I B V} {i : I} (hs : Silent x i) (pos : Position V) (b : Fin B) :
    Layer.quick tree i pos b x = 0 := by
  unfold Layer.quick base
  split <;> simp [terminal, hs (some b)]
  split <;> simp [hs.price, W, hs none]

end Cslib.Polyhedra.Hirsch.Layer
