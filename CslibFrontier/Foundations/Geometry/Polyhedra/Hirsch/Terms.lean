/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Interpolation

/-!
# Layered transition worlds, free binary terms, and turn-budgeted walks

Introduces the abstract well-founded transition system `Cslib.Polyhedra.Hirsch.Layer.World` on `n`
layers, constructs the full binary-tree free world (`World.Shape`, `World.Term`, `World.free`,
`World.full_free`), and develops turn-budgeted walks and escapes (`World.Walk`, `World.Escape`),
rank induction (`World.induct`), and the lexicographic boundary-distance cost (`World.cost`,
`World.cost_step`) used to build contracting state sequences in [OpenAI2026Hirsch].

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.World`, `Cslib.Polyhedra.Hirsch.Layer.World.Full`: well-founded
  two-directional `n`-layer transition system and its fullness (layer surjectivity and midpoint
  parent) condition.
* `Cslib.Polyhedra.Hirsch.Layer.World.Shape`, `Cslib.Polyhedra.Hirsch.Layer.World.Shape.depth`,
  `Cslib.Polyhedra.Hirsch.Layer.World.Term`, `Cslib.Polyhedra.Hirsch.Layer.World.freeStep`,
  `Cslib.Polyhedra.Hirsch.Layer.World.free`: binary tree shapes, terms, and the free `n`-layer
  world.
* `Cslib.Polyhedra.Hirsch.Layer.World.turn`, `Cslib.Polyhedra.Hirsch.Layer.World.Walk`,
  `Cslib.Polyhedra.Hirsch.Layer.World.Escape`: direction-change cost, turn-budgeted walks within an
  invariant predicate `ok`, and walks escaping to a non-live state.
* `Cslib.Polyhedra.Hirsch.Layer.World.distance`, `Cslib.Polyhedra.Hirsch.Layer.World.cost`:
  directional boundary distance and lexicographic `(turns, distance)` cost measure.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.World.full_free`: the free world `World.free n` is `World.Full`.
* `Cslib.Polyhedra.Hirsch.Layer.World.Walk.good`,
  `Cslib.Polyhedra.Hirsch.Layer.World.Walk.mono`,
  `Cslib.Polyhedra.Hirsch.Layer.World.Walk.more`,
  `Cslib.Polyhedra.Hirsch.Layer.World.Walk.redirect`,
  `Cslib.Polyhedra.Hirsch.Layer.World.Walk.append`: basic structural, monotonicity, budget,
  redirection, and concatenation lemmas for `World.Walk`.
* `Cslib.Polyhedra.Hirsch.Layer.World.induct`: well-founded induction along live steps via
  decreasing `World.rank`.
* `Cslib.Polyhedra.Hirsch.Layer.World.cost_step`: every budget-respecting step from a live state
  strictly decreases `World.cost`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Terms` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

namespace Cslib.Polyhedra.Hirsch.Layer

/-- Well-founded two-directional transition system over `n` layers where every live state steps
west (`layer - 1`) and east (`layer + 1`) while strictly decreasing `rank`. -/
structure World (X : Type*) (n : ℕ) where
  /-- Layer index in `{0, ..., n - 1}` of each state. -/
  layer : X → ℕ
  /-- Every state has layer strictly less than `n`. -/
  bound : ∀ x, layer x < n
  /-- Predicate identifying non-terminal states that admit west and east steps. -/
  live : X → Prop
  /-- Transition function taking a state and direction (`false` = west, `true` = east) to its
  successor state. -/
  step : X → Bool → X
  /-- Stepping west (`false`) from a live state decreases `layer` by `1`. -/
  west : ∀ x, live x → layer (step x false) + 1 = layer x
  /-- Stepping east (`true`) from a live state increases `layer` by `1`. -/
  east : ∀ x, live x → layer (step x true) = layer x + 1
  /-- Natural-number rank that strictly decreases along every step from a live state. -/
  rank : X → ℕ
  /-- Both transitions from a live state strictly decrease `rank`. -/
  decrease : ∀ x, live x → ∀ d, rank (step x d) < rank x

namespace World

variable {X : Type*} {n : ℕ} (w : World X n)

/-- A world is full if every layer `j < n` is inhabited and any two states at layers `j` and
`j + 2` admit a live common parent stepping west to the first and east to the second. -/
def Full : Prop :=
  (∀ j < n, ∃ x, w.layer x = j) ∧
  ∀ x y, w.layer x + 2 = w.layer y →
    ∃ z, w.live z ∧ w.step z false = x ∧ w.step z true = y

/-- Full binary tree shape whose leaves (`tip`) represent terminal states and forks (`fork`)
represent live branching states. -/
inductive Shape where
  | tip
  | fork (west east : Shape)

/-- Height of a binary tree `Shape` (`0` for `tip`, `max a.depth b.depth + 1` for `fork a b`). -/
def Shape.depth : Shape → ℕ
  | .tip => 0
  | .fork a b => max a.depth b.depth + 1

/-- State `(i, s) : Fin n × Shape` of the free `n`-layer transition world. -/
abbrev Term (n : ℕ) := Fin n × Shape

/-- West/east transition on `Term n`, descending into the left/right subtree of a `fork` while
shifting the layer index by `-1` or `+1` (clamped at `n - 1`). -/
def freeStep : Term n → Bool → Term n
  | (i,.tip), _ => (i,.tip)
  | (i,.fork a _), false => (⟨i.val - 1, by omega⟩, a)
  | (i,.fork _ b), true => (⟨min (i.val + 1) (n - 1), by have := i.isLt; omega⟩, b)

/-- Free `n`-layer `World` on `Term n`, with interior non-tip terms live and rank given by
`Shape.depth`. -/
def free (n : ℕ) : World (Term n) n where
  layer x := x.1.val
  bound x := x.1.isLt
  live x := x.2 ≠ .tip ∧ 0 < x.1.val ∧ x.1.val + 1 < n
  step := freeStep
  west := by rintro ⟨i, _ | ⟨a, b⟩⟩ hh <;> simp_all [freeStep]; omega
  east := by rintro ⟨i, _ | ⟨a, b⟩⟩ hh <;> simp_all [freeStep]; omega
  rank x := x.2.depth
  decrease := by rintro ⟨i, _ | ⟨a, b⟩⟩ hh (_ | _) <;> simp_all [freeStep, Shape.depth]

/-- The free `n`-layer world `World.free n` is `World.Full`. -/
theorem full_free (n : ℕ) : (free n).Full := by
  refine ⟨fun j hj => ⟨(⟨j, hj⟩,.tip), rfl⟩, ?_⟩
  rintro ⟨i, a⟩ ⟨j, b⟩ hh
  change i.val + 2 = j.val at hh
  refine ⟨(⟨i.val + 1, by omega⟩,.fork a b), ?_, ?_, ?_⟩
  · simp [free]
    omega
  · simp [free, freeStep]
  · simp [free, freeStep, Fin.ext_iff]
    omega

/-- Direction-change cost: `0` when `d = e` and `1` when `d ≠ e`. -/
def turn (d e : Bool) : ℕ := if d = e then 0 else 1

/-- Existence of a walk starting at `x` with incoming direction `d` and turn budget `k` that
stays within `ok` and ends at a state satisfying `stop`. -/
inductive Walk (ok stop : X → Prop) : X → Bool → ℕ → Prop
  | done {x d k} (good : ok x) (last : stop x) : Walk ok stop x d k
  | go {x d e k m} (good : ok x) (live : w.live x) (budget : m + turn d e ≤ k)
      (tail : Walk ok stop (w.step x e) e m) : Walk ok stop x d k

/-- A walk staying within `ok` until reaching a non-live (terminal) state. -/
abbrev Escape (ok : X → Prop) := w.Walk ok (fun x => ¬w.live x)

variable {w} {ok stop ok' stop' : X → Prop} {x : X} {d : Bool} {k : ℕ}

/-- The starting state of a `Walk ok stop` satisfies `ok`. -/
theorem Walk.good (hw : w.Walk ok stop x d k) : ok x := by cases hw <;> assumption

/-- Monotonicity of `Walk` in both the invariant predicate `ok` and stopping predicate `stop`. -/
theorem Walk.mono (hw : w.Walk ok stop x d k) (ho : ∀ x, ok x → ok' x)
    (hs : ∀ x, stop x → stop' x) : w.Walk ok' stop' x d k := by
  induction hw with
  | done hg hl => exact .done (ho _ hg) (hs _ hl)
  | go hg hl hb _ ih => exact .go (ho _ hg) hl hb ih

/-- Enlarging the turn budget from `k` to `m ≥ k` preserves `Walk`. -/
theorem Walk.more (hw : w.Walk ok stop x d k) {m : ℕ} (hm : k ≤ m) : w.Walk ok stop x d m := by
  cases hw with
  | done hg hl => exact .done hg hl
  | go hg hl hb ht => exact .go hg hl (hb.trans hm) ht

/-- Changing the initial incoming direction of a `Walk` increases its turn budget by at most `1`.
-/
theorem Walk.redirect (hw : w.Walk ok stop x d k) (e : Bool) : w.Walk ok stop x e (k + 1) := by
  cases hw with
  | done hg hl => exact .done hg hl
  | go hg hl hb ht =>
    refine .go hg hl ?_ ht
    unfold turn at *
    split <;> omega

/-- Concatenating a `Walk ok stop` of budget `k` with a `Walk ok stop'` of budget `m` from every
`stop` state yields a `Walk ok stop'` of budget `k + m`. -/
theorem Walk.append (hw : w.Walk ok stop x d k) {m : ℕ}
    (hs : ∀ x, stop x → ∀ d, w.Walk ok stop' x d m) : w.Walk ok stop' x d (k + m) := by
  induction hw with
  | done _ hl => exact (hs _ hl _).more (by omega)
  | go hg hl hb _ ih => exact .go hg hl (by omega) ih

/-- Well-founded induction on a `World` using strict decrease of `w.rank` across live steps. -/
theorem induct (w : World X n) (p : X → Prop)
    (step : ∀ x, (w.live x → ∀ d, p (w.step x d)) → p x) : ∀ x, p x := by
  intro x
  induction x using (measure w.rank).wf.induction with
  | h x ih => exact step x (fun hl d => ih _ (w.decrease x hl d))

/-- Distance from layer `j` to the boundary in direction `d` (`n - 1 - j` going east, `j` going
west). -/
def distance (n j : ℕ) (d : Bool) := if d then n - 1-j else j

/-- Lexicographic progress measure `k * n + distance n j d` combining turn budget and boundary
distance. -/
def cost (n j : ℕ) (d : Bool) (k : ℕ) := k * n + distance n j d

/-- Every state's directional boundary distance `distance n (w.layer x) d` is strictly less than
`n`. -/
private theorem distance_lt (w : World X n) (x : X) (d : Bool) : distance n (w.layer x) d < n := by
  have := w.bound x
  unfold distance
  split <;> omega

/-- Any live step respecting `m + turn d e ≤ k` strictly decreases `World.cost`. -/
theorem cost_step (hl : w.live x) {e : Bool} {m : ℕ} (hb : m + turn d e ≤ k) :
    cost n (w.layer (w.step x e)) e m < cost n (w.layer x) d k := by
  unfold cost
  by_cases he : d = e
  · subst e
    have hm := Nat.mul_le_mul_right n (show m ≤ k by simpa [turn] using hb)
    have h₁ := w.west x hl
    have h₂ := w.east x hl
    have h₃ := w.bound (w.step x true)
    cases d <;> simp only [distance, Bool.false_eq_true, ↓reduceIte] <;> omega
  · have hm := Nat.mul_le_mul_right n (show m + 1 ≤ k by simpa [turn, he] using hb)
    rw [add_mul, one_mul] at hm
    have := w.distance_lt (w.step x e) e
    omega

end World
end Cslib.Polyhedra.Hirsch.Layer
