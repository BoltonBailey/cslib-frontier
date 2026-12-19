/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Route

/-!
# Rootward propagation of safety along forest tracks

Develops the propagation invariant along rootward paths of a physical forest in
[OpenAI2026Hirsch]. A `Network` assigns parameters, edge costs, and margin-separated node sizes to
a forest `tree`; a `Network.Track` records the propagated values, pairwise gaps, and red thresholds
along `tree.path i`. The main results `Track.safe_run` and `Track.safe_floor` show that any
nonzero propagated speed maintains the `Track.Safe` invariant and therefore keeps the corresponding
floor or red constraint strictly slack.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Parameters.allow`: internal node allowance `par.eps * par.lam / 4`.
* `Cslib.Polyhedra.Hirsch.Layer.Network`: assignment of `Parameters`, edge costs, and node sizes on
  a forest satisfying the parent-to-child margin condition `10 * (par j).delta < size i`.
* `Cslib.Polyhedra.Hirsch.Layer.Network.Good`: predicate asserting every edge `(j, l)` on a path
  has cost in `[-(par j).delta, 0)`.
* `Cslib.Polyhedra.Hirsch.Layer.Network.Track`: bank-indexed values, pairwise gaps, and red levels
  propagating along `tree.path i`.
* `Cslib.Polyhedra.Hirsch.Layer.Network.Track.Hit`,
  `Cslib.Polyhedra.Hirsch.Layer.Network.Track.Safe`: root red-constraint activity and the step-`k`
  safety invariant guaranteeing good paths and strict pairwise gap slack.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Parameters.allow_pos`,
  `Cslib.Polyhedra.Hirsch.Layer.Parameters.dpos`: positivity of `par.allow` and `par.delta`.
* `Cslib.Polyhedra.Hirsch.Layer.Network.good_cons`,
  `Cslib.Polyhedra.Hirsch.Layer.Network.parent_bound`: cons-unfolding for `Good` and strict depth
  bound `tree.depth j < h` for any parent node `j`.
* `Cslib.Polyhedra.Hirsch.Layer.Network.Track.quick_pos`: positivity of `out.val 0 b` along a good
  path when the root red constraint is inactive.
* `Cslib.Polyhedra.Hirsch.Layer.Network.Track.safe_run`,
  `Cslib.Polyhedra.Hirsch.Layer.Network.Track.safe_floor`: inductive propagation of `Safe` wherever
  a linear speed recurrence is nonzero, and strict slackness of the floor/red bound under `Safe`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Propagation` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Layer

variable {I : Type*} {L V h B : ℕ} {code : Bundles L V}

/-- Internal node size allowance `par.eps * par.lam / 4`. -/
def Parameters.allow (par : Parameters code) := par.eps * par.lam / 4

/-- The allowance `par.allow` is strictly positive. -/
theorem Parameters.allow_pos (par : Parameters code) : 0 < par.allow :=
  div_pos (mul_pos par.epos par.lpos) (by norm_num)

/-- The target negative-cost scale `par.delta` is strictly positive. -/
theorem Parameters.dpos (par : Parameters code) : 0 < par.delta := by
    linarith [par.lpos, par.lsmall]

/-- Assignment of node parameters, edge costs, and margin-separated sizes across a forest `tree`. -/
structure Network (tree : Forest I (Fin V) h) (code : Bundles L V) where
  /-- Scale parameters assigned to each node `i : I`. -/
  par : I → Parameters code
  /-- Vector of outgoing edge costs at each node `i : I`. -/
  cost : I → Values V
  /-- Positive threshold size assigned to each node `i : I`. -/
  size : I → ℝ
  /-- Positivity of `size i` at every node. -/
  positive : ∀ i, 0 < size i
  /-- Every non-leaf node (`tree.depth i < h`) has `size i = (par i).allow`. -/
  internal : ∀ i, tree.depth i < h → size i = (par i).allow
  /-- Margin separation `10 * (par j).delta < size i` across every forest edge `i → (j, l)`. -/
  margin : ∀ i j l, tree.path i = (j, l) :: tree.path j → 10 * (par j).delta < size i

namespace Network

variable {tree : Forest I (Fin V) h} (net : Network tree code)

/-- A forest path is `Good` if every edge `(j, l)` on it satisfies
`-(net.par j).delta ≤ net.cost j l < 0`. -/
def Good (path : List (I × Fin V)) : Prop :=
  ∀ e ∈ path, -(net.par e.1).delta ≤ net.cost e.1 e.2 ∧ net.cost e.1 e.2 < 0

/-- Characterizes `net.Good` on a cons path `((j, l) :: tail)`. -/
theorem good_cons (j l tail) : net.Good ((j, l) :: tail) ↔
    (-(net.par j).delta ≤ net.cost j l ∧ net.cost j l < 0) ∧ net.Good tail := by
  simp [Good]

/-- Any parent node `j` appearing at the head of `tree.path i` has depth strictly less than `h`. -/
theorem parent_bound {i j l} (he : tree.path i = (j, l) :: tree.path j) : tree.depth j < h := by
  simpa [Forest.depth, he] using tree.bounded i

/-- Bank-indexed trajectory `(val, gap, red)` propagating affine costs along `tree.path i`. -/
structure Track (i : I) (B : ℕ) where
  /-- Propagated value `val k b` at step `k` and bank `b : Fin B`. -/
  val : ℕ → Fin B → ℝ
  /-- Pairwise sum lower bound `gap k` enforced at step `k`. -/
  gap : ℕ → ℝ
  /-- Red-row threshold `red b` compared against the root value `val (tree.depth i) b`. -/
  red : Fin B → ℝ
  /-- Each red threshold `red b` is bounded above by the root node's size. -/
  raised : ∀ b, red b ≤ net.size (tree.node i (tree.depth i))
  /-- Nonnegativity `0 ≤ val k b` at every step `k ≤ tree.depth i` and bank `b`. -/
  floor : ∀ k ≤ tree.depth i, ∀ b, 0 ≤ val k b
  /-- Pairwise separation `gap k ≤ val k b + val k d` for distinct banks `b ≠ d`. -/
  pair : ∀ k ≤ tree.depth i, ∀ b d, b ≠ d → gap k ≤ val k b + val k d
  /-- The step-`k` gap is at least the size of `tree.node i k`. -/
  gapLow : ∀ k ≤ tree.depth i, net.size (tree.node i k) ≤ gap k
  /-- Affine propagation step `val (k + 1) b = eps j * (cost j l + val k b)` along edge `k`. -/
  step : ∀ k (hk : k < tree.depth i) b,
    let j := tree.node i (k + 1)
    val (k + 1) b = (net.par j).eps * (net.cost j (tree.path i)[k].2 + val k b)
  /-- Step-`k + 1` gap formula `gap (k + 1) = eps j * delta j` for `j = tree.node i (k + 1)`. -/
  stepGap : ∀ k < tree.depth i, gap (k + 1) =
    (net.par (tree.node i (k + 1))).eps * (net.par (tree.node i (k + 1))).delta

namespace Track

variable {net} {i : I} (out : net.Track i B)

/-- Predicate asserting that bank `b` hits its root red threshold `val (tree.depth i) b = red b`. -/
def Hit (b : Fin B) := out.val (tree.depth i) b = out.red b

/-- Along a good path from `tree.node i k` with `k < tree.depth i`, `out.val k b` is strictly
positive. -/
private theorem good_pos {k} (hk : k < tree.depth i) (hg : net.Good (tree.path (tree.node i k)))
    (b : Fin B) :
    0 < out.val k b := by
  rw [tree.step_node i hk, net.good_cons] at hg
  have hh := out.floor (k + 1) hk b
  rw [out.step k hk] at hh
  have := nonneg_of_mul_nonneg_right hh (net.par _).epos
  linarith [hg.1.2]

/-- Along a good path from `i`, if `0 ≤ out.red b ≤ out.val (tree.depth i) b` and bank `b` does
not hit `out.red b`, then `0 < out.val 0 b`. -/
theorem quick_pos (hg : net.Good (tree.path i)) {b : Fin B} (hr : 0 ≤ out.red b)
    (hf : out.red b ≤ out.val (tree.depth i) b) (hn : ¬out.Hit b) : 0 < out.val 0 b := by
  by_cases hh : 0 < tree.depth i
  · exact out.good_pos hh hg b
  · have he : tree.depth i = 0 := by omega
    rw [← he]
    exact hr.trans_lt (lt_of_le_of_ne hf (Ne.symm hn))

/-- Safety invariant at step `k` and bank `b`: the remaining path is `Good`, either `val k b`
exceeds the node size or `¬ out.Hit b`, and all pairwise sums `val k b + val k d` strictly exceed
`gap k`. -/
def Safe (k : ℕ) (b : Fin B) : Prop :=
  net.Good (tree.path (tree.node i k)) ∧
  (net.size (tree.node i k) < out.val k b ∨ ¬out.Hit b) ∧
  ∀ d, b ≠ d → out.gap k < out.val k b + out.val k d

/-- Advances `Safe` from step `k` to `k + 1` either from `out.Safe k b` or from a fresh high-cost
edge on a good suffix path. -/
private theorem next_safe {k : ℕ} (hk : k < tree.depth i) (b : Fin B)
    (hh : out.Safe k b ∨
      (net.Good (tree.path (tree.node i (k + 1))) ∧
        (net.par (tree.node i (k + 1))).lam / 4 <
          net.cost (tree.node i (k + 1)) (tree.path i)[k].2)) :
    out.Safe (k + 1) b := by
  let j := tree.node i (k + 1)
  let par := net.par j
  let cost := net.cost j (tree.path i)[k].2
  have edge := tree.step_node i hk
  have margin : 10 * par.delta < net.size (tree.node i k) := net.margin _ _ _ edge
  have size : net.size j = par.allow := net.internal _ (parent_bound edge)
  have step : ∀ b, out.val (k + 1) b = par.eps * (cost + out.val k b) := out.step k hk
  have both : net.Good (tree.path j) ∧ -par.delta ≤ cost ∧
      (par.lam / 4 < cost + out.val k b ∨ ¬out.Hit b) := by
    rcases hh with ⟨hg, hl, _⟩ | ⟨hg, hc⟩
    · rw [edge, net.good_cons] at hg
      have hc : -par.delta ≤ cost := hg.1.1
      exact ⟨hg.2, hc, hl.imp_left (fun hv => by linarith [par.lsmall, par.dpos])⟩
    · change par.lam / 4 < cost at hc
      exact ⟨hg, by linarith [par.lpos, par.dpos], Or.inl (by linarith [out.floor k hk.le b])⟩
  refine ⟨both.1, both.2.2.imp_left (fun hv => ?_), fun d hbd => ?_⟩
  · rw [size, step, Parameters.allow, mul_div_assoc]
    exact mul_lt_mul_of_pos_left hv par.epos
  · rw [out.stepGap k hk, step, step, ← mul_add]
    apply mul_lt_mul_of_pos_left _ par.epos
    change par.delta < _
    linarith [out.pair k hk.le b d hbd, out.gapLow k hk.le, both.2.1, par.dpos]

/-- If a bank-indexed speed sequence satisfies the affine step recurrence and starts `Safe` (with
all nonzero price injections occurring at good high-cost edges), then `out.Safe k b` holds wherever
`speed k b ≠ 0`. -/
theorem safe_run (speed : ℕ → Fin B → ℝ) (price : I → Values V)
    (start : ∀ b, speed 0 b ≠ 0 → out.Safe 0 b)
    (moving : ∀ j l, price j l ≠ 0 → net.Good (tree.path j) ∧ (net.par j).lam / 4 < net.cost j l)
    (step : ∀ k (hk : k < tree.depth i) b,
      let j := tree.node i (k + 1)
      speed (k + 1) b = price j (tree.path i)[k].2 + (net.par j).eps * speed k b) :
    ∀ k ≤ tree.depth i, ∀ b, speed k b ≠ 0 → out.Safe k b := by
  intro k
  induction k with
  | zero => exact fun _ => start
  | succ k ih =>
    intro hk b hn
    apply out.next_safe hk b
    by_cases he : speed k b = 0
    · rw [step k hk, he, mul_zero, add_zero] at hn
      exact .inr (moving _ _ hn)
    · exact .inl (ih (by omega) b he)

/-- Whenever `out.Safe k b` holds for `k ≤ tree.depth i`, `out.val k b` is strictly separated from
its floor (`out.red b` at the root `k = tree.depth i`, and `0` at earlier steps). -/
theorem safe_floor {k b} (hk : k ≤ tree.depth i) (hs : out.Safe k b) :
    out.val k b ≠ if k = tree.depth i then out.red b else 0 := by
  split
  · rename_i he
    subst k
    exact hs.2.1.elim (fun hl => ((out.raised b).trans_lt hl).ne') id
  · exact (out.good_pos (by omega) hs.1 b).ne'

end Track
end Network
end Cslib.Polyhedra.Hirsch.Layer
