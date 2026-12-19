/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGameModel
public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Forall2
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Foundations.Data.List.Counting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Extremal-Price Game Computations, State Duplication, Mass Bounds, and Expert Skeletons

This module develops the recursive coordinate-duplication framework underlying the strongly
polynomial extremal-price game learner in Sections 4 and 7 of [OpenAI2026StronglyPolynomialLP]:
general-return adaptive computations (`Computation`), median-based state transitions and
designated-label root queries (`States`), sign-dependent vertex masses and truncation depth
(`States.Mass`), oracle bridges (`States.designatedQuery`, `States.feedbackAt`), public expert
skeletons and threshold tests (`Skeleton`, `Expert`, `Probe`, `Test`), mixed-radix vertex
encoding (`States.Mass.vertexEquivFin`), deterministic skeleton enumeration
(`Skeleton.enumerate`), and sequential parent-feedback acquisition (`States.feedbackAll`).

## Main definitions

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Computation`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Computation.Reaches`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Computation.traverse`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Computation.iterate`:
  general-return adaptive query computations and history-dependent adversarial reachability.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States.parentPrices`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States.Extreme`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States.Succeeds`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States.Path`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States.Path.rootQuery`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States.Reachable`:
  duplicated-coordinate median prices, designated-label paths, and surplus invariants.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States.Mass.Vertex`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States.Mass.depth`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States.Mass.weight`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States.Mass.leafPrice`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States.Mass.vertexEquivFin`:
  binary-duplicated vertex hierarchy, sign-dependent masses, terminal prices, and mixed-radix
  indexing.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States.designatedQuery`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States.feedbackAt`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States.feedbackVector`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States.feedbackAll`:
  root-query adapters and sequential parent-feedback acquisition.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Skeleton`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Expert`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Probe`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Test`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Skeleton.enumerate`:
  public expert skeletons, 65-coordinate comparison tests, and deterministic skeleton enumeration.

## Main results

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States.rootQuery_extreme`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States.one_designated_label`:
  Lemma 4.1 transfer of active surplus maximizers to a single designated root query.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States.Mass.depth_first`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States.Mass.leaf_succeeds`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States.Mass.child_mass_le_one`,
  `PriceGame.States.Mass.maximum_pivot_admissible`:
  truncation depth, terminal-leaf soundness, and mass-preservation bounds for active copies.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States.feedbackAt_correct`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States.feedbackAll_correct`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States.feedbackAll_height`:
  correctness and query-count bounds for parent feedback via designated root queries.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Skeleton.card_sources_le`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Skeleton.pairTest_difference`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Skeleton.outsideTest_difference`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Skeleton.length_enumerate_le`:
  65-source locality, utility-threshold identities, and polynomial skeleton-count bound.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP],
  Sections 4 and 7 (Lemma 4.1 and Sections 4.2 and 7)
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.PriceGame.{Computation,States,StatesMass}`,
  `OAI.Optimization.LinearProgramming.PriceGame.{StatesOracle,Experts,VertexEncoding}`, and
  `OAI.Optimization.LinearProgramming.PriceGame.{Skeletons,StatesFeedback}`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame

universe u v w

/-! ## Finite adaptive computations -/

/-- A finite adaptive computation with values of any result type. Each query asks for
one coordinate of a single rational price vector. -/
inductive Computation (N : ℕ) (α : Type u) : Type u where
  /-- Return `value` immediately without querying the oracle. -/
  | pure (value : α)
  /-- Issue `query` and branch on the returned Boolean reply. -/
  | ask (query : Query N) (next : Bool → Computation N α)

namespace Computation

variable {N R : ℕ} {anchor : Fin N} {α : Type u} {β : Type v} {γ : Type w}

/-- Sequential composition, retaining both possible continuations of every query. -/
@[expose] def bind (p : Computation N α) (f : α → Computation N β) : Computation N β :=
  match p with
  | .pure a => f a
  | .ask q next => .ask q fun b => (next b).bind f

/-- Binding a pure value applies the continuation immediately. -/
@[simp, scoped grind =]
theorem bind_pure (a : α) (f : α → Computation N β) : (pure a).bind f = f a := rfl

/-- Binding a query pushes the continuation into both branches. -/
@[simp, scoped grind =]
theorem bind_ask (q : Query N) (next : Bool → Computation N α)
    (f : α → Computation N β) :
    (ask q next).bind f = .ask q fun b => (next b).bind f := rfl

/-- Right unit law for `Computation.bind`. -/
@[simp, scoped grind =]
theorem bind_pure_right (p : Computation N α) : p.bind pure = p := by
  induction p with
  | pure => rfl
  | ask _ _ ih => simp [ih]

/-- Associativity of `Computation.bind`. -/
theorem bind_assoc (p : Computation N α) (f : α → Computation N β) (g : β → Computation N γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | pure => rfl
  | ask _ _ ih => simp [ih]

/-- Post-compose the output of a finite computation with `f`. -/
@[expose] def map (p : Computation N α) (f : α → β) : Computation N β :=
  p.bind fun a => .pure (f a)

/-- A program can ask the same question repeatedly without imposing equality on
unforced replies. This permits arbitrary dependence on the observed history. -/
inductive Reaches (h : Hidden N R anchor) : Computation N α → α → Prop where
  /-- A pure computation reaches only its own value. -/
  | pure (a : α) : Reaches h (.pure a) a
  /-- A query node reaches `a` along any reply consistent with `h.Forced`. -/
  | ask {q : Query N} {next : Bool → Computation N α} {reply : Bool} {a : α}
      (allowed : h.Forced q → reply = h.positive) (rest : Reaches h (next reply) a) :
      Reaches h (.ask q next) a

/-- Reachability at a `pure` computation holds iff the values are equal. -/
@[simp]
theorem reaches_pure_iff (h : Hidden N R anchor) (a b : α) :
    Reaches h (.pure a) b ↔ b = a := by
  constructor
  · intro hr
    cases hr
    rfl
  · rintro rfl
    exact .pure _

/-- Reachability at an `ask` node decomposes into a permitted reply and continuation trace. -/
theorem reaches_ask_iff (h : Hidden N R anchor) (q : Query N)
    (next : Bool → Computation N α) (a : α) :
    Reaches h (.ask q next) a ↔ ∃ b, (h.Forced q → b = h.positive) ∧ Reaches h (next b) a := by
  constructor
  · intro hr
    cases hr with
    | ask allowed rest => exact ⟨_, allowed, rest⟩
  · rintro ⟨b, hb, hr⟩
    exact .ask hb hr

/-- Reachability of `p.bind f` factors through an intermediate reachable value of `p`. -/
theorem reaches_bind_iff (h : Hidden N R anchor) (p : Computation N α)
    (f : α → Computation N β) (b : β) :
    Reaches h (p.bind f) b ↔ ∃ a, Reaches h p a ∧ Reaches h (f a) b := by
  induction p with
  | pure _ => simp
  | ask q next ih =>
    rw [bind_ask, reaches_ask_iff]
    constructor
    · rintro ⟨reply, allowed, rest⟩
      obtain ⟨a, ha, hret⟩ := (ih reply).mp rest
      exact ⟨a, .ask allowed ha, hret⟩
    · rintro ⟨a, hr, hret⟩
      obtain ⟨reply, allowed, rest⟩ := (reaches_ask_iff h q next a).mp hr
      exact ⟨reply, allowed, (ih reply).mpr ⟨a, rest, hret⟩⟩

/-- Reachability of `p.map f` is the image of reachable outputs of `p` under `f`. -/
theorem reaches_map_iff (h : Hidden N R anchor) (p : Computation N α) (f : α → β) (b : β) :
    Reaches h (p.map f) b ↔ ∃ a, Reaches h p a ∧ f a = b := by
  rw [map, reaches_bind_iff]
  simp only [reaches_pure_iff]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- Worst-case number of queries, including arbitrary inconsistent replies. -/
@[expose] def height : Computation N α → ℕ
  | .pure _ => 0
  | .ask _ next => max (next false).height (next true).height + 1

/-- Composition bound for the worst case. The continuation may depend on the result. -/
theorem height_bind_le (p : Computation N α) (f : α → Computation N β) (K : ℕ)
    (hf : ∀ a, (f a).height ≤ K) : (p.bind f).height ≤ p.height + K := by
  induction p with
  | pure a => simpa [height] using hf a
  | ask _ _ ih =>
    simp only [bind_ask, height]
    have hfalse := ih false
    have htrue := ih true
    omega

/-- Mapping the output of a computation preserves its worst-case query height. -/
@[simp, scoped grind =]
theorem height_map (p : Computation N α) (f : α → β) : (p.map f).height = p.height := by
  induction p with
  | pure _ => rfl
  | ask _ next ih =>
    change max ((next false).map f).height ((next true).map f).height + 1 = _
    rw [ih, ih]
    rfl

/-- Interpret the complete transcript dynamically. -/
@[expose] def run (reply : List (Query N × Bool) → Query N → Bool) (p : Computation N α)
    (history : List (Query N × Bool) := []) : α :=
  match p with
  | .pure a => a
  | .ask q next =>
    let b := reply history q
    (next b).run reply ((q, b) :: history)

/-- Running against any history-dependent oracle obeying `h.Forced` reaches the output. -/
theorem reaches_run (h : Hidden N R anchor) (reply : List (Query N × Bool) → Query N → Bool)
    (valid : ∀ history q, h.Forced q → reply history q = h.positive)
    (p : Computation N α) (history : List (Query N × Bool)) :
    Reaches h p (p.run reply history) := by
  induction p generalizing history with
  | pure _ => exact .pure _
  | ask q _ ih => exact .ask (valid history q) (ih (reply history q) _)

/-- Specialize a general interactive computation to the principal binary-output tree. -/
@[expose] def toTree : Computation N Bool → Tree N
  | .pure b => .result b
  | .ask q next => .ask q fun b => (next b).toTree

/-- Existing binary-output programs can be composed with arbitrary result types. -/
@[expose] def ofTree : Tree N → Computation N Bool
  | .result b => .pure b
  | .ask q next => .ask q fun b => ofTree (next b)

/-- Converting a `Tree` to a `Computation` and back is the identity. -/
@[simp, scoped grind =]
theorem toTree_ofTree (t : Tree N) : (ofTree t).toTree = t := by
  induction t with
  | result => rfl
  | ask _ _ ih => simp [ofTree, toTree, ih]

/-- Converting a Boolean computation to a `Tree` preserves worst-case query height. -/
@[simp, scoped grind =]
theorem height_toTree (p : Computation N Bool) : p.toTree.height = p.height := by
  induction p with
  | pure => rfl
  | ask _ _ ih => simp [toTree, height, Tree.height, ih]

/-- `Tree.Reaches` on `p.toTree` agrees with `Computation.Reaches` on `p`. -/
theorem reaches_toTree_iff (h : Hidden N R anchor) (p : Computation N Bool) (b : Bool) :
    Tree.Reaches h p.toTree b ↔ Reaches h p b := by
  induction p with
  | pure _ =>
    constructor
    · intro hr
      cases hr
      exact .pure _
    · intro hr
      cases hr
      exact .result _
  | ask _ _ ih =>
    constructor
    · intro hr
      cases hr with
      | ask allowed rest => exact .ask allowed ((ih _).mp rest)
    · intro hr
      cases hr with
      | ask allowed rest => exact .ask allowed ((ih _).mpr rest)

/-- Use standard `do` notation for finite adaptive computations. -/
instance : Monad (Computation N) where
  pure := Computation.pure
  bind := Computation.bind

/-- Run an ordered sequence of finite computations, preserving the order of replies. -/
@[expose] def traverse (f : α → Computation N β) : List α → Computation N (List β)
  | [] => .pure []
  | a :: as => (f a).bind fun b => (traverse f as).map (b :: ·)

/-- Reachable outputs of `traverse` are exactly pointwise reachable output lists. -/
theorem reaches_traverse_iff (h : Hidden N R anchor) (f : α → Computation N β) (xs : List α)
    (ys : List β) :
    Reaches h (traverse f xs) ys ↔ List.Forall₂ (fun x y => Reaches h (f x) y) xs ys := by
  induction xs generalizing ys with
  | nil => simp [traverse]
  | cons _ _ ih =>
    rw [traverse, reaches_bind_iff]
    constructor
    · rintro ⟨_, hb, hrest⟩
      obtain ⟨_, hy, rfl⟩ := (reaches_map_iff _ _ _ _).mp hrest
      exact .cons hb ((ih _).mp hy)
    · intro hy
      cases hy with
      | cons hb htail =>
        exact ⟨_, hb, (reaches_map_iff _ _ _ _).mpr ⟨_, (ih _).mpr htail, rfl⟩⟩

/-- Query height of `traverse f xs` is bounded by the sum of elementwise heights. -/
theorem height_traverse_le (f : α → Computation N β) (xs : List α) :
    (traverse f xs).height ≤ (xs.map fun x => (f x).height).sum := by
  induction xs with
  | nil => simp [traverse, height]
  | cons a _ ih =>
    rw [traverse]
    exact (height_bind_le _ _ (traverse f _).height (fun _ => (height_map _ _).le)).trans
      (by simpa using Nat.add_le_add_left ih (f a).height)

/-- Repeat a sequential update. Each step sees the value returned by its predecessor. -/
@[expose] def iterate (step : α → Computation N α) : ℕ → α → Computation N α
  | 0, a => .pure a
  | k + 1, a => (step a).bind (iterate step k)

/-- Query height of `k` iterations of a step of height at most `K` is at most `k * K`. -/
theorem height_iterate_le (step : α → Computation N α) (K : ℕ) (bound : ∀ a, (step a).height ≤ K)
    (k : ℕ) (a : α) : (iterate step k a).height ≤ k * K := by
  induction k generalizing a with
  | zero => simp [iterate, height]
  | succ k ih =>
    rw [iterate, Nat.succ_mul]
    exact (height_bind_le _ _ _ ih).trans
      (by simpa [Nat.add_comm] using Nat.add_le_add_left (bound a) (k * K))

/-- Every execution of an iteration preserves a stepwise invariant, including one
whose statement depends on the number of elapsed updates. -/
theorem iterate_invariant (h : Hidden N R anchor) (step : α → Computation N α)
    (inv : ℕ → α → Prop)
    (keep : ∀ t a, inv t a → ∀ b, Reaches h (step a) b → inv (t + 1) b)
    (k t : ℕ) (a b : α) (ha : inv t a) (hb : Reaches h (iterate step k a) b) :
    inv (t + k) b := by
  induction k generalizing t a with
  | zero =>
    obtain rfl := (reaches_pure_iff h _ _).mp hb
    simpa using ha
  | succ k ih =>
    obtain ⟨a', hstep, hrest⟩ := (reaches_bind_iff h _ _ _).mp hb
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using
      ih (t + 1) a' (keep t a ha a' hstep) hrest

end Computation

/-! ## Duplicated-coordinate prices and designated-label reduction -/

namespace States

/-- The hidden sign is encoded as `true` for `+1` and `false` for `-1`. -/
@[expose] def signed (h : Bool) (x : ℚ) : ℚ := if h then x else -x

/-- Median of three values, including repeated entries. -/
@[expose] def median₃ (a b c : ℚ) : ℚ := max (min a b) (min (max a b) c)

/-- A copy in the opposite direction is always active. A copy in the hidden
sign direction is active exactly when the baseline misses the new threshold. -/
@[expose] def childActive {I : Type*} (S : I → Prop) (P y : I → ℚ) (h : Bool) (t' : ℚ)
    (q : I × Bool) : Prop :=
  S q.1 ∧ (q.2 = !h ∨ signed h (y q.1) < P q.1 - t')

/-- Parent price vector formed by taking the coordinatewise median of the baseline and both
duplicated child prices. -/
@[expose] def parentPrices {I : Type*} (y : I → ℚ) (x : I × Bool → ℚ) (i : I) : ℚ :=
  median₃ (y i) (x (i, false)) (x (i, true))

/-- A designated coordinate is active and maximizes nonnegative surplus. -/
@[expose] def Extreme {I : Type*} (S : I → Prop) (P x : I → ℚ) (h : Bool) (t : ℚ)
    (i : I) : Prop :=
  S i ∧ 0 ≤ P i - t - signed h (x i) ∧
    ∀ j, S j → P j - t - signed h (x j) ≤ P i - t - signed h (x i)

/-- A price vector succeeds at threshold `t` if every active coordinate has nonpositive surplus. -/
@[expose] def Succeeds {I : Type*} (S : I → Prop) (P x : I → ℚ) (h : Bool) (t : ℚ) : Prop :=
  ∀ i, S i → P i - t ≤ signed h (x i)

/-- A lower bound on the always-active copy and a conditional lower bound on
its sibling imply the corresponding lower bound on the signed median. -/
private theorem median_bound (h : Bool) (y a b T U : ℚ) (hU : 0 ≤ U)
    (ha : T - signed h (if h then a else b) ≤ U)
    (hb : signed h y < T → T - signed h (if h then b else a) ≤ U) :
    T - signed h (median₃ y a b) ≤ U := by
  by_cases hy : signed h y < T
  · specialize hb hy
    cases h <;> simp only [signed, Bool.false_eq_true, ite_false, ite_true] at * <;>
      simp only [median₃, max_def, min_def] <;> split_ifs <;> linarith
  · cases h <;> simp only [signed, Bool.false_eq_true, ite_false, ite_true] at * <;>
      simp only [median₃, max_def, min_def] <;> split_ifs <;> linarith

/-- The median transfer inequality in upper-bound form, also covering zero surplus. -/
theorem median_surplus_le {I : Type*} {S : I → Prop} {P y : I → ℚ} {h : Bool}
    {t' U : ℚ} (x : I × Bool → ℚ) {i : I} (hi : S i) (hU : 0 ≤ U)
    (hcopy : ∀ s, childActive S P y h t' (i, s) → P i - t' - signed h (x (i, s)) ≤ U) :
    P i - t' - signed h (parentPrices y x i) ≤ U := by
  apply median_bound h (y i) (x (i, false)) (x (i, true)) (P i - t') U hU
  · cases h <;> exact hcopy _ ⟨hi, Or.inl rfl⟩
  · intro hy
    cases h <;> exact hcopy _ ⟨hi, Or.inr hy⟩

/-- Pass child prices to the parent, replacing the designated coordinate's
median with the designated copy's actual price. -/
@[expose] def override {I : Type*} [DecidableEq I] (y : I → ℚ) (x : I × Bool → ℚ)
    (q : I × Bool) (j : I) : ℚ :=
  if j = q.1 then x q else parentPrices y x j

/-- Evaluating `override` at the designated coordinate returns the designated copy's price. -/
@[simp, scoped grind =]
theorem override_self {I : Type*} [DecidableEq I] (y : I → ℚ) (x : I × Bool → ℚ)
    (q : I × Bool) : override y x q q.1 = x q := by
  simp [override]

/-- Evaluating `override` away from the designated coordinate returns `parentPrices`. -/
@[simp, scoped grind =]
theorem override_of_ne {I : Type*} [DecidableEq I] (y : I → ℚ) (x : I × Bool → ℚ)
    (q : I × Bool) {j : I} (h : j ≠ q.1) : override y x q j = parentPrices y x j := by
  simp [override, h]

/-- One upward step preserves designation, including ties and a changing shift. -/
theorem extreme_override {I : Type*} [DecidableEq I] {S : I → Prop} {P y : I → ℚ}
    {h : Bool} {t t' : ℚ} (hshift : t ≤ t') {x : I × Bool → ℚ} {q : I × Bool}
    (hq : Extreme (childActive S P y h t') (fun z => P z.1) x h t' q) :
    Extreme S P (override y x q) h t q.1 := by
  obtain ⟨hact, hpos, hmax⟩ := hq
  refine ⟨hact.1, ?_, ?_⟩
  · rw [override_self]
    linarith
  · intro j hj
    by_cases heq : j = q.1
    · rw [heq]
    · rw [override_self, override_of_ne _ _ _ heq]
      have hmed := median_surplus_le x hj hpos (fun s hs => hmax (j, s) hs)
      linarith

/-- Child success transfers its new threshold to every active parent coordinate. -/
theorem succeeds_parent {I : Type*} {S : I → Prop} {P y : I → ℚ} {h : Bool}
    {t' : ℚ} {x : I × Bool → ℚ}
    (hchild : Succeeds (childActive S P y h t') (fun z => P z.1) x h t') :
    Succeeds S P (parentPrices y x) h t' := by
  intro i hi
  have hmed := median_surplus_le x hi (le_refl (0 : ℚ)) (fun s hs => by
    have hc := hchild (i, s) hs
    dsimp only at hc
    linarith)
  linarith

/-- Parent feedback reads the oracle answer only at a tie. -/
@[expose] def feedback (y d : ℚ) (answer : Bool) : Bool :=
  if y < d then true else if d < y then false else answer

/-- Both assertions of the feedback implication. -/
theorem succeeds_feedback {I : Type*} {S : I → Prop} {P y : I → ℚ} {h : Bool}
    {t t' : ℚ} (hshift : t ≤ t') {x : I × Bool → ℚ}
    (hchild : Succeeds (childActive S P y h t') (fun z => P z.1) x h t')
    (answer : I → Bool)
    (hanswer : ∀ i, Extreme S P (parentPrices y x) h t i → answer i = h) :
    Succeeds S P (parentPrices y x) h t' ∧
    ∀ i, S i → signed h (y i) ≤ P i - t' →
      feedback (y i) (parentPrices y x i) (answer i) = h := by
  have hs := succeeds_parent hchild
  refine ⟨hs, ?_⟩
  intro i hi hbase
  have hd := hs i hi
  by_cases heq : parentPrices y x i = y i
  · have hext : Extreme S P (parentPrices y x) h t i := by
      refine ⟨hi, ?_, ?_⟩
      · rw [heq]
        linarith
      · intro j hj
        have hj' := hs j hj
        rw [heq]
        linarith
    simpa [feedback, heq] using hanswer i hext
  · have hstrict : signed h (y i) ≤ signed h (parentPrices y x i) := hbase.trans hd
    cases h <;> simp only [signed, Bool.false_eq_true, ite_false, ite_true] at hstrict
    · have hlt : parentPrices y x i < y i := lt_of_le_of_ne (neg_le_neg_iff.mp hstrict) heq
      simp [feedback, hlt, not_lt_of_gt hlt]
    · have hlt : y i < parentPrices y x i := lt_of_le_of_ne hstrict (Ne.symm heq)
      simp [feedback, hlt]

/-- A path to a node records only the public baselines from its ancestors. A path
ending at type `J` has one price and one possible designation for each `j : J`. -/
inductive Path (I : Type u) : Type u → Type (u + 1) where
  /-- Empty path at the root coordinate type `I`. -/
  | root : Path I I
  /-- Duplication step appending public baseline prices `y` and decidable equality `dec`. -/
  | extend {J : Type u} (parent : Path I J) (y : J → ℚ) (dec : DecidableEq J) : Path I (J × Bool)

/-- Compute the single root query by successively overriding ancestor prices.
Its computation takes no oracle and has no access to the hidden state. -/
@[expose] def Path.rootQuery {I : Type u} : {J : Type u} → Path I J → (J → ℚ) → J → ((I → ℚ) × I)
  | _, .root, x, i => (x, i)
  | _, .extend parent y dec, x, q => parent.rootQuery (@override _ dec y x q) q.1

/-- The invariants needed to transfer designation. Monotone changes of shift
include every allowed pivot choice, and the proof applies without a mass bound. -/
inductive Reachable {I : Type u} (h : Bool) (P : I → ℚ) (S : I → Prop) :
    {J : Type u} → Path I J → (J → ℚ) → (J → Prop) → ℚ → Prop where
  /-- Base reachability at the root with zero threshold shift. -/
  | root : Reachable h P S .root P S 0
  /-- Step reachability duplicating coordinates under a monotone shift `t ≤ t'`. -/
  | extend {J : Type u} [DecidableEq J] {parent : Path I J}
      {value : J → ℚ} {active : J → Prop} {t t' : ℚ}
      (previous : Reachable h P S parent value active t) (y : J → ℚ) (hshift : t ≤ t') :
      Reachable h P S (.extend parent y inferInstance) (fun q => value q.1)
        (childActive active value y h t') t'

/-- Lemma 4.1 of [OpenAI2026StronglyPolynomialLP]. An active child maximizer of nonnegative
surplus is sent to a root maximizer by a query independent of the state witnessing extremality. -/
theorem rootQuery_extreme {I J : Type u} {h : Bool} {P : I → ℚ} {S : I → Prop}
    {path : Path I J} {value : J → ℚ} {active : J → Prop} {t : ℚ}
    (reachable : Reachable h P S path value active t) :
    ∀ (x : J → ℚ) (i : J), Extreme active value x h t i →
      Extreme S P (path.rootQuery x i).1 h 0 (path.rootQuery x i).2 := by
  induction reachable with
  | root => exact fun _ _ hext => hext
  | extend _ _ hshift ih =>
    exact fun _ _ hext => ih _ _ (extreme_override hshift hext)

/-- An answer to the single computed root query therefore supplies the designated
label, even when the rest of the current oracle transcript is adversarial. -/
theorem one_designated_label {I J : Type u} {h : Bool} {P : I → ℚ} {S : I → Prop}
    {path : Path I J} {value : J → ℚ} {active : J → Prop} {t : ℚ}
    (reachable : Reachable h P S path value active t) (x : J → ℚ) (i : J) (answer : Bool)
    (root_rule : Extreme S P (path.rootQuery x i).1 h 0 (path.rootQuery x i).2 → answer = h)
    (hext : Extreme active value x h t i) : answer = h :=
  root_rule (rootQuery_extreme reachable x i hext)

/-! ## Sign-dependent masses, truncation depth, and terminal prices -/

namespace Mass

open Finset

/-- Coordinates at a node after a given number of duplications. -/
@[expose] def Vertex (n : ℕ) : ℕ → Type
  | 0 => Fin n
  | l + 1 => Vertex n l × Bool

/-- Every duplicated vertex level is finite. -/
instance vertexFintype (n : ℕ) : (l : ℕ) → Fintype (Vertex n l)
  | 0 => inferInstanceAs (Fintype (Fin n))
  | l + 1 =>
    letI := vertexFintype n l
    inferInstanceAs (Fintype (Vertex n l × Bool))

/-- Truncation depth `⌊log₂ n⌋ + 1` at which opposing-sign weight products exceed `1`. -/
@[expose] def depth (n : ℕ) : ℕ := n.log2 + 1

/-- The copy matching the sign is eight times as heavy, and the other has half the mass. -/
@[expose] def factor (h tag : Bool) : ℚ := if tag = h then 8 else 1 / 2

/-- Sign-dependent vertex mass at duplication depth `l`. -/
@[expose] def weight (n : ℕ) : (l : ℕ) → Bool → Vertex n l → ℚ
  | 0, _, _ => 1 / n
  | l + 1, h, (i, tag) => factor h tag * weight n l h i

/-- Every vertex weight is nonnegative. -/
theorem weight_nonneg (n l : ℕ) (h : Bool) (i : Vertex n l) :
    0 ≤ weight n l h i := by
  induction l with
  | zero =>
    dsimp only [weight]
    positivity
  | succ l ih =>
    change 0 ≤ factor h i.2 * weight n l h i.1
    apply mul_nonneg _ (ih i.1)
    unfold factor
    split <;> norm_num

/-- Number of successive copies whose tags match this sign. -/
@[expose] def matchingTags (n : ℕ) : (l : ℕ) → Bool → Vertex n l → ℕ
  | 0, _, _ => 0
  | l + 1, h, (i, tag) => matchingTags n l h i + if tag = h then 1 else 0

/-- The count of matching duplication tags never exceeds the depth `l`. -/
theorem matchingTags_le (n l : ℕ) (h : Bool) (i : Vertex n l) : matchingTags n l h i ≤ l := by
  induction l with
  | zero => rfl
  | succ _ ih =>
    obtain ⟨i, tag⟩ := i
    have hprev := ih i
    simp only [matchingTags]
    split <;> omega

/-- All weights at depth `l` have the same available denominator. Each matching copy
multiplies the corresponding integer numerator by sixteen. -/
theorem weight_dyadic (n l : ℕ) (h : Bool) (i : Vertex n l) :
    weight n l h i = (16 : ℚ) ^ matchingTags n l h i / ((n : ℚ) * 2 ^ l) := by
  induction l with
  | zero => simp [weight, matchingTags]
  | succ _ ih =>
    obtain ⟨i, tag⟩ := i
    simp only [weight, matchingTags, ih, factor]
    by_cases hth : tag = h <;> simp [hth, pow_succ, div_eq_mul_inv] <;> ring

/-- Explicit numerators have at most `4 * l + 1` binary digits. -/
theorem numerator_le (n l : ℕ) (h : Bool) (i : Vertex n l) :
    (16 : ℕ) ^ matchingTags n l h i ≤ 2 ^ (4 * l) := by
  calc
    (16 : ℕ) ^ matchingTags n l h i ≤ 16 ^ l :=
      Nat.pow_le_pow_right (by decide) (matchingTags_le n l h i)
    _ = 2 ^ (4 * l) := by
      rw [pow_mul]
      rfl

/-- Product of the `true` and `false` weights of any vertex at depth `l`. -/
theorem weight_product (n l : ℕ) (i : Vertex n l) :
    weight n l true i * weight n l false i = 4 ^ l / (n : ℚ) ^ 2 := by
  induction l with
  | zero => simp [weight, pow_two]
  | succ l ih =>
    obtain ⟨i, tag⟩ := i
    change (factor true tag * weight n l true i) * (factor false tag * weight n l false i) = _
    have hf : factor true tag * factor false tag = 4 := by cases tag <;> norm_num [factor]
    rw [mul_mul_mul_comm, hf, ih, pow_succ]
    ring

/-- The opposing-sign weight product exceeds `1` precisely from `depth n` onward. -/
theorem depth_first (n l : ℕ) (hn : 0 < n) (i : Vertex n l) :
    1 < weight n l true i * weight n l false i ↔ depth n ≤ l := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  rw [weight_product, lt_div_iff₀ (pow_pos hnq 2), one_mul]
  have hp : (4 : ℚ) ^ l = (2 : ℚ) ^ l * (2 : ℚ) ^ l := by
    rw [← mul_pow, show (2 : ℚ) * 2 = 4 by norm_num]
  rw [pow_two, hp, ← mul_self_lt_mul_self_iff (le_of_lt hnq) (by positivity)]
  change (n : ℚ) < 2 ^ l ↔ n.log2 + 1 ≤ l
  exact_mod_cast (Nat.log2_lt (k := l) hn.ne').symm

/-- Number of duplicated coordinates at depth `l`. -/
theorem card_vertices (n l : ℕ) : Fintype.card (Vertex n l) = 2 ^ l * n := by
  induction l with
  | zero =>
    change Fintype.card (Fin n) = _
    simp
  | succ l ih =>
    change Fintype.card (Vertex n l × Bool) = _
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ]
    ring

/-- Up to `depth n`, the vertex space has size at most `2 * n ^ 2`. -/
theorem card_vertices_le (n l : ℕ) (hn : 0 < n) (hl : l ≤ depth n) :
    Fintype.card (Vertex n l) ≤ 2 * n ^ 2 := by
  rw [card_vertices]
  have hpow : 2 ^ l ≤ 2 ^ depth n := Nat.pow_le_pow_right (by decide) hl
  have hdepth : 2 ^ depth n ≤ 2 * n := by
    rw [depth, pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le hn.ne')
  calc
    2 ^ l * n ≤ (2 * n) * n := Nat.mul_le_mul_right n (hpow.trans hdepth)
    _ = 2 * n ^ 2 := by ring

/-- Sign-independent terminal leaf price selecting `±upper` by the `true`-sign weight test. -/
@[expose] def leafPrice (n : ℕ) (upper : ℚ) (i : Vertex n (depth n)) : ℚ :=
  if weight n (depth n) true i ≤ 1 then upper else -upper

/-- Every root active subset has total mass at most `1`. -/
theorem root_mass_le_one (n : ℕ) (hn : 0 < n) (h : Bool) (S : Finset (Fin n)) :
    ∑ i ∈ S, weight n 0 h i ≤ 1 := by
  have hc := S.card_le_univ
  rw [Fintype.card_fin] at hc
  simp only [weight, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  apply (div_le_one (by exact_mod_cast hn)).2
  exact_mod_cast hc

/-- The leaf's mass test gives the correct signed price simultaneously for every possible state. -/
theorem leafPrice_signed (n : ℕ) (hn : 0 < n) (upper : ℚ) (h : Bool)
    (i : Vertex n (depth n)) (hi : weight n (depth n) h i ≤ 1) :
    (if h then leafPrice n upper i else -leafPrice n upper i) = upper := by
  have hprod := (depth_first n (depth n) hn i).2 le_rfl
  cases h with
  | true => simp [leafPrice, hi]
  | false =>
    have hnpos : ¬weight n (depth n) true i ≤ 1 := by
      intro hpos
      have hle := mul_le_mul_of_nonneg_right hpos (weight_nonneg n (depth n) false i)
      rw [one_mul] at hle
      exact (not_lt_of_ge (hle.trans hi)) hprod
    simp [leafPrice, hnpos]

/-- At truncation depth, any active set of total mass at most `1` succeeds with `leafPrice`. -/
theorem leaf_succeeds (n : ℕ) (hn : 0 < n) (upper shift : ℚ) (h : Bool)
    (S : Finset (Vertex n (depth n))) (P : Vertex n (depth n) → ℚ)
    (hS : ∑ i ∈ S, weight n (depth n) h i ≤ 1)
    (hP : ∀ i ∈ S, P i ≤ upper) (ht : 0 ≤ shift) (i : Vertex n (depth n)) (hi : i ∈ S) :
    P i - shift ≤ (if h then leafPrice n upper i else -leafPrice n upper i) := by
  have hmass : weight n (depth n) h i ≤ 1 :=
    (Finset.single_le_sum (f := weight n (depth n) h)
      (fun j _ => weight_nonneg n (depth n) h j) hi).trans hS
  rw [leafPrice_signed n hn upper h i hmass]
  exact (sub_le_self _ ht).trans (hP i hi)

section Active

variable {ι : Type*} [DecidableEq ι]

/-- The cheap copy of every active vertex, and the matching copy of each strict violator. -/
@[expose] def childActive (h : Bool) (S U : Finset ι) : Finset (ι × Bool) :=
  (S ×ˢ {!h}) ∪ (U ×ˢ {h})

/-- Exact mass decomposition of `childActive` into half of `S` plus eight times `U`. -/
theorem sum_childActive (w : ι → ℚ) (h : Bool) (S U : Finset ι) :
    ∑ v ∈ childActive h S U, factor h v.2 * w v.1 =
      1 / 2 * (∑ i ∈ S, w i) + 8 * (∑ i ∈ U, w i) := by
  have hdis : Disjoint (S ×ˢ {!h}) (U ×ˢ {h}) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have a : p.2 = !h := by simpa using (Finset.mem_product.mp hp).2
    have b : p.2 = h := by simpa using (Finset.mem_product.mp hq).2
    cases h <;> simp_all
  unfold childActive
  rw [Finset.sum_union hdis, Finset.sum_product, Finset.sum_product]
  cases h <;> simp [factor, Finset.mul_sum]

/-- If `S` has mass at most `1` and violators `U` have mass at most `1 / 16`, then
`childActive h S U` has mass at most `1`. -/
theorem child_mass_le_one (w : ι → ℚ) (h : Bool) (S U : Finset ι)
    (hS : ∑ i ∈ S, w i ≤ 1) (hU : ∑ i ∈ U, w i ≤ 1 / 16) :
    ∑ v ∈ childActive h S U, factor h v.2 * w v.1 ≤ 1 := by
  rw [sum_childActive]
  linarith

/-- At a shifted threshold only coordinates whose previous surplus strictly exceeds the
pivot surplus keep a second copy. -/
@[expose] def violators (S : Finset ι) (threshold : ι → ℚ) (shift : ℚ) : Finset ι :=
  S.filter (fun i => shift < threshold i)

/-- A threshold transition preserves total mass `≤ 1` whenever its strict violators have
mass at most `1 / 16`. -/
theorem transition_admissible (w : ι → ℚ) (h : Bool) (S : Finset ι)
    (threshold : ι → ℚ) (shift : ℚ)
    (hS : ∑ i ∈ S, w i ≤ 1)
    (hviol : ∑ i ∈ violators S threshold shift, w i ≤ 1 / 16) :
    ∑ v ∈ childActive h S (violators S threshold shift), factor h v.2 * w v.1 ≤ 1 :=
  child_mass_le_one w h S _ hS hviol

/-- Whenever some active coordinate exceeds shift `t`, choosing the maximum threshold pivot
leaves zero strict violators and preserves total mass `≤ 1`. -/
theorem maximum_pivot_admissible (w : ι → ℚ) (h : Bool) (S : Finset ι)
    (threshold : ι → ℚ) (t : ℚ) (hS : ∑ i ∈ S, w i ≤ 1)
    (hpos : ∃ i ∈ S, t < threshold i) :
    ∃ j ∈ S, t < threshold j ∧ (∀ i ∈ S, threshold i ≤ threshold j) ∧
      ∑ v ∈ childActive h S (violators S threshold (threshold j)),
        factor h v.2 * w v.1 ≤ 1 := by
  obtain ⟨i, hi, hi'⟩ := hpos
  obtain ⟨j, hj, hmax⟩ := S.exists_max_image threshold ⟨i, hi⟩
  refine ⟨j, hj, hi'.trans_le (hmax i hi), hmax, transition_admissible w h S threshold _ hS ?_⟩
  have hempty : violators S threshold (threshold j) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨hk, hgt⟩ := Finset.mem_filter.mp hk
    exact (not_lt_of_ge (hmax k hk)) hgt
  rw [hempty, Finset.sum_empty]
  norm_num

end Active

end Mass

/-! ## Connecting path queries to the partial-support price oracle -/

private theorem median₃_cases (a b c : ℚ) :
    median₃ a b c = a ∨ median₃ a b c = b ∨ median₃ a b c = c := by
  simp only [median₃, max_def, min_def]
  split_ifs <;> simp_all

/-- An arbitrary price encoding invariant holds at all of a path's public baselines. -/
@[expose] def Path.pricesSatisfy {I : Type u} (good : ℚ → Prop) : {J : Type u} → Path I J → Prop
  | _, .root => True
  | _, .extend parent y _ => parent.pricesSatisfy good ∧ ∀ j, good (y j)

/-- Writing the root query only selects from supplied rationals. In particular its
largest numerator and denominator lengths are bounded by the input price lengths. -/
theorem rootQuery_pricesSatisfy {I J : Type u} (good : ℚ → Prop) (p : Path I J)
    (bases : p.pricesSatisfy good) (x : J → ℚ) (hprice : ∀ j, good (x j)) (i : J) :
    ∀ j, good ((p.rootQuery x i).1 j) := by
  induction p with
  | root => exact hprice
  | extend _ y dec ih =>
    obtain ⟨hb, hy⟩ := bases
    apply ih hb (fun j => @override _ dec y x i j) _ i.1
    intro j
    unfold override
    split
    · exact hprice i
    · unfold parentPrices
      rcases median₃_cases (y j) (x (j, false)) (x (j, true)) with he | he | he
      · rw [he]
        exact hy j
      · rw [he]
        exact hprice _
      · rw [he]
        exact hprice _

section OracleBridge

variable {N R : ℕ} {anchor : Fin N}

/-- The hidden values used for the surplus representation in the price-game proof. -/
@[expose] def priority (h : Hidden N R anchor) (i : Fin N) : ℚ := (R : ℚ) + 1 - h.cost i

/-- A nonnegative surplus maximizer is an active exact minimizer for the paper's
original oracle. The oracle is free to answer arbitrarily at all other coordinates. -/
theorem forced_of_extreme (h : Hidden N R anchor) (q : Query N)
    (hq : Extreme (· ∈ h.active) (priority h) q.prices h.positive 0 q.index) :
    h.Forced q := by
  obtain ⟨hi, _, hmax⟩ := hq
  refine ⟨hi, fun j hj => ?_⟩
  have hm := hmax j hj
  change (h.cost q.index : ℕ) + signed h.positive (q.prices q.index) ≤
    (h.cost j : ℕ) + signed h.positive (q.prices j)
  simp only [priority, sub_zero] at hm
  linarith

/-- The actual single query generated from a descendant price vector. -/
@[expose] def designatedQuery {J : Type} (p : Path (Fin N) J) (x : J → ℚ) (i : J) : Query N :=
  let q := p.rootQuery x i
  ⟨q.1, q.2⟩

/-- Read one designated price-oracle reply and return it immediately. -/
@[expose] def readDesignated {J : Type} (p : Path (Fin N) J) (x : J → ℚ) (i : J) : Tree N :=
  .ask (designatedQuery p x i) .result

/-- `readDesignated` issues exactly one price query. -/
@[simp, scoped grind =]
theorem readDesignated_height {J : Type} (p : Path (Fin N) J) (x : J → ℚ) (i : J) :
    (readDesignated p x i).height = 1 := rfl

/-- `readDesignated` recovers `h.positive` whenever `i` is `Extreme` at a reachable node. -/
theorem readDesignated_correct {J : Type} (h : Hidden N R anchor) {p : Path (Fin N) J}
    {value : J → ℚ} {active : J → Prop} {t : ℚ}
    (reached : Reachable h.positive (priority h) (· ∈ h.active) p value active t)
    (x : J → ℚ) (i : J) (hext : Extreme active value x h.positive t i) :
    Tree.Correct h (readDesignated p x i) := by
  have forced : h.Forced (designatedQuery p x i) :=
    forced_of_extreme h _ (rootQuery_extreme reached x i hext)
  intro _ hrun
  cases hrun with
  | ask allowed rest =>
    cases rest
    exact allowed forced

/-- At a strict price change the feedback is local. At a tie it uses exactly
one designated root query. -/
@[expose] def feedbackAt {J : Type} (p : Path (Fin N) J) (y : J → ℚ) (x : J × Bool → ℚ)
    (i : J) : Tree N :=
  let d := parentPrices y x
  if y i < d i then .result true else if d i < y i then .result false
  else readDesignated p d i

/-- `feedbackAt` issues at most one price query. -/
theorem feedbackAt_height {J : Type} (p : Path (Fin N) J) (y : J → ℚ)
    (x : J × Bool → ℚ) (i : J) : (feedbackAt p y x i).height ≤ 1 := by
  simp only [feedbackAt]
  split_ifs <;> simp [Tree.height]

/-- When the child prices succeed at shift `t' ≥ t`, `feedbackAt` correctly recovers
`h.positive` at every active coordinate whose baseline is at most `value i - t'`. -/
theorem feedbackAt_correct {J : Type} (h : Hidden N R anchor) {p : Path (Fin N) J}
    {value y : J → ℚ} {active : J → Prop} {t t' : ℚ}
    (reached : Reachable h.positive (priority h) (· ∈ h.active) p value active t)
    (hshift : t ≤ t') (x : J × Bool → ℚ)
    (win : Succeeds (childActive active value y h.positive t') (fun q => value q.1)
      x h.positive t')
    (i : J) (hi : active i) (eligible : signed h.positive (y i) ≤ value i - t') :
    Tree.Correct h (feedbackAt p y x i) := by
  have hwin := succeeds_parent win
  have hdi := hwin i hi
  simp only [feedbackAt]
  split_ifs with hup hdown
  · intro _ hb
    cases hb
    cases hsign : h.positive with
    | true => rfl
    | false =>
      simp [signed, hsign] at eligible hdi
      linarith
  · intro _ hb
    cases hb
    cases hsign : h.positive with
    | false => rfl
    | true =>
      simp [signed, hsign] at eligible hdi
      linarith
  · have heq : parentPrices y x i = y i := le_antisymm (le_of_not_gt hup) (le_of_not_gt hdown)
    apply readDesignated_correct h reached
    refine ⟨hi, ?_, ?_⟩
    · rw [heq]
      linarith
    · intro j hj
      have hj' := hwin j hj
      rw [heq]
      linarith

end OracleBridge

/-- The finite mass calculation and the designation proof use the same active copies. -/
theorem mem_childActive_iff {J : Type*} [DecidableEq J] (S : Finset J) (P y : J → ℚ)
    (h : Bool) (t' : ℚ) (q : J × Bool) :
    q ∈ Mass.childActive h S (Mass.violators S (fun i => P i - signed h (y i)) t') ↔
      childActive (· ∈ S) P y h t' q := by
  obtain ⟨i, tag⟩ := q
  simp only [Mass.childActive, Mass.violators, Finset.mem_union, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_filter, childActive]
  have hcmp : (t' < P i - signed h (y i)) ↔ signed h (y i) < P i - t' := by
    constructor <;> intro hh <;> linarith
  cases h <;> cases tag <;> simp [hcmp]

end States

/-! ## Public expert skeletons and comparison tests -/

section Experts

open States.Mass Finset

/-- The vertex coordinates have an executable equality test at every depth. -/
instance vertexDecidableEq (N : ℕ) : (k : ℕ) → DecidableEq (Vertex N k)
  | 0 => inferInstanceAs (DecidableEq (Fin N))
  | k + 1 =>
    letI := vertexDecidableEq N k
    inferInstanceAs (DecidableEq (Vertex N k × Bool))

/-- Project a depth-`k` duplicated vertex back to its original root coordinate in `Fin N`. -/
@[expose] def rootVertex (N : ℕ) : (k : ℕ) → Vertex N k → Fin N
  | 0, i => i
  | k + 1, (i, _) => rootVertex N k i

/-- Public baselines on the path. Only entries strictly above the current node are inspected. -/
abbrev History (N : ℕ) := (k : ℕ) → Vertex N k → ℚ

/-- Update the baseline history at level `k` with price vector `x`. -/
@[expose] def History.push {N : ℕ} (h : History N) (k : ℕ) (x : Vertex N k → ℚ) : History N :=
  fun j => if eq : j = k then eq.symm ▸ x else h j

/-- Optional ancestral pivot descriptor at some strictly earlier level `j < k`. -/
abbrev Pivot (N k : ℕ) := Option ((j : Fin k) × Vertex N j)

/-- Depth, sign, 64-tuple of vertices (with repetitions), and an ancestral pivot descriptor. -/
abbrev Skeleton (N : ℕ) :=
  (k : Fin (depth N)) × Bool × ((Fin 64 → Vertex N k) × Pivot N k)

namespace Skeleton

variable {N : ℕ}

/-- Target duplication depth of a skeleton. -/
abbrev level (s : Skeleton N) : ℕ := s.1

/-- Sign hypothesis (`true` for `+1`, `false` for `-1`) encoded by a skeleton. -/
abbrev positive (s : Skeleton N) : Bool := s.2.1

/-- The 64 candidate vertices monitored by a skeleton at `s.level`. -/
abbrev tuple (s : Skeleton N) : Fin 64 → Vertex N s.level := s.2.2.1

/-- Optional ancestral pivot descriptor of a skeleton. -/
abbrev pivot (s : Skeleton N) : Pivot N s.level := s.2.2.2

/-- Root coordinate corresponding to the `j`-th vertex in `s.tuple`. -/
@[expose] def origin (s : Skeleton N) (j : Fin 64) : Fin N :=
  rootVertex N s.level (s.tuple j)

/-- The only original cost coordinates that can affect this expert's comparisons. -/
@[expose] def sources (s : Skeleton N) : Finset (Fin N) :=
  (univ.image s.origin) ∪ s.pivot.toFinset.image (fun j => rootVertex N j.1 j.2)

/-- Every skeleton depends on at most 65 original coordinates (64 tuple entries plus 1 pivot). -/
theorem card_sources_le (s : Skeleton N) : s.sources.card ≤ 65 := by
  have hfirst : (univ.image s.origin).card ≤ 64 :=
    calc
      _ ≤ (univ : Finset (Fin 64)).card := card_image_le
      _ = 64 := by simp
  have hsecond : (s.pivot.toFinset.image (fun j => rootVertex N j.1 j.2)).card ≤ 1 := by
    apply card_image_le.trans
    cases s.pivot <;> simp
  exact (card_union_le _ _).trans (Nat.add_le_add hfirst hsecond)

/-- Apply the skeleton's sign to a rational price `x`. -/
@[expose] def signed (s : Skeleton N) (x : ℚ) : ℚ := if s.positive then x else -x

/-- Threshold shift induced by the skeleton's ancestral pivot under `raw` and `history`. -/
@[expose] def shift (s : Skeleton N) (raw : Fin N → ℚ) (history : History N) : ℚ :=
  match s.pivot with
  | none => 0
  | some ⟨j, v⟩ => raw (rootVertex N j v) - s.signed (history j v)

end Skeleton

/-- Values on unused coordinates are ignored, so an expert requires at most 65 raw entries. -/
structure Expert (N : ℕ) where
  /-- Public combinatorial skeleton fixing level, sign, 64-tuple, and pivot. -/
  skeleton : Skeleton N
  /-- Underlying raw coordinate priorities. -/
  raw : Fin N → ℚ

namespace Expert

variable {N : ℕ}

/-- Whether `e` operates at duplication depth `k`. -/
@[expose] def isLocal (e : Expert N) (k : ℕ) : Bool := decide (e.skeleton.level = k)

/-- A repeated good in the tuple remains a single market option. -/
@[expose] def accepts (e : Expert N) (k : ℕ) (i : Vertex N k) : Bool :=
  if h : k = e.skeleton.level then decide (∃ j : Fin 64, e.skeleton.tuple j = h ▸ i)
  else false

/-- Shifted coordinate value `raw (rootVertex k i) - shift` for expert `e`. -/
@[expose] def intercept (e : Expert N) (history : History N) {k : ℕ} (i : Vertex N k) : ℚ :=
  e.raw (rootVertex N k i) - e.skeleton.shift e.raw history

/-- Utility assigned by expert `e` to the `j`-th candidate at price vector `y`. -/
@[expose] def utility (e : Expert N) (history : History N) (y : Vertex N e.skeleton.level → ℚ)
    (j : Fin 64) : ℚ :=
  e.intercept history (e.skeleton.tuple j) - e.skeleton.signed (y (e.skeleton.tuple j))

end Expert

/-- Public trial probe recording a depth, current prices, and ancestor baseline history. -/
structure Probe (N : ℕ) where
  /-- Duplication depth of the current node. -/
  level : ℕ
  /-- Proposed price vector at `level`. -/
  prices : Vertex N level → ℚ
  /-- Ancestor baseline prices along the path. -/
  history : History N

/-- A single-coordinate feature, or an ordered difference of coordinates. -/
abbrev Feature (N : ℕ) := Fin N × Option (Fin N)

/-- Evaluate a single-coordinate or pairwise-difference feature on raw priorities `raw`. -/
@[expose] def featureValue {N : ℕ} (raw : Fin N → ℚ) (f : Feature N) : ℚ :=
  match f.2 with
  | none => raw f.1
  | some j => raw f.1 - raw j

/-- A feature and a queried threshold, retaining equalities as separate outcomes. -/
structure Test (N : ℕ) where
  /-- Coordinate or difference feature being tested. -/
  feature : Feature N
  /-- Public rational threshold compared against `featureValue`. -/
  threshold : ℚ
  deriving DecidableEq

namespace Skeleton

variable {N : ℕ}

/-- Pairwise utility comparison test between tuple entries `j` and `j'` at prices `y`. -/
@[expose] def pairTest (s : Skeleton N) (y : Vertex N s.level → ℚ) (j j' : Fin 64) : Test N :=
  ⟨(s.origin j, some (s.origin j')), s.signed (y (s.tuple j) - y (s.tuple j'))⟩

/-- Outside-option utility comparison test for tuple entry `j` against `0`. -/
@[expose] def outsideTest (s : Skeleton N) (history : History N) (y : Vertex N s.level → ℚ)
    (j : Fin 64) : Test N :=
  match s.pivot with
  | none => ⟨(s.origin j, none), s.signed (y (s.tuple j))⟩
  | some ⟨k, i⟩ =>
    ⟨(s.origin j, some (rootVertex N k i)), s.signed (y (s.tuple j) - history k i)⟩

/-- Compute the observed feature thresholds at exactly the skeleton's destination. -/
@[expose] def testsAt (s : Skeleton N) (probe : Probe N) : List (Test N) :=
  if h : probe.level = s.level then
    let y : Vertex N s.level → ℚ := h ▸ probe.prices
    (List.ofFn fun j : Fin 64 =>
      s.outsideTest probe.history y j ::
        List.ofFn fun j' : Fin 64 => s.pairTest y j j').flatten
  else []

/-- Pairwise utility differences equal the corresponding `pairTest` feature minus threshold. -/
theorem pairTest_difference (e : Expert N) (history : History N)
    (y : Vertex N e.skeleton.level → ℚ) (j j' : Fin 64) :
    let t := e.skeleton.pairTest y j j'
    e.utility history y j - e.utility history y j' =
      featureValue e.raw t.feature - t.threshold := by
  dsimp only [Expert.utility, Expert.intercept, pairTest, featureValue, origin, signed]
  split_ifs <;> ring

/-- Outside-option utility equals the corresponding `outsideTest` feature minus threshold. -/
theorem outsideTest_difference (e : Expert N) (history : History N)
    (y : Vertex N e.skeleton.level → ℚ) (j : Fin 64) :
    let t := e.skeleton.outsideTest history y j
    e.utility history y j = featureValue e.raw t.feature - t.threshold := by
  dsimp only [Expert.utility, Expert.intercept, shift, outsideTest, featureValue, origin, signed]
  cases e.skeleton.pivot with
  | none =>
    dsimp only
    ring
  | some a =>
    obtain ⟨k, i⟩ := a
    dsimp only
    split_ifs <;> ring

end Skeleton

end Experts

/-! ## Executable mixed-radix vertex indexing -/

namespace States.Mass

/-- Encode nested coordinate pairs using mixed-radix indexing. Both maps are executable;
the code constructs the equivalence recursively and needs no choice of enumeration. -/
@[expose] def vertexEquivFin (n : ℕ) : (k : ℕ) → Vertex n k ≃ Fin (n * 2 ^ k)
  | 0 => finCongr (by simp)
  | k + 1 =>
    ((vertexEquivFin n k).prodCongr finTwoEquiv.symm).trans
      (finProdFinEquiv.trans (finCongr (by rw [pow_succ, Nat.mul_assoc])))

/-- Array decoding recovers exactly the requested vertex, at every depth. -/
theorem decode_encode (n k : ℕ) (v : Vertex n k) :
    (vertexEquivFin n k).symm ((vertexEquivFin n k) v) = v :=
  (vertexEquivFin n k).symm_apply_apply _

/-- Every array address is used. -/
theorem encode_decode (n k : ℕ) (j : Fin (n * 2 ^ k)) :
    (vertexEquivFin n k) ((vertexEquivFin n k).symm j) = j :=
  (vertexEquivFin n k).apply_symm_apply _

end States.Mass

/-! ## Deterministic enumeration of public skeletons -/

section Skeletons

open States.Mass

namespace Skeleton

/-- Deterministic list of all duplicated vertices at depth `k`. -/
@[expose] def vertices (N : ℕ) : (k : ℕ) → List (Vertex N k)
  | 0 => List.finRange N
  | k + 1 => (vertices N k).flatMap fun i => [(i, false), (i, true)]

/-- Every depth-`k` vertex appears in `vertices N k`. -/
@[simp]
theorem mem_vertices (N k : ℕ) (i : Vertex N k) : i ∈ vertices N k := by
  induction k with
  | zero => exact List.mem_finRange i
  | succ k ih =>
    obtain ⟨j, b⟩ := i
    apply List.mem_flatMap.mpr
    refine ⟨j, ih j, ?_⟩
    change (j, b) ∈ ([(j, false), (j, true)] : List (Vertex N k × Bool))
    cases b <;> simp

/-- `vertices N k` has exact length `N * 2 ^ k`. -/
@[simp, scoped grind =]
theorem length_vertices (N k : ℕ) : (vertices N k).length = N * 2 ^ k := by
  induction k with
  | zero =>
    rw [vertices, pow_zero, mul_one]
    exact List.length_finRange
  | succ k ih =>
    change ((vertices N k).flatMap
      fun i => ([(i, false), (i, true)] : List (Vertex N k × Bool))).length = _
    rw [List.length_flatMap_of_forall_length_eq (k := 2) (fun _ _ => rfl), ih, pow_succ,
      Nat.mul_assoc]

/-- Ordered tuples with repetitions and fixed arity, enumerated without hidden data. -/
@[expose] def tuples {α : Type*} (xs : List α) : (k : ℕ) → List (Fin k → α)
  | 0 => [Fin.elim0]
  | k + 1 => xs.flatMap fun a => (tuples xs k).map fun as => Fin.cons a as

/-- Every `k`-tuple taking values in `xs` appears in `tuples xs k`. -/
theorem mem_tuples {α : Type*} (xs : List α) (k : ℕ) (f : Fin k → α)
    (hf : ∀ i, f i ∈ xs) : f ∈ tuples xs k := by
  induction k with
  | zero =>
    simpa [tuples] using (funext (fun i : Fin 0 => i.elim0) : f = Fin.elim0)
  | succ _ ih =>
    apply List.mem_flatMap.mpr
    refine ⟨f 0, hf 0,
      List.mem_map.mpr ⟨Fin.tail f, ih _ (fun i => hf i.succ), Fin.cons_self_tail f⟩⟩

/-- `tuples xs k` has exact length `xs.length ^ k`. -/
@[simp, scoped grind =]
theorem length_tuples {α : Type*} (xs : List α) (k : ℕ) :
    (tuples xs k).length = xs.length ^ k := by
  induction k with
  | zero => simp [tuples]
  | succ k ih =>
    rw [tuples, List.length_flatMap_of_forall_length_eq (k := xs.length ^ k) (by simp [ih]),
      pow_succ, Nat.mul_comm]

/-- Deterministic enumeration of all ancestral pivot descriptors available at level `k`. -/
@[expose] def pivots (N k : ℕ) : List (Pivot N k) :=
  none :: (List.finRange k).flatMap fun j : Fin k =>
    (vertices N j).map fun i => some ⟨j, i⟩

/-- Every pivot descriptor at depth `k` appears in `pivots N k`. -/
@[simp]
theorem mem_pivots (N k : ℕ) (p : Pivot N k) : p ∈ pivots N k := by
  cases p with
  | none => simp [pivots]
  | some a =>
    obtain ⟨j, i⟩ := a
    simp only [pivots, List.mem_cons, Option.some_ne_none, false_or, List.mem_flatMap]
    exact ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨i, mem_vertices _ _ _, rfl⟩⟩

/-- Upper bound on the number of ancestral pivot descriptors at level `k`. -/
theorem length_pivots_le (N k : ℕ) : (pivots N k).length ≤ 1 + k * (N * 2 ^ k) := by
  unfold pivots
  rw [List.length_cons]
  have h := List.length_flatMap_le (l := List.finRange k)
    (f := fun j : Fin k => (vertices N j).map fun i => (some ⟨j, i⟩ : Pivot N k))
    (k := N * 2 ^ k) (by
      intro j _
      rw [List.length_map, length_vertices]
      exact Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by decide) j.isLt.le))
  rw [List.length_finRange] at h
  omega

/-- Enumerate skeletons independently of the hidden signs and costs. -/
@[expose] def enumerate (N : ℕ) : List (Skeleton N) :=
  (List.finRange (depth N)).flatMap fun k : Fin (depth N) =>
    ([false, true] : List Bool).flatMap fun sign =>
      (tuples (vertices N k) 64).flatMap fun tuple =>
        (pivots N k).map fun pivot => ⟨k, sign, tuple, pivot⟩

/-- Every public skeleton appears in `enumerate N`. -/
@[simp]
theorem mem_enumerate {N : ℕ} (s : Skeleton N) : s ∈ enumerate N := by
  obtain ⟨k, sign, tuple, pivot⟩ := s
  apply List.mem_flatMap.mpr
  refine ⟨k, List.mem_finRange k, List.mem_flatMap.mpr ⟨sign, ?_,
    List.mem_flatMap.mpr ⟨tuple, ?_, ?_⟩⟩⟩
  · cases sign <;> simp
  · exact mem_tuples _ _ _ (fun _ => mem_vertices _ _ _)
  · exact List.mem_map.mpr ⟨pivot, mem_pivots _ _ _, rfl⟩

/-- The fixed exponent 64 appears in the bound on the number of skeletons, not in a loop
depending on the costs. -/
theorem length_enumerate_le (N : ℕ) (hN : 0 < N) :
    (enumerate N).length ≤ depth N * (2 * ((2 * N ^ 2) ^ 64 * (1 + depth N * (2 * N ^ 2)))) := by
  let v := 2 * N ^ 2
  let D := depth N
  have hv (k : Fin D) : N * 2 ^ k.val ≤ v := by
    have hc := card_vertices_le N k hN k.isLt.le
    simpa [v, card_vertices, Nat.mul_comm (2 ^ k.val) N] using hc
  have hp (k : Fin D) : (pivots N k.val).length ≤ 1 + D * v :=
    (length_pivots_le _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul k.isLt.le (hv k)) 1)
  let perSign (k : Fin D) (s : Bool) : List (Skeleton N) :=
    (tuples (vertices N k) 64).flatMap fun as =>
      (pivots N k).map fun p => ⟨k, s, as, p⟩
  have hsign (k : Fin D) (s : Bool) : (perSign k s).length ≤ v ^ 64 * (1 + D * v) := by
    calc
      _ ≤ (tuples (vertices N k) 64).length * (1 + D * v) :=
        List.length_flatMap_le fun _ _ => by simpa only [List.length_map] using hp k
      _ ≤ _ := by
        rw [length_tuples, length_vertices]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hv k) _)
  have htwo (k : Fin D) : (([false, true] : List Bool).flatMap (perSign k)).length ≤
      2 * (v ^ 64 * (1 + D * v)) :=
    List.length_flatMap_le (fun sign _ => hsign k sign)
  have hall := List.length_flatMap_le (l := List.finRange D)
    (f := fun k : Fin D => ([false, true] : List Bool).flatMap (perSign k)) (fun k _ => htwo k)
  rw [List.length_finRange] at hall
  exact hall

end Skeleton

end Skeletons

/-! ## Sequential parent-feedback acquisition -/

namespace States

section FeedbackList

variable {N R : ℕ} {anchor : Fin N} {J : Type}

/-- Read the supplied coordinate list in order. At a strict price change the value
is local. The program requests the designated label only at a tie. -/
@[expose] def feedbackList (p : Path (Fin N) J) (y : J → ℚ) (x : J × Bool → ℚ)
    (coords : List J) : Computation N (List Bool) :=
  Computation.traverse (fun i => Computation.ofTree (feedbackAt p y x i)) coords

/-- Interpret an answer list as a coordinate vector. On the public coordinate
enumeration every entry is present; the default is used only outside that enumeration. -/
@[expose] def lookupFeedback [DecidableEq J] : List J → List Bool → J → Bool
  | j :: js, b :: bs, i => if i = j then b else lookupFeedback js bs i
  | _, _, _ => false

private theorem lookupFeedback_of_forall₂ [DecidableEq J] (ok : J → Bool → Prop)
    {js : List J} {bs : List Bool} (all : List.Forall₂ ok js bs) {i : J} (hi : i ∈ js) :
    ok i (lookupFeedback js bs i) := by
  induction all with
  | nil => simp at hi
  | @cons j _ _ _ hhead _ ih =>
    by_cases he : i = j
    · subst j
      simpa [lookupFeedback] using hhead
    · have hm := List.mem_cons.mp hi
      simpa [lookupFeedback, he] using ih (hm.resolve_left he)

/-- Collect parent feedback on `coords` and index the resulting replies as a vector `J → Bool`. -/
@[expose] def feedbackVector [DecidableEq J] (p : Path (Fin N) J) (y : J → ℚ) (x : J × Bool → ℚ)
    (coords : List J) : Computation N (J → Bool) :=
  (feedbackList p y x coords).map (lookupFeedback coords)

/-- `feedbackAt` uses one query on a tie (`parentPrices y x i = y i`) and zero otherwise. -/
theorem feedbackAt_height_eq (p : Path (Fin N) J) (y : J → ℚ) (x : J × Bool → ℚ) (i : J) :
    (feedbackAt p y x i).height = if parentPrices y x i = y i then 1 else 0 := by
  by_cases h : parentPrices y x i = y i
  · simp [feedbackAt, h]
  · rcases lt_or_gt_of_ne h with hl | hl
    · simp [feedbackAt, hl, not_lt_of_gt hl, h, Tree.height]
    · simp [feedbackAt, hl, h, Tree.height]

/-- The feedback vector charges at most one root query for each tied coordinate.
Duplicate entries in the supplied enumeration are counted with multiplicity. -/
theorem feedbackVector_height [DecidableEq J] (p : Path (Fin N) J) (y : J → ℚ)
    (x : J × Bool → ℚ) (coords : List J) :
    (feedbackVector p y x coords).height ≤
      (coords.filter fun i => decide (parentPrices y x i = y i)).length := by
  rw [feedbackVector, Computation.height_map]
  have hb := Computation.height_traverse_le
    (fun i => Computation.ofTree (feedbackAt p y x i)) coords
  apply hb.trans
  clear hb
  induction coords with
  | nil => simp
  | cons i _ ih =>
    have ht : (Computation.ofTree (feedbackAt p y x i)).height = (feedbackAt p y x i).height := by
      rw [← Computation.height_toTree, Computation.toTree_ofTree]
    simp only [List.map_cons, List.sum_cons, ht, feedbackAt_height_eq]
    by_cases he : parentPrices y x i = y i
    · simp [he]
      omega
    · simpa [he] using ih

/-- A single public execution supplies simultaneous correct signs at every eligible,
active coordinate when the child succeeds. No compatibility between unforced answers
at different coordinates is required. -/
theorem feedbackVector_correct [DecidableEq J] (h : Hidden N R anchor) {p : Path (Fin N) J}
    {value y : J → ℚ} {active : J → Prop} {t t' : ℚ}
    (reached : Reachable h.positive (priority h) (· ∈ h.active) p value active t)
    (hshift : t ≤ t') (x : J × Bool → ℚ)
    (win : Succeeds (childActive active value y h.positive t') (fun q => value q.1)
      x h.positive t')
    (coords : List J) (v : J → Bool)
    (run : Computation.Reaches h (feedbackVector p y x coords) v) :
    ∀ i ∈ coords, active i → signed h.positive (y i) ≤ value i - t' → v i = h.positive := by
  obtain ⟨_, hbs, rfl⟩ := (Computation.reaches_map_iff h _ _ _).mp run
  have hall := (Computation.reaches_traverse_iff h _ _ _).mp hbs
  intro i hi hai hei
  have hacq := lookupFeedback_of_forall₂ _ hall hi
  have hreach := (Computation.reaches_toTree_iff h _ _).mpr hacq
  rw [Computation.toTree_ofTree] at hreach
  exact feedbackAt_correct h reached hshift x win i hai hei _ hreach

end FeedbackList

section FeedbackAll

variable {N R : ℕ} {anchor : Fin N}

/-- The complete feedback obtained by the probe stage of a recursive trial. -/
@[expose] def feedbackAll {l : ℕ} (p : Path (Fin N) (Mass.Vertex N l))
    (y : Mass.Vertex N l → ℚ) (x : Mass.Vertex N (l + 1) → ℚ) :
    Computation N (Mass.Vertex N l → Bool) :=
  feedbackVector p y x (Skeleton.vertices N l)

/-- `feedbackAll` issues at most `Fintype.card (Mass.Vertex N l)` root queries. -/
theorem feedbackAll_height {l : ℕ} (p : Path (Fin N) (Mass.Vertex N l))
    (y : Mass.Vertex N l → ℚ) (x : Mass.Vertex N (l + 1) → ℚ) :
    (feedbackAll p y x).height ≤ Fintype.card (Mass.Vertex N l) := by
  unfold feedbackAll
  have hlen : (Skeleton.vertices N l).length = Fintype.card (Mass.Vertex N l) := by
    rw [Skeleton.length_vertices, Mass.card_vertices, Nat.mul_comm]
  exact (feedbackVector_height _ _ _ _).trans ((List.length_filter_le ..).trans hlen.le)

/-- `feedbackAll` recovers `h.positive` simultaneously on every active eligible vertex. -/
theorem feedbackAll_correct {l : ℕ} (h : Hidden N R anchor) {p : Path (Fin N) (Mass.Vertex N l)}
    {value y : Mass.Vertex N l → ℚ} {active : Mass.Vertex N l → Prop} {t t' : ℚ}
    (reached : Reachable h.positive (priority h) (· ∈ h.active) p value active t)
    (hshift : t ≤ t') (x : Mass.Vertex N (l + 1) → ℚ)
    (win : Succeeds (childActive active value y h.positive t') (fun q => value q.1)
      x h.positive t')
    (v : Mass.Vertex N l → Bool)
    (run : Computation.Reaches h (feedbackAll p y x) v) :
    ∀ i, active i → signed h.positive (y i) ≤ value i - t' → v i = h.positive :=
  fun i => feedbackVector_correct h reached hshift x win _ v run i (Skeleton.mem_vertices _ _ _)

end FeedbackAll

end States

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame
