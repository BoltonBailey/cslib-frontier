/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.RAM.Cost
public import Mathlib.Data.List.Forall2

/-!
# CostedIR core: a typed first-order expression language with declared cost annotations

Defines the pure expression core of `CostedIR`, a typed first-order intermediate representation
(`Expr`) with explicit operation signatures (`OpSig`), explicit map key comparators (`MapKeyOrd`),
runtime-bounded iteration (`Expr.whileB`), list destructuring (`Expr.caseList`), unclamped
list combinators, and dynamic cost annotations (`Expr.costAt`).

**Scope note (declared annotations, not running-time bounds):** `Expr.costAt` (and `Expr.cost` on
the loop-free static fragment `Expr.IsStatic`) are declared annotations computed from the syntax
and evaluation of an expression. Compilation to uniform `Cslib.WordRAM` machines and multi-tape
Turing machines is tracked under #2205. This module proves no running-time bound on any machine
model.

## Design overview

1. **Syntax and semantics are separate.** Types (`Ty B`), operation signatures (`OpSig B`), and
   expressions (`Expr O Γ t`) depend only on sort tags `B : Type` and on the signature `O`, never
   on carrier types or primitive implementations. Interpretations (`SortInterp`, `OpsInterp`)
   enter only in evaluation (`Expr.eval`) and in the dynamic cost annotation (`Expr.costAt`).
2. **Uniform runtime-bounded iteration and unclamped list combinators.** List operations (`take`,
   `appendL`, `findB`, `anyB`, `mapB`, `foldrB`) operate on the full runtime list without a
   compile-time truncation cap `K`. After evaluating the list, `caseList` charges a fixed annotation
   overhead for destructuring it. `whileB` iterates a step expression up to a runtime `.nat` bound
   with early termination on `none`. One fixed expression can use these operations on inputs of
   arbitrary size.
3. **Opaque sorts and finite maps.** A base sort `.base b` has no eliminator in `Expr` other than
   `Expr.op`. The map type `Ty.map cap k v` fixes the capacity `cap` in the type, and a map node
   carries a key equality test and a strict order `(eqE, ltE)` as expressions in
   `Expr O [k, k] .bool`, so no `Classical.decEq` on an opaque sort is needed. `Expr.eval` works
   on association lists clamped to `cap`, through `mapLookup` and `mSetVal`.
4. **Every expression node is charged.** Each `Expr` constructor adds at least one unit to the
   cost of its subexpressions; in particular `Expr.op` adds `O.cost o + 1`. Operations declared
   at cost zero therefore cannot form arbitrarily long chains of constant cost.
5. **Dynamic vs. static annotations.** `Expr.costAt` charges the selected branch and each
   visited element or iteration of the list and while combinators (`findCostAt`, `mapCostAt`,
   `foldrCostAt`, `whileCostAt`). Map nodes use the declared budgets for a balanced-tree backend.
   On the static fragment (`Expr.IsStatic`, including static key comparators such as
   `MapKeyOrd.nat`), `Expr.costAt` is bounded by `Expr.cost` (`Expr.costAt_le_cost`).

## Main definitions

- `Ty`, `Var`, `OpSig`: types, de Bruijn variables, and atomic operation signatures.
- `Expr`, `Expr.v0`, `Expr.v1`, `Expr.v2`: pure expressions and de Bruijn variable shorthands.
- `MapKeyOrd`, `MapKeyOrd.nat`: bundled key comparators and the built-in comparator on `.nat`.
- `mapGetOverhead`, `mapSetOverhead`, `Expr.IsStatic`, `Expr.cost`, `Expr.staticWidth`: static
  cost and width annotations, loop-free fragment predicate, and map overhead formulas.
- `SortInterp`, `Ty.denote`, `Env`, `Env.get`, `OpsInterp`: semantic interpretations and typed
  environments.
- `whileEval`, `Expr.eval`, `mapLookup`, `mSetVal`: expression evaluation, bounded state-machine
  iteration, and the list operations behind `Expr.mGet` and `Expr.mSet`.
- `findCostAt`, `mapCostAt`, `foldrCostAt`, `whileCostAt`, `Expr.costAt`: dynamic cost
  annotations.

## Main results

- `whileEval_congr`, `findCostAt_congr`, `mapCostAt_congr`, `foldrCostAt_congr`,
  `whileCostAt_congr`: relational congruence for loop evaluation and specialized cost.
- `Expr.costAt_le_cost`: on loop-free expressions (`Expr.IsStatic`), `Expr.costAt` never exceeds
  `Expr.cost`.
- `Expr.costAt_pos`: every expression has a positive specialized cost annotation.
- `Expr.le_staticWidth`, `Expr.staticWidth_mono`, `Expr.staticWidth_le_add_cost`: monotonicity
  and cost upper bound for `Expr.staticWidth`.
-/

public section

namespace Cslib.Computability.CostedIR

open Cslib

/-! ## 1. Syntactic Types, Variables, and Signatures -/

/-- First-order value types over syntactic base-sort tags `B`. The map type `.map cap k v` carries
its capacity `cap` in the type, so every operation on a map uses the same capacity. -/
inductive Ty (B : Type) where
  /-- Opaque base sort indexed by `b : B`. -/
  | base (b : B)
  /-- Unit type. -/
  | unit
  /-- Boolean type. -/
  | bool
  /-- Natural number type. -/
  | nat
  /-- Optional value type. -/
  | opt (t : Ty B)
  /-- Product type. -/
  | prod (t u : Ty B)
  /-- Disjoint sum type. -/
  | sum (t u : Ty B)
  /-- Finite list type. -/
  | list (t : Ty B)
  /-- Finite map type with keys `k` and values `v`. Well-formed maps have at most `cap` entries. -/
  | map (cap : ℕ) (k v : Ty B)
  deriving DecidableEq, Repr

/-- Typed de Bruijn variables in context `Γ`. -/
inductive Var {B : Type} : List (Ty B) → Ty B → Type where
  /-- Innermost bound variable. -/
  | zero {Γ t} : Var (t :: Γ) t
  /-- Shifted variable in an extended context. -/
  | succ {Γ t u} : Var Γ t → Var (u :: Γ) t

/-- Purely syntactic signature of atomic operations over sort tags `B`.
Contains no `eval` field, so ASTs over `OpSig B` cannot depend on runtime primitive instances. -/
structure OpSig (B : Type) where
  /-- Index type of atomic operation tags. -/
  Op : Type
  /-- Domain type of each operation. -/
  dom : Op → Ty B
  /-- Codomain type of each operation. -/
  cod : Op → Ty B
  /-- Declared syntactic cost annotation of each operation. -/
  cost : Op → ℕ
  /-- Declared upper bound on how much each atomic operation can increase `Ty.Fits` bit-width.
  Defaults to `cost` so operations that do not specify a tighter width bound inherit their time
  cost; operations whose outputs fit within the input width (or grow by `O(1)` / `O(log n)`) can
  set a smaller `widthDelta` without reducing `cost`. -/
  widthDelta : Op → ℕ := cost
  /-- Width growth cannot exceed the declared time cost annotation. -/
  widthDelta_le_cost : ∀ o, widthDelta o ≤ cost o := by intro _; omega

/-! ## 2. Pure Expressions (`Expr`) and Static Annotations -/

/-- Pure expressions over `O : OpSig B` in context `Γ`.
- `.base b` is eliminated only via `Expr.op`.
- Multiplication, division, and modulus use static constant operands (`mulK`, `divK`, `modK`).
- List combinators (`take`, `appendL`, `findB`, `anyB`, `mapB`, `foldrB`) traverse the full
  runtime list, `caseList` branches on an evaluated list, and `whileB` iterates up to a runtime
  `.nat` bound with early exit on `none`.
- Map lookups (`mGet`) and updates (`mSet`) carry explicit key-equality and strict-order
  expressions `(eqE, ltE : Expr O [k, k] .bool)`, enforcing sort opacity without
  `Classical.decEq`; their capacity is the index `cap` of the map type `.map cap k v`. -/
inductive Expr {B : Type} (O : OpSig B) : List (Ty B) → Ty B → Type where
  /-- Variable reference. -/
  | var {Γ t} : Var Γ t → Expr O Γ t
  /-- Unit literal. -/
  | unit {Γ} : Expr O Γ .unit
  /-- Boolean literal. -/
  | bool {Γ} : Bool → Expr O Γ .bool
  /-- Natural number literal. -/
  | nat {Γ} : ℕ → Expr O Γ .nat
  /-- Natural number addition. -/
  | add {Γ} : Expr O Γ .nat → Expr O Γ .nat → Expr O Γ .nat
  /-- Truncating natural number subtraction. -/
  | sub {Γ} : Expr O Γ .nat → Expr O Γ .nat → Expr O Γ .nat
  /-- Multiplication by a static constant `k`. -/
  | mulK {Γ} : ℕ → Expr O Γ .nat → Expr O Γ .nat
  /-- Division by a static constant `k`. -/
  | divK {Γ} : ℕ → Expr O Γ .nat → Expr O Γ .nat
  /-- Modulo by a static constant `k`. -/
  | modK {Γ} : ℕ → Expr O Γ .nat → Expr O Γ .nat
  /-- Strict less-than comparison on naturals. -/
  | lt {Γ} : Expr O Γ .nat → Expr O Γ .nat → Expr O Γ .bool
  /-- Equality test on naturals. -/
  | eqN {Γ} : Expr O Γ .nat → Expr O Γ .nat → Expr O Γ .bool
  /-- Boolean negation. -/
  | not {Γ} : Expr O Γ .bool → Expr O Γ .bool
  /-- Boolean conjunction. -/
  | and {Γ} : Expr O Γ .bool → Expr O Γ .bool → Expr O Γ .bool
  /-- Conditional expression. -/
  | ite {Γ t} : Expr O Γ .bool → Expr O Γ t → Expr O Γ t → Expr O Γ t
  /-- Pair construction. -/
  | pair {Γ t u} : Expr O Γ t → Expr O Γ u → Expr O Γ (.prod t u)
  /-- First projection. -/
  | fst {Γ t u} : Expr O Γ (.prod t u) → Expr O Γ t
  /-- Second projection. -/
  | snd {Γ t u} : Expr O Γ (.prod t u) → Expr O Γ u
  /-- Left sum injection. -/
  | inl {Γ t u} : Expr O Γ t → Expr O Γ (.sum t u)
  /-- Right sum injection. -/
  | inr {Γ t u} : Expr O Γ u → Expr O Γ (.sum t u)
  /-- `Option.none` constructor. -/
  | none {Γ t} : Expr O Γ (.opt t)
  /-- `Option.some` constructor. -/
  | some {Γ t} : Expr O Γ t → Expr O Γ (.opt t)
  /-- Pattern match on `Option`. -/
  | caseOpt {Γ t u} : Expr O Γ (.opt t) → Expr O Γ u → Expr O (t :: Γ) u → Expr O Γ u
  /-- Pattern match on `Sum`. -/
  | caseSum {Γ t u v} : Expr O Γ (.sum t u) → Expr O (t :: Γ) v → Expr O (u :: Γ) v →
      Expr O Γ v
  /-- Pattern match on `List`: nil branch, or cons branch binding head (`v0`) and tail (`v1`).
  Both cost annotations add one for the match after evaluating the list. -/
  | caseList {Γ t u} : Expr O Γ (.list t) → Expr O Γ u → Expr O (t :: .list t :: Γ) u →
      Expr O Γ u
  /-- Local pure `let`-binding. -/
  | letE {Γ t u} : Expr O Γ t → Expr O (t :: Γ) u → Expr O Γ u
  /-- Application of an atomic operation from `O`. -/
  | op {Γ} (o : O.Op) : Expr O Γ (O.dom o) → Expr O Γ (O.cod o)
  /-- Empty list literal. -/
  | nil {Γ t} : Expr O Γ (.list t)
  /-- List cons. -/
  | cons {Γ t} : Expr O Γ t → Expr O Γ (.list t) → Expr O Γ (.list t)
  /-- List length. -/
  | len {Γ t} : Expr O Γ (.list t) → Expr O Γ .nat
  /-- Prefix `l.take n`. -/
  | take {Γ t} : Expr O Γ .nat → Expr O Γ (.list t) → Expr O Γ (.list t)
  /-- List append `a ++ b`. -/
  | appendL {Γ t} : Expr O Γ (.list t) → Expr O Γ (.list t) → Expr O Γ (.list t)
  /-- Pure `find?` over a list. -/
  | findB {Γ t} : Expr O Γ (.list t) → Expr O (t :: Γ) .bool → Expr O Γ (.opt t)
  /-- Pure `any` over a list. -/
  | anyB {Γ t} : Expr O Γ (.list t) → Expr O (t :: Γ) .bool → Expr O Γ .bool
  /-- Pure `map` over a list. -/
  | mapB {Γ t u} : Expr O Γ (.list t) → Expr O (t :: Γ) u → Expr O Γ (.list u)
  /-- Pure `foldr` over a list. -/
  | foldrB {Γ t u} : Expr O Γ (.list t) → Expr O Γ u → Expr O (t :: u :: Γ) u →
      Expr O Γ u
  /-- Runtime-bounded state-machine iteration: evaluates `bound` to `k` and `init` to `s₀`, then
  iterates `step` at most `k` times, returning the current state early on `none` or continuing
  with `s'` on `some s'`. -/
  | whileB {Γ s} : Expr O Γ .nat → Expr O Γ s → Expr O (s :: Γ) (.opt s) → Expr O Γ s
  /-- Empty map literal. -/
  | mEmpty {Γ cap k v} : Expr O Γ (.map cap k v)
  /-- Map lookup with explicit comparators `(eqE, ltE)`; the capacity comes from the type. -/
  | mGet {Γ cap k v} (eqE ltE : Expr O [k, k] .bool) :
      Expr O Γ (.map cap k v) → Expr O Γ k → Expr O Γ (.opt v)
  /-- Map insert or update with explicit comparators `(eqE, ltE)`; the capacity comes from the
  type. -/
  | mSet {Γ cap k v} (eqE ltE : Expr O [k, k] .bool) :
      Expr O Γ (.map cap k v) → Expr O Γ k → Expr O Γ v → Expr O Γ (.map cap k v)

section ExprHelpers

variable {B : Type} {O : OpSig B}

/-- De Bruijn variable `0` (innermost binder). -/
@[expose] def Expr.v0 {Γ t} : Expr O (t :: Γ) t := .var .zero

/-- De Bruijn variable `1`. -/
@[expose] def Expr.v1 {Γ t a} : Expr O (a :: t :: Γ) t := .var (.succ .zero)

/-- De Bruijn variable `2`. -/
@[expose] def Expr.v2 {Γ t a b} : Expr O (a :: b :: t :: Γ) t :=
  .var (.succ (.succ .zero))

/-- Reusable bundle of equality and strict-order expressions on the key type `k` of a map type
`.map cap k v`. -/
structure MapKeyOrd (O : OpSig B) (k : Ty B) where
  /-- Syntactic key-equality test in context `[k, k]`. -/
  eqE : Expr O [k, k] .bool
  /-- Syntactic strict key-order test in context `[k, k]`. -/
  ltE : Expr O [k, k] .bool

/-- Built-in key comparator on `.nat`. -/
@[expose] def MapKeyOrd.nat (O : OpSig B) : MapKeyOrd O .nat where
  eqE := .eqN .v0 .v1
  ltE := .lt .v0 .v1

end ExprHelpers

/-- Declared cost-annotation overhead of a map lookup at capacity `cap` (budgeted for a balanced
search tree whose height is at most twice the bit length of `cap`). -/
@[expose] def mapGetOverhead (cap eqCost ltCost : ℕ) : ℕ :=
  (2 * RAM.bitLength cap + 1) * (eqCost + ltCost + 4) + 1

/-- Declared cost-annotation overhead of a map update at capacity `cap` (budgeted for
path-copying insertion and rebalancing). -/
@[expose] def mapSetOverhead (cap eqCost ltCost : ℕ) : ℕ :=
  2 * (2 * RAM.bitLength cap + 1) * (eqCost + ltCost + 8) + 1

/-- `mapGetOverhead` dominates the sum of the two comparator costs. -/
theorem add_le_mapGetOverhead (cap eqCost ltCost : ℕ) :
    eqCost + ltCost ≤ mapGetOverhead cap eqCost ltCost := by
  have hmul : 1 * (eqCost + ltCost + 4) ≤
      (2 * RAM.bitLength cap + 1) * (eqCost + ltCost + 4) :=
    Nat.mul_le_mul_right _ (by omega)
  simp only [mapGetOverhead]
  omega

/-- `mapSetOverhead` dominates `RAM.bitLength cap + (eqCost + ltCost)`. -/
theorem bitLength_add_le_mapSetOverhead (cap eqCost ltCost : ℕ) :
    RAM.bitLength cap + (eqCost + ltCost) ≤ mapSetOverhead cap eqCost ltCost := by
  have h1 : (2 * RAM.bitLength cap + 1) * 1 ≤
      (2 * RAM.bitLength cap + 1) * (eqCost + ltCost + 8) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : 1 * (eqCost + ltCost + 8) ≤
      (2 * RAM.bitLength cap + 1) * (eqCost + ltCost + 8) :=
    Nat.mul_le_mul_right _ (by omega)
  simp only [mapSetOverhead, Nat.mul_assoc]
  omega

/-- Whether an expression and its embedded map comparators belong to the static-cost fragment
(without `take`, `appendL`, `findB`, `anyB`, `mapB`, `foldrB`, or `whileB`). For these expressions,
`Expr.costAt OI ρ ≤ e.cost` holds for every environment `ρ` (`Expr.costAt_le_cost`). -/
@[expose] def Expr.IsStatic {B : Type} {O : OpSig B} :
    {Γ : List (Ty B)} → {t : Ty B} → Expr O Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none
  | _, _, .nil | _, _, .mEmpty => True
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a
  | _, _, .len a => a.IsStatic
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b =>
      a.IsStatic ∧ b.IsStatic
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .caseList a b c =>
      a.IsStatic ∧ b.IsStatic ∧ c.IsStatic
  | _, _, .mGet eqE ltE m key => eqE.IsStatic ∧ ltE.IsStatic ∧ m.IsStatic ∧ key.IsStatic
  | _, _, .mSet eqE ltE m key val =>
      eqE.IsStatic ∧ ltE.IsStatic ∧ m.IsStatic ∧ key.IsStatic ∧ val.IsStatic
  | _, _, .take _ _ | _, _, .appendL _ _ | _, _, .findB _ _ | _, _, .anyB _ _
  | _, _, .mapB _ _ | _, _, .foldrB _ _ _ | _, _, .whileB _ _ _ => False

/-- Declared static cost annotation of an expression. On loop-free expressions (`Expr.IsStatic`),
this is a constant upper bound on `Expr.costAt` (`Expr.costAt_le_cost`); for expressions with
runtime loops or unclamped list traversals, use `Expr.costAt`. Every node adds at least one unit
to the cost of its subexpressions. This is a declared annotation, not a running-time bound. -/
@[expose] def Expr.cost {B : Type} {O : OpSig B} : {Γ : List (Ty B)} → {t : Ty B} → Expr O Γ t → ℕ
  | _, _, .var _ => 1
  | _, _, .unit => 1
  | _, _, .bool _ => 1
  | _, _, .nat n => RAM.bitLength n
  | _, _, .add a b => a.cost + b.cost + 1
  | _, _, .sub a b => a.cost + b.cost + 1
  | _, _, .mulK k a => a.cost + RAM.bitLength k
  | _, _, .divK k a => a.cost + RAM.bitLength k
  | _, _, .modK k a => a.cost + RAM.bitLength k
  | _, _, .lt a b => a.cost + b.cost + 1
  | _, _, .eqN a b => a.cost + b.cost + 1
  | _, _, .not a => a.cost + 1
  | _, _, .and a b => a.cost + b.cost + 1
  | _, _, .ite c a b => c.cost + max a.cost b.cost + 1
  | _, _, .pair a b => a.cost + b.cost + 1
  | _, _, .fst a => a.cost + 1
  | _, _, .snd a => a.cost + 1
  | _, _, .inl a => a.cost + 1
  | _, _, .inr a => a.cost + 1
  | _, _, .none => 1
  | _, _, .some a => a.cost + 1
  | _, _, .caseOpt e n s => e.cost + max n.cost s.cost + 1
  | _, _, .caseSum e l r => e.cost + max l.cost r.cost + 1
  | _, _, .caseList e n c => e.cost + max n.cost c.cost + 1
  | _, _, .letE e b => e.cost + b.cost + 1
  | _, _, .op o a => a.cost + O.cost o + 1
  | _, _, .nil => 1
  | _, _, .cons x l => x.cost + l.cost + 1
  | _, _, .len l => l.cost + 1
  | _, _, .take n l => n.cost + l.cost + 1
  | _, _, .appendL a b => a.cost + b.cost + 1
  | _, _, .findB l p => l.cost + p.cost + 1
  | _, _, .anyB l p => l.cost + p.cost + 1
  | _, _, .mapB l f => l.cost + f.cost + 1
  | _, _, .foldrB l z f => l.cost + z.cost + f.cost + 1
  | _, _, .whileB b init step => b.cost + init.cost + step.cost + 1
  | _, _, .mEmpty => 1
  | _, _, .mGet (cap := cap) eqE ltE m key =>
      m.cost + key.cost + mapGetOverhead cap eqE.cost ltE.cost
  | _, _, .mSet (cap := cap) eqE ltE m key val =>
      m.cost + key.cost + val.cost + mapSetOverhead cap eqE.cost ltE.cost

/-- Static width annotation from starting environment width `W`. On static expressions
(`Expr.IsStatic`), this upper-bounds `Expr.widthAt` (`Expr.widthAt_le_staticWidth`), tracking width
growth via `O.widthDelta` so operations and key comparators with `widthDelta = 0` and literals
fitting in `W` add zero width growth across arbitrary loops. On non-static expressions (`take`,
`appendL`, `findB`, `anyB`, `mapB`, `foldrB`, `whileB`) it returns the syntactic annotation
`W + e.cost` rather than a bound on dynamic `Expr.widthAt`. -/
@[expose] def Expr.staticWidth {B : Type} {O : OpSig B} :
    {Γ : List (Ty B)} → {t : Ty B} → ℕ → Expr O Γ t → ℕ
  | _, _, W, .var _ | _, _, W, .unit | _, _, W, .bool _ | _, _, W, .none => W
  | _, _, W, .nil | _, _, W, .mEmpty => max W 1
  | _, _, W, .nat n => max W (RAM.bitLength n)
  | _, _, W, .add a b => max (a.staticWidth W) (b.staticWidth W) + 1
  | _, _, W, .sub a b | _, _, W, .lt a b | _, _, W, .eqN a b | _, _, W, .and a b
  | _, _, W, .pair a b => max (a.staticWidth W) (b.staticWidth W)
  | _, _, W, .mulK k a => a.staticWidth W + RAM.bitLength k
  | _, _, W, .divK k a | _, _, W, .modK k a => max (a.staticWidth W) (RAM.bitLength k)
  | _, _, W, .not a | _, _, W, .fst a | _, _, W, .snd a | _, _, W, .inl a
  | _, _, W, .inr a | _, _, W, .some a | _, _, W, .len a => a.staticWidth W
  | _, _, W, .ite c a b => max (c.staticWidth W) (max (a.staticWidth W) (b.staticWidth W))
  | _, _, W, .caseOpt e n s =>
      let W₁ := e.staticWidth W
      max (n.staticWidth W₁) (s.staticWidth W₁)
  | _, _, W, .caseSum e l r =>
      let W₁ := e.staticWidth W
      max (l.staticWidth W₁) (r.staticWidth W₁)
  | _, _, W, .caseList e n c =>
      let W₁ := e.staticWidth W
      max (n.staticWidth W₁) (c.staticWidth W₁)
  | _, _, W, .letE e b => b.staticWidth (e.staticWidth W)
  | _, _, W, .op o a => a.staticWidth W + O.widthDelta o
  | _, _, W, .cons x l => max (x.staticWidth W) (l.staticWidth W) + 1
  | _, _, W, .mGet eqE ltE m key =>
      let W₀ := max (m.staticWidth W) (key.staticWidth W)
      max (eqE.staticWidth W₀) (ltE.staticWidth W₀)
  | _, _, W, .mSet (cap := cap) eqE ltE m key val =>
      let W₁ := max (max (m.staticWidth W) (key.staticWidth W)) (val.staticWidth W)
      max (max (eqE.staticWidth W₁) (ltE.staticWidth W₁)) (RAM.bitLength cap)
  | _, _, W, e@(.take _ _) | _, _, W, e@(.appendL _ _) | _, _, W, e@(.findB _ _)
  | _, _, W, e@(.anyB _ _) | _, _, W, e@(.mapB _ _) | _, _, W, e@(.foldrB _ _ _)
  | _, _, W, e@(.whileB _ _ _) => W + e.cost

/-- `Expr.staticWidth` never drops below the starting width `W`. -/
theorem Expr.le_staticWidth {B : Type} {O : OpSig B} {Γ : List (Ty B)} {t : Ty B}
    (e : Expr O Γ t) (W : ℕ) : W ≤ e.staticWidth W := by
  induction e generalizing W with
    simp only [Expr.staticWidth]
  | var | unit | bool | none => exact le_rfl
  | nil | mEmpty | nat => exact le_max_left ..
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih => exact ih W
  | divK _ _ ih | modK _ _ ih | ite _ _ _ ih _ _ => exact (ih W).trans (le_max_left ..)
  | mulK _ _ ih | op _ _ ih => exact (ih W).trans (Nat.le_add_right ..)
  | sub _ _ iha _ | lt _ _ iha _ | eqN _ _ iha _ | and _ _ iha _ | pair _ _ iha _ =>
      exact (iha W).trans (le_max_left ..)
  | add _ _ iha _ | cons _ _ iha _ =>
      exact ((iha W).trans (le_max_left ..)).trans (Nat.le_succ _)
  | letE _ _ ihe ihb => exact (ihe W).trans (ihb _)
  | caseOpt _ _ _ ihe ihn _ | caseSum _ _ _ ihe ihn _ | caseList _ _ _ ihe ihn _ =>
      exact ((ihe W).trans (ihn _)).trans (le_max_left ..)
  | mGet _ _ _ _ iheq _ ihm _ =>
      exact ((ihm W).trans (le_max_left ..)).trans ((iheq _).trans (le_max_left ..))
  | mSet _ _ _ _ _ iheq _ ihm _ _ =>
      exact (((ihm W).trans (le_max_left ..)).trans (le_max_left ..)).trans
        (((iheq _).trans (le_max_left ..)).trans (le_max_left ..))
  | take | appendL | findB | anyB | mapB | foldrB | whileB => exact Nat.le_add_right ..

/-- `Expr.staticWidth` is monotone in the starting width `W`. -/
theorem Expr.staticWidth_mono {B : Type} {O : OpSig B} {Γ : List (Ty B)} {t : Ty B}
    (e : Expr O Γ t) {W₁ W₂ : ℕ} (h : W₁ ≤ W₂) : e.staticWidth W₁ ≤ e.staticWidth W₂ := by
  induction e generalizing W₁ W₂ with
    simp only [Expr.staticWidth]
  | var | unit | bool | none => exact h
  | nil | mEmpty | nat => exact max_le_max_right _ h
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih => exact ih h
  | divK _ _ ih | modK _ _ ih => exact max_le_max_right _ (ih h)
  | mulK _ _ ih | op _ _ ih => exact Nat.add_le_add_right (ih h) _
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb | pair _ _ iha ihb =>
      exact max_le_max (iha h) (ihb h)
  | add _ _ iha ihb | cons _ _ iha ihb => exact Nat.add_le_add_right (max_le_max (iha h) (ihb h)) 1
  | ite _ _ _ ihc iha ihb => exact max_le_max (ihc h) (max_le_max (iha h) (ihb h))
  | letE _ _ ihe ihb => exact ihb (ihe h)
  | caseOpt _ _ _ ihe ihn ihs | caseSum _ _ _ ihe ihn ihs | caseList _ _ _ ihe ihn ihs =>
      exact max_le_max (ihn (ihe h)) (ihs (ihe h))
  | mGet _ _ _ _ iheq ihlt ihm ihk =>
      have h0 := max_le_max (ihm h) (ihk h)
      exact max_le_max (iheq h0) (ihlt h0)
  | mSet _ _ _ _ _ iheq ihlt ihm ihk ihv =>
      have h1 := max_le_max (max_le_max (ihm h) (ihk h)) (ihv h)
      exact max_le_max_right _ (max_le_max (iheq h1) (ihlt h1))
  | take | appendL | findB | anyB | mapB | foldrB | whileB => exact Nat.add_le_add_right h _

/-- `Expr.staticWidth W` never exceeds `W + e.cost`. -/
theorem Expr.staticWidth_le_add_cost {B : Type} {O : OpSig B} {Γ : List (Ty B)} {t : Ty B}
    (e : Expr O Γ t) (W : ℕ) : e.staticWidth W ≤ W + e.cost := by
  induction e generalizing W with
    simp only [Expr.staticWidth, Expr.cost]
  | var | unit | bool | none | nil | mEmpty | nat => omega
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | len _ ih =>
      exact (ih W).trans (Nat.le_succ _)
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih =>
      have := ih W
      omega
  | op o _ ih =>
      have := ih W
      have := O.widthDelta_le_cost o
      omega
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb =>
      have := iha W
      have := ihb W
      omega
  | ite _ _ _ ihc iha ihb =>
      have := ihc W
      have := iha W
      have := ihb W
      omega
  | letE e _ ihe ihb =>
      have := ihe W
      have := ihb (e.staticWidth W)
      omega
  | caseOpt e _ _ ihe ihn ihs | caseSum e _ _ ihe ihn ihs | caseList e _ _ ihe ihn ihs =>
      have := ihe W
      have := ihn (e.staticWidth W)
      have := ihs (e.staticWidth W)
      omega
  | mGet eqE ltE m key iheq ihlt ihm ihk =>
      refine le_trans ?_ (Nat.add_le_add_left (Nat.add_le_add_left
        (add_le_mapGetOverhead _ eqE.cost ltE.cost) _) _)
      have := ihm W
      have := ihk W
      have := iheq (max (m.staticWidth W) (key.staticWidth W))
      have := ihlt (max (m.staticWidth W) (key.staticWidth W))
      omega
  | mSet eqE ltE m key val iheq ihlt ihm ihk ihv =>
      refine le_trans ?_ (Nat.add_le_add_left (Nat.add_le_add_left
        (bitLength_add_le_mapSetOverhead _ eqE.cost ltE.cost) _) _)
      have := ihm W
      have := ihk W
      have := ihv W
      have := iheq (max (max (m.staticWidth W) (key.staticWidth W)) (val.staticWidth W))
      have := ihlt (max (max (m.staticWidth W) (key.staticWidth W)) (val.staticWidth W))
      omega
  | take | appendL | findB | anyB | mapB | foldrB | whileB => exact le_rfl

/-! ## 3. Semantic Interpretations, Environments, and Evaluation -/

/-- Semantic interpretation of base-sort tags `B`: carrier types `den`, a bit-width measure
`words` used by `Ty.Fits`, and an optional arena allocation footprint `heapWords` (in machine
words, defaulting to `0` for immediate word-encoded base sorts). -/
structure SortInterp (B : Type) where
  /-- Carrier type for each base sort tag. -/
  den : B → Type
  /-- Bit-width measure on each base sort carrier (used by `Ty.Fits`). -/
  words : (b : B) → den b → ℕ
  /-- Arena heap-word footprint needed to materialize each base value in an append-only Word-RAM
  arena (defaults to `0` for immediate single-word sorts). -/
  heapWords : (b : B) → den b → ℕ := fun _ _ => 0

/-- Denotation of a first-order type `t : Ty B` under `S : SortInterp B`. A map type
`.map cap k v` denotes association lists `List (k.denote S × v.denote S)`. The capacity does not
change the carrier; it takes effect in `Expr.eval`, where a lookup reads at most `cap` entries
and an update returns at most `cap` entries. -/
@[expose, reducible] def Ty.denote {B : Type} (S : SortInterp B) : Ty B → Type
  | .base b => S.den b
  | .unit => Unit
  | .bool => Bool
  | .nat => ℕ
  | .opt t => Option (t.denote S)
  | .prod t u => t.denote S × u.denote S
  | .sum t u => t.denote S ⊕ u.denote S
  | .list t => List (t.denote S)
  | .map _ k v => List (k.denote S × v.denote S)

/-- Typed evaluation environment under `S : SortInterp B`. -/
inductive Env {B : Type} (S : SortInterp B) : List (Ty B) → Type where
  /-- Empty environment. -/
  | nil : Env S []
  /-- Extended environment binding the head variable. -/
  | cons {Γ t} : t.denote S → Env S Γ → Env S (t :: Γ)

/-- Variable lookup in a typed environment. -/
@[expose] def Env.get {B : Type} {S : SortInterp B} :
    {Γ : List (Ty B)} → {t : Ty B} → Env S Γ → Var Γ t → t.denote S
  | _, _, .cons x _, .zero => x
  | _, _, .cons _ ρ, .succ v => ρ.get v

/-- Semantic interpretation of `O : OpSig B` over `S : SortInterp B`. -/
structure OpsInterp {B : Type} (S : SortInterp B) (O : OpSig B) where
  /-- Pure evaluator for each atomic operation tag. -/
  eval : (o : O.Op) → (O.dom o).denote S → (O.cod o).denote S

/-- Bounded state-machine iteration: runs `step` at most `n` times starting from `s`, returning the
current state early on `none` or continuing with `s'` on `some s'`. -/
@[expose] def whileEval {α : Type} (step : α → Option α) : ℕ → α → α
  | 0, s => s
  | n + 1, s => match step s with
    | Option.none => s
    | Option.some s' => whileEval step n s'

/-- While evaluation respects a relation on states when related states yield matching
stop decisions and related successor states. -/
theorem whileEval_congr {α : Type} {R : α → α → Prop} {s₁ s₂ : α → Option α}
    (hstep : ∀ a b, R a b →
      (s₁ a = none ∧ s₂ b = none) ∨
        ∃ a' b', s₁ a = some a' ∧ s₂ b = some b' ∧ R a' b') :
    ∀ n {a b}, R a b → R (whileEval s₁ n a) (whileEval s₂ n b)
  | 0, _, _, hab => hab
  | n + 1, a, b, hab => by
    simp only [whileEval]
    rcases hstep a b hab with ⟨h₁, h₂⟩ | ⟨a', b', h₁, h₂, hab'⟩
    · rw [h₁, h₂]; exact hab
    · rw [h₁, h₂]; exact whileEval_congr hstep n hab'

/-- Pure expression evaluator given `OI : OpsInterp S O`. Maps are association lists clamped to
the capacity `cap` of their type. The `.mGet` and `.mSet` arms are the bodies of `mapLookup` and
`mSetVal` written out: those two functions evaluate the comparator with `Expr.eval`, so they can
only be defined after it. `Expr.eval_mGet` and `Expr.eval_mSet` state the two identities. -/
@[expose] def Expr.eval {B : Type} {S : SortInterp B} {O : OpSig B} (OI : OpsInterp S O) :
    {Γ : List (Ty B)} → {t : Ty B} → Expr O Γ t → Env S Γ → t.denote S
  | _, _, .var v, ρ => ρ.get v
  | _, _, .unit, _ => ()
  | _, _, .bool b, _ => b
  | _, _, .nat n, _ => n
  | _, _, .add a b, ρ => a.eval OI ρ + b.eval OI ρ
  | _, _, .sub a b, ρ => a.eval OI ρ - b.eval OI ρ
  | _, _, .mulK k a, ρ => k * a.eval OI ρ
  | _, _, .divK k a, ρ => a.eval OI ρ / k
  | _, _, .modK k a, ρ => a.eval OI ρ % k
  | _, _, .lt a b, ρ => decide (a.eval OI ρ < b.eval OI ρ)
  | _, _, .eqN a b, ρ => decide (a.eval OI ρ = b.eval OI ρ)
  | _, _, .not a, ρ => !(a.eval OI ρ)
  | _, _, .and a b, ρ => a.eval OI ρ && b.eval OI ρ
  | _, _, .ite c a b, ρ => if c.eval OI ρ then a.eval OI ρ else b.eval OI ρ
  | _, _, .pair a b, ρ => (a.eval OI ρ, b.eval OI ρ)
  | _, _, .fst a, ρ => (a.eval OI ρ).1
  | _, _, .snd a, ρ => (a.eval OI ρ).2
  | _, _, .inl a, ρ => Sum.inl (a.eval OI ρ)
  | _, _, .inr a, ρ => Sum.inr (a.eval OI ρ)
  | _, _, .none, _ => Option.none
  | _, _, .some a, ρ => Option.some (a.eval OI ρ)
  | _, _, .caseOpt e n s, ρ => match e.eval OI ρ with
    | Option.none => n.eval OI ρ
    | Option.some x => s.eval OI (.cons x ρ)
  | _, _, .caseSum e l r, ρ => match e.eval OI ρ with
    | Sum.inl x => l.eval OI (.cons x ρ)
    | Sum.inr y => r.eval OI (.cons y ρ)
  | _, _, .caseList e n c, ρ => match e.eval OI ρ with
    | [] => n.eval OI ρ
    | x :: tl => c.eval OI (.cons x (.cons tl ρ))
  | _, _, .letE e b, ρ => b.eval OI (.cons (e.eval OI ρ) ρ)
  | _, _, .op o a, ρ => OI.eval o (a.eval OI ρ)
  | _, _, .nil, _ => []
  | _, _, .cons x l, ρ => x.eval OI ρ :: l.eval OI ρ
  | _, _, .len l, ρ => (l.eval OI ρ).length
  | _, _, .take n l, ρ => (l.eval OI ρ).take (n.eval OI ρ)
  | _, _, .appendL a b, ρ => a.eval OI ρ ++ b.eval OI ρ
  | _, _, .findB l p, ρ => (l.eval OI ρ).find? fun x => p.eval OI (.cons x ρ)
  | _, _, .anyB l p, ρ => (l.eval OI ρ).any fun x => p.eval OI (.cons x ρ)
  | _, _, .mapB l f, ρ => (l.eval OI ρ).map fun x => f.eval OI (.cons x ρ)
  | _, _, .foldrB l z f, ρ =>
    (l.eval OI ρ).foldr (fun x acc => f.eval OI (.cons x (.cons acc ρ))) (z.eval OI ρ)
  | _, _, .whileB b init step, ρ =>
    whileEval (fun s => step.eval OI (.cons s ρ)) (b.eval OI ρ) (init.eval OI ρ)
  | _, _, .mEmpty, _ => []
  | _, _, .mGet (cap := cap) eqE _ m key, ρ =>
    (((m.eval OI ρ).take cap).find? fun entry =>
      eqE.eval OI (.cons entry.1 (.cons (key.eval OI ρ) .nil))).map Prod.snd
  | _, _, .mSet (cap := cap) eqE _ m key val, ρ =>
    let l' := (m.eval OI ρ).take cap
    let filtered := l'.filter fun entry =>
      !(eqE.eval OI (.cons entry.1 (.cons (key.eval OI ρ) .nil)))
    if filtered.length < l'.length then (key.eval OI ρ, val.eval OI ρ) :: filtered
    else if l'.length < cap then (key.eval OI ρ, val.eval OI ρ) :: l'
    else l'

section MapOperations

variable {B : Type} {S : SortInterp B} {O : OpSig B} {k v : Ty B}

/-- Lookup in an association list: the value of the first entry whose key the equality test
`eqE` matches with `key`. -/
@[expose] def mapLookup (OI : OpsInterp S O) (eqE : Expr O [k, k] .bool)
    (l : List (k.denote S × v.denote S)) (key : k.denote S) : Option (v.denote S) :=
  (l.find? fun entry => eqE.eval OI (.cons entry.1 (.cons key .nil))).map Prod.snd

/-- Update of an association list at capacity `cap`. The list is first clamped to its first `cap`
entries. If an entry matches `key`, all matching entries are removed and `(key, val)` is put at
the front, so the updated key moves to the front. If no entry matches, `(key, val)` is put at the
front when fewer than `cap` entries are present, and the clamped list is returned unchanged
otherwise. -/
@[expose] def mSetVal (OI : OpsInterp S O) (cap : ℕ) (eqE : Expr O [k, k] .bool)
    (l : List (k.denote S × v.denote S)) (key : k.denote S) (val : v.denote S) :
    List (k.denote S × v.denote S) :=
  let l' := l.take cap
  let filtered := l'.filter fun entry => !(eqE.eval OI (.cons entry.1 (.cons key .nil)))
  if filtered.length < l'.length then (key, val) :: filtered
  else if l'.length < cap then (key, val) :: l'
  else l'

/-- A map lookup evaluates to `mapLookup` on the map clamped to the capacity of its type. -/
@[simp] theorem Expr.eval_mGet (OI : OpsInterp S O) {Γ : List (Ty B)} {cap : ℕ}
    (eqE ltE : Expr O [k, k] .bool) (m : Expr O Γ (.map cap k v)) (key : Expr O Γ k)
    (ρ : Env S Γ) :
    (Expr.mGet eqE ltE m key).eval OI ρ =
      mapLookup OI eqE ((m.eval OI ρ).take cap) (key.eval OI ρ) := rfl

/-- A map update evaluates to `mSetVal` at the capacity of the map type. -/
@[simp] theorem Expr.eval_mSet (OI : OpsInterp S O) {Γ : List (Ty B)} {cap : ℕ}
    (eqE ltE : Expr O [k, k] .bool) (m : Expr O Γ (.map cap k v)) (key : Expr O Γ k)
    (val : Expr O Γ v) (ρ : Env S Γ) :
    (Expr.mSet eqE ltE m key val).eval OI ρ =
      mSetVal OI cap eqE (m.eval OI ρ) (key.eval OI ρ) (val.eval OI ρ) := rfl

end MapOperations

/-! ## 4. Dynamic Input-Specialized Cost Annotation (`Expr.costAt`) -/

/-- Dynamic cost of an early-stopping list scan (`findB` / `anyB`): charges `pCost x + 1` per
inspected element and stops at the first element where `pVal x = true`. -/
@[expose] def findCostAt {α : Type} (pVal : α → Bool) (pCost : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => pCost x + 1 + if pVal x then 0 else findCostAt pVal pCost xs

/-- Dynamic cost of mapping a body over a list (`mapB`): sums `fCost x + 1` over all elements. -/
@[expose] def mapCostAt {α : Type} (fCost : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => fCost x + 1 + mapCostAt fCost xs

/-- Dynamic cost of a right fold (`foldrB`): sums `fCost x acc + 1` along the right-to-left
accumulator trace starting from `z`. -/
@[expose] def foldrCostAt {α β : Type} (fVal : α → β → β) (fCost : α → β → ℕ) (z : β) :
    List α → ℕ
  | [] => 0
  | x :: xs => foldrCostAt fVal fCost z xs + fCost x (xs.foldr fVal z) + 1

/-- Dynamic cost of `whileEval`: charges `stepCost s + 1` per executed iteration and stops early
when `stepVal s = none`. -/
@[expose] def whileCostAt {α : Type} (stepVal : α → Option α) (stepCost : α → ℕ) : ℕ → α → ℕ
  | 0, _ => 0
  | n + 1, s =>
      stepCost s + 1 + match stepVal s with
        | Option.none => 0
        | Option.some s' => whileCostAt stepVal stepCost n s'

/-- Related lists have the same scan cost when predicates and charges agree on related entries. -/
theorem findCostAt_congr {α : Type} {R : α → α → Prop}
    {p₁ p₂ : α → Bool} {c₁ c₂ : α → ℕ} :
    ∀ {xs ys : List α}, List.Forall₂ R xs ys →
      (∀ a b, R a b → p₁ a = p₂ b) → (∀ a b, R a b → c₁ a = c₂ b) →
      findCostAt p₁ c₁ xs = findCostAt p₂ c₂ ys
  | [], [], .nil, _, _ => rfl
  | x :: _, y :: _, .cons hxy htl, hp, hc => by
    simp only [findCostAt, hp x y hxy, hc x y hxy]
    split
    · rfl
    · rw [findCostAt_congr htl hp hc]

/-- Related lists have the same map cost when charges agree on related entries. -/
theorem mapCostAt_congr {α : Type} {R : α → α → Prop} {c₁ c₂ : α → ℕ} :
    ∀ {xs ys : List α}, List.Forall₂ R xs ys → (∀ a b, R a b → c₁ a = c₂ b) →
      mapCostAt c₁ xs = mapCostAt c₂ ys
  | [], [], .nil, _ => rfl
  | x :: _, y :: _, .cons hxy htl, hc => by
    simp only [mapCostAt, hc x y hxy, mapCostAt_congr htl hc]

/-- Related right folds have equal cost when the step preserves the accumulator relation and
charges agree on related entries and accumulators. -/
theorem foldrCostAt_congr {α β : Type} {R : α → α → Prop} {Q : β → β → Prop}
    {f₁ f₂ : α → β → β} {c₁ c₂ : α → β → ℕ} {z₁ z₂ : β} :
    ∀ {xs ys : List α}, List.Forall₂ R xs ys → Q z₁ z₂ →
      (∀ a b c d, R a b → Q c d → Q (f₁ a c) (f₂ b d)) →
      (∀ a b c d, R a b → Q c d → c₁ a c = c₂ b d) →
      foldrCostAt f₁ c₁ z₁ xs = foldrCostAt f₂ c₂ z₂ ys
  | [], [], .nil, _, _, _ => rfl
  | x :: _, y :: _, .cons hxy htl, hz, hf, hc => by
    have hq := List.rel_foldr (R := R) (P := Q) (fun {a b} hr {c d} hs => hf a b c d hr hs) hz htl
    simp only [foldrCostAt, foldrCostAt_congr htl hz hf hc, hc x y _ _ hxy hq]

/-- Related while executions have equal cost when their stop decisions and per-step charges
agree and their successors stay related. -/
theorem whileCostAt_congr {α : Type} {R : α → α → Prop}
    {s₁ s₂ : α → Option α} {c₁ c₂ : α → ℕ}
    (hstep : ∀ a b, R a b →
      (s₁ a = none ∧ s₂ b = none) ∨
        ∃ a' b', s₁ a = some a' ∧ s₂ b = some b' ∧ R a' b')
    (hc : ∀ a b, R a b → c₁ a = c₂ b) :
    ∀ n {a b}, R a b → whileCostAt s₁ c₁ n a = whileCostAt s₂ c₂ n b
  | 0, _, _, _ => rfl
  | n + 1, a, b, hab => by
    simp only [whileCostAt, hc a b hab]
    rcases hstep a b hab with ⟨h₁, h₂⟩ | ⟨a', b', h₁, h₂, hab'⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂]; dsimp only
      rw [whileCostAt_congr hstep hc n hab']

/-- Input-specialized cost annotation of `e` at `ρ`. It follows the selected branch, evaluates
`let`-bound values, and adds the charges of visited elements and iterations in list combinators
and `whileB`. Map nodes use `mapGetOverhead` and `mapSetOverhead` with the comparators' static
annotations. The map budgets describe a balanced-tree backend, whose implementation must
certify its own execution within the budget. -/
@[expose] def Expr.costAt {B : Type} {S : SortInterp B} {O : OpSig B} (OI : OpsInterp S O) :
    {Γ : List (Ty B)} → {t : Ty B} → Expr O Γ t → Env S Γ → ℕ
  | _, _, .var _, _ => 1
  | _, _, .unit, _ => 1
  | _, _, .bool _, _ => 1
  | _, _, .nat n, _ => RAM.bitLength n
  | _, _, .add a b, ρ => a.costAt OI ρ + b.costAt OI ρ + 1
  | _, _, .sub a b, ρ => a.costAt OI ρ + b.costAt OI ρ + 1
  | _, _, .mulK k a, ρ => a.costAt OI ρ + RAM.bitLength k
  | _, _, .divK k a, ρ => a.costAt OI ρ + RAM.bitLength k
  | _, _, .modK k a, ρ => a.costAt OI ρ + RAM.bitLength k
  | _, _, .lt a b, ρ => a.costAt OI ρ + b.costAt OI ρ + 1
  | _, _, .eqN a b, ρ => a.costAt OI ρ + b.costAt OI ρ + 1
  | _, _, .not a, ρ => a.costAt OI ρ + 1
  | _, _, .and a b, ρ => a.costAt OI ρ + b.costAt OI ρ + 1
  | _, _, .ite c a b, ρ =>
      c.costAt OI ρ + (if c.eval OI ρ then a.costAt OI ρ else b.costAt OI ρ) + 1
  | _, _, .pair a b, ρ => a.costAt OI ρ + b.costAt OI ρ + 1
  | _, _, .fst a, ρ => a.costAt OI ρ + 1
  | _, _, .snd a, ρ => a.costAt OI ρ + 1
  | _, _, .inl a, ρ => a.costAt OI ρ + 1
  | _, _, .inr a, ρ => a.costAt OI ρ + 1
  | _, _, .none, _ => 1
  | _, _, .some a, ρ => a.costAt OI ρ + 1
  | _, _, .caseOpt e n s, ρ =>
      e.costAt OI ρ + (match e.eval OI ρ with
        | Option.none => n.costAt OI ρ
        | Option.some x => s.costAt OI (.cons x ρ)) + 1
  | _, _, .caseSum e l r, ρ =>
      e.costAt OI ρ + (match e.eval OI ρ with
        | Sum.inl x => l.costAt OI (.cons x ρ)
        | Sum.inr y => r.costAt OI (.cons y ρ)) + 1
  | _, _, .caseList e n c, ρ =>
      e.costAt OI ρ + (match e.eval OI ρ with
        | [] => n.costAt OI ρ
        | x :: tl => c.costAt OI (.cons x (.cons tl ρ))) + 1
  | _, _, .letE e b, ρ => e.costAt OI ρ + b.costAt OI (.cons (e.eval OI ρ) ρ) + 1
  | _, _, .op o a, ρ => a.costAt OI ρ + O.cost o + 1
  | _, _, .nil, _ => 1
  | _, _, .cons x l, ρ => x.costAt OI ρ + l.costAt OI ρ + 1
  | _, _, .len l, ρ => l.costAt OI ρ + 1
  | _, _, .take n l, ρ => n.costAt OI ρ + l.costAt OI ρ + min (n.eval OI ρ) (l.eval OI ρ).length + 1
  | _, _, .appendL a b, ρ => a.costAt OI ρ + b.costAt OI ρ + (a.eval OI ρ).length + 1
  | _, _, .findB l p, ρ =>
      l.costAt OI ρ +
        findCostAt (fun x => p.eval OI (.cons x ρ)) (fun x => p.costAt OI (.cons x ρ))
          (l.eval OI ρ) + 1
  | _, _, .anyB l p, ρ =>
      l.costAt OI ρ +
        findCostAt (fun x => p.eval OI (.cons x ρ)) (fun x => p.costAt OI (.cons x ρ))
          (l.eval OI ρ) + 1
  | _, _, .mapB l f, ρ =>
      l.costAt OI ρ + mapCostAt (fun x => f.costAt OI (.cons x ρ)) (l.eval OI ρ) + 1
  | _, _, .foldrB l z f, ρ =>
      l.costAt OI ρ + z.costAt OI ρ +
        foldrCostAt (fun x acc => f.eval OI (.cons x (.cons acc ρ)))
          (fun x acc => f.costAt OI (.cons x (.cons acc ρ))) (z.eval OI ρ) (l.eval OI ρ) + 1
  | _, _, .whileB b init step, ρ =>
      b.costAt OI ρ + init.costAt OI ρ +
        whileCostAt (fun s => step.eval OI (.cons s ρ)) (fun s => step.costAt OI (.cons s ρ))
          (b.eval OI ρ) (init.eval OI ρ) + 1
  | _, _, .mEmpty, _ => 1
  | _, _, .mGet (cap := cap) eqE ltE m key, ρ =>
      m.costAt OI ρ + key.costAt OI ρ + mapGetOverhead cap eqE.cost ltE.cost
  | _, _, .mSet (cap := cap) eqE ltE m key val, ρ =>
      m.costAt OI ρ + key.costAt OI ρ + val.costAt OI ρ + mapSetOverhead cap eqE.cost ltE.cost

/-! ## 5. Bounds on the Cost Annotation -/

/-- Every expression has a positive specialized cost annotation. -/
theorem Expr.costAt_pos {B : Type} {S : SortInterp B} {O : OpSig B} {OI : OpsInterp S O}
    {Γ : List (Ty B)} {t : Ty B} (e : Expr O Γ t) (ρ : Env S Γ) : 1 ≤ e.costAt OI ρ := by
  cases e with
  | nat k | mulK k _ | divK k _ | modK k _ =>
    have h := RAM.one_le_bitLength k
    simp only [Expr.costAt]
    omega
  | _ => simp only [Expr.costAt, mapGetOverhead, mapSetOverhead]; omega

/-- On loop-free expressions (`Expr.IsStatic`), `Expr.costAt` never exceeds `Expr.cost`. -/
theorem Expr.costAt_le_cost {B : Type} {S : SortInterp B} {O : OpSig B} (OI : OpsInterp S O)
    {Γ : List (Ty B)} {t : Ty B} (e : Expr O Γ t) (hs : e.IsStatic) (ρ : Env S Γ) :
    e.costAt OI ρ ≤ e.cost := by
  induction e with
  | var | unit | bool | nat | none | nil | mEmpty =>
    simp only [Expr.costAt, Expr.cost, le_refl]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | op _ _ ih | len _ ih =>
    have := ih hs ρ; simp only [Expr.costAt, Expr.cost]; omega
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2
  | and _ _ ih1 ih2 | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 =>
    have := ih1 hs.1 ρ; have := ih2 hs.2 ρ; simp only [Expr.costAt, Expr.cost]; omega
  | mGet _ _ _ _ _ _ ihm ihk =>
    have := ihm hs.2.2.1 ρ
    have := ihk hs.2.2.2 ρ
    simp only [Expr.costAt, Expr.cost]; omega
  | mSet _ _ _ _ _ _ _ ih1 ih2 ih3 =>
    have := ih1 hs.2.2.1 ρ
    have := ih2 hs.2.2.2.1 ρ
    have := ih3 hs.2.2.2.2 ρ
    simp only [Expr.costAt, Expr.cost]; omega
  | letE e b ihe ihb =>
    have := ihe hs.1 ρ; have := ihb hs.2 (.cons (e.eval OI ρ) ρ)
    simp only [Expr.costAt, Expr.cost]; omega
  | ite c a b ihc iha ihb =>
    have := ihc hs.1 ρ; have := iha hs.2.1 ρ; have := ihb hs.2.2 ρ
    simp only [Expr.costAt, Expr.cost]; split <;> omega
  | caseOpt e n s ihe ihn ihs =>
    have := ihe hs.1 ρ; have := ihn hs.2.1 ρ
    simp only [Expr.costAt, Expr.cost]
    split
    · omega
    · next x _ => have := ihs hs.2.2 (.cons x ρ); omega
  | caseSum e l r ihe ihl ihr =>
    have := ihe hs.1 ρ
    simp only [Expr.costAt, Expr.cost]
    split
    · next x _ => have := ihl hs.2.1 (.cons x ρ); omega
    · next y _ => have := ihr hs.2.2 (.cons y ρ); omega
  | caseList e n c ihe ihn ihc =>
    have := ihe hs.1 ρ; have := ihn hs.2.1 ρ
    simp only [Expr.costAt, Expr.cost]
    split
    · omega
    · next x tl _ => have := ihc hs.2.2 (.cons x (.cons tl ρ)); omega
  | take | appendL | findB | anyB | mapB | foldrB | whileB =>
    exact False.elim hs

end Cslib.Computability.CostedIR
