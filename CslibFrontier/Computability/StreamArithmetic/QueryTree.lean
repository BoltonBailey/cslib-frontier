/-
Copyright (c) 2026 Jonathan Katz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Katz
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Basic

/-!
# Uncompiled conditional query trees for signed-digit streams

This module provides uncompiled deterministic conditional query-tree semantics and active-query
tracing as an intermediate helper after, and not a formalization of,
[OpenAI2026LogSpace, Section 10.1, Lemma 10.2]. Native Turing-machine or counter-program space
realization of regenerated gate evaluation remains open and is tracked in #9181.

A `QueryProg Op Struct α` represents a deterministic finite query tree that:
* queries operand stream digits `(op, j)` (`queryDigit`),
* queries structural predicates `sOp` (`queryStruct`), and
* returns a value of type `α` (`ret`).

Continuations in `QueryProg` (`queryDigit`, `queryStruct`), post-processing maps
(`QueryProg.map`), and leaf predicates (`CondBoolTree.digitBit`) are arbitrary host Lean
functions. Accordingly, this module certifies only exact evaluation semantics (`eval`),
executed-query tracing (`activeQueries`) with unselected-branch exclusion, query substitution
(`substDigits`), and a query-count bound for `CondBoolTree.toQueryProg`. It makes no claim about
uniformity, computability, or Turing-machine workspace.

## Main definitions

* `Cslib.StreamArithmetic.QueryEvent`: a single executed operand-digit or structural query.
* `Cslib.StreamArithmetic.QueryProg`: uncompiled deterministic finite conditional query tree.
* `Cslib.StreamArithmetic.QueryProg.bind`: sequential composition of conditional query trees.
* `Cslib.StreamArithmetic.QueryProg.substDigits`: substitution of subprograms for operand digit
  queries.
* `Cslib.StreamArithmetic.CondBoolTree`: uncompiled conditional binary Boolean tree after
  [OpenAI2026LogSpace, Lemma 10.2].

## Main results

* `Cslib.StreamArithmetic.QueryProg.eval_bind`, `activeQueries_bind`: evaluation semantics and
  executed-query trace of sequential composition.
* `Cslib.StreamArithmetic.QueryProg.eval_substDigits`, `mem_activeQueries_substDigits`:
  evaluation semantics and executed-query characterization under digit substitution.
* `Cslib.StreamArithmetic.CondBoolTree.toQueryProg_eval`,
  `CondBoolTree.length_activeQueries_toQueryProg_le`: evaluation equivalence and short-circuiting
  query-count bound (`≤ 2 ^ depth`) for uncompiled `CondBoolTree` trees.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Section 10.1 (after Lemma 10.2; 23 September 2026, revision `7ef5c0cc`, not peer reviewed).
-/

public section

namespace Cslib.StreamArithmetic

universe u u' v w w'

/-- An oracle query event executed along the active branch of a `QueryProg`, recording the
requested operand/place or structural predicate. -/
inductive QueryEvent (Op : Type u) (Struct : Type v) : Type (max u v)
  | digit (op : Op) (place : ℕ)
  | struct (sOp : Struct)
  deriving DecidableEq

/-- Uncompiled deterministic finite conditional query tree over operand streams `Op` and
structural predicates `Struct`, returning `α`. Continuations are arbitrary host Lean functions;
this type carries no machine-space or uniformity semantics (see #9181). -/
inductive QueryProg (Op : Type u) (Struct : Type v) (α : Type w) : Type (max u v w)
  | ret (val : α)
  | queryDigit (op : Op) (place : ℕ) (next : ℤ → QueryProg Op Struct α)
  | queryStruct (sOp : Struct) (next : Bool → QueryProg Op Struct α)

namespace QueryProg

variable {Op : Type u} {Struct : Type v}

/-- Evaluate a `QueryProg` against operand streams `env` and structural predicates `sEnv`. -/
@[expose] def eval {α : Type w} (prog : QueryProg Op Struct α) (env : Op → ℕ → ℤ)
    (sEnv : Struct → Bool) : α :=
  match prog with
  | .ret val => val
  | .queryDigit op j next => eval (next (env op j)) env sEnv
  | .queryStruct sOp next => eval (next (sEnv sOp)) env sEnv

/-- Ordered trace of all oracle queries actually executed along `(env, sEnv)`. Unselected branches
are not traversed and do not appear in the trace. -/
@[expose] def activeQueries {α : Type w} (prog : QueryProg Op Struct α) (env : Op → ℕ → ℤ)
    (sEnv : Struct → Bool) : List (QueryEvent Op Struct) :=
  match prog with
  | .ret _ => []
  | .queryDigit op j next => .digit op j :: activeQueries (next (env op j)) env sEnv
  | .queryStruct sOp next => .struct sOp :: activeQueries (next (sEnv sOp)) env sEnv

/-- Host-level post-processing of the return value; preserves `activeQueries`. -/
@[expose] def map {α : Type w} {β : Type w'} (f : α → β) :
    QueryProg Op Struct α → QueryProg Op Struct β
  | .ret a => .ret (f a)
  | .queryDigit op j next => .queryDigit op j (fun d => map f (next d))
  | .queryStruct sOp next => .queryStruct sOp (fun b => map f (next b))

/-- Sequential composition of conditional query trees: run `p`, then pass its result to `k`. -/
@[expose] def bind {α : Type w} {β : Type w'}
    (p : QueryProg Op Struct α) (k : α → QueryProg Op Struct β) : QueryProg Op Struct β :=
  match p with
  | .ret a => k a
  | .queryDigit op j next => .queryDigit op j (fun d => bind (next d) k)
  | .queryStruct sOp next => .queryStruct sOp (fun b => bind (next b) k)

@[simp]
theorem eval_map {α : Type w} {β : Type w'} (f : α → β) (p : QueryProg Op Struct α)
    (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) :
    (p.map f).eval env sEnv = f (p.eval env sEnv) := by
  induction p with
  | ret _ => rfl
  | queryDigit _ _ _ ih | queryStruct _ _ ih => exact ih _

@[simp]
theorem activeQueries_map {α : Type w} {β : Type w'} (f : α → β) (p : QueryProg Op Struct α)
    (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) :
    (p.map f).activeQueries env sEnv = p.activeQueries env sEnv := by
  induction p with
  | ret _ => rfl
  | queryDigit _ _ _ ih | queryStruct _ _ ih => exact congrArg (_ :: ·) (ih _)

@[simp]
theorem eval_bind {α : Type w} {β : Type w'} (p : QueryProg Op Struct α)
    (k : α → QueryProg Op Struct β) (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) :
    (p.bind k).eval env sEnv = (k (p.eval env sEnv)).eval env sEnv := by
  induction p with
  | ret _ => rfl
  | queryDigit _ _ _ ih | queryStruct _ _ ih => exact ih _

@[simp]
theorem activeQueries_bind {α : Type w} {β : Type w'} (p : QueryProg Op Struct α)
    (k : α → QueryProg Op Struct β) (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) :
    (p.bind k).activeQueries env sEnv =
      p.activeQueries env sEnv ++ (k (p.eval env sEnv)).activeQueries env sEnv := by
  induction p with
  | ret _ => rfl
  | queryDigit _ _ _ ih | queryStruct _ _ ih =>
    simp only [bind, activeQueries, eval, List.cons_append]
    exact congrArg (_ :: ·) (ih _)

/-- Substitute child query trees `child op u` for every operand digit query `(op, u)` in `prog`.
Structural queries on `Struct` pass through unchanged. -/
@[expose] def substDigits {Op₂ : Type u'} {α : Type w}
    (prog : QueryProg Op Struct α) (child : Op → ℕ → QueryProg Op₂ Struct ℤ) :
    QueryProg Op₂ Struct α :=
  match prog with
  | .ret a => .ret a
  | .queryDigit op u next =>
      (child op u).bind (fun d => substDigits (next d) child)
  | .queryStruct sOp next =>
      .queryStruct sOp (fun b => substDigits (next b) child)

/-- Semantic soundness of `substDigits`: evaluating the composed query tree equals evaluating
`prog` against the stream environment produced by `child`. -/
theorem eval_substDigits {Op₂ : Type u'} {α : Type w}
    (prog : QueryProg Op Struct α) (child : Op → ℕ → QueryProg Op₂ Struct ℤ)
    (env₂ : Op₂ → ℕ → ℤ) (sEnv : Struct → Bool) :
    (prog.substDigits child).eval env₂ sEnv =
      prog.eval (fun op u => (child op u).eval env₂ sEnv) sEnv := by
  induction prog with
  | ret _ => rfl
  | queryDigit _ _ _ ih => simp only [substDigits, eval_bind, eval]; exact ih _
  | queryStruct _ _ ih => exact ih _

/-- Characterization of every oracle query emitted by `prog.substDigits child`: it is either a
pass-through structural query of `prog`, or a query emitted by `child op u` for some active digit
query `(op, u)` of `prog`. -/
theorem mem_activeQueries_substDigits {Op₂ : Type u'} {α : Type w}
    (prog : QueryProg Op Struct α) (child : Op → ℕ → QueryProg Op₂ Struct ℤ)
    (env₂ : Op₂ → ℕ → ℤ) (sEnv : Struct → Bool) {ev : QueryEvent Op₂ Struct}
    (hev : ev ∈ (prog.substDigits child).activeQueries env₂ sEnv) :
    (∃ sOp, QueryEvent.struct sOp ∈ prog.activeQueries
        (fun op u => (child op u).eval env₂ sEnv) sEnv ∧ ev = .struct sOp) ∨
      ∃ op u,
        QueryEvent.digit op u ∈ prog.activeQueries
          (fun op u => (child op u).eval env₂ sEnv) sEnv ∧
        ev ∈ (child op u).activeQueries env₂ sEnv := by
  induction prog with
  | ret _ => nomatch hev
  | queryDigit op u _ ih =>
    simp only [substDigits, activeQueries_bind, List.mem_append] at hev
    rcases hev with hevC | hevNext
    · exact .inr ⟨op, u, List.mem_cons_self, hevC⟩
    · exact (ih _ hevNext).imp (fun ⟨s, h, e⟩ => ⟨s, .tail _ h, e⟩)
        (fun ⟨o, u', h, hc⟩ => ⟨o, u', .tail _ h, hc⟩)
  | queryStruct sOp _ ih =>
    rcases List.mem_cons.mp hev with rfl | hevNext
    · exact .inl ⟨sOp, List.mem_cons_self, rfl⟩
    · exact (ih _ hevNext).imp (fun ⟨s, h, e⟩ => ⟨s, .tail _ h, e⟩)
        (fun ⟨o, u', h, hc⟩ => ⟨o, u', .tail _ h, hc⟩)

end QueryProg

section ConditionalBooleanTrees

/-- Uncompiled bounded-fan-in conditional Boolean tree after, and not a machine-space
formalization of, [OpenAI2026LogSpace, Lemma 10.2] (native space realization is tracked in #9181):
* constants `const b`,
* unary negation `notGate c`,
* binary `andGate c₁ c₂` and `orGate c₁ c₂`,
* conditional selector `condGate sel onTrue onFalse` (evaluates `sel` first, then only the
  selected branch),
* digit-bit leaf `digitBit op j bitPred` testing a host Lean predicate of digit `(op, j)`,
* structural leaf `structLeaf sOp`. -/
inductive CondBoolTree (Op : Type u) (Struct : Type v) : Type (max u v)
  | const (b : Bool)
  | notGate (child : CondBoolTree Op Struct)
  | andGate (left right : CondBoolTree Op Struct)
  | orGate (left right : CondBoolTree Op Struct)
  | condGate (sel onTrue onFalse : CondBoolTree Op Struct)
  | digitBit (op : Op) (place : ℕ) (bitPred : ℤ → Bool)
  | structLeaf (sOp : Struct)

namespace CondBoolTree

variable {Op : Type u} {Struct : Type v}

/-- Direct mathematical Boolean evaluation of a `CondBoolTree`. -/
@[expose] def eval (tree : CondBoolTree Op Struct) (env : Op → ℕ → ℤ)
    (sEnv : Struct → Bool) : Bool :=
  match tree with
  | .const b => b
  | .notGate c => !(c.eval env sEnv)
  | .andGate l r => l.eval env sEnv && r.eval env sEnv
  | .orGate l r => l.eval env sEnv || r.eval env sEnv
  | .condGate sel t f => if sel.eval env sEnv then t.eval env sEnv else f.eval env sEnv
  | .digitBit op j pred => pred (env op j)
  | .structLeaf sOp => sEnv sOp

/-- Longest root-to-leaf syntactic depth of a `CondBoolTree`. -/
@[expose] def depth : CondBoolTree Op Struct → ℕ
  | .const _ => 0
  | .notGate c => c.depth + 1
  | .andGate l r => max l.depth r.depth + 1
  | .orGate l r => max l.depth r.depth + 1
  | .condGate s t f => max s.depth (max t.depth f.depth) + 1
  | .digitBit _ _ _ => 0
  | .structLeaf _ => 0

/-- Uncompiled depth-first query-tree translation of a `CondBoolTree` (helper after, and not a
formalization of, [OpenAI2026LogSpace, Lemma 10.2]; native gate regeneration and stack-space
realization are tracked in #9181). Evaluating `condGate sel t f` queries `sel` first and then only
the selected branch. -/
@[expose] def toQueryProg : CondBoolTree Op Struct → QueryProg Op Struct Bool
  | .const b => .ret b
  | .notGate c => c.toQueryProg.map (! ·)
  | .andGate l r => l.toQueryProg.bind fun b₁ => r.toQueryProg.map (b₁ && ·)
  | .orGate l r => l.toQueryProg.bind fun b₁ => r.toQueryProg.map (b₁ || ·)
  | .condGate sel t f => sel.toQueryProg.bind fun b => if b then t.toQueryProg else f.toQueryProg
  | .digitBit op j pred => .queryDigit op j fun d => .ret (pred d)
  | .structLeaf sOp => .queryStruct sOp .ret

/-- Evaluation-equivalence helper for uncompiled `CondBoolTree.toQueryProg` (not a machine-space
formalization of [OpenAI2026LogSpace, Lemma 10.2]; see #9181). -/
@[simp]
theorem toQueryProg_eval (tree : CondBoolTree Op Struct)
    (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) :
    tree.toQueryProg.eval env sEnv = tree.eval env sEnv := by
  induction tree with
  | const _ | digitBit _ _ _ | structLeaf _ => rfl
  | notGate _ ih => simp only [toQueryProg, eval, QueryProg.eval_map, ih]
  | andGate _ _ ihl ihr | orGate _ _ ihl ihr =>
    simp only [toQueryProg, eval, QueryProg.eval_bind, QueryProg.eval_map, ihl, ihr]
  | condGate s _ _ ihs iht ihf =>
    simp only [toQueryProg, eval, QueryProg.eval_bind, ihs]
    cases s.eval env sEnv <;> simp [iht, ihf]

/-- Uncompiled query-count helper for `CondBoolTree.toQueryProg` (not a machine-space
formalization of [OpenAI2026LogSpace, Lemma 10.2]; see #9181): because `condGate` evaluates only
its selected branch, the number of executed leaf queries is at most `2 ^ tree.depth`. -/
theorem length_activeQueries_toQueryProg_le (tree : CondBoolTree Op Struct)
    (env : Op → ℕ → ℤ) (sEnv : Struct → Bool) :
    (tree.toQueryProg.activeQueries env sEnv).length ≤ 2 ^ tree.depth := by
  induction tree with
  | const _ | digitBit _ _ _ | structLeaf _ =>
    simp [toQueryProg, QueryProg.activeQueries, depth]
  | notGate _ ih =>
    simp only [toQueryProg, QueryProg.activeQueries_map, depth, Nat.pow_succ]
    omega
  | andGate l r ihl ihr | orGate l r ihl ihr =>
    simp only [toQueryProg, QueryProg.activeQueries_bind, QueryProg.activeQueries_map,
      List.length_append, depth, Nat.pow_succ]
    have hl : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have hr : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    omega
  | condGate s t f ihs iht ihf =>
    simp only [toQueryProg, QueryProg.activeQueries_bind, toQueryProg_eval,
      List.length_append, depth, Nat.pow_succ]
    have hs : 2 ^ s.depth ≤ 2 ^ max s.depth (max t.depth f.depth) :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    cases s.eval env sEnv
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hf : 2 ^ f.depth ≤ 2 ^ max s.depth (max t.depth f.depth) :=
        Nat.pow_le_pow_right (by decide) ((le_max_right _ _).trans (le_max_right _ _))
      omega
    · simp only [↓reduceIte]
      have ht : 2 ^ t.depth ≤ 2 ^ max s.depth (max t.depth f.depth) :=
        Nat.pow_le_pow_right (by decide) ((le_max_left _ _).trans (le_max_right _ _))
      omega

end CondBoolTree

end ConditionalBooleanTrees

end Cslib.StreamArithmetic
